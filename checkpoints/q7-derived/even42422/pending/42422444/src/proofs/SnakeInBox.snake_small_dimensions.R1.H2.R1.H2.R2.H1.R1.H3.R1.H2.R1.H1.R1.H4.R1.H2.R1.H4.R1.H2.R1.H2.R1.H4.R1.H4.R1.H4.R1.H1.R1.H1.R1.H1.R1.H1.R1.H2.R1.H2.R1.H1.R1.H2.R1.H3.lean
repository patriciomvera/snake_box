import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s36100 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 7674701308757696561188) (lf 57349)) (node (lf 53330676293661) (lf 10469212184) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033746499) (lf 1026943867054456884) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 7453160220494521352200) (lf 15369789635) (lf 15369789635))) (node (node (lf 110510650499205) (lf 3457393) (lf 7674737355146901635140) (lf 110510650499205)) (node (lf 6862972516324592599178) (lf 105563585773596) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5973352521) (lf 1008911876090396736) (lf 5973352521) (lf 5973352521)) (node (lf 15906726093) (lf 7674737322161552801800) (lf 15906726093) (lf 15906726093))) (node (node (lf 5435957261) (lf 85767544340491) (lf 5435957261) (lf 5435957261)) (node (lf 105564995960976) (lf 15033172020) (lf 105564995960976) (lf 105564995960976)) (node (lf 6375989323) (lf 9372063010803357253738) (lf 6375989323) (lf 6375989323)) (node (lf 17114783927) (lf 7305793435686459179020) (lf 17114783927) (lf 17114783927))) (node (node (lf 48930482233365) (lf 100061195714571) (lf 48930482233365) (lf 48930482233365)) (node (lf 855787295844221098) (lf 16643981398) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 66526426865689) (lf 134702523875376) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293453) (lf 7010501420816051503126) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335429) (lf 3227973) (lf 7674701309857208188966) (lf 1335429)) (node (lf 11476983971) (lf 13690830872) (lf 11476983971) (lf 11476983971)) (node (lf 97926681079912863791333380) (lf 9150485880549023481910) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099004218327990436) (lf 936823494652723208) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (node (lf 130304007577771) (lf 900805692213329948) (lf 130304007577771) (lf 130304007577771)) (node (lf 972888033719779464) (lf 1008916274136907848) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 131407411994831) (lf 7231790286609372577804) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1812111379) (lf 12482723851) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 139650191573046) (lf 1499191) (lf 1499191)) (node (lf 6510223439) (lf 1103472078054785036) (lf 6510223439) (lf 6510223439)) (node (lf 2007229) (lf 7010456383720266088468) (lf 2007229) (lf 2007229))) (node (node (lf 10671579283) (lf 1144016568389681163) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956087) (lf 819749693805723692) (lf 69823350956087) (lf 69823350956087)) (node (lf 14899888330) (lf 1103500669115629636) (lf 14899888330) (lf 14899888330)) (node (lf 3326231) (lf 7305766419586253045782) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483101701) (lf 3211601) (lf 936849889374634032) (lf 2483101701)) (node (lf 125355399856260) (lf 136347495333912) (lf 125355399856260) (lf 125355399856260)) (node (lf 56629748359235) (lf 9150639002936354357302) (lf 56629748359235) (lf 56629748359235)) (node (lf 1108016365720846534) (lf 7969741112153366380552) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 7526974222789667537028) (lf 94560952975371) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488437388) (lf 900805693153017884) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15772246211) (lf 1117004865827668044) (lf 15772246211) (lf 15772246211)) (node (lf 202317522141232) (lf 7305604284502109274124) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 29139004497941) (lf 15436177510) (lf 29139004497941) (lf 29139004497941)) (node (lf 100617327796375) (lf 125357211287616) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008921229322158224) (lf 1103500665894404116) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1153061708850118878) (lf 7969732111551181389844) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 103914386186389) (lf 112155958018059) (lf 103914386186389) (lf 103914386186389)) (node (lf 105015911309471) (lf 9371846803936382615596) (lf 105015911309471) (lf 105015911309471)) (node (lf 12913288357382309134366) (lf 6051162634893771505672) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3309861) (lf 7231889373497756303386) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 909834889216999492) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 125351037141016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 8412724206189379584058) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630363545429098570) (lf 882806691161735176) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1433745) (lf 128649974185995) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 109962706092076) (lf 11745452199) (lf 11745452199)) (node (lf 112713566560397) (lf 1144040757645852756) (lf 112713566560397) (lf 112713566560397)) (node (lf 1108019663920054450) (lf 7305676342096147333132) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 47832446984211) (lf 1053936877918584843) (lf 47832446984211) (lf 47832446984211)) (node (lf 136352328261814) (lf 125358016593996) (lf 136352328261814) (lf 136352328261814)) (node (lf 103367511405016791359471638) (lf 1103489671851704356) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260675) (lf 7674701299961603538964) (lf 3260675) (lf 3260675))) (node (node (lf 4228112407) (lf 125351037157387) (lf 4228112407) (lf 4228112407)) (node (lf 175926222913568) (lf 1008908577555300404) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510223393) (lf 7010429355525432049672) (lf 6510223393) (lf 6510223393)) (node (lf 3178801) (lf 130854232637472) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548869) (lf 3211583) (lf 8781415882289246978086) (lf 548869)) (node (lf 87046200935750735069642768) (lf 918820090991050776) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15235326147) (lf 1144039658134208564) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 693629111553441800) (lf 15504007331) (lf 15504007331))) (node (node (lf 109960357789828) (lf 3506547) (lf 109960357789828) (lf 109960357789828)) (node (lf 8633913991695749628042) (lf 10469687324) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912455614661) (lf 1008911876090413120) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906480301) (lf 8191264170624869285896) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288604689) (lf 1008892084880637963) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 16643981364) (lf 3959857203) (lf 3959857203)) (node (lf 7449862223) (lf 134699301470216) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161176) (lf 8781650055176219508748) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10330573011789929414664) (lf 1035927979182309430) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 855786745484361882) (lf 128657893703776) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 103971162662587912732344344) (lf 1103496269726875696) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3244303) (lf 7969759134248457289750) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335431) (lf 3227975) (lf 828759099868315690) (lf 1335431)) (node (lf 15235113123) (lf 15301640216) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311491) (lf 9371864823832450269238) (lf 125907840311491) (lf 125907840311491)) (node (lf 7449927751) (lf 6493992579054663139336) (lf 7449927751) (lf 7449927751))) (node (node (lf 80999653353768227677749252) (lf 3539327) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125901) (lf 1144000075715215388) (lf 130303739125901) (lf 130303739125901)) (node (lf 58829174317131) (lf 1144024264971288648) (lf 58829174317131) (lf 58829174317131)) (node (lf 140203773452495) (lf 7969660049559096819724) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3422773267) (lf 13422878792) (lf 3422773267) (lf 3422773267)) (node (lf 11437512780695877238806) (lf 12482936890) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 101553310987325458780586000) (lf 1103486371706159116) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 69826438225983) (lf 747678904554356756) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1286173) (lf 105558753935371) (lf 1286173) (lf 1286173)) (node (lf 96114251527134608588390430) (lf 7527091331768779194412) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 122059885199514) (lf 1103500669249847366) (lf 122059885199514) (lf 122059885199514)) (node (lf 3244315) (lf 7969876227838769135638) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630618117) (lf 3539285) (lf 7305766433879904206896) (lf 4630618117)) (node (lf 56628540203047) (lf 1026920777309929496) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217785703672605851654) (lf 8412580091001303466042) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720617126) (lf 828755799051681800) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 385041) (lf 105557411430411) (lf 385041) (lf 385041)) (node (lf 4228259887) (lf 918820091528314908) (lf 4228259887) (lf 4228259887)) (node (lf 5436448843) (lf 9372062994310682837068) (lf 5436448843) (lf 5436448843)) (node (lf 679987) (lf 765688905285763084) (lf 679987) (lf 679987))) (node (node (lf 83417800140907063963435012) (lf 16644137080) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135801968320663) (lf 112163608428616) (lf 135801968320663) (lf 135801968320663)) (node (lf 5839151123) (lf 1103490770423824406) (lf 5839151123) (lf 5839151123)) (node (lf 17249067257) (lf 7969741118750436147220) (lf 17249067257) (lf 17249067257))) (node (node (lf 103364630364308) (lf 1053954470104891403) (lf 103364630364308) (lf 103364630364308)) (node (lf 140200551833775) (lf 1008900880974118956) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202833862863) (lf 828739306377019400) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260711) (lf 7969759136447480545306) (lf 3260711) (lf 3260711)))) (node (node (node (lf 319495) (lf 3228009) (lf 936857586492899398) (lf 319495)) (node (lf 58827831894059) (lf 123151745466392) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933703852103) (lf 9372062984415078187066) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407546245323) (lf 972878683709308936) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1695883) (lf 774704900767711243) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 123156845821996) (lf 16040452263) (lf 16040452263)) (node (lf 130305886822541) (lf 1026943867054456918) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147495) (lf 828759097855049740) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517546408279781031942) (lf 102258474123275) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414164371814629418) (lf 139651667968076) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526426882133) (lf 1103500666968145956) (lf 66526426882133) (lf 66526426882133)) (node (lf 3547567) (lf 7453376399873705295892) (lf 3547567) (lf 3547567))) (node (node (lf 12819095707) (lf 1117015862219309152) (lf 12819095707) (lf 12819095707)) (node (lf 141300197744825) (lf 1026926274868150324) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345490641) (lf 7969660047360073564168) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309873) (lf 972891874627551264) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548875) (lf 3375425) (lf 882806693175001126) (lf 548875)) (node (lf 2617548835) (lf 1116978477548142616) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 9150422830154240180278) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 7305604282303086018568) (lf 1876069) (lf 1876069))) (node (node (lf 106507) (lf 3424633) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 136349911810076) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614601) (lf 9372062987713613070400) (lf 114912455614601) (lf 114912455614601)) (node (lf 8523735147) (lf 5682263784414951669772) (lf 8523735147) (lf 8523735147))) (node (node (lf 11879456909) (lf 1116978477548142603) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 109963377180726) (lf 12282388627) (lf 12282388627)) (node (lf 16040730831) (lf 1103486371437723656) (lf 16040730831) (lf 16040730831)) (node (lf 1153058410315284664) (lf 828744804740546580) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10404098780955983101962) (lf 918836583665713163) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953559213) (lf 136354743648356) (lf 12953559213) (lf 12953559213)) (node (lf 136354476007624) (lf 134703329247300) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195157) (lf 855785094336987158) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597579) (lf 3162443) (lf 7674701312056231444522) (lf 1597579)) (node (lf 55528894275589) (lf 17046683672) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907840311429) (lf 1035927976699134006) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808136231) (lf 6272640657369000624136) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95118293082253) (lf 9060401163) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577741) (lf 819740899725983772) (lf 130304007577741) (lf 130304007577741)) (node (lf 12175328513094792527882) (lf 9150611991234194735176) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1076488969238724782) (lf 6272568601973985820684) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14161191059) (lf 1106006) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 128655343566906) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085556937) (lf 1103512759985618956) (lf 123709085556937) (lf 123709085556937)) (node (lf 141304358953183) (lf 855765297221861396) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 15944730714125) (lf 1116998270033264704) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405471) (lf 8412553061706957799468) (lf 106115691405471) (lf 106115691405471)) (node (lf 696397) (lf 1103500669518282826) (lf 696397) (lf 696397)) (node (lf 3522845) (lf 7969930271034297679894) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000343173) (lf 3178841) (lf 7969885249331675054128) (lf 10000343173)) (node (lf 10847144912193109417990) (lf 109956800512024) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127007083520195) (lf 8265042167208377647162) (lf 127007083520195) (lf 127007083520195)) (node (lf 843849) (lf 7969759126551875895304) (lf 843849) (lf 843849))) (node (node (lf 385031) (lf 9060384792) (lf 385031) (lf 385031)) (node (lf 7449468971) (lf 1026906483659014172) (lf 7449468971) (lf 7449468971)) (node (lf 5167996941) (lf 1026943867054456916) (lf 5167996941) (lf 5167996941)) (node (lf 2007251) (lf 909804095509102604) (lf 2007251) (lf 2007251))) (node (node (lf 85771907383428) (lf 819749693805658123) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076626847213796245654) (lf 125357748158536) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48933972254741) (lf 16443179040) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249018049) (lf 855785094202769428) (lf 17249018049) (lf 17249018049))) (node (node (lf 1302559) (lf 9328836692) (lf 1302559) (lf 1302559)) (node (lf 9371810785588751548574) (lf 864791188308672564) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1144037465621381278) (lf 7969624018563054534664) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3195179) (lf 936839987327189024) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1368199) (lf 3457387) (lf 1071971072872398928) (lf 1368199)) (node (lf 90068884532267570048622602) (lf 1117015860944044056) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933166964745) (lf 8412616123096857378880) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411765419) (lf 7453340364479616499720) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433759) (lf 819740903416971292) (lf 1433759) (lf 1433759)) (node (lf 4362477613) (lf 139649520484396) (lf 4362477613) (lf 4362477613)) (node (lf 1062962225558880396) (lf 8634103170363527299168) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523800663) (lf 882806691430170636) (lf 8523800663) (lf 8523800663))) (node (node (lf 819742003734659206) (lf 5637570571) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11584834533905444192282) (lf 15435874388) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66526426882121) (lf 134702523793446) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227913) (lf 7674755343157132083220) (lf 3227913) (lf 3227913))) (node (node (lf 14966841503) (lf 1117018059967332363) (lf 14966841503) (lf 14966841503)) (node (lf 869299194305118384) (lf 1008916274136809524) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 140752589668568) (lf 6051207670890045292552) (lf 140752589668568) (lf 140752589668568)) (node (lf 3473717) (lf 828755800930730020) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 972878685722574886) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 12214255640) (lf 11208532131) (lf 11208532131)) (node (lf 55530505183301) (lf 7527172402059630149686) (lf 55530505183301) (lf 55530505183301)) (node (lf 125909316706469) (lf 101164196823048) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1155211) (lf 3219847) (lf 1155211) (lf 1155211)) (node (lf 1351104630041640972) (lf 7379472334386467536924) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 119310502109321) (lf 8412634141893413404744) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826438324327) (lf 6272559594774731063308) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14027202705) (lf 11543863340) (lf 14027202705) (lf 14027202705)) (node (lf 169328347856932) (lf 123157516910646) (lf 169328347856932) (lf 169328347856932)) (node (lf 14966972615) (lf 1103496267042521096) (lf 14966972615) (lf 14966972615)) (node (lf 2105589) (lf 7969669061156398088212) (lf 2105589) (lf 2105589))) (node (node (lf 10671595675) (lf 1026922976333217803) (lf 10671595675) (lf 10671595675)) (node (lf 1564735) (lf 139653412798566) (lf 1564735) (lf 1564735)) (node (lf 14967005387) (lf 1103489673596534846) (lf 14967005387) (lf 14967005387)) (node (lf 3211543) (lf 972878684648833046) (lf 3211543) (lf 3211543)))) (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 8781541985277836836906) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 100059182432280) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026930679425286276) (lf 1116992771199778870) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135805726941383) (lf 7231871349203642138632) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112710479093893) (lf 85771235328024) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709976289488486564) (lf 864776896133988380) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 129206375243971) (lf 9371999941716876279880) (lf 129206375243971) (lf 129206375243971)) (node (lf 909393) (lf 6125012663782550487052) (lf 909393) (lf 909393))) (node (node (lf 12013756563) (lf 15301640203) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 112163071557696) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008921229322191048) (lf 1103478675661520916) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140204310388959) (lf 972858889278324756) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 2214830093) (lf 109960491597896) (lf 2214830093) (lf 2214830093)) (node (lf 140200686117047) (lf 900814489246040108) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825498701911) (lf 5460866824533992112136) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277089) (lf 855768595756744730) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074117765) (lf 3162463) (lf 936853188446388286) (lf 11074117765)) (node (lf 819750800901554310) (lf 112155823800344) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1035937878814244998) (lf 1008908577555513402) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 991305) (lf 7010555456314998652936) (lf 991305) (lf 991305))) (node (node (lf 81605370723245044590002182) (lf 123154362794008) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 11543150636) (lf 11879702699) (lf 11879702699)) (node (lf 12248998395249496195084) (lf 1053967664244621396) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2023603) (lf 828753600296828940) (lf 2023603) (lf 2023603))) (node (node (lf 10470203524) (lf 94567328809004) (lf 10470203524) (lf 10470203524)) (node (lf 12886417590) (lf 139651399532616) (lf 12886417590) (lf 12886417590)) (node (lf 52232775720983) (lf 1103475378200330276) (lf 52232775720983) (lf 52232775720983)) (node (lf 3187075) (lf 999900282278887444) (lf 3187075) (lf 3187075))) (node (node (lf 6375612447) (lf 128649974677515) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 1026920777309929524) (lf 1581121) (lf 1581121)) (node (lf 53332690018385) (lf 6124985639985762959368) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375405) (lf 107764488110112) (lf 3375405) (lf 3375405)))) (node (node (node (lf 79791760533807327459983364) (lf 3285391) (lf 8781532989073698357310) (lf 79791760533807327459983364)) (node (lf 102815948431523) (lf 94568469331996) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535120437257) (lf 918839882737614912) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071986469458493610) (lf 7674728314962298044424) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1187857) (lf 900805696709787676) (lf 1187857) (lf 1187857)) (node (lf 864788446912544912) (lf 13422362676) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5436465223) (lf 9372063005305799114848) (lf 5436465223) (lf 5436465223)) (node (lf 17114800375) (lf 7231979437793722482700) (lf 17114800375) (lf 17114800375))) (node (node (lf 18143619768329) (lf 126452897726516) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911276715) (lf 15033172054) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526963769429) (lf 1103500667102363686) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178765) (lf 101165136347158) (lf 3178765) (lf 3178765))) (node (node (lf 18143888220177) (lf 1144040758518464614) (lf 18143888220177) (lf 18143888220177)) (node (lf 1153027620096901296) (lf 126450682986548) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7181475939) (lf 828744803935240200) (lf 7181475939) (lf 7181475939)) (node (lf 3408183) (lf 855785095276511268) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 90117) (lf 3440955) (lf 7969849213937586257956) (lf 90117)) (node (lf 35736342700049) (lf 774704900767711256) (lf 35736342700049) (lf 35736342700049)) (node (lf 13356277955) (lf 1035951066443415604) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 7674521149379438624776) (lf 15369789603) (lf 15369789603))) (node (node (lf 79174032212100) (lf 3482023) (lf 7969930297422576746566) (lf 79174032212100)) (node (lf 8633859947400709554314) (lf 109961632350236) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852041) (lf 1026926274868314176) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726061) (lf 7969885227341442498568) (lf 15906726061) (lf 15906726061))) (node (node (lf 2214731785) (lf 85771235786780) (lf 2214731785) (lf 2214731785)) (node (lf 105564995944592) (lf 15301640244) (lf 105564995944592) (lf 105564995944592)) (node (lf 7449731147) (lf 1103458883646619656) (lf 7449731147) (lf 7449731147)) (node (lf 16577781943) (lf 7969885229540465754124) (lf 16577781943) (lf 16577781943))) (node (node (lf 48929945329673) (lf 100064886947894) (lf 48929945329673) (lf 48929945329673)) (node (lf 855787295844221082) (lf 17046683734) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66526963769417) (lf 1103489672657010736) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326221) (lf 7969732112650693017622) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597573) (lf 3342661) (lf 7674737338654227218470) (lf 1597573)) (node (lf 12013854883) (lf 688152) (lf 12013854883) (lf 12013854883)) (node (lf 97926681115941660810297348) (lf 918834385179476022) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074083391570215076) (lf 972852292208558088) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 42334217707533) (lf 3441023) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915460059301) (lf 1026906483658752028) (lf 103915460059301) (lf 103915460059301)) (node (lf 972891882211819656) (lf 1026930672914825288) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 131407411994799) (lf 7305577262904345001996) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3422724115) (lf 12483387450) (lf 3422724115) (lf 3422724115)) (node (lf 34638307581975) (lf 105565599039546) (lf 34638307581975) (lf 34638307581975)) (node (lf 5436448841) (lf 1103475376589717516) (lf 5436448841) (lf 5436448841)) (node (lf 1941693) (lf 7305604288900155785236) (lf 1941693) (lf 1941693))) (node (node (lf 12550660251) (lf 900825483422728203) (lf 12550660251) (lf 12550660251)) (node (lf 34638576148527) (lf 94563637559340) (lf 34638576148527) (lf 34638576148527)) (node (lf 14899888282) (lf 1103512763743715396) (lf 14899888282) (lf 14899888282)) (node (lf 3408153) (lf 7674701301061115166742) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 972878686393663536) (lf 4630585349)) (node (lf 1026915284114751620) (lf 139646432870424) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 47834058006599) (lf 9372062982216054931510) (lf 47834058006599) (lf 47834058006599)) (node (lf 1108016365720846502) (lf 8191102041038283653128) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 7527046280383705464964) (lf 9060122648) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 8265042150715703230492) (lf 1433647) (lf 1433647)) (node (lf 8634004080183119200394) (lf 1117004865827684428) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974947) (lf 7453178237092054122508) (lf 974947) (lf 974947))) (node (node (lf 46731190542357) (lf 15704612970) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015642742935) (lf 128655746220096) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008921229187940496) (lf 134700240994326) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1153061708850118846) (lf 828753600833699860) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 103914386186381) (lf 1008918473160097803) (lf 103914386186381) (lf 103914386186381)) (node (lf 140200551866551) (lf 918828887621337132) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101321423) (lf 6124949611188743929864) (lf 15101321423) (lf 15101321423)) (node (lf 3162407) (lf 7305676349792728727578) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3342687) (lf 936856486981271620) (lf 1105927)) (node (lf 1400875) (lf 126450682986520) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 9150593969139103825978) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630363545429098538) (lf 891813890416492552) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695889) (lf 136348502523928) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 112161729380396) (lf 12819226795) (lf 12819226795)) (node (lf 130306155323589) (lf 1117021358502264916) (lf 130306155323589) (lf 130306155323589)) (node (lf 2040053) (lf 7453250294686092181516) (lf 2040053) (lf 2040053))) (node (node (lf 84022336846697872777953286) (lf 1116987273641295883) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16644571321) (lf 126457528238156) (lf 16644571321) (lf 16644571321)) (node (lf 1777753) (lf 1103490771363348516) (lf 1777753) (lf 1777753)) (node (lf 3318163) (lf 7969849205141493235732) (lf 3318163) (lf 3318163))) (node (node (lf 6375596055) (lf 128649974693899) (lf 6375596055) (lf 6375596055)) (node (lf 106115691421881) (lf 900825483422728244) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332287299617) (lf 7231790284410349322248) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211569) (lf 891820483057057824) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 155655) (lf 3244351) (lf 828759099599880230) (lf 155655)) (node (lf 87046201075363972919820304) (lf 85767544340504) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13624729795) (lf 7527109351664846848054) (lf 13624729795) (lf 13624729795)) (node (lf 15772442819) (lf 6125012661583527231496) (lf 15772442819) (lf 15772442819))) (node (node (lf 109960827576454) (lf 3252619) (lf 109960827576454) (lf 109960827576454)) (node (lf 1417261) (lf 123155772080156) (lf 1417261) (lf 1417261)) (node (lf 119310502125765) (lf 1026926274868330560) (lf 119310502125765) (lf 119310502125765)) (node (lf 1067481769849749676) (lf 7969930263337716285448) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5436088337) (lf 1026906483658555403) (lf 5436088337) (lf 5436088337)) (node (lf 3959873587) (lf 17046683700) (lf 3959873587) (lf 3959873587)) (node (lf 14027448523) (lf 1103472077786349576) (lf 14027448523) (lf 14027448523)) (node (lf 136905775325369) (lf 5682272796012252938260) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1269787) (lf 1116992771199516683) (lf 1269787) (lf 1269787)) (node (lf 12953559227) (lf 136354475212896) (lf 12953559227) (lf 12953559227)) (node (lf 103972048137830297584074776) (lf 1103500667773452336) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3260687) (lf 8781415873493153955862) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597575) (lf 3260743) (lf 972878685991010346) (lf 1597575)) (node (lf 8338730055520019054755) (lf 15435874328) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840344261) (lf 100061330178102) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927719) (lf 7010501413119470108680) (lf 7449927719) (lf 7449927719))) (node (node (lf 81000833945388945089052676) (lf 9059893259) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 7084369465202851627036) (lf 97318390243469) (lf 97318390243469)) (node (lf 12175202411205714526218) (lf 8634085142770878251080) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 140203773452463) (lf 8191020978444014092300) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10134659219) (lf 13691314252) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091763) (lf 12482953274) (lf 105015777091763) (lf 105015777091763)) (node (lf 114912858317001) (lf 1103490769752735756) (lf 114912858317001) (lf 114912858317001)) (node (lf 1720444884563640414) (lf 765693303332274196) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 18143888236565) (lf 105558888153099) (lf 18143888236565) (lf 18143888236565)) (node (lf 96114251522628260181950494) (lf 819749695819005996) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 794709) (lf 1103503967784779846) (lf 794709) (lf 794709)) (node (lf 3277083) (lf 7674737329858134196246) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 7674701315354766327856) (lf 4630683653)) (node (lf 10846928735012479320070) (lf 105558753935384) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217821732469624815622) (lf 9150449853951027707962) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870067985174806694) (lf 7010528434717234380808) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647185) (lf 109960223064088) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 8265060165114212745244) (lf 7449485359) (lf 7449485359)) (node (lf 44535388921869) (lf 123151745466452) (lf 44535388921869) (lf 44535388921869)) (node (lf 1666396739890462770) (lf 101164465258508) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 83418980732527781374738436) (lf 17046683659) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7010591510958326464662) (lf 13422461000) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728707) (lf 1103500666028621846) (lf 1728707) (lf 1728707)) (node (lf 17249067233) (lf 7453250299084138692628) (lf 17249067233) (lf 17249067233))) (node (node (lf 103364630364300) (lf 1117004865827602443) (lf 103364630364300) (lf 103364630364300)) (node (lf 140200551833759) (lf 1116987273641623596) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202833862815) (lf 7010393326728413020168) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309863) (lf 8781415875692177211418) (lf 3309863) (lf 3309863)))) (node (node (node (lf 581639) (lf 3309929) (lf 1071965575314260038) (lf 581639)) (node (lf 58827831861283) (lf 125351037157400) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436416071) (lf 7527172407557188288576) (lf 5436416071) (lf 5436416071)) (node (lf 130307900137643) (lf 999900281473581064) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1302663) (lf 85770967089180) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 125355869110316) (lf 16040583343) (lf 16040583343)) (node (lf 1062963875027697860) (lf 1117015860944044118) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8121147479) (lf 7010555458514021908492) (lf 8121147479) (lf 8121147479))) (node (node (lf 86871553228934) (lf 105557411659787) (lf 86871553228934) (lf 86871553228934)) (node (lf 1414164371814629402) (lf 704596) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 48934106603545) (lf 1103503965503078436) (lf 48934106603545) (lf 48934106603545)) (node (lf 3383707) (lf 7674737328758622568468) (lf 3383707) (lf 3383707))) (node (node (lf 14966579355) (lf 1144037459110920203) (lf 14966579355) (lf 14966579355)) (node (lf 141300197744817) (lf 918844280247222324) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345441489) (lf 8191020976244990836744) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375413) (lf 828753601907441700) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286739) (lf 3408193) (lf 891813892429758502) (lf 286739)) (node (lf 2885984291) (lf 1144000075715018776) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 7527136373262611120182) (lf 15235375299) (lf 15235375299)) (node (lf 6778560549) (lf 7453178234893030866952) (lf 6778560549) (lf 6778560549))) (node (node (lf 221195) (lf 3449251) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 139648446742556) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502125705) (lf 918844280784126024) (lf 119310502125705) (lf 119310502125705)) (node (lf 8523735143) (lf 666609712812425228) (lf 8523735143) (lf 8523735143))) (node (node (lf 14026940557) (lf 1144000075715018763) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 112162400469046) (lf 12550824099) (lf 12550824099)) (node (lf 13893198023) (lf 1103489669972656136) (lf 13893198023) (lf 13893198023)) (node (lf 9445854497302812229816) (lf 7010438369321756573716) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10404224882845061103626) (lf 102260219002891) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12953559197) (lf 139653278580836) (lf 12953559197) (lf 12953559197)) (node (lf 15034163400) (lf 134704134553680) (lf 15034163400) (lf 15034163400)) (node (lf 3227925) (lf 882806692101259286) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335443) (lf 3195211) (lf 7453367404769078444074) (lf 1335443)) (node (lf 10773132750418740527108) (lf 94561490010136) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026932878649893058) (lf 1053942375477051446) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 131407143526599) (lf 6494001586253917896712) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112710479126669) (lf 136348770959367) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915460010125) (lf 8412535038512355262492) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893214411) (lf 8634112164368642523208) (lf 13893214411) (lf 13893214411)) (node (lf 1144045712696787118) (lf 7305586270103599759372) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10403111059) (lf 15033491552) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091735) (lf 136351925076026) (lf 105015777091735) (lf 105015777091735)) (node (lf 114912724066449) (lf 1103464382010146836) (lf 114912724066449) (lf 114912724066449)) (node (lf 141304358887647) (lf 891794094777696276) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1946378253) (lf 918844280247222283) (lf 1946378253) (lf 1946378253)) (node (lf 140200686117051) (lf 7379562415175108132908) (lf 140200686117051) (lf 140200686117051)) (node (lf 696349) (lf 1103512764146368586) (lf 696349) (lf 696349)) (node (lf 3178785) (lf 8781623039076013375510) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074084997) (lf 3227993) (lf 7969930285327948841008) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 109956934729752) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127007486189767) (lf 9150485882748046737466) (lf 127007486189767) (lf 127007486189767)) (node (lf 991333) (lf 8191120055436793167880) (lf 991333) (lf 991333))) (node (node (lf 385055) (lf 5637341195) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 1035913683047972892) (lf 4228243495) (lf 4228243495)) (node (lf 44535388872717) (lf 1053965465221333076) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007219) (lf 972854491231813644) (lf 2007219) (lf 2007219))) (node (node (lf 10470203538) (lf 837764092583575563) (lf 10470203538) (lf 10470203538)) (node (lf 9076653869361651826838) (lf 126457259802696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5704818709) (lf 134703462531104) (lf 5704818709) (lf 5704818709)) (node (lf 17248821441) (lf 882806691967041556) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214846491) (lf 123154631229524) (lf 2214846491) (lf 2214846491)) (node (lf 9371810785588751483038) (lf 918834384642424884) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1843297) (lf 5534689829625983565832) (lf 1843297) (lf 1843297)) (node (lf 3244331) (lf 909820588183601184) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1630343) (lf 3539307) (lf 7305793463174249873470) (lf 1630343)) (node (lf 90068884532267569981440010) (lf 1117018059967332376) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 4899528713) (lf 8486403099391829803072) (lf 4899528713) (lf 4899528713)) (node (lf 129207851638955) (lf 7969849198544423469064) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695903) (lf 837755296490422283) (lf 1695903) (lf 1695903)) (node (lf 11215908654132681342992) (lf 12214255668) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1062963875027648652) (lf 9150612004428334268512) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8523800631) (lf 891813890684928012) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143619768341) (lf 9328820276) (lf 18143619768341) (lf 18143619768341)) (node (lf 105016045559979) (lf 15704342612) (lf 105016045559979) (lf 105016045559979)) (node (lf 48934106505241) (lf 1103489671985922086) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260681) (lf 7969930269934786052116) (lf 3260681) (lf 3260681))) (node (node (lf 999903581552459926) (lf 1144039658134208523) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231151800) (lf 1026930672914726964) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589668560) (lf 6124994647185017716744) (lf 140752589668560) (lf 140752589668560)) (node (lf 3506485) (lf 7010528450110397169700) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 999900283486847014) (lf 1106053)) (node (lf 11476967587) (lf 12482723864) (lf 11476967587) (lf 11476967587)) (node (lf 55531042054213) (lf 900819986669961270) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497435301) (lf 882780298318970888) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1269899) (lf 3416479) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 774704903452196892) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311039013001) (lf 8633995070778330677320) (lf 119311039013001) (lf 119311039013001)) (node (lf 61030076833839) (lf 6493920523659648335884) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 936845489248239752) (lf 425995) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 169328347856916) (lf 125356540198966) (lf 169328347856916) (lf 169328347856916)) (node (lf 16040714439) (lf 1103500665089097736) (lf 16040714439) (lf 16040714439)) (node (lf 2105581) (lf 693635708623208468) (lf 2105581) (lf 2105581))) (node (node (lf 102814874558611) (lf 1053944574500093963) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356244535) (lf 136355146301546) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967005339) (lf 1103512763341062206) (lf 14967005339) (lf 14967005339)) (node (lf 3227927) (lf 999900282413105174) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1089541) (lf 3375437) (lf 7969903260431649685546) (lf 1089541)) (node (lf 94569074278532) (lf 109955995041816) (lf 94569074278532) (lf 94569074278532)) (node (lf 1026932878448541828) (lf 8412724203990356328502) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805726941351) (lf 7305658325498614562824) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112711552835717) (lf 1105944) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707655931444491223180) (lf 8412580074508629049372) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772262603) (lf 9372062992111659581512) (lf 15772262603) (lf 15772262603)) (node (lf 909361) (lf 6272586616372495335436) (lf 909361) (lf 909361))) (node (node (lf 14161240211) (lf 15301959780) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669463) (lf 12885590080) (lf 135802102669463) (lf 135802102669463)) (node (lf 8265082710607389065360) (lf 134702523645972) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 140204310388927) (lf 1071938082556870676) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1946329101) (lf 1026930672914726923) (lf 1946329101) (lf 1946329101)) (node (lf 140200686117039) (lf 8265042159511796252716) (lf 140200686117039) (lf 140200686117039)) (node (lf 12913153249393488019486) (lf 5534653800828964536328) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3326241) (lf 891797393312579610) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13221601413) (lf 3211615) (lf 972881985465417790) (lf 13221601413)) (node (lf 1035923583015338118) (lf 1026932871938015256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035941177416278150) (lf 1026922976333430842) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1621361843396968520) (lf 7305703361494888349704) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 1187979) (lf 125353386082328) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 100067101294636) (lf 11879702695) (lf 11879702695)) (node (lf 114912724082885) (lf 1117018059967332436) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859795) (lf 8191102043237306908684) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 1026915279751708683) (lf 1237015) (lf 1237015)) (node (lf 136352328261814) (lf 13690896460) (lf 136352328261814) (lf 136352328261814)) (node (lf 48934106488855) (lf 1103478676735262756) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195139) (lf 1071957876316946452) (lf 3195139) (lf 3195139))) (node (node (lf 2080595991) (lf 136347495596043) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 1035927976698888244) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690018337) (lf 6272559592575707807752) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391789) (lf 114361557975072) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9740205138888510980100) (lf 3309935) (lf 7674737351848366751806) (lf 9740205138888510980100)) (node (lf 129204227498147) (lf 10469408796) (lf 129204227498147) (lf 129204227498147)) (node (lf 5973286981) (lf 8265060184905422045248) (lf 5973286981) (lf 5973286981)) (node (lf 1062978719843958954) (lf 7969876220142187741192) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1140957193) (lf 918820090991050763) (lf 1140957193) (lf 1140957193)) (node (lf 105564995961004) (lf 13690830900) (lf 105564995961004) (lf 105564995961004)) (node (lf 6376005711) (lf 9150621013826612281444) (lf 6376005711) (lf 6376005711)) (node (lf 16712130791) (lf 7305766414088694906892) (lf 16712130791) (lf 16712130791))) (node (node (lf 48930482233367) (lf 136347495333899) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015911276699) (lf 15301640278) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287332377) (lf 1103512761730449446) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195149) (lf 891795194289324054) (lf 3195149) (lf 3195149))) (node (node (lf 35736342732825) (lf 1117021358502264843) (lf 35736342732825) (lf 35736342732825)) (node (lf 1597507) (lf 136347495596084) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 7010438362724686807048) (lf 7181492323) (lf 7181492323)) (node (lf 3424567) (lf 936849888569327652) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155653) (lf 3473723) (lf 828755801064947750) (lf 155653)) (node (lf 53330676293657) (lf 819740897712504856) (lf 53330676293657) (lf 53330676293657)) (node (lf 13624713411) (lf 1117015860944044084) (lf 13624713411) (lf 13624713411)) (node (lf 15772475619) (lf 7969669054559328321544) (lf 15772475619) (lf 15772475619))) (node (node (lf 900799099506311300) (lf 3359091) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8633913991695816810634) (lf 112160655638556) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436416009) (lf 1116998268757901376) (lf 5436416009) (lf 5436416009)) (node (lf 15906676941) (lf 8191246156226359771144) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473609) (lf 85767678558219) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 15435874356) (lf 1466419) (lf 1466419)) (node (lf 6375989319) (lf 1103463281693196296) (lf 6375989319) (lf 6375989319)) (node (lf 2039929) (lf 8191246158425383026700) (lf 2039929) (lf 2039929))) (node (node (lf 48930482233353) (lf 100061329932299) (lf 48930482233353) (lf 48930482233353)) (node (lf 855787295844155546) (lf 125359358771296) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 66526963769369) (lf 1103490772168654896) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162383) (lf 828753600967917590) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1138823) (lf 3162439) (lf 7969885243834116915238) (lf 1138823)) (node (lf 15235080355) (lf 704536) (lf 15235080355) (lf 15235080355)) (node (lf 97926681115943860034904068) (lf 8412634131997808754742) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1099008066820014244) (lf 6125057697579801018376) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 42333143932933) (lf 3473791) (lf 42333143932933) (lf 42333143932933)) (node (lf 95119232770189) (lf 1035913683047710748) (lf 95119232770189) (lf 95119232770189)) (node (lf 972891882211803272) (lf 1053952271081701448) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 140203773485263) (lf 7453151215494289850380) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5570207763) (lf 12885426187) (lf 5570207763) (lf 5570207763)) (node (lf 11437512784544503578662) (lf 109963645616186) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510223437) (lf 1103478675124649996) (lf 6510223437) (lf 6510223437)) (node (lf 140753864851644) (lf 7969687075554907602964) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 12550627475) (lf 918839882200645639) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705591) (lf 1026915279751774252) (lf 69823216705591) (lf 69823216705591)) (node (lf 14899822746) (lf 1103492972668338246) (lf 14899822746) (lf 14899822746)) (node (lf 3162395) (lf 7969849206241004863510) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1409392645) (lf 3342673) (lf 1071957878195994672) (lf 1409392645)) (node (lf 125355869642884) (lf 100061195714584) (lf 125355869642884) (lf 125355869642884)) (node (lf 56630687899719) (lf 7527136375461634375738) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071983720075411622) (lf 8781397851398063046664) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7527046286980976582794) (lf 9328558104) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719403) (lf 8412616103305648078876) (lf 3288719403) (lf 3288719403)) (node (lf 1679437) (lf 9150593979034708475980) (lf 1679437) (lf 1679437)) (node (lf 974899) (lf 7969687071156861091852) (lf 974899) (lf 974899))) (node (node (lf 46732801155093) (lf 16644104312) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802505322663) (lf 136352327729216) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728595) (lf 1103472078725873686) (lf 1728595) (lf 1728595)) (node (lf 1153061708849987774) (lf 7010510426915794632724) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 103914386137229) (lf 1026932871938015243) (lf 103914386137229) (lf 103914386137229)) (node (lf 140200551866543) (lf 8265060173910305767468) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114603743) (lf 6272523563778688778248) (lf 17114603743) (lf 17114603743)) (node (lf 3211559) (lf 7453250302382673575962) (lf 3211559) (lf 3211559)))) (node (node (node (lf 73735) (lf 3514795) (lf 999906881764573252) (lf 73735)) (node (lf 58827831877675) (lf 136347495596056) (lf 58827831877675) (lf 58827831877675)) (node (lf 4899528773) (lf 8486529196882861523002) (lf 4899528773) (lf 4899528773)) (node (lf 1630363545428901930) (lf 909828288926007304) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1302667) (lf 10469212171) (lf 1302667) (lf 1302667)) (node (lf 16040452267) (lf 11543412780) (lf 16040452267) (lf 16040452267)) (node (lf 114912724033677) (lf 1144042956669141076) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007269) (lf 7969759128750899150860) (lf 2007269) (lf 2007269))) (node (node (lf 84023517438318590189256710) (lf 1116987274916986924) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1531963) (lf 128656551526476) (lf 1531963) (lf 1531963)) (node (lf 53332287348821) (lf 1103492970386636836) (lf 53332287348821) (lf 53332287348821)) (node (lf 3449251) (lf 8781505944386189901844) (lf 3449251) (lf 3449251))) (node (node (lf 6375858207) (lf 139646433148939) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421873) (lf 105558753935412) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025179345) (lf 7305577260705321746440) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244337) (lf 936857579513495584) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155659) (lf 3309887) (lf 7010555472807673069606) (lf 155659)) (node (lf 87046201075363972919787536) (lf 1026906483658555416) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161600707) (lf 837769591886659638) (lf 14161600707) (lf 14161600707)) (node (lf 15772442787) (lf 6272586614173472079880) (lf 15772442787) (lf 15772442787))) (node (node (lf 109960827576452) (lf 3375481) (lf 109960827576452) (lf 109960827576452)) (node (lf 26941055131685) (lf 125354795368476) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514274869385) (lf 8412724209487914467392) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 8191327221019652587528) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 1035913685531148316) (lf 5436219409) (lf 5436219409)) (node (lf 12550856883) (lf 102266795671606) (lf 12550856883) (lf 12550856883)) (node (lf 14027448519) (lf 1103478674856214536) (lf 14027448519) (lf 14027448519)) (node (lf 141303956054201) (lf 675621310113693716) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 32437673631771) (lf 1116992772475125814) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107373) (lf 139653010145376) (lf 12685107373) (lf 12685107373)) (node (lf 103972048137830297449857048) (lf 1103512762401538096) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3293455) (lf 7010555464011580047382) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1204363) (lf 3293511) (lf 7231979454286396899370) (lf 1204363)) (node (lf 1351717) (lf 15704342552) (lf 1351717) (lf 1351717)) (node (lf 112713432342661) (lf 1008906378532257846) (lf 112713432342661) (lf 112713432342661)) (node (lf 6912794663) (lf 7305649318299359805448) (lf 6912794663) (lf 6912794663))) (node (node (lf 81000834017446539126980612) (lf 85771235328007) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 7379517370382741323804) (lf 130304007577765) (lf 130304007577765)) (node (lf 99740291179273090748661770) (lf 9371954905720602493000) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1144045712696983758) (lf 8781316788803793485836) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10403094675) (lf 1106004) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 123157785346106) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085573325) (lf 1103492968776024076) (lf 123709085573325) (lf 123709085573325)) (node (lf 1720444884563640382) (lf 792714901499150356) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 18143888236557) (lf 1035933476740448320) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691405495) (lf 8412535047308448284716) (lf 106115691405495) (lf 106115691405495)) (node (lf 794701) (lf 1103512763877933126) (lf 794701) (lf 794701)) (node (lf 3293467) (lf 7969885235038023893014) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630814725) (lf 3408215) (lf 7969849220534656024624) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 105558888153112) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821735768226848774) (lf 7527172404258653405242) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 843877) (lf 7305676339897124077576) (lf 843877) (lf 843877))) (node (node (lf 253963) (lf 109955994812427) (lf 253963) (lf 253963)) (node (lf 3154468903) (lf 8412634117704157593628) (lf 3154468903) (lf 3154468903)) (node (lf 5167996997) (lf 125351037157460) (lf 5167996997) (lf 5167996997)) (node (lf 2023669) (lf 855760899175350284) (lf 2023669) (lf 2023669))) (node (node (lf 83418980840614172431630340) (lf 17046790270) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651925158) (lf 13422477384) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728659) (lf 134701180551200) (lf 1728659) (lf 1728659)) (node (lf 17249067201) (lf 7010555462912068419604) (lf 17249067201) (lf 17249067201))) (node (node (lf 846763051944411276) (lf 1144026463994478603) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 7084410014100092207262) (lf 1144008871808499756) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 17114587343) (lf 7305541231908302716936) (lf 17114587343) (lf 17114587343)) (node (lf 3326247) (lf 972867685371379744) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122439) (lf 3359083) (lf 936859785516154954) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 136347495612440) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120453641) (lf 900825484362317888) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411962059) (lf 1071957875511640072) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433735) (lf 85765396856843) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 126455380754476) (lf 1450033) (lf 1450033)) (node (lf 936861435992506508) (lf 1144039658134208598) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121147447) (lf 7453277316283856453644) (lf 8121147447) (lf 8121147447))) (node (node (lf 100065692762246) (lf 112155286732811) (lf 100065692762246) (lf 100065692762246)) (node (lf 1414164371814563866) (lf 15033172052) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 66526963769431) (lf 1103512761596231716) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178761) (lf 7969885233938512265236) (lf 3178761) (lf 3178761))) (node (node (lf 12819095703) (lf 1035953267949748324) (lf 12819095703) (lf 12819095703)) (node (lf 106115557171377) (lf 109956800512052) (lf 106115557171377) (lf 106115557171377)) (node (lf 1153045214564909264) (lf 5682272789415183171592) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3391797) (lf 7010510435711887654948) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548883) (lf 3440961) (lf 909828290939273254) (lf 548883)) (node (lf 2886000675) (lf 11543085080) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 864791189650931766) (lf 1613893) (lf 1613893)) (node (lf 1603336999258325028) (lf 747672307484590088) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 352267) (lf 3539321) (lf 352267) (lf 352267)) (node (lf 1351106279510458404) (lf 774704901304713244) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 119311039013061) (lf 918844280918343752) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449927727) (lf 6051198665889813790732) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456905) (lf 11543085063) (lf 11879456905) (lf 11879456905)) (node (lf 12550824083) (lf 12214501430) (lf 12550824083) (lf 12550824083)) (node (lf 14966972619) (lf 1103490769484300296) (lf 14966972619) (lf 14966972619)) (node (lf 1121531563521802424) (lf 7305586274501646270484) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 87421711769747) (lf 102263910203450) (lf 87421711769747) (lf 87421711769747)) (node (lf 12684992669) (lf 128658296356966) (lf 12684992669) (lf 12684992669)) (node (lf 16644833497) (lf 134704671424600) (lf 16644833497) (lf 16644833497)) (node (lf 3326229) (lf 891813891356016662) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597587) (lf 3244363) (lf 7969876238833885413418) (lf 1597587)) (node (lf 10773348923200854310916) (lf 918828887084204056) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 918844288368394372) (lf 1116992771199762486) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407143526567) (lf 828753600028393480) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552868493) (lf 85770966892568) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739076749) (lf 7379562406379015110684) (lf 130303739076749) (lf 130303739076749)) (node (lf 129206509478091) (lf 9150620998433449492552) (lf 129206509478091) (lf 129206509478091)) (node (lf 1144045712428351662) (lf 7969669056758351577100) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 12013723795) (lf 15033171979) (lf 12013723795) (lf 12013723795)) (node (lf 135802505339063) (lf 139650460008506) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709085556881) (lf 134700106776596) (lf 123709085556881) (lf 123709085556881)) (node (lf 141304358887615) (lf 909808493555613716) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 18143888187405) (lf 109956800512007) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691372719) (lf 7527172396562072010796) (lf 106115691372719) (lf 106115691372719)) (node (lf 630813) (lf 1103512764549021776) (lf 630813) (lf 630813)) (node (lf 3211553) (lf 765696601867157530) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221568645) (lf 3277145) (lf 882809992917844030) (lf 13221568645)) (node (lf 127005875298467) (lf 1026930672914726936) (lf 127005875298467) (lf 127005875298467)) (node (lf 927851487757353094) (lf 8412634134196832010298) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 827465) (lf 8781415865796572561416) (lf 827465) (lf 827465))) (node (node (lf 647199) (lf 9328820248) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 1116978477548601372) (lf 7449468967) (lf 7449468967)) (node (lf 5436448781) (lf 1117015860944044116) (lf 5436448781) (lf 5436448781)) (node (lf 2023651) (lf 828752500785184780) (lf 2023651) (lf 2023651))) (node (node (lf 10000416900) (lf 918828887084204043) (lf 10000416900) (lf 10000416900)) (node (lf 9076653868811560468630) (lf 128656283091016) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544182333624451366932) (lf 134703730999328) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1157564758855778496) (lf 891813891221798932) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 2214846487) (lf 125351037141003) (lf 2214846487) (lf 2214846487)) (node (lf 9371810785588483047582) (lf 100061195714612) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6510338137) (lf 5682263782215928414216) (lf 6510338137) (lf 6510338137)) (node (lf 3260715) (lf 1071950177184858144) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1122313) (lf 3244399) (lf 7674728344649111994430) (lf 1122313)) (node (lf 102816082665643) (lf 1144039658134208536) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933703852101) (lf 8633977051981774651456) (lf 48933703852101) (lf 48933703852101)) (node (lf 1071986469458690250) (lf 8781505937789120135176) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1695919) (lf 837755301926486044) (lf 1695919) (lf 1695919)) (node (lf 106114751783085) (lf 12482723892) (lf 106114751783085) (lf 106114751783085)) (node (lf 1695823) (lf 9371972933313251541088) (lf 1695823) (lf 1695823)) (node (lf 7986798679) (lf 909828289194442764) (lf 7986798679) (lf 7986798679))) (node (node (lf 13745439023113) (lf 5771788299) (lf 13745439023113) (lf 13745439023113)) (node (lf 105016045559963) (lf 16643981396) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526426882073) (lf 1103490771497566246) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293449) (lf 6272586621870053474326) (lf 3293449) (lf 3293449))) (node (node (lf 35736342749213) (lf 1053968765970890854) (lf 35736342749213) (lf 35736342749213)) (node (lf 1153027620231151792) (lf 112155823800372) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 140752589619408) (lf 6272568599774962565128) (lf 140752589619408) (lf 140752589619408)) (node (lf 3522869) (lf 828759099465662500) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 1071957877524906022) (lf 1138821)) (node (lf 12013838499) (lf 12885426200) (lf 12013838499) (lf 12013838499)) (node (lf 55531042086981) (lf 900819986804178998) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008066820260036) (lf 891787497707929608) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1400971) (lf 3359103) (lf 1400971) (lf 1400971)) (node (lf 103915728511147) (lf 819740897712701468) (lf 103915728511147) (lf 103915728511147)) (node (lf 972891882211819716) (lf 9371864833728054919240) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 110621361574202983892762670) (lf 828743704692031500) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1204243) (lf 1138740) (lf 1204243) (lf 1204243)) (node (lf 1387137825643986964) (lf 126456051843126) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16040845519) (lf 1103512759717183496) (lf 16040845519) (lf 16040845519)) (node (lf 2105533) (lf 6272586620770541846548) (lf 2105533) (lf 2105533))) (node (node (lf 10537361555) (lf 1116994970222805003) (lf 10537361555) (lf 10537361555)) (node (lf 35738356244527) (lf 139653681234026) (lf 35738356244527) (lf 35738356244527)) (node (lf 14966939803) (lf 1103490773510832196) (lf 14966939803) (lf 14966939803)) (node (lf 3277079) (lf 1071957876451164182) (lf 3277079) (lf 3277079)))) (node (node (node (lf 872488965) (lf 3457357) (lf 7969930282029413957674) (lf 872488965)) (node (lf 125355869642914) (lf 125351036878872) (lf 125355869642914) (lf 125355869642914)) (node (lf 1026932878649892996) (lf 9150593966940080570422) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 131407143297191) (lf 7453232278088559411208) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552966797) (lf 196619) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488486540) (lf 7527172387765978988572) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893198019) (lf 1008918473160163404) (lf 13893198019) (lf 13893198019)) (node (lf 7449747505) (lf 828747003226963980) (lf 7449747505) (lf 7449747505))) (node (node (lf 7748434236364146507923) (lf 15436144742) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 12885606464) (lf 105015642841255) (lf 105015642841255)) (node (lf 941365585509941392) (lf 1103489670777962516) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 140204310257855) (lf 828752501322055700) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10477894764999764770828) (lf 112155823800331) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 140200686117023) (lf 8412616112101741101100) (lf 140200686117023) (lf 140200686117023)) (node (lf 12913288357932668928030) (lf 5682227753418909384712) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3195173) (lf 972862187813208090) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3244383) (lf 1071961177267748926) (lf 11074183301)) (node (lf 1035927981061849222) (lf 5772050456) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035941177349128326) (lf 1116994970223018042) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925227) (lf 7969786148149640167432) (lf 1925227) (lf 1925227))) (node (node (lf 1187975) (lf 125351036649483) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 102266124582956) (lf 12819243183) (lf 12819243183)) (node (lf 130306155323595) (lf 1144039658134208596) (lf 130306155323595) (lf 130306155323595)) (node (lf 1859763) (lf 828755799320117260) (lf 1859763) (lf 1859763))) (node (node (lf 47830836387863) (lf 1026915282369413164) (lf 47830836387863) (lf 47830836387863)) (node (lf 136352328261814) (lf 13690912844) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232641372183) (lf 134702523777060) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227907) (lf 7231979442191768993812) (lf 3227907) (lf 3227907))) (node (node (lf 4228112411) (lf 136348770959444) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028272) (lf 1144014369366392884) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332689952801) (lf 6493920521460625080328) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440941) (lf 118759604551712) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9740205143286557491204) (lf 3342703) (lf 7969885257028256448574) (lf 9740205143286557491204)) (node (lf 129205167038635) (lf 100066027552796) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933166948361) (lf 9371864829330008408128) (lf 48933166948361) (lf 48933166948361)) (node (lf 1071985919098699946) (lf 8191237149027105013768) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 2214731789) (lf 918820095219302428) (lf 2214731789) (lf 2214731789)) (node (lf 97318457409680) (lf 688180) (lf 97318457409680) (lf 97318457409680)) (node (lf 7449747535) (lf 9150639029324633423974) (lf 7449747535) (lf 7449747535)) (node (lf 16712130743) (lf 7453340366678639755276) (lf 16712130743) (lf 16712130743))) (node (node (lf 48929945346057) (lf 139646432870411) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015911211163) (lf 15435874390) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426865737) (lf 1103478677137915946) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244301) (lf 936831191234117654) (lf 3244301) (lf 3244301))) (node (node (lf 53328528777241) (lf 1117021359777448042) (lf 53328528777241) (lf 53328528777241)) (node (lf 4765294659) (lf 139646433132596) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 7231799291609604079624) (lf 15504023779) (lf 15504023779)) (node (lf 3522871) (lf 7231979450987862016036) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 286725) (lf 3522875) (lf 7305676356389798494246) (lf 286725)) (node (lf 87045020344130017658339344) (lf 900805692213133336) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14161584323) (lf 1035953265466703924) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 8191029983444245594120) (lf 15504007363) (lf 15504007363))) (node (node (lf 900799099506311300) (lf 3424627) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8633913990596238000266) (lf 10469670940) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5973286921) (lf 1144019866924777536) (lf 5973286921) (lf 5973286921)) (node (lf 15906676909) (lf 8781541966586139164680) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957257) (lf 85771235803164) (lf 5435957257) (lf 5435957257)) (node (lf 3691421747) (lf 15704342580) (lf 3691421747) (lf 3691421747)) (node (lf 7449731143) (lf 1103464381204840456) (lf 7449731143) (lf 7449731143)) (node (lf 8121147481) (lf 8781541968785162420236) (lf 8121147481) (lf 8121147481))) (node (node (lf 10330573015638421454868) (lf 1026920777309929483) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 846779546229620890) (lf 126458870415456) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66526426767385) (lf 1103492971191943216) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211535) (lf 7969741119849947774998) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204359) (lf 3211591) (lf 7969930279830390702118) (lf 1204359)) (node (lf 12013887651) (lf 15033171992) (lf 12013887651) (lf 12013887651)) (node (lf 125907571876035) (lf 9150503894947532996662) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892455) (lf 6272631650169745866760) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 3506559) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125925) (lf 1116978477548339228) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 1117002666804412488) (lf 1663051) (lf 1663051)) (node (lf 140203773485231) (lf 7674512144379207122956) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1812127763) (lf 12886040640) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 112162668904506) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510223433) (lf 134702523580428) (lf 6510223433) (lf 6510223433)) (node (lf 2089087) (lf 8781343814799604269076) (lf 2089087) (lf 2089087))) (node (node (lf 6862900449933387776138) (lf 918839882200645643) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96111964126363120197550110) (lf 7379517379178834346028) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14094516378) (lf 1103496271203270726) (lf 14094516378) (lf 14094516378)) (node (lf 3195163) (lf 7305793441184017317910) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2483134469) (lf 3490133) (lf 7231979457584931782704) (lf 2483134469)) (node (lf 1368103) (lf 100061329932312) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 864793388674187322) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108012517094375590) (lf 6494019600652427411464) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 139275) (lf 102258473893899) (lf 139275) (lf 139275)) (node (lf 3288719399) (lf 9150485866255372320796) (lf 3288719399) (lf 3288719399)) (node (lf 44535388921925) (lf 9150611993433217990732) (lf 44535388921925) (lf 44535388921925)) (node (lf 811059) (lf 8781343810401557757964) (lf 811059) (lf 811059))) (node (node (lf 46732801187861) (lf 16643981323) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322647) (lf 139650862661696) (lf 135802505322647) (lf 135802505322647)) (node (lf 5839167571) (lf 134702523662358) (lf 5839167571) (lf 5839167571)) (node (lf 1153061708313116862) (lf 7305658332095684329492) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 86321998758028) (lf 1035940073810214988) (lf 86321998758028) (lf 86321998758028)) (node (lf 140200551866527) (lf 9371864818334892130348) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101321375) (lf 6493884492663606050824) (lf 15101321375) (lf 15101321375)) (node (lf 3227943) (lf 7674611231267590848538) (lf 3227943) (lf 3227943)))) (node (node (node (lf 188423) (lf 3457381) (lf 1071964475802632260) (lf 188423)) (node (lf 32438747488291) (lf 139646433132568) (lf 32438747488291) (lf 32438747488291)) (node (lf 40136939708425) (lf 9371972912422530613306) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630361895557480490) (lf 936849886690279432) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1433739) (lf 10470121500) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 11543429164) (lf 12819226791) (lf 12819226791)) (node (lf 130306155323533) (lf 1144050653250650196) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523817079) (lf 8191120057635816423436) (lf 8523817079) (lf 8523817079))) (node (node (lf 84023517546408279848181766) (lf 100059182432267) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638576050203) (lf 136353133035596) (lf 34638576050203) (lf 34638576050203)) (node (lf 48934106603593) (lf 1103496268921569316) (lf 48934106603593) (lf 48934106603593)) (node (lf 3482023) (lf 7969876226739257507860) (lf 3482023) (lf 3482023))) (node (node (lf 10671579287) (lf 1026943867054456843) (lf 10671579287) (lf 10671579287)) (node (lf 106115691389105) (lf 1008911876090232884) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345490649) (lf 7674512142180183867400) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260721) (lf 972886377069330464) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 286731) (lf 3350935) (lf 855785095410728998) (lf 286731)) (node (lf 1335331) (lf 1035913683047514136) (lf 1335331) (lf 1335331)) (node (lf 15235342531) (lf 8412553067204515938358) (lf 15235342531) (lf 15235342531)) (node (lf 8634112179769926238370) (lf 7010456377123196321800) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1138699) (lf 3408249) (lf 1138699) (lf 1138699)) (node (lf 26941055131661) (lf 126454307012636) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311039013063) (lf 9150593972437638709312) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449960551) (lf 5534689831825006821388) (lf 7449960551) (lf 7449960551))) (node (node (lf 9731940489) (lf 1053928081825431563) (lf 9731940489) (lf 9731940489)) (node (lf 12282388643) (lf 105565330604086) (lf 12282388643) (lf 12282388643)) (node (lf 14966989007) (lf 134702523547656) (lf 14966989007) (lf 14966989007)) (node (lf 1153058410315284696) (lf 6272568606372032331796) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 85231410240267290920763402) (lf 864793387331960843) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685107357) (lf 126459138850916) (lf 12685107357) (lf 12685107357)) (node (lf 136904298930377) (lf 134702926594110) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326223) (lf 7969786155846221561878) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335435) (lf 3342663) (lf 7305766430581369323562) (lf 1335435)) (node (lf 55528894341157) (lf 16643981336) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907571875973) (lf 1026920777310175286) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029808365639) (lf 7969732104954111623176) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 86321394720901) (lf 1105931) (lf 86321394720901) (lf 86321394720901)) (node (lf 103915728511117) (lf 7527091322972686172188) (lf 103915728511117) (lf 103915728511117)) (node (lf 12175328513094859710474) (lf 8486529204579442917448) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1144045712696983726) (lf 6124994649384040972300) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12013707411) (lf 688139) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 125356808634426) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085573321) (lf 1103496267310956556) (lf 123709085573321) (lf 123709085573321)) (node (lf 1720444884563509310) (lf 101165002129428) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214830107) (lf 1116998268757737483) (lf 2214830107) (lf 2214830107)) (node (lf 106115691405487) (lf 9150404810258172526636) (lf 106115691405487) (lf 106115691405487)) (node (lf 794653) (lf 1103496271471706186) (lf 794653) (lf 794653)) (node (lf 3326235) (lf 8191246163922941165590) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9463472261) (lf 3490135) (lf 7674737344151785357360) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 1026926274868150296) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821735768159698950) (lf 900822185693216826) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 991335) (lf 7453250292487068925960) (lf 991335) (lf 991335))) (node (node (lf 385035) (lf 112155286503435) (lf 385035) (lf 385035)) (node (lf 4228243499) (lf 1008892084881096732) (lf 4228243499) (lf 4228243499)) (node (lf 42336231399437) (lf 136347495612500) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007267) (lf 891789696731185164) (lf 2007267) (lf 2007267))) (node (node (lf 85771907383428) (lf 94561490010123) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651925142) (lf 123158724870216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385237) (lf 134701985955872) (lf 5973385237) (lf 5973385237)) (node (lf 17249018081) (lf 7305703368091958116372) (lf 17249018081) (lf 17249018081))) (node (node (lf 103364630315148) (lf 5772050443) (lf 103364630315148) (lf 103364630315148)) (node (lf 9371810785588751548590) (lf 1144008871808516140) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 17114587295) (lf 7453115184498247565320) (lf 17114587295) (lf 17114587295)) (node (lf 3162411) (lf 101166210138144) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1237127) (lf 3391851) (lf 972891881070067792) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 139646433148952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5973286983) (lf 8265042170506912530496) (lf 5973286983) (lf 5973286983)) (node (lf 131407411962027) (lf 7305766411889671651336) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695879) (lf 85771235524636) (lf 1695879) (lf 1695879)) (node (lf 4362477615) (lf 136350985551916) (lf 4362477615) (lf 4362477615)) (node (lf 1062963875027697804) (lf 1144040757645852758) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8523800679) (lf 855785093665898508) (lf 8523800679) (lf 8523800679))) (node (node (lf 100066162565254) (lf 9060384820) (lf 100066162565254) (lf 100066162565254)) (node (lf 1414162721943142426) (lf 15301640276) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332287348761) (lf 1103478676869480486) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211529) (lf 8191246162823429537812) (lf 3211529) (lf 3211529))) (node (node (lf 14966579351) (lf 1053967664244621323) (lf 14966579351) (lf 14966579351)) (node (lf 141300197695665) (lf 109956934729780) (lf 141300197695665) (lf 141300197695665)) (node (lf 123709958062288) (lf 675614713043927048) (lf 123709958062288) (lf 123709958062288)) (node (lf 3424565) (lf 6494019616045590200356) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548899) (lf 3473729) (lf 936849888703545382) (lf 548899)) (node (lf 6644129827) (lf 426008) (lf 6644129827) (lf 6644129827)) (node (lf 46734412161093) (lf 9150449851752004452406) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307497681093) (lf 792708304429383688) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 614411) (lf 3187075) (lf 614411) (lf 614411)) (node (lf 1351106279510458380) (lf 7084324429206577840156) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912455598217) (lf 8265060189303468556360) (lf 114912455598217) (lf 114912455598217)) (node (lf 8523735119) (lf 6124985642184786214924) (lf 8523735119) (lf 8523735119))) (node (node (lf 14026940553) (lf 11543085067) (lf 14026940553) (lf 14026940553)) (node (lf 837769598262853778) (lf 12214517814) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16040714443) (lf 1103492968507588616) (lf 16040714443) (lf 16040714443)) (node (lf 1153058410180837560) (lf 7674521155976508391444) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 102815008792731) (lf 102260353220619) (lf 102815008792731) (lf 102815008792731)) (node (lf 864795044787617948) (lf 136354877866086) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16644776136) (lf 134706147819630) (lf 16644776136) (lf 16644776136)) (node (lf 3162391) (lf 936849887629803542) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597603) (lf 3260747) (lf 7969885246033140170794) (lf 1597603)) (node (lf 125905692565667) (lf 94563637493784) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412634141899923931268) (lf 1144014369366638646) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 127008828350631) (lf 7010510420318724866056) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 95118293049477) (lf 85763786211339) (lf 95118293049477) (lf 95118293049477)) (node (lf 6936768500368374268044) (lf 864776895999770652) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980291) (lf 9371981927318366765128) (lf 13758980291) (lf 13758980291)) (node (lf 9372022478413690945710) (lf 8781325796003048243212) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14161207443) (lf 15301927012) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 109964048269376) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085524113) (lf 1103472078591655956) (lf 123709085524113) (lf 123709085524113)) (node (lf 141304358756543) (lf 936830091722489876) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 2214830101) (lf 109956800512011) (lf 2214830101) (lf 2214830101)) (node (lf 106115691372703) (lf 900814489111822380) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826911) (lf 1103512765085892696) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 101165404782618) (lf 3244321) (lf 3244321)))) (node (node (node (lf 10000375941) (lf 3342681) (lf 891817192172601406) (lf 10000375941)) (node (lf 127005875364007) (lf 1144024264971190296) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486430125394151096454) (lf 9371864826031473524794) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121000009) (lf 828759097586614280) (lf 8121000009) (lf 8121000009))) (node (node (lf 647215) (lf 9060401176) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 1144000075715477532) (lf 7449600047) (lf 7449600047)) (node (lf 5167947789) (lf 1144037459110920276) (lf 5167947789) (lf 5167947789)) (node (lf 2023635) (lf 7010501415318493364236) (lf 2023635) (lf 2023635))) (node (node (lf 85771907383428) (lf 94563637493771) (lf 85771907383428) (lf 85771907383428)) (node (lf 136902151184567) (lf 136352864600136) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232775721031) (lf 134704670638112) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162371) (lf 936849887495585812) (lf 3162371) (lf 3162371))) (node (node (lf 4228128799) (lf 126452897726548) (lf 4228128799) (lf 4228128799)) (node (lf 9371806279240076607646) (lf 100061329932340) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6510338081) (lf 666607513789169672) (lf 6510338081) (lf 6510338081)) (node (lf 3309867) (lf 104465953177632) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9739988966106397196292) (lf 3260783) (lf 7969876249829001691198) (lf 9739988966106397196292)) (node (lf 129204361732267) (lf 1144040757645852696) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436416069) (lf 9150485886046581620800) (lf 5436416069) (lf 5436416069)) (node (lf 1071986469458690218) (lf 7305793433487435923464) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 7600842271574581133446) (lf 864776894657298443) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751766673) (lf 12885426228) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436465227) (lf 9150639026026098540640) (lf 5436465227) (lf 5436465227)) (node (lf 7986667575) (lf 936849886958714892) (lf 7986667575) (lf 7986667575))) (node (node (lf 48929945346069) (lf 125351036878859) (lf 48929945346069) (lf 48929945346069)) (node (lf 103916399583387) (lf 17046683732) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287332425) (lf 1103496269055787046) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326217) (lf 7305604289999667413014) (lf 3326217) (lf 3326217))) (node (node (lf 35736342749209) (lf 1117019160754192486) (lf 35736342749209) (lf 35736342749209)) (node (lf 1153027620231119024) (lf 125351037141044) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1859683) (lf 6493929528659879837704) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 7010555471708161441828) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 7231979452087373643814) (lf 1204357)) (node (lf 15235063971) (lf 13422362648) (lf 15235063971) (lf 15235063971)) (node (lf 97926090784102505085681668) (lf 8265042165009354391606) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099008066820260004) (lf 909801896485847048) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1663115) (lf 3383707) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 864776894657495068) (lf 97318390292621) (lf 97318390292621)) (node (lf 936859236700815496) (lf 109956934828104) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 140203773485287) (lf 7010429357724455305228) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1543675923) (lf 12214255627) (lf 1543675923) (lf 1543675923)) (node (lf 169328347742228) (lf 128655075131446) (lf 169328347742228) (lf 169328347742228)) (node (lf 1712209) (lf 1103463281961631756) (lf 1712209) (lf 1712209)) (node (lf 2007277) (lf 828747003763834900) (lf 2007277) (lf 2007277))) (node (node (lf 12550643867) (lf 1116994971498381370) (lf 12550643867) (lf 12550643867)) (node (lf 69823350956091) (lf 139654620758136) (lf 69823350956091) (lf 69823350956091)) (node (lf 14161633435) (lf 1103496271069052996) (lf 14161633435) (lf 14161633435)) (node (lf 3293463) (lf 7231979443291280621590) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1409359877) (lf 3178833) (lf 855785096081817648) (lf 1409359877)) (node (lf 1026915284114751620) (lf 126450682724376) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630279) (lf 9371972910223507357750) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 7674593206973476683784) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 6346382602072256233604) (lf 1138712) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709974640019669132) (lf 900805693018800156) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772278987) (lf 1026932871938080844) (lf 15772278987) (lf 15772278987)) (node (lf 663601) (lf 7010456379322219577356) (lf 663601) (lf 663601))) (node (node (lf 1220629) (lf 15435874315) (lf 1220629) (lf 1220629)) (node (lf 105015642841239) (lf 123158187999296) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008921229322190992) (lf 1103496267847827476) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140203773386943) (lf 7010501419716539875348) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 86322065875085) (lf 112159514853452) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911309487) (lf 8633977040986658373676) (lf 105015911309487) (lf 105015911309487)) (node (lf 105785658228184424395685918) (lf 630578716770140168) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3227941) (lf 828753601236353050) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221666949) (lf 3277151) (lf 891820490707484740) (lf 13221666949)) (node (lf 1035927981531652230) (lf 123151745450008) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1646665) (lf 1144016568389894202) (lf 1646665) (lf 1646665)) (node (lf 61030076604459) (lf 855785093397463048) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302673) (lf 126452897726488) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 105564659515436) (lf 16040468655) (lf 16040468655)) (node (lf 114912724082829) (lf 1053968763756265556) (lf 114912724082829) (lf 114912724082829)) (node (lf 1728691) (lf 7010528436916257636364) (lf 1728691) (lf 1728691))) (node (node (lf 47832447000599) (lf 1035922481624170540) (lf 47832447000599) (lf 47832447000599)) (node (lf 16644513974) (lf 123158993305676) (lf 16644513974) (lf 16644513974)) (node (lf 103367511432038939215151126) (lf 1103486373316771876) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3252619) (lf 7305766418486741418004) (lf 3252619) (lf 3252619))) (node (node (lf 6375596059) (lf 139646433132555) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028256) (lf 102260219002932) (lf 175926223028256) (lf 175926223028256)) (node (lf 6510288929) (lf 828743704423596040) (lf 6510288929) (lf 6510288929)) (node (lf 3457325) (lf 122058139484192) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9740205143287027277830) (lf 3408241) (lf 7969930293024530235454) (lf 9740205143287027277830)) (node (lf 129205167022243) (lf 102265050841116) (lf 129205167022243) (lf 129205167022243)) (node (lf 4899512329) (lf 105558888316992) (lf 4899512329) (lf 4899512329)) (node (lf 15906726117) (lf 7453376393276635529224) (lf 15906726117) (lf 15906726117))) (node (node (lf 3288473613) (lf 85770967351324) (lf 3288473613) (lf 3288473613)) (node (lf 864788446912544912) (lf 704564) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5302214727) (lf 9372063008604333998182) (lf 5302214727) (lf 5302214727)) (node (lf 17114783975) (lf 7674701295563557027852) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143619751945) (lf 837769590141796363) (lf 18143619751945) (lf 18143619751945)) (node (lf 102816351084699) (lf 15704342614) (lf 102816351084699) (lf 102816351084699)) (node (lf 48933972287513) (lf 1103500667370799146) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260685) (lf 972859988789952534) (lf 3260685) (lf 3260685))) (node (node (lf 53328528777233) (lf 1144050653250650123) (lf 53328528777233) (lf 53328528777233)) (node (lf 5033730115) (lf 139646433148980) (lf 5033730115) (lf 5033730115)) (node (lf 15772459235) (lf 7305586267904576503816) (lf 15772459235) (lf 15772459235)) (node (lf 3359035) (lf 7305766427282834440228) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p36100 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xba4359520d86461f2a905c03d0159482607183008fa71dc43e95207820a13fc8f6520389ee01942009202a40b0194901c46d0891480608285050c5a47b28fcd1f901b147fe28b86b2a3fb0bac35951fb85ca1aca8fcc7890ee201ea3c7c78f01b147de032817902c947d606f80f105f947ce32f84b0a3e30c8412c51ef8ee2210a8f6c4730ebf01943af51af82f246ba8f5c78501b10a16142824ca3d30e6c1d08b34a3cf03c435951e5873e2c328f1c48f0a8147862018434a3bf01740a751d780ca475a8eec367074d476e3b887e4a3b3040c03fc06500fd475e0208076a3ab05e408182c70f95474e032804308fe01e28e8c1d101be03c439483a922630f6418047cb80ca457c43087cb0496004c0039130a2bf01943ba879f22bd453e8a78250a39f454c3d4513b8032036489d875a8faf21843eb51cd8256472a0b6c06f02d9472e03781ef02d520864458820a393086c15e51c787ea0d8a417c80f105d47161f38300a21b44348cb47c38f8603628e1c059054a470610d823a8f0f1e1c06c513d86ce036489e818ea15f036429490af0f0946fe8bf8206a28b08648a251bd80ba46328ddc06501f602a403c91b98ee21df2136c36704d922060388880a36f0b741e951ab81e246aa8dac09504d91fb644d87eca3670e7c1ee51b19142200644d8800a35f019408181d5040e058c8d6d1530f6d46ae06f8300a1b301b402890d8a35304448cf51a7908a203c3c1445580e614342018454a34b01740aa47818fae21843c051a385b60c028b8c09902220aac8b851a1912220528cfc2ab05f9467616d8258a337037c0759158a20701bc095816c91030b6c4404891912622423c6c78d01b1229e4278865114d435e184831a8f9f1f3c86b82f28fff0f7488187fea3331bc42dc872ea32f0c2418c519583d20f5a8c9c30b074a0daa8c8c5110d65227644f889d22211e463c888990edd463e28880f68ec7043c3b1518d843208ea8c5c0e30d6545e61849178a31309bc06c913b0fa1461e44b87cea30b08543188252a307222c3e35181866605ba8bfc7b70ee3222c3b8416f80de05ba8b9c06922e545f60bc8206a2f7019c06c915102d145e618c90fd06d545de44f87fea2eb03cc1eb5173807e01da3f6c7ed06311dee44c877aa2e3016405f5163812a01a410a916304de45be3e2916d91321f428a7d14f0f8d45ae0349162a297074c0d680d901561f0e3c288970ef11d8e04c804f017d1d663e187cb0eb21d8c3b6882d229545a63c480d88ebf03643c287890eb21d7c3b688292297452c03d5167911620a28b2c7cb10c220b28b1c21504994586200855d089d457e03b800502c5457605482f30ef6456e44c87e2a2b301440415157813e142c07b5155a2a203628a6d14d01b1454e445879aa2a31e6c8a7c88b0f1145363c590cb02c51fa63b187e8a29700242244797912e1e5a8a4c0670082040c0bc914780ee446e06c911b0ed94516173914380e20cc412c47ab90f21eaa896d12d0f8545060ed8162a27f225c3e147a791321e9a412c897104944f63d3913b91321e1a89cc7ab10f220da89bc7b3041144d61eb82dd07f144ce08780828f3b1e7443c87c8a263058c03b912f8f2e44b644b876ca2571ed4894c8990f21091604e8244a24f1d8c3e55125809e020a891c8a110df226c437512185ba044417e42858f9603643b1878c848b0b8c142423d847a0084122511f8932022288ec21504951f8617980d90fc2446e44b8784a23301c4173888184320962044c06d01111d9e3b38880a22f01cc20184588ffb008c01b823a810b015404243d1822a0bf21e7c3d101e20f3a3b4c7690ff943f687e87fea22b088c11286e08ed744043b5889ca22702cc27951118dce1cba887c31b221b223c885c89b0fd9442640a83dc8ed71dac4468708a20f1bf4371875106ae1c4a882d0c70071440e3b58810a2031bcc39747f790221fbe44f87f68ecb1fbc1ef8765102943fe44e90fd913e1faa87dc15f064d221e44386caa1f31be43a150f78eca1fec193484b913e212a87ac383070a0c4c14150f391261fba878c033006a183a877c22905ca0a0a876c0b3039543ae367909aa1d30b8c14050e785c20a0a2a1c681097613aa29cc53901c6150a872c7490e21438e37983a10649438600f80350869437e10e821b070d43761c18387013a086c17182828547086c1518280a1b701b486cc115010512062408e8b08d63a0a38bc74f0e2d1206240846f1d01435e44b87e0a1ab0e341c350d38e9a43461c88724a19f01cc22a50cd9056432e43c879ca19303a40778038a18f087410f86e0a18b01cc2898454a18701cc38786fb08b9430628e80f6a17f1bec38a50bd806a055a85dc06d0105216644b8858a173163c38b50b78dc61c5a85ac50f0a8142ce0368115010d42c62948825215f225c41f50ad85be1ad2855c5e90e4942a628680730912100c22b50a38a1a428a853c06d0a1a124422b408580da045c24b8084a14b14342488454a14712442a050a18d121b4484fc3950e494276368909b87261c9284cc2e50509425e1108280a12b1b44849c6890e49424631e8c6ca11f14bc29b80f6a11b1cb4845c88d2113227c44e50878db61b5c323864105d20962644c6ed0e1131be185839b06d131b611082e104c115c6636856d0ae231ba636cc6d0b063222842c2f10529) (ReplayFast.packedGroup 6 0x46e405552b98d0219ea95bc01f21754ad62ff861ca55b0f4c1ea838f25594ace16f82f8a563124404352af85a245a2956c30d070d4aae1d880f6a5530b740f8922ca54f07c486052a58d6a1acc302867aa547178c29452a187fa111a449c06d1125493e0f6806f249d4a7e0b58035219d4a7610480ab25371dec3da52898a3a4a2294cc51908b9430617590c0a52f146422d52958bfe19ea8b2d16508994a4e3c9877ca52307b48ea528fa2fe0822946c4032517146486752898e7e49b2943c03302a94a162d68208a5070c241b45281a32e43f41b4527f89a602aa93ec50d219d49ee18c910b24f3204c1ee52778bc60822159c2b505661c921f4c3e90e4949d620190cea4e700dc21b517990621e3c3b6882f00f600242234149a2f205228d6c5db0ab208248d68164a4e315740b45137906244da937c613046949b617586b4a4d715440a550dfa1be08ea8e7c165239e064292ed25d079949a6201845ca4cf00a411d526586ca0f32931c62708b949863b8807aa4bf014c85d525d85d61d0292dc62d24b30ff4224525789ce030a92ac68305710aee28d80f6856f0aec39182b6a4a71a04392523b8e7e0bac1ea484f8066090a365c84f0d9548be0f6816ea2831e5c8a0521d8ee201fa909c77100ed482e08984e50185481e34182bc8f9f025414682130f9d1f4e3e9807a8813102420386e0a40b077c418520180ee44bc8a0473585d61cd41ea51f780a242ea8f9c2c723d5466e095919b02d547ae07f8047052645728eac12b02d520260bc914086a745b4404434b86961b641a951bb84a246168b284488f1301c43c447cf858a1f3a85ec02321794576048915c8f8702443e1428580d20a128a7c069229d452e07e914aa2c7025c9035161858e48023acc06b0eb145260ea91488f8f01a43e3426d812a09b28acc1072425449604b91f2a187025c90e50b980d6461244fc50122c1226e04891ba91331b8c861489783aa48ea449c1152249222e039922e911307548fb488783aa4752442c4f92409220e048920a90fb0b348b1487b8dc642e203dc06500f501de032807680fb019403e407980ca01e20c7c093031d092e034824a815b0244056426f812a09ba0c8c0930321064e0498192889701ac225444980d61122054c091015112b604b84ac888f01ac223444f80d6113a226c06b0899093e034824e84a701a4129424d80d20932128c06904a105a6033816882cb019c0b2416780ce059a0b1c06702c512ae04b84aa895f025c25740ab812202aa139c09504e512c604b84b084e30254138487980de4562434c893110d1fee44987fa8fb7226c3ed475d91161d72432c88b10d1214e44588528f7f222c3df479391161e4a418c89723d51d5e44b87569037225c418481990362062403c81b100d1fd640d87f48f63206c3d8484f90ca213a423c865108d21c64418870907b220c41e48679106219a3b0c89f0ec121b644f886c901f203c43e4863901e218a42bc80f10ad211640788449047203c411486190c221ea435c86110d51f0643087c090bf21e442f485590f221523dcc8790f711d6e44c875a903f226440f47bd91321ef2365c8890d951d8644286ca80331d8400c475d8eba00623adc75b00311d5e3ab8018a37f040c03291bea43701a490d5141824e019c8a0524983a649228cec071233943be04e90eea1cf027487350e9813a43a2872c6e321c91c5e3718716a17f1b8c85f42a3813a0a8a852c0732149428e08b90a281870264061461f8dca187a848c0712121096603882588987027c261426180e2098212ec07104b9096e038825a84bf01c412f4289813a0a22140c09d05010a0e04e8282a12f027484b4287813a0a1a387c6e30e1d115e039845682e301bc0b8408b80da022a060c099018102fe04c80be818b0264062416b80de05aa30ec6e50c39189637286248c431b9431046238dca188a043c06d010d1c4637187108e2b1b8c38a47138dc61c4a0d3c09b034d1166039845888b701cc22d50c588164312859c053216531b60388c6ca4a31d2c392524f85d6463a3e7c7cf04dd49363428724a497061410451bfa37e01da924c093024206ac0c752478c1600e2922c4e50a79490e3f887df91061f7a8b9c10522e5456e164810907b60bca3e8d15b0fa1424e3a983912125490634484eaa47f015c0a7445d80e611728eed153101544768af880d90c220321fbc2d300d207748ee83f722391f1e16981dd06ce44741d583f78f8e222c40543f187ee1c741f84839901e20e23d2c8970f4948f604880ff0526011c054523b823e05cc0b1523982220c0291bc035087548d604d81eb245948ce01b843aa463086412050db80a6436a84cc09d2131479e0368053010d1e2e07991e681b31e2c06c5133809e01b4899522f8232143407b522d823247c628780f6810700a401080828f871f0c056408d80aa02323cdc2df06011e2603280d900ca1e24445879b23e2058a915c3db040d48a656f8add073e2bc2913c113039d4896412876ca4471e9c4135221898a14f290fd1ad0419487620091f2a29f453c06c521b859a447290cc119242d20ce44c8832a42f027416c80f68f0b019406c8785112e1db403d80070509454606c915102c920a606c87850f12225c445876d105201e40048446a42b01c416d80f6a42711e4294521181c603d417e520f8a3a)) (q (ReplayFast.packedGroup 6 0x230a475c96f11d6051447f496f828605044b7541580e2096c01780f6a8271bfc3a050d18ea64342a08c05101114f9638083b927c9503e391871b07e9503633091230e55502e39181cb0392015c06142a38bfe4a541518674a81312ec27854078bfa18729a7c61f0c3a01849a75405872a1a2405e82bca807109c2178038a46f007c91b540187420f7a9ffce352022119c80953fda00a405432f901ca7f71bec96dc7510e2127a696d807a93bb27a42d589dc9dbb0a4c76e53f9813e026c2d253f781ce4fd60178258a7e714c42fa4f1d813e027494a8099006200743408f1ca7e31ad433e53ef8d1a1cb278fcf2f1e3e06b474e53eda216435a78ec4f109de14c421c4f0f86363c2e3fa88950e113b2637286870e49274643387f0932b0c1c18d4983a1e6465a4b9c6531275241e148828d1dd523d676b828f1fed23c648e822f127523be04f809b0b8a169246ac09d1e3a23540d681b11e55235678e8099013a3a640d58ec89097212c462c393013200b400e809b02aa0732425c8b9109623c42d98982917322e447788c5028e2352477c143028225ca45cc8b911de0514481484b813e026c4ca85b311ea22e4477830b0636169c2d287eb0a8a241c2db884b0dee057c2b5855e932b00b400e814f27ce027404d88d5132a25cc185831b0fd61fbc4e886f702be0c9c78783671e154fae37b90fa90931fd442453e9813200b400e809b02aa071a9f3c0e5005a05c29f2c74d0e894f8e1c88099003a027401790d327bb4c2c15f4fb590e2201278ec099013a026c75d8fb5036a3c7298ac0e701b60c0287bc4ff26293b3600e802f04813afe75f93dd1e6206c47664fb9a1ee228a75fcebf1f714f8604c809b1f6e3af40da8f1ea7bf00f403c91b9110521a643488a29e43039c06d82fc9d7f3c840da8ebea7bb06ac0d68e9e9da706c476953db85c2088412d53d9a3a64f5e8978162a7ab0b6c9e653d380b6030a20ccb6f16b610645a54229844e08a437053d18dc208a41c353cf812a0b143c653cd8432096a9e5d351072a03029e4c5d101be14fa9e3c1190a7d4f16318844ca787049c8a853c1812e140441853bf85a607948b453bd81fe04246df53bb80ae4eca9dcc17d02cd4ede2ec85bea76b131c2698efca767044414f80c2a76307a49d7c37d034d4eb6377872ca757146c22d53a985b20bf29d3c50d0a794e9616c829b2747086c140489d913a22329d0c5f90c294e7e9c780f701360e1a9cec4cb098e3a8270fce1f088d4e6e754817d1d1d4e6627c846d262211329cbc03d099602aa3c0c28f0f013ace3188eb28f0302a43c091b4a72b1eac3bf80aaa727076c093818ea72346e4054526b809649aa9c7c09d05c603da9c6c6810ced4e2e1738258a71315442c4479188fa15443c88078a70f047c0938e908f231e440a553858eb61dba8a8c06722a14e0e0308038a703084c14891b4a6ff1d2c3a0537d8c0e4dee38186e0a6f3038c070873f0d651f4616282f30fa246d29bbc2c504260a3413753758a0e18a4224537383ce04cc0b8443d8a2610f28aac1d522aa059a9b8c1e906fa0b8c1e6536f86fa43a29b6c39904c60e029b5c6c30e554da61e9837b25594d9e15883038222030a17dc30301c20bea9b2d0f310294d8e1d6830d07011dae1d2876aa6c302f40e7535f96124d763298b02a6b70b741eb535987f24aa42fa53578ea21c920acc12d034d054e0ac801f02a54d56348872ca6a70b8c1ea42a385ca0a8a21ec40b08ad10ce219802308794d4608980c2a69f101421a534d873e0db29a5c091012a0a5a9a4c30707420c9a203c6db0c3e1874030840708694d1e43687d8a68b200c87990d6a68709f486a46658d2219929a0c5ff0ce94cfe25d85a0a67b067c2d1533b8c0600e299cc6e70e114cde17183d2a66b1b9492653338c06180401c53318dae1682997c38d0e4946868d083de852f0bc414b532d84fa19da995c27d07014ca6184836ea64f086c1415325812e0254992473d8e7a0e0a992c5f90ccd0dc618583a506e14656171837d23294c8e034882d22ce449c8b4800f04994c8604b850310614c7e00f823aa63b100c24590cea537081c94d80a8a637016c06043ab86ce0eaa98cc05d04814c5e3bd8826a62b1004239931388924c46912807aa61f019c2ae889f219a05a2986c1b501510e9e16483db074d4c2e3728240a613010c082847f00f54c1e3028674a60b0b241ed878d101a0e9a981c0ff099e012405653018086119c2248e1fa44a01e26e7cdcf1c3e03ec7684dcf820603f46e752ff809e030297ec2df25f7144435852f983ce04cc0d352f781c6038493692f58c0a1aca979c2dd05f94bc6054929b04114bbe0f0832302c54bb6080804909a602b294ac67f25294bae0d3813b0b414ba617e80f50a794b9e02b8154a5cb126c045432f891e05b4197927ca5c7037c17e52e182320bf296fc04100f5491e3069246a5bb00d4097813108ba0cee31986390dc10cbe197833b081f103c20686e0a27b0254167913ca5b744b412652d985ba0f9c96552d7881210d292bc2b124ad4b5624790cea5a745c415581c907260c0a968c01f02d54b3e10891d7225a092a8b2d165049d4b362498086a597046418052c9835a081a963c4fb10614b1603781ed01ed4b0e01e807687db0fb439252c1864205ba95fc03d08f2134c95ec0792577) (q (ReplayFast.packedGroup 6 0x1a2439285e71d0a13ec2dd4fe3836a3f8a7f3c095042a1d6a7f1c0fd01553e9e039806d00de37fc0bb88d69ee71e4c3d448e380da01cc0378dff03aa047c0388e3b01da03ac03188e304121edc3da91530f4e225c97783211cde0f8c1e6836506ea492470848e380e601b40da8dcd01d60374039806d004e006c0d481ab294e02fa46dc1b52539159e036807300de37fc2408e1d02e6159c03680731cc61964471870b0ca2195446d456780da01cc2b38e829d9f011407e8ece9e2b39e473b84771d01120678a807300da1204a2f8de49edb17ac3928f6981de0374273853c9cf311ac73c448189023c547b44f6b80de01b42328dfc9ed301b4232945f1bc53d9e19188869e9f4a3c03b4f1588fe3c527a3c29301593c56039848108e601bc7d3946d1fc51206013801b02aa1202468c06f00da07640f18dee8903234424094ad00de01b42398dd287df51441f6c3ef07d91206039848128be3dac039806d090a37926f5c3e728a1379e34983a12759120624088d108be4a4ca2f8073293e52742f587250056006c799843500da01cc6f2806f1e2a05e408181e30ba616dc07584c509b613947b48ea3012e140401e8de71e4637ac97581a9253937ae03680731bca040c0378f1500e23d1c07680dd00c60d941c5838d06ea0bfc7af8f4f06464c126f3c179020637aa458c6eb0e1112064688f671eda22c4039806d090122c645880731bcd22c6038806f08e211b48138fb120a63fa44584f6d9eda11cc7b6807300e23dcc24390249ee73db4039806f1ee6121c7d64f739ece3db40398f73090e41427b9cf6d00e63dcc0be81791fcd3dce1638f6d020a23440f192930b6e1f2c90683211ee601cc83e85f128d703b407587530e960f52458c50500c6078c2ae88b128830414163883122a21db400280769edb2344039806d1eda3a0c03794ad1c093db6468807300de01b47b68dff1ee715644984f6d8aae24c27b3c45f01de03b406e807300da517c7b98f671bca34146f484631bc64b2ca4e946b0a813d9ea2f8f7308be03b406e8f6d08ce11c4a478f6728824b2ca4e946ba1a20bf27b6c8d100e601bc78a946b1ed93dce03994991ee63db42418f6a9ee711c42368f72a93301cc03694991bc952b62ae8930a8d71564a3554ab842a0a12a54c2cd270145ae166916aa93b03bc06e949ca94f3844a52c38d034d1f8e3de87e2a9470f3473754a18df21c3aa4fc02b00361b9421c549d89c614f2a3ec19f061a0e0a468d45f11a13c2e78590d6a107223c88589949edf0c8c83d4de7890a121c84148d19bce01cc0368de511a212147b548d180da01cc6f38de51ede01bc78a92930bca3db40be88d70acf159c468529388be51026f3c4731bcd37ae0d692929bcf01b46f5944700da01bc6e98dd7293a37a42f2947d1bcd52760bd949b8ab6235aa4ccde908d2379aa4bc82b22ce432c8b4800d02c939e62328e78a92b17f430f514b8126452aa49c8330f895246169920c9fd301bc7d881791fd11926885831e8c8b192436a8644a91f00ac00d86e5087234f27c9cf9302f23f62a46c46720c54a4e01e80ab1f77484c3be4ecf836a4a4a760cec11f7606c47674ec1836a06ac760548b8f2e058a7bdc07300de3dec0ba8f32a9130dec18b5487897619d2a42c2af05f1520e34480bd09e552061c783d2a78710042554e0983b64f0a3f6c7ed111d36fea408dbf03623822a40c1b5035636f2949c0ab2526052aa3fd4751cc51d963b290d6a8fb01cc036846b1bc94c4e00b8007262551ee039806f00da11ac6ff50e58df24392a2ac38f28a951e6021807928ef108440f876ea8cb01bc0369464a8eb11b423c905ea8e74c5c05554718dfa0d5c96d527b860e49ea980c3fd260127464e88318a8df03bc07585d09c5f3e0c71781791f9951b60bc88ba9d1b01cc037806d1d1a381c2ad8e84a8d705f446b54699cd205ec6fc5465a8c651946ef806f00da519e0b98df8a8cb01bca31806d1c31518ea31817902fe3c42a31cf2f02ea3de20b4c2530f3a05a2a30ce0302e6379aa2fc027003605527efc1791fbd4bd632392f50c915176349872aa8b70e84880945987ba515e40c88a8a6c30e549b05455833e0722a29d10b06353c5e0bc817f1e2d3766a24843891bf18b46ec48db91be512446d545181da0374180544f85360be2a26c38b07e9230e47588c29197237c465844511ad512e3438624a89301cc0389442a88f24cca22c5ab1259510e2fe8646a88303bc06e8540a7bb1c849ee543fa17650f60108258a8771dcc415846d088e002403c54398ce219cc32043a783ae0e9aa1bc2c705091d663ac824c8fef1fdc1ef54358db61b7c1155433827204bc0e45431871a0e0aa17c1e702d550b61fe8463088d50ae16a824ca4c314a49308842a82f013ca0b511f80aa447aa14c4ab083e20d64108834a84f146c22b542581c6038439f86b6a8471c043a147ad859603fc8b44781a22a09620c7c367051e1eb40c7800500261e023d6c7ad0f561f5c3bf826d000e02a2a10c38f0e491e061628780a83f037406d840500be00e2a0ec2cd04a5506e02f843aa83304dc0b84159837e0562a0bc10f010d4d8e29a85f29547145c3368413098528f643687ea941b05ac1aa496f87164d8a47fc8ff12de28340a28ad092df05040a38a6091ff28f4551814317ed230e45a88d1028e) (ReplayFast.packedGroup 6 0x4efa925c103249549fe28793c8a4cf13ec9db5257820e4e62922c1e3261d0eae16783aaa477146c96e4ec58dba3b126f6c0991bd9236e34188da9e8f011c7a342a38e460a8a909c1df032545ce28393c4a273040493f50f9808a4c32877c101257d09b6167826ca1cf140c89250c389fe430a85cc2d12171227e035889e913700f444d4e8d84463a326dec4f71b793f8e0228fe2a18304cca175097820a4ef2840c3a1220141f60f8923aa0a7044c9e550518226495a441c0fb110521ee3a7887a9edb1d347b6504f8cfe4d02813c749294140963a490f8a0470b8484b4fa79f4e030c0108023050603d42614fe98c621d627f3c19f0b493ef60cf8faf8b461b7c1c34fab812602549944fa781c2038c141803709853e8628e82e501ed3e5628c931c9ef71b641c04f77845e0a624b0cf7712b619fc4b04f778d0e1a0c4f74f6f843209624ddc58f137610744db483ba11220ea7b6c3b928453dae16d825e829b15440a64ed38066007c12048299052000c0088e1e9d8b0e0c1c4838d21dd3a36196825c9d17086412e424fa626093a740c6dd0c8d39f62ff867f0c3d39ee0bc94909cf304143ac4e73a25e01e2734c3fd0895397608980c49cb70a348ad4e518a2e0b9433886b08eb34c4c3ac4e41842a507270ac74b0e893196329864f18c903be0778ed31f7937e6a318e689be31bd437586f119fd33eea318df928c605ec70c4cb98caa37c265bc6550ca2196467d4cb3996632dc3478cb899671a4c3488cb29c0f1c0c2fe86409c07193c5a94e01870e0a6c86e4df796a237c632c8b90996b107420d8b489963193432a8653196932be658864f195d25e601e89789bdb01b408790c09bd7126ca0b4dd9821e4bfa11fc21b047d374630480389b7b0ffc26384aa9b770f5c1ea8d9d87160e1a4ebc22121cd25e607d939100ed24ce02684770c261082475c6810c1612e433a48e394f22a341178a7a8d5f1914320834902e11ab635680f50d5d236e13e82b891af0b6c12d48d18ad615bc2ba8cd482bb0ff427c84d300924bb43e1877d02ba459c22345678116022407184818046433a031c631285500ae03780630056159c24088d108e23dfc0bf88ba91a301bc036846f1c09018e2b3847300da00ac0378063252624cc70148cb8ef2206c25540eb836a3672031c56708e6018c2f2806f00da00ac2b3848108be341c6f78e0711a2232c1bb88db01d6235c6dd48db8a0a01bc03680dd00363db49e588e31bfa131426f8ded07fa380409081ab095644e40c848d780de01b401580631a0e159c46583770bca381c4688def0ba6120402280fd036a235c145839511d64bc246bc06d005601bc0388df30ace18b42828d071ede03b406e8e811be222ac72d8df69197117ca4e8f6a80c700ac031806f00da51ec701402b8056018e2398566805700ac240856700c605cc03684651c35018ea23802b00c6159c0368e7911ae17942ae84651cf900ae22f80631ede159c24088db119605d4015801b087225e4a24870b0b2d25e6038806d12f218b470a497993ae05144bc48db890205cc465c0631ede159c22f802b0036236c3858dd91195236e22f859700c5236602288da91570844a1b4897836e08222f5c54106ef17ac39240eb8126024404a80ed01d601b40138029112e36f46e2837705020e540d348978126025c06e806d0036238c9e584df1c251f5e8da87d7279d149e1909370888703f494d406380c612040ba88ba81df06d40d58ec480c71204031856702ee526a031c5671eee018c22188d680c73ddc03684811156388c0388e411ede159c22f889706420c8c739806300da3a2c29388d928d617d2031c1d500e201b4720811f01de037403192d91cba0b1c08480d922a21ee42ae8e8d0a8203b407585d3041a0f642e283d4912f22ac0ea806d00e2390408f845f01da037403188970f3237ac8a6810b01fa04247458dd11cba3db473d83fd00963f9c728829f05f937ae038806d1c820b1c1698e5d1bd639ca7bbc06d090205cc7114f6f890204fca3288ba9edb03bc06e92449ed3136c29e4f4f83c63a162ae81649d07136c21a4d9d852602a26a4c2f107c1230e23f8485210122d623f8d9c8acf12042b388b5027e3dec45d48b58ace01cc03788b511863a0c6a481d5090a3eaa6a4c567090205fc039807100de3a148118fab209e35248b94e858ace12040bf8103007e149c7a74e838ace121446188b50ace1204039807100de41a48118fab023e51441ec83e71ede46ba6a4c1d502fe040c3b987b9288a0822499c5271265238e07580dd004e006c0e194a5017d22d622f80ef01da03ac06e807300de238c0ea81d303ae07647ca8f771f423ebc45a83e306ea0f4c2e28540916b238c0ea806f00e607647d78d490ace12040bf813f08be4a4c85588c31ed2073c45a48e388be03bc06e85410ace12040bf8103007e238c90987b69d03006c9334e5b87da0be2471c5d30ace12040bf81030412230e24081a91185159e039806d0902117c07680dd00de34547318dff023e159c7d38e831c3a05cc0ea816522a61edca238e851d02238c07e81091b9a396c7b68f6907da5212471c5d300da01cc0378dff03aa05cc68a820911c606d47b68dcc9d0b174c036807300de37fc0ea811f02e605948a987b70f42218c68a80dd0036042c10488e3035206d46e680c1017e)))) (q (q (ReplayFast.packedGroup 6 0x2bf241dc517013e1b5c2a6803901da512435a44d9872a1a0c17682bd014217fc33d861d082a08b4253868d10761afc26c483d96ea16c45b344d9aafa55fca5f87f10fd620f484484d928ba2da2abfcb390b622ceaabecb152af716c4589483b8d7e2bdc5798afb1616136441d945ca8df0e542ff868304fa19dca37819f1f5e0e14175873f03e24ab2abcd1870f6551be2ff868304fa19dc33d809f0dca55d4a3752ab875e4aaaa37ca4d072a067c7d7838521a651bc9535577832e0e12abac68321a129361ca80b105ee0af2525c569149616045265573a67a3f9c63fc54b0985292e63f8575149555c625194a5217555be0cf85a6aadb0a4c4bc556b81c2037c1ea55698fda2c52ab3c7030c8555961d083dcaac708bc57255618b8a4cf2a71c38f032e538a61cc6f10de630e2aafc6fb2abb1d3c2c7870ea7e71d3c2c793f2aab7067ca9d555982aa073aa78c38f078e065c1c14535878a53c41c0452d8a6a14b407b4cd98b5633626e8c6071ba14e860cf8382914f229c2af489d8dce22724e8c9d1274133ce0cf94b499b733cc2d58cdaaaaf469c294555590361de23ebc2c50fad29a62c0856914d1530e18d94c30abd554e1ac90e4a8d70c1ca355551845e2bc2aa7c18b0391213e02e884ea6d74dac3314bd78de21bcc5eb5341a68255362fc8662a9ab1a4433153dd845e4f7414c53d1a7a25352aa5c5ab15c955262d58bf6aa03067ca805547a6ca0c6aaa2d10b0f4555060cf9540aa87173425985a4aa830e3ca80d5012a7f0c54a9d5501871e5402a36c52b28d90aee03982baaa7b103c22e553b83924b9c0e5553985d21e02a9bc61d00c208ea846d08d0e1154d609b816caa671bfc3a1553185e22ceaa97d08927dd54b68948826aa035404a6a528780424a1aa90c38f2a4154ae2d685ab16b554a602d81ccaa4f500c30e552593ae0cc41c05353870e4d4c1c15501804200cca805523885e1882a90c6df0a9a53540109500aa3f2db42d88b5e99ab1b5c2d34bf58b562fd2662c0e30ba12fd62d68bf4998333142d585ad1981331666a85b11989547628a84c2aa370ba412c5519843653caa8bc5fd0c41110e0ec8442aa2b008401b8434a6f71b942fe937a9943324c2d68ca099af1bcc3964ca999ae160c6545513987a15dc6105511860e1bb4192550182aa5402616cc2d0afa307aa71c0e529c5543e04d802529f9543632c8a1eaa1753e41c0550982d60d2aa83c5150a2e4b72a82c5fb0d1e198aa81c5150ba154061c781c8a9ff196457c4bf18cb22fc2a7ec383070a0274a7c54fb813602741c254f986260c5401c54f789e2044c2a054f585e20f72a79c2d9050553c61728742a9df052c8958208a9db1d341d98744a9d7101426154e98dce3c3aa2cd4590e5928361d6830d1419539e323864329cb146c86754e381e207c487a54378d0a50daa70c6e50d0a50829eed3dd0fb9537e34886610d861cb2842d0850fbe205c1ee54dd861a0f0c1c154db861a0f0c1c054c3a216213296ec74929853dee1c592dd0e9a3deaa6cc22f15d1535e1178aeea9ab0e1c1c182e3050552ee1838f0e8bbf1b741c045d7861a0efc1c045d58742175c2ef85d507be515c88045d787423224a4c888d0bae422488053ad84025002891c6992976448c9d654d38db2191aa68c22f16dd533e1868388a99b0e8493d46efa976448c37754cb845e2b7aa64c6d904b2192a395c2590c8d1bbe34c86ef0e55290e0a18a42a98f1b343678640a98b15747554f7b87663dea99dc6250c3e10c499d4a07828a281a3f6c7ed191152e61c7819f2971530e37c8740a9831a34a2e54bf860e0c627dec38f1f7933a62b4857919d152f6117831ea97717ec34c8660a973168ca5bc6d10e4952d61c5830d075a0e0a567c6d70b452b265658cbd159216b45674cbd8b5e16d465e4acb8b6216ac2d98acaa96701640604f3b860e3ceaa58c50b0bd9183e209860e8ccf28f43334f3b845a0c62793cf271e7606b475654af8a16130aa56c3c30e021d12a53c40b0a26130aa52c49d00aa128a7bdcf7b0e891fb618387eca9431bec32546498c921c22a4fc0f307a952761c89356a3430e6c8d0549b8e924b4aa4cc3a12341523e16c8288a90b07a41e9547b806a008c0aa546d8a6603daa35c14506355196371874f0e49517637983a10e5951460cb81caa88b1d2ca09543b8e9a1d0287ed0fd250532ae2bc857d195543fe87f872ca86f10aca0352dd87664b72a15c5fd2839508e377945ca83b1bec3204cdf8d26337a9eed0f3063d284e0a3814514251926324888ea797018412053c9804609029e2c6cd0e494efe01480ed05114ef617b82c0a5bb1d3496e53578dc64d5a994d32921fa465a670c68f19c1227644e8708a76f14c42c785eca73310b4279510f8ad2443a841d0831911443e1838147221e32229a0c871114a1cb28d0d1a119114c4e21882390c454c3e34993aca2ab019c8aa530d900231ba97fcf571e5e17747ac484990920c7a978c22105c20a2296ec7470e8a1bfc72852d38df21d120abc12d02ad29762b68a5ca57f0e948c991b1a3621cb2930c10724c1063e164818e8ed71bcc3b5529d81fa4bc28d6c1d9235944f60ee913ca5370444969515d81fe45720a6c04b029903ae08480ea91b303f446c52938e3e4f72483c107287523d648388f48f5b02443d6528f80d2) (ReplayFast.packedGroup 6 0x3aea3e8c213051a1f42b23ce9b1d2a1f3c74c56458d024de2ac2c037006a561290fc1d5243d590e0ea9641243f487c0b1564182e63a72b1fc4d31fc624cc4118782a5cb045c972563d80a6090411d86870c39407e80f862d1ffe184c839563b872a1a0ca32501f9fda184c80f56398e9e17d293bc10b24ed58de11082e104b158d67b7805301c242ea8d1c115234558ce0288154ac63144c205845cac5f4c8c224962d802258ae00b8284a54711a4951561bac36169c2d186212c531014a8e55f18cfe57c2b13c5090d39589625d85a6ac4717142d1562185d2097aa29c14528a552c62e194b10b4148ce03092330485587e38d9406ac3b095411d561b8db6168c2d384132a3921a6434872eac3316ec0c887a710b5585e3409356ac2b0edc1f8561389821682b08c63d0941583e0308c509cf30b1c73c50f5871e0e0c3698385013a5084340868921e9583620084ff00d6025c0ed878f107212aa00cc3ff009a00628fcc06523f1582e04e8099056e2462b04c03f024206ac08181912b6201e2b03c4c7126558160f185592b3550b6282942cac0713e42ad942ca3e3045c03681f123e1580627f8401088d57fe244928cabfb04840e98190a57b11f426792bcabf7176c0ec924a8f2300fc3c855f983b60592938c1e324e157de1fe84632beb154420f54418936045c2f29440abe719c48fd55f18bfe19daaf7c10500f553a61ce83dc9fbf18149964fb98de23ee48cc4f9b861253a239ec6d90dae067c99e838f0e79152608f85490abd39ae7cd8fdf1cd557b60cf838f070557ae2838211230957a633884c29ef71b5c7bd85a0abcf0c241b555e58cba1ac2af1c103040e45fc03c476186121d829c2d38500f557862ae8906abbf0c2c1cd8324abbb01cc038806f0e06308436e8354a6570e3499555dba65a09f42ef532d8d064cb2aecc63d197503ae02280ea875707741d555d582e65752aebc7530be532f62d98cbca6271a249894ded83e237b246dc38d11b53d1e07f8f46a8131a04a0450f981fa43e2969c74925a556b634395ac82bb019c0ae51d185ae47428a6c06722994c160eb9304a92f019ca4b51858c62461403155d583aa566aae9c479008601e270fc7c90ee601dc003824c920f05e4483846d2196222400a80051c3d44160299104aba30bdc17a80f699571d2c65555cf80be4b5aae6c607219d4b4e37c874105d64b4aae5d0e12a1157260288086ab8f1bfc3558742ab8b1d2c2f855c3a5fa1d1aae0c05f0869565613a8384aa8f12cc2d04cd3877a0eec07b4cab8b8a17ca652d5472b29160e6558ca50b06334a9dec0b1277956fe02a8088a31703848c555bdab420bf2addc39f28b156e604d809f0b4d56de19a86e0ab6b1b5c36c813caa1f0e3c04d809d01ca039c956950eab67043c06155b18f4e1dbaad7c63b0dc132861c981ce992f32842d585b1192d308638186468aef30842bb55ad8c0608dc30f4c91839e072c09691a498d331a46484df18072066ca7e46e99be21ba287fc39f21fe465aa33c26526990a561328294a8c7518c70c94671bbd28f651e8662ab5716c457d55a9851a0f72814c09b013a0e1a7f8c71d039d3b768148edd1fe1419e82a90650e52419a628c09f18a1569e0f88382ab4b16ac5bb4b27964e16c459451e9833a47a2ad1c5d10b49568616c82df0ced544e2ff9512ab3f40fc77782931ff1544e30f95132b3b018430e55378ef644e60249138a63f1b7410e953698b300cc98f4c51880a00e2627cc4f18a215f462c4c4f8af2313a6f4d5991e7237a40bc8f18ab37047c0b255999c4638140bf8f7e9c4705cc0ba8e22ab2f0b8c1444c2d8cbe09ba26cc5ff09b130866168583184106560ca81c8a6931bcc9a44e098aba3822634cc690736310aacac39f07bd43262a6819d219254742d350c98b42168c261819d2191564e0cc85a29843306c60f857918415646132879a982f1c0c18786e09823304460b558f807e01e2ac6c86d0cc547965908b3507362d1a846d08d23ca2c3a627c583189d562e1a89589826e1b825ddcbbb0af22edaa89c5ff0cf6470430f430f861e544a905c05b2415136626c8676aa270c4401c54418a1e14ea846c3a1074a2c8a65dc2e904b532b6373908c989701a4a204c1798960e9460b4ca9997632b465451b1817a13ba63bc6df06990db61cf91b106d915dea898c348ae315c463b8c850aee323a65dccbb19ce15dc67c4cad8afa15e46565587873e0da2ac2c317081120a60358828aa13017c0aa4c4795fa15a457f4c15988e0e9460a4c1187420e7c60854498332169aa19c6fd107530e63738c3890770c441a6479ba32e0e7c87e44d98d0617fc30f82370c3a018433d840509b2027c1ca86e510761c943aa879b0bfe1b9437d94490dc250cc01c479b89b21a0c2ff867b0c3a187c0308237080a20ec28b809f0d6a03b40788039033a17442d145e9873e4c3a26cc5ff0d0619ec28b809f072a1b94392879b046e08e425d84d90c3a10142f487030d465124a8445e98c3a101428b883b013e1ad407680e1007206742d185e70bd211749a790bb094554261ca80392a120674ac1c0b1039524a60158928aa1303dc0cc85c7007247a62a685a299df0d8ca8446e98dd233ba3cdc395057e0ae4058879a89b351bc11684d923d25602abfc39b24f547a6abf957d23d249eaac0cafb0b62)) (q (ReplayFast.packedGroup 6 0xccc39f8df310ba390a121cdcf1282090c0538dcf1b3a18b44a480e701ca00bca3883d304b625344918e471c6d090e0538dcf1b3a039c00e809d005e026c18690d504862504316887512ba23c412d8e2490eb3674316801d005e090c6e780e7005e096c48e8919045e3892053cdcf1b3a21d471f80a381ce03a435a80e7005e098404f8e3d09fe02646e1809b1c160274718806b01ca38ac722862913ea19e433e86830d021b744af89c71b7638e405380a3227a38da43ac0e7005e098404f809d0e4e38cc71f8e311c7a38ac72284ff080218a4168869d13da21d48b38655089138ce7198e3f8c5a250271cc09b1c16039401681271c7138ce01680e501ce00bc1308e331c7305c46f94e3381ce00bc130809f1c7a100427f80991b86026c705809d1c621c9c035808f024e076c42e8e430e7e38dc167836703261ebc3d5883901b212c407f81010cba38cc97e8e3e90bb026c70581db013e38f420084ff006200742ae85c110ba216c8b38833088e12ac22f8465098a10dc71c4e6581d2039c04f809d27e138ae718865f1c89373e6e78e2b013e026c2d386d70db61b7c32086471cfe03a4073809f013a4a9438d87111291394e0d682089c57373c4a48e2b0df603a407393f725e9392607480e50ba138ae04d809d299e51c4715894d1246391e1cf89269c5700740178241013a02646e58e4b1c560a4407380db0602582a709c09d0136385a6e7cdcf1c262522713c09d01360e341c24e13813a026c8728e1306ae212c70bc38b0709384e8728dcd1c25063e0ee81ad031d384e07380db0132007404e802f0136090418082b706b2533c71d8e2711e224626e7cdcd1b9e43944fe809f013a39247328e130cbe39b2709c73f27f1373e6ce89491b9e0d5c1d9884a913f227c91192129beb02646fa90971b8d37d607f80fd1c2d373e04e8dcf1c26026c70683590c4e0c8419883330c8a37d439f8127248a394a709c7491b9a039c06d801d005e384c322873f06020d64a5682411c77250cb0582651245384e073802f2285373e073802f1b9e450c04e809f1c9e026c7098627011e38f432282cd042a1cfc74481df0a0a0a126e7c09f0132373a6e2cdc51c4e0a4c7234dcd8dfe1814b4c4d9dad9e367473193f91b9a56e2716c3671cdd373607380e5013a026c36b86db0dbe37343238e2d0e7e38ea716c09b1c2202747268e6f071238b273fc0e701ca027404d8e3b866236ea716c367133d373604e8e4d013e39fc74386410cbe18144fe4d9d8132039c06d801d013a00bc6ce9471048238b46e68301056d373604c8dcd013a393414889189b3b1bec31380e7013a00bc04d82590c8e1b7471d8d9d109538ee073802f04b238ec00e96cb013a3934a51916f22d5528e04e8e4d042a026c70880991b9a039c0728291295209b41b294a2ad9f2504326893aad9b3a1c3158e3aad970904716533b8d0a4ceab64c037006a0c5ab63c6850c395a762fe969ca77f0afc16093bf242d5b1601a854b2d87169cb26d64d0b415b061c6829f05ba0e1c0f480f6ad670e54b5956bf8966170c2d056bd84fa0c540d290d4ad77027404f9294948b09f41c688db057e04440604a39853e1d8a502ca39148a051c5024c078ca6193c60356b9820e04146c456b7a42a190aa6cd4d91709534657286e529a15ad64128850ad6757441fa565b89be044cb2d56b184225abe163824cad5b1dec7f152258eda01da03ed22500f95aae412881cad53138421d56a58942128cb5296a789ca4c6aa39c1012c02132ca394ad5820e574a553cad5028a2a9a535c58114d55a96089810f094557de02595f6ad471c0c1aa56a18d065a7e3028676ad3b58dc3254351869a0d440f6958b02d55a6e13c90d4ad331a7c3205273804249cab4bc2e706621e02b4ac6870c3d5a4e34f92dcad2312ec7f3568f8a3a145498355a783d6569a3f1c6ff0d3e190a119c105058a084c020828d05e61f8c119568d80ca041416280d8ad170f6c16491eaad131c8c0e55319806e00bc0148021071e542a8edc2192631229e8ed91d68e5f1bc4453872ea9df047c0ea94ee906b0ffc2568835084156ce02795b2ad0f01649a85685874a0c2c1b4567d8d0609f41c283810dba167433d4fb78a3a47f275ed67d1f6e3af2b41c6850c495a0609681310b4559fe2e294ecacfb06d475e4eb9836a06ac75c567b85a6094263bc6d718ed46ee31682d323753fa62838fe8a8ef010c1ff84cf28ee59e607d807aacef075c085878eaceb1ab4358851d0e8959ce1728288ace3143422d566f98de0e6c3ff54578e9a334c3a253cfa8ae5002791cf231d45461674d8e971d223a4c7518ea500d2486c0e9810909fe449c9e74f39a4fa3cce01180869e4b3aa479281ad1e713c8e79981ad1e453b2e7508e971d46141c10883fd08c6461275ececb03563af27dbc1b11f6d59b6b358b910c9a2e5aa6bcb9129ae2c22b35c6530c9e2e3a9fad3f501ed51a602080788fcf082c3dc87e69f3351a40c281791f3159a612f825b06724452b33c03d015159961c981caacc708a4140566183d20df4975565f83aa05e4af1565d851e0b1417951dba3b60bcab2dc50b0a7959662448454acaf100427f8448acab00f403c565381be03cc29e56518ab6294ab27c50b29d50dae185836a92df485c4b7835eac9b07ac0d3564b83de05bab24c0950126) (q (ReplayFast.packedGroup 6 0x13f427d8ea31d5a3aac0398e9302364a9c74f8f671d1e07bc31990c493d3000c00789e8954b025c27b87848c67114401286330c4e01cc55283212cf644fc3b6807b007605ac09b8c1695531afc7534aa582e2506409a833a95333a3c9cd920c952b0e3c0e74a67a7b63a62521c1d102dd1f9e8ad83db03ae1f9a51bc2ab241528ce1ca80b1039d284e2c0858519a1283e75e8f1e94072ddc1cf8b2893fb3f7470c817d1ef127e66088c6893ef322461f49f582fa060c0c28f0c93db040c8be49dd91fa299a4e9c9d313ba2a6c0a28a9493bb05040a18ba293a728dc50181471465271e7c98e60937f26fc7b884cf1d4d26fe26984c71d4926e64dc8fef05923fca4dcc2c5059e3fda4d8c17902cd26b61fe9374931b146c4c6499f8dca48c24c6d5d90c7a00dc22e498983aa156c0b3426da2da09b24b9c0fb27bd259602d86e5080a5aa24aec2d50f0925660ed87ab0321252637183631a75250e50b8a23028e28024a0cb6f172215a45bd493b8a361172493c9270c5618b46d649279af618a46ba491d8a12452248cc6e306c6343a486c015088d240e5078ad3028a2a9247eca1314862aa247cc355263e08f246fc8e711bd23c62d585af150d239e473820503fa2a02473cb3f03f62a2a46fca27143a080450048d586a603da461c139034d22fe12d83549173045cae448b38c26328a43acc3718be0e6c643484b95ee532c5a0472b8612514a35bcbb70b662a6234cc39302a50eae08a808a8713122430e42f9813e027404d83890dbe169a077c0ef1e49009601286590c9e0eac9f486990b6616d42d789bf1372274c29882f88d3323e4486943711fa16c448143ab92e600921cbd3cf21010be604f8099085613b2012c02505f227721a9c0e901ca027c04d95a2804b03a40188025219e009417c8099005a007404d8155038e03a4072809f0132026c2d285d1204e123c98e84ed197a2b2c48142f9804a03a40188949219e557c22e426b8d12427a134c6d90dba19020d9c29504ca56343ec418f84ca59ba0c6cfd702f23e420a7c03d22b9029e1848ca4814711cc4614025814625241a986fd0642009437180e701b6027c04c802d003a026c49383ab04d20cc4195891d117e1a640c7818d12460e3c05388e7029e0be40fd814111aa46140d98f1a831b1b8c01283530dfa0eac134833106561a640c788bf123a249c190809f0132023c016801d01360d941cb839511ce053c0fd814104d6235478d8e931e6a3ca427f818d01f618b4166914e872f4fa41cb418f873203a407380e501b6007404e802f20520f4c39283010d6e246411d872b2d76510c71d89410d62063a395c91d12460c2449d88f106321fac8bb92831c76373432689408d6f026400e809d005e1a1c12082b68d33039c072871d0e9240a41e942698dfa039c07290e50e220f4c38e8268875700941a9809b013a533c491802d003a24740aa88bf124e026404d83ab038e239a1d5c09d013607ec0a08f1b1e560d9c798435386a600941ac435386a60eac3884353a1ca03a4072809f01361d3cad14025a8e2212c01280e501d2036c073947127ea0264016801d013a026c70983b31b761b744ae8e650d6e4fa40a78943129a250448e88bf11ce1a640a08f26814b1b9434390d08147028c01780e704b60264016801d01360d4c0aa8941038e02944734269861a40a20c7c18f0c5618a4803418fa07218b480440a7813a026c18690d4814b026404d8dbf11be09aa051c0a3014e039c06d85fd1c0e3084052830128e22522052c3532d7603a407386b3014a0074017823b292a09a434289590b622b8a052c099005a027404d8687056e0af41ca894921ca0cc48ef8df5117237846ee8db91bb6375c0c78dd48147029c4f680a51e4202941a9809d01361cac4258e27076643541f380a30db24b6c4fb472ba62a02961a980a484d73b0479140a5814e02944af887504d60ecc39548758132027434389c68e570074017823b04d2554c4b2426b84d6028c4a0426b814a029c073802f04b2039c072809d0136510c4ae86ff1b7509a604c809d1b8a09a46e0828d1b8d09a614782911c51029605396bb013e0264047809d013633541a9872b116626344fe89b1131221d49f3899f1b860e6c7078e4b1b9639c472c8dfb04d209ac07f84ff0802076c093960d01b244ec3d580a5032121d6b5d80e7013a026c1c288750e4636724c4c9b1131a039c04e802f013627dc1308989133e0e2436f95b89313370c1cd862d1c6d1cae053835319aa5aec07480e713121cac4d680a30d624092395c0e7005e17f437d872a9313029c073802f13121be44fa85fd0e5527d681296bb01d2039c3584989814e0d4cb5d8dcf1312028e07380a72d7603a435b802f04c2028cb66498981ce03a435b89f9131227d434883a11ce9373eb5d80e901ce1acca154dc3813a026c7268e2d1c21028e31680a29b3b3dbca4a4cd59c26212a4f6c0db004a039407480e727ea5aec2fe86450c8e1bfc35949c7871a0af24afc0e701ca212c1e6495d8db23a0243ac645013a026c1c48ec529a5217674a86131d410eae04f809b19a9029e053835381b6007485d424384ca0bc47f740a78486029c6e78d9d12822524314862d0e4e0c840738099003a0274017809b21ca096c1208e251c62382c6e18e4504260a4442e8e3707560d4c136485d8e4e) (ReplayFast.packedGroup 6 0x588412c963700ee189c31d863d1d321dc488a8ea31c5643dc2828ea50b323aaa414c63f1d5a36e408181d101e620a474a8041240201dc748876d0ede07ac3cb881f1d5626c40b1855d0ab200547518ea90c7a4eac98e9631091e3a8475296071d4d20a631f8ead1b72040c74f916f1d4611cc414807f1d561db40f5879722872024748511d8c7e3ab46dc81031d3e074407980f11d360b241ed88a706420ea48af8727101a1fa41d3915b06ca0a2c81186b50d663a6431e865d06ce3a8cb238e91105207ac75548a79b723a7c1ed82c902063dbc74a8041114e0a2c1468e990442424463682831d46189c33890f71d4918fe7b88db9020618fc74881eb22863aac284911d0642220474a914922fb58dc04a8e98a23b3a7c755810303a2457c40691d08753040c1ed911d075145be078863d279920a608181d101be03c4239855d0a0a20a416482cf1d363a6473ac29b05f918fe8a181d11b72024c31f8ea30c52141c8f6463f82b6062c0f98093228603cc6dc8d1f1cea00dc10c8e9508ba18fc8a491150a0616647524e75824e450c0788db922de13f42818ea71d4a39d420581d101e603c46dc8f6f06424f647508489219d45be093809303a203c43c4514381e236e406482d105ae0b2c74c8e9f1d3608840f681e91d263a3c7488179123a39d674a80412402370e1908258923b22041e093a480fb18a4239807d08991ef60f88e93123a3aaa014c2211d32086474a802f005239d431e87bd1b863a8a73ac2211d32086474a8037005e00a449d8ea30aba156c7558ea9254e07c473a8e19023544ee31e893aa2630b4475682c51d361ef473a4dcb9b96189cb10509f83da05c26e5c0c9213e3a6c4408dcb1d29427e1628ebc99ab009484b8e9f213e335474c512d844258dc69d8df4a12f0b2416b9096a13f0b1416890979d363ab408c85112429093e239862d049d3af6b1b8e989beb045416d825b21761c0c7478e931d82008c01d805300aa217474e83311d3e425c7508ea708ee3a4c0858067022a022c75e84931d4613e41fe8df5104e20ac8b3881f10be38ac2108e99098a26fca1c951d1d5617742ae85ba9d7b3a9c75e849ca12f015475086271d26045419092e51d5211ec0bd808b09223a8c2ad8989219a39a281cc259006605b2804c3ff0959401e174851b0d613f767b88eac9f27124479990a69ef31ae47534f718d763a6a79ac32324361f34417855b1cd13cc62488ea69e57117c23f845708063a82794c3ff2c0d3c9e16d8e9b05d23c9635d8eac95972b2c29e4f2385b63a6c1748dc09e3f0d9c0c9416983c2019c191800f22d245ec8c1801304a5003e006800f02d13c6e737820c9d8307540eb8e879d1e0d0c74f47bd81c6037c07080db0f7a36e408b8e391b5a3a9a3dec213045a18f4751862701f2038c020847300f643dc3b6876f1d4a461c74387bd1d360a349bb82350cba217435f84051d4e136c2614e8782323a9c74384f909fa3a8c31e8eac9d0f3a4c08c8ea701f2038c06f8797104a010431380951a3e3a1c751846d24ae22146ce80150ee61ee476080d3059e0b4474f8ead0c6a18ec78d8e8f02f215740b18eab06421cfc83e85d107b2174c1064f1b868605c4786c1352b113b06032914910623a3c0e981d71d223a7c1a193729d0f04647538041090a3674313876d227e3a1c74b8ebd8c7a35ea743c213059a0932740d12d00f539d608c8ea71d0203e408a8db902323a9c7498e751d2e038475e8ea31d0e096a75ece93022a36e40bc81d5012a019408c8ea701f211b4483855d28d23aac3b68771106238ac1688e9f1d134a247564e87806e038c22e4e8189ee13e473fcea52c623a8a73ac09502f2075416692cf2292524419084fb09fa3a7474f8eab1d5a39c61f3907c9cdf05e41364e658aba09b272cd1811d39393622f80f91d4e045c2478e931b723aa4725c18500fd391e27e8ea69b7f423c6df4e458ce2169a721c1171d4e04546d64e3f8cba0a2271ed0a51d4d38ee31386b49c7301b408a80f69c6f3a6414d82fa9c670d94718c1a9034d38b60eb82c9106138ae04a82cf22d138a689682509c4b0b1c1668e9b24323a6270cc5110e7e17942e84e1388164292708c4092705383e0388d1f23ae01dc74a803b0432010c01c84091d41382e74e8dfb866e3a3a6fac44926ea189c3168ead1d2e020c65d4df3a26208326f0c4611d42015422f80889bbb18b42244ddb8d7a3a6a6eac0411b39372e02090f68447088410c82b71d4e13e4035828b1d26042c6e58391039e088c1f38e9c84db05c4747422384423a6404a8223041e00cc74f83811aea0b3c0d3878704da3a426e7c4fd1d59372e110821923460ada112c2191d2a08940414dc79d323a5474d82b7051a2baa112c22504423a6411680e3022a3a6c15b828d1b8e1234310885d15d5371e01b90ce9b8b433c07180869b874a9ca624ad38a0a2b4c7554dc18d7a3ab26dfc6bd1d4d36b635f8e9a9b3b041c03d4d7b8d723ab26bac1d71d2534ee19b8e9c99ab58dc668c3311d3932f620083ff1d463a84652c48d0119328e07182e3289d321e04a94aa98d33a649b88e90986f04cc9d84c11802e018a086c10d05aa11b47f44bb79d422e8e26d964e95a713fc27c8ea51d4e027c8f84acb89b63a824aec62b13d22572319cea70c4e0b1c4f4802500ea0bb468f878509f2))))) (q (q (q (ReplayFast.packedGroup 6 0xcbc7538e93123a3a7c0f88eab0bba13e408589071b72089475480291d2e074407982d5059a0b1c7568e991d3639a422f8499089a3a84415916710be210c2df85290e4e57cc4df4e69865e3a9c74984f90216241c1d58db8931300a43168e96923b0cbc7538e9309f2042c0148e9705a618b40b442259d26156c1978ea708d213e408585e302f608943d0884510ae14a42d88588865f0cbc6dc8e9323763aa473487a120723a3c1128ea309224612112c17b00523a5c4c48225123940e681c8e9b065e36e48b280291d2e037c0f690db1d3e3a5485d82d30422008c853824ca37740e474d832f1b72126c1d551658f9a39a64179185065e36e40148e9708be126c24884971d523a8c750862d1cd2155c2ad91651d5540e61978db91d2600a474b81d1058e04248c2845f0936124424b8ea91d463a8431683fd2c5e40e428287cd1d5620bc0f7844b0ab63a3a853c6270c5a429c7515185865e45246dc516583de3a3a8a4c0df01150cbe197888982063a4a00bc3230c5a11cc2ae91bb002e4592197c88900523a5c0e8832f1d4618b4239962f05a63a7c9068225159744bc03f432f80523a5c44481d11a3e2b2c7528097230a47448a4916f1d5a483474f92191d1e539401a832f1d3948661698323229e189c9d5520d83da3a4c0bc8e8ea3a346145658ea5012e468c755888901e6450c75491d123a647c698e8ea0a3a3025c0148e9700d2074407980df0eda1dcc3b887970f4a4f043dc928f059a0b1c74f81ed03d2020c7498e8f1d2215049c385d3032659bc106514380523a5c8d18eab090e450a8c2cacb1d4a025c0148e9723463aac444845f091e3aa48b7914380fe1db43b88797251e3a7c0f681e91d1e3a442ac93872bf12b2e0148e97234622240e890c508be123c244916f1d4201fc021876d0ede1dd43d2881f10d625747568ce9059a0b1c74c8e9b0ce22b2c97e4ce9a2de00a474b806903a2451c0498e9103ce07a48a1495d85aa2572565c62709123a842478ea908be529c2628531286e2b2c10d885d0cb633a42124acb83a203c4144828306ca068c74885a303261b7c093943103da3a3a114c2290511222607980df0196468c75585011d4a222422f847f159522268c28ead0196468c75585051d4622243b685011d4a01fc8aa916ea34700a474b81d103de07c47478e7b1d3d461606580d700523a5c0e8850922b63aac0f781f122872a6474f503981ae00a474b862d0a0a094475581ef03e23a3c48ec3231d3d222689f87a50f2e035c0148e97123a189c8b5824d04a23a64107801320723a3c1918e9f03e23a4c75588890a02156475290c5091e3aa281cc1d101e2079c0f78e911d56140475286711d0b0a244d8c3650325247606580291d2e07444d88e9f123a3aac0f78e8f1cf739ec74949b183e23aac48ec5010f7b58c4752463f82123a4a112c1d103da07a40f88e8f270e3a147554167820a475a041c1ed03d23a4c8a18e8e805300a407890391d3900a674781671d5a020c6dc802922921ef47494083a30a08947518083123a18fa112d18502ce3ab411291a28c7f46141908e9302ce3ab474780831bea3a6c08489b119a23a7a041c0df010500a60b38ead1d1e07446dc91491d26040c0148ea923a24ee48658773090e01fa0b3ce8f01e218fc12c8167123a460688e8db8923b3a3c6fa8e931d3605ec75492e5155118fe06f802121763a4c6dc8e8f02f200a48c08ea8805336e40818179123a3ab40b382191d2a010403b876d0f2e18fc0e881e900524e1c0b2491d9b7205e408181d122b61ef48f88003000a01048a68e9505960b4431f8e9b123a3a628f8c1790f7a040c0e891f100ee00349eb51f1a29201940e881030f7a48048a38e9105ae07a474f51d19b723aa48b7855923a23aaa8f6c0f301be477e24984818902021a8d1cdf51ee1461606f80f1287d433617e8e9a82cf03c412d95d91d460964190862703a2037c8c291a31b7211cc8e88eab0a0a34ec747855d222a43340b351d183de07c4747863f1d25468e85d911f00a6545c42e8a28a30b576475180f104b63aa423782590642189c06f918523463aac0f78e8f1d2618fc2ad898921761e8402a882f1cd23a828d1d5d91d46155c51251859d5207b40f88e8f1d56156451251819b72074410c8e950082460474f81ed03d207c47498e8f270e3aac081855900ee44bc0b251819d26088474c82cf073236e410c80951d2a010403281d10206451c8c08eab03de18fc74751818a0a263475141f99d52037c078916f1b723a4c85d817b00423a3c74e81f91d2e0cdc12c41f99d5245bc6dc8e9302f63a3c0f38e910126071c06f90bb00a63a5402a81d105a6084442e9181050a07e45469517151d46068b78db901be42ec01180f30c4e18b422e8ea2a2df3aa40c28e92a2933a4c0c28e9d1d52456c07891491d2e44747479039866e40e28adc50709fa140c7518ea71d4a455624790c4a2930b540e88e930206257422f847308fe12147518ea108aa3a9a88ec1791d2544562ae844c8f7b0c8406f80f104b258dc10c8e991d2a025416891150f7a020c6dc5115864203c412c802101be42ec31f49b183a20b5c28389b10aba3aac0f58e91270e024c8a649b1a92e455404a882980223a64227862727b518fe88e863f1d5a36e40818e9f03a203c40328d1f10520c844408e950082) (ReplayFast.packedGroup 6 0x10f4753850f1d56032c3d5885f032216f40ff8e9284e73ab413981331d22024c06781dd1a763a5c03487d50f1a21848938e7f1d5618ac39483991a763a5c09a8133019e00cc01496270cba389474c92c11c8139fe3ea803525323a8cb258d3b1d2e18c40998e910126033c0ee8321229d1f5628385031cfd09ce01482730e0605ba139c6271d5a04cc74881dd073234ec74b8137026a033c0198d1f0dc218147128e99042a0d9c3ea82730cbe3a946439097806a009c016802909ea13f428384c31d4e3a8ca36927c8fab04743ea87ab032538961449431050534ee69d8e249c7f12c41b28e3e9cd300a40b740cf858600cc06782591cd23ab40678d1f0622425c2a68372a12f033c16190398066096a734c0cf058600cc12c82d71cd23a7a739c035227539a666880ce9c4b00cc12c4de188da37846dc4e01a48a3a3a3aec25b06e718d4ad740cf858600d400f8027005a00a474b82d505a60b1c1668ead1d3e3a6c74c8e251d4e033c07b8e391d2636e43ae94f906fa0dcc7348e011d2a4de435986b100823aac39d85dd0a9a189c06b80c91a3e1b8419d8ea308da43dc9308ea5098a2a8a734ce97059a3a641698e9f0eba0df416a8ead1bbb1534722475d9d2e0b1c74d8029005a0b0c0678e391b720b4c74f80271d2603dc7128ea7059a3a6416a8ead01ae032401a80331a3e0a2487482f7079a4cdc188873f1cd21a7c755813712763a3caf08ea2819f009c74b8e251d4e0b3474c82c71d360b4c74f82d51d5a0324161811d006600a468f851d1d5639cc06783d707a60a2419083111d260f641f3866f0bba562c1a396431d1d033e16a8ead0a2e3a9428d8ea30802147475580271c4a3a9c1668e99058e3a6c1698e9f01ae0344067811d006a007c016836529f20df41b98e9124261ea43d79167107212c432e8e011d2a08443ae80411b7237846ee4e7385aa3ab428e8eab004e389475382cd1d320b4c74f80d701a60b0c08e80330e4e1a94144836506fa3a4490987af10c616f42ee8e929c4b0b5475680290a223892734c73b0cde1b8272cc0291cb24e6a718c16b1d1d33a627e85070a063a9c7518ea5013e222a1d4c7271d26075419080db1d3600a403a817902363a741988e9f212e0ea2616c17903aa047400293871c6246fa533c1e10ee2019c21e8e2b1d321db4412815b001a005441882d305923a5c74d8a671b724f6c313863d110a3a8a533c2211bea58da4c4c1e100ce10f40bc89bf185a1db43b888250f2e058c006801513123ab44c68ea309f22214715862714cd30b621e8acb890a01e24dfc1e100ce10f40018009000a01040b18e950f42454c9ea882f0c4e2214751863d1d5a262627e82d722d125666ba8e9e90af00a40b5483f8a3600a416f80251c7116fe17581152389120616f918e865f040c0c2807884a70764749422585a230b20fcc8331b79020e01482c3059638e474d4029810636e4014845f044a3a8c07980df0901020e014832f1d4e089475180f3090611e48f88ea880530cbc753843d010613ec7558029234636e2014c32f1d4e020c27b8ea5044a3a8c0148ea902d3124c862402980523a5c1978ea7010613ec75581f11d3e07bc74783231d2607ac9c3843d0bc605ec41f921e81070cbc753843d03a2020c74985bf1b7207e474f81ed03d207c474793871d5617740b482531d5215648d681650f42215c2d9858884a716fc6dc822523da3a8a0b4c169065e3a9c21e82251d4600a474b81d101be05ec754849323ce0eac74a88ab1d3507e61978ea7087a020c2df8db902d23a4c1128ea300523a5c03481d101e6037c16980d90f72094c74781ef1d56177441f820d23be07e241fc0df01e20f641ed83011d35094e0148e9700d20cbc753843d02d20744169916923060894751832304a6004c8f6914d0f7b05ec7544169865e3a9c21e82251d4600a474b80f3012e024c0678ea51d22102c0f381e903d63a3c74f8eab02d2156486784931d5116fe749832f1d4e10f40148e970b7e024c001800d1d22079c0f48e8f1d3e05e473992ee8b7f3a4c1978ea7087a020c0148e9703a21e141698e9f03da07a49068e8f1d224e1c03f8773035e256221ec10b1d25020e31382251d460cbc75380831b723a4c21e848d09263a8475485e30f7a08947519631065e3a9c0148e9700d207440788ea5137e0ffc2948843108220fc41088331062581c25682cd058e3a5432e8e991d36086c14d8282887b089475180f308b5020e31382251d46074407980831312115c21e84031d4a3a8404b85be810700a474b82d304923a7c9068acb0105262631389891d5245bc8a1800319d126261128ea303a2122c750804323f21ef604b87bc8b7f010c8fc422580523a5c1128e8f03da3a7c169832f1d4e3a4c08585bf1b7211b427c89890eb116fe2df9148923b118495045bf865e3a9c27c82251d1e079c748809303a200a474b80691d26042c0f68e9f05a6036442f916922ce07bc75580f301e2117c4838ea90aae499c22691730e4e189c35a8eac844b0cbc75384f900523a5c03481d1044a3aa4749810b0b7e157475581f103d63a7c748938705a60c8c0499169229a459c0bc8db92292241e22f849924b63a822dfc32f1d4e3a4c08584f900523a5c03481d101be241c6dc891d1d3e07a47488093131216fc8b49167089a117c04545bf9312)) (q (ReplayFast.packedGroup 6 0x19b412c84911e463a9a4aec66d0d3a009c016802908a6390c07b82eb05ba3f72336c035003e37120ffc1ff0cda3a7a0ffc1ff1b7216a419080631d1e00d401983231d2e09647918e3c8cdb07fc6dc84f5006a009c01680291c8603dc1758ead214a391a0ffc0631d1e447433680cb09ea00d40ff466d80ea13d42d4832100c63a3c3b6913f14863a9c27e84fb1d5a3aac3368e970646257474f8e9d1ce2046a521c03509ea047406a80631d1e1db43cb8165219e16a4014848f1d521564755885f1d36290c29b85d1204e289c2b2856d14c9290e3b6913f09ea1a744ae8e970c7a3c924aec69d0c4e16a40318e8f004e00a4191916b1d3e4e3c74c485f80c63a3c013802d0052217a34ec0350d3a117242fd2a902323a7c90a83231d2d1a762d4832100c63a3c067811d006a00cc07a84f50a32144c286851b04c23aac7528ea71d5a3a5c0f18097087a217c8a884591d1e117c34e895d1b71217e2868ea7087a018c747806709ea146475581e3019e144c752809710621db42d4803502be156422c8ea90916124c75095d31b7116a62d4850d1d4e1ef628d8d7a8b5300d4867806308be1ef48658773148636e442f8e970b523a6c608939b09164c247504c118c7e01fa565c48f09124e6c8e98ea08cdb13f47398eac8b5300cc01485a905b619b242fca431b721ef486587730f3e449c22f80cf10c2217c74d80cb0b51290e2488ea70d7e3a6c2d4883f1b9d217e22f80cf10be01ea430d5ef10bf001c12547bd80c63a3c3de87d583aa3a4a3dec0631d1e04740b1869d23011e764f4914e8d3b124c3de8e928b53018c7478067019e047401a869d05be0b6c16e82d91d5a3a5c74f8e9903c202542d49169087a3a9c867848f0c56390489384910f3e36e49cd92ee8f1b1e74720469d80c63a3c067811d004e00b401480f7111638e407c8ea71b723a4c0bc81d502c6453486580030ee62b2a336cce91d5a18f412d45a9a306498c72041dd8642097206cc7a923060854191824a80c703640318ead05d23a5c0ee82e51d32486c1908e6883bb03640318ead02663a441758e9f05ca3a641b381dd023a12be25787c480c7036435d8e9b05b20b6c74c8e970b521f14031862722d5018e2d487c501b21aec74d82db1d2e0b6474c82150cda018c751466d81b203d401a845c8b5304cc74880d90d763a6c16e8e9f05b23a641b381dd023a12be3d3819283ff01fc22f90ce83bb04cc42f8e9081b33a4c3368ea30b523a942578ead005a009c0148d3b006a036428484fd19d21f5484b8eab1d4e3a6c302927d1b7e1f8ca36927e81b304cc74881d3148612bc756802d004e00a40ff80f701f234ec74b80690126033c08e803301b21e343d5886103ba321c34e8e990cba3a12521c66d1d4616a4442c8851d4907760998e9103a619b475185a91d4a1c9c0ee88858c4e58c20eecd3b1d2e01a40998e910126033c0168027005207fc07b80f901b21eac0ee8e9f023a453c41bc32113620f5a336c4af1d5a00b4013802903fe03dc07c81dd1d3e34ec74b81331d22033c3188507106d16a62538133026e169a257c5a903fe1ad468f8029026604d409b81dd1d3e290c2578ea50c4e0cec4428ea2895f19b433884af0dc1290e2d481ff0d6522160168027005207fc07b80f903ba3a7c69d8e9702663a4406784ff106f20dc42fc1d31d2520de049914f064248ba3e4c3d706ca484a2d4c1dd1d3e04cc09b873f0b4512be39d83471b7507fe099813703fe3a8c28c85130b5107fe41b8ea71a763a5c3e481ff1d3213d403481331d22024c067811d095e3ab428e85171d563a940ef840101b21e3c3d58839032216d425544af842a13d40998e91019e007c03186310f9a321c41781df095e3aac20085151d4920de3e481ff1d3213d407181dd1d3e34ec74b81331d22033c016850d249e143c7518ead1d5618c40ef8c868f9304cc09b843d1d4e143c28585a8886f22246dc4333a5b23a720ffc1dd1d3e07fc74e8333148507fe27a8d3b1d2e01a40998e910126033c00f80d90f1a45a43c787ab224e459c41c81ff1d5a10dc289850b1d463a9c3188c11095f13d40718449110a12ba21bc1331d22024c06784f51a763a5c03480d90f561e3c41c81ff1d5a45a48b380e303ba3a7c08e801f00663a9421b828906ca484c75585190a1e3a8c75386310802480c22484af9b72117c04344379d4a13d404980cf00d21e3c41c91690ee2197482784f5006a007c25884af08020ffc2628ea31d4210dc22f848d091636e472c807e83ff13d408e80330a36147428b8ea31d563a9490984011c7d07763e487ab03fe04cc7488399026e04d401981dd106e3a620eec1dd023a3c7a41bce451c491f260ff827302663a440ee8d3b1d2e01a40498137026a033c68f80d90f9213e427b8ea31d4a0cecb1847c9806a04d409b81ff0ee604cc74881dd0126033c69d8e9700d209cc06c802d004e00a427a80f710be3aac3e483990066347c41b8ea309fe3a94726862722d63a643388e249c9b1ac435a866d10ef1ce437048379a3e20da42fcd1f09f61414751883786763934a134273804e00b401480f9087a03dc2888ea683ff04cc74881dd073234ec74b8135019e0474013802d006600a4756827301f210f407b8ea70a1a143c2858ea31d563a94318872903fe21dc41b9627218619747128e9883ff) (q (ReplayFast.packedGroup 6 0xa4753850f1d2603dc0ea81171b7205e42ce8ea5012e1e22139c09703bb16747524011804e00b401480f9087a03dc2878ea6801f00cc0078e9704e60b9c6e1800f1d2e09cc17380631d1e078c0ff8ea30aba0364748813b0272033c08e80331a3e49c43d0882f03ba45ec04a809700223a64752844f06fa189c97882610ce60d1437041dd80660772139c00f1d2e00cc13984af0c7e3a6c16d81dd83ba189c12d44af9d3e12bc0ff8ea3023a018c747827324e21e844179153001e3a5c0f1855d01b23a4409c8067019e00cc8bd8e2b00223a6422782e10c4e06941308ead069e1c0439489e4895f07fc751811d00c63a3c13992710f4220bc8a9800f1d2e078c2ae8067019e12bc8bd8e2b105112be06c8e910276347c31f8e9b05b659a431381dc84e7003c74b83210066064e7938258801f018c747800f064616fc74f400f83263a6c0ff8ea304e63ab431884af00c63a3c0f1855d019e04740ee800f22f516fe0c98e9b03fe3a8c1398ead0c6212bc2db802906423a741f383d525ba0d82257c1ff1d46018c747811d05b20b7474c8e9f06461e34938433386663a7a139c1931d360b7c0d282731d25069606c8e910066025404b8e99034a3a92139c1931d360b7c13980631d1e078c0ff8ea30aba033c08e915122f605e4b2083231b7216fc74f419380c63a3c0f181ff1d46157403380cf023a007c31f81931b723a4c2e08ead095e45443c7817b105e3aa44838088895f00cc04a80971d323a9425786712ce5170631f80631d1e078c0ff8ea30aba033c09ec631027912be06c8e9103fe3a8c0318e8f023a0d941be8e9f064649c48ee83a6832718fc0318e8f03c607fc751855d01b23a440678033027a18c47568193012a025c74c8ea505ca069633881a50511064e0318e8f019e078c0ff8ea30aba047488e9150827b4c8cb16844e81b307fc75180631d1e019c067809303b604f474b87271d36170431f862701b23aac2ae85050f1e20bcb15844e81b3064c74f802d0e4e3a6c06c8027005218fc34e84af1d5a04f474b8063031607fc7518e8f006a007c39f87c909fe2b4c7528db91d26221c19095f30f091f262578ead03263a7c39f87271d360364014863f00c63a3c0ed809300ce033c08e87870f4e20dc049813d1d2e018c74781db0e4e3a6c31f85c10c4e033c8a741938e4e3a6c09e8e9700c63a3c19181928e4f12bc756813d1d2e018c74781db012607fc75180cf023a009c016802905be09cc34e80f71c7204646dc8e931d4e05e427c8e9d1c1245347558321064639c474f469d895e3ab40318e8f03b6024c0ff8ea300ce033c27a85170a3a14443c78ea51d563a9c417869c8b8312bc75680631d1e076c04981ff1d46019c0678e9b0c7e227c3c7882f0b82145c28e85111d4a3aac753869d880215746f084468b8307fc75180631d1e00a40c584af1d5a3a6c06c869d064204f474b83231d3e3a7446b8eab0aba18fc0ed80cf0126019c44f878f10c61e1c3d3811d0f921c9c2e047c980521f2246bc02d004e03dc01a801f0e7e509483e83d707c653e46ee8386913f018c747813d1d2e1a741918e9f064203642578ead031607fc7518035003e009c016802909ea141427f80f71d563a9439f94250ce21e161eb94f91b751a7674d80d9027a3a5c0ff8ea300c63a3c0c98e9f0d3a2b4c6dc88871d251a7674d81931d3e18fc2578ead00c63a3c0ed809303fe3a8c067811d22f61574336d2891d55064e06c863f095e3ab409e8e9700c63a3c0ed809303fe3a8c03380cf0066064c3c387850d3a20cc74c8365051219743388ea5080212c20c9c1ff1d46018c7478027005a00a427a84f901ee3a9c08b8db91ece3a4a06cc4af1d5a04f474b80631d1e076c067811d05d60b9474f8e9906ce03640c944af827a3a5c0318e8f03b607fc75180cf0c62141c33684af1d3618fc46b832314863a7a257c66d03fe3a8c09e8e9700c63a3c0ed811d05b20b7474c8e9f06ce0c8c25790b88cdb07fc751813d1d2e18c40318e8f023a009c01680290cda26c407c843d0c7e077407b8ea71d360c8c287850b1d3e3a747558ea507ce499444f49b19ee2018c747813d1d2e235c74e83231d3e07fc751850703b6033c04980670f0e1e9c336811d00520f9c4d883cc91af07fc751850700c63a3c0ed80cf012604f474b8631229d19b60ff8ea30a0e04f474b863100c63a3c0ed8093019e0c848a781dd83fe3a8c0318e8f023a009c016802901f210f407b8ea70a1e142c75592451d4904f6019866d027a18fc46b8e9a827b062c336813d0066304417082e705b63a6474f8e9b03ba1e12608c66d207104f60ff8ea300c600cc2838ead05d20984188854d0279257666882588d3b018c747809300ce1a723c2c0631d1e024c03383670d3b4c14749466d80c607fc0c5866d05d218d401a801f004e00b40198d1f0a9a305c12c466dab6a09a432086db027916a62868ea683ff018c74787d512ba3a5c01a802d00c63a3c2d483231d3e033c34e862703fe19b46dc8a43064200a474e8c111d360f9c4458ea7087a321c74c93711d22024c14287850422117c74a8ca3219d30463368db903fe1a7431380cf006a18fc792851b219e117c4f4878494870b741718e9b1d3218fc643495d8d3a16a419080330c7a46747ee466d8b520c840318e8f0066257474f83231d2e) (ReplayFast.packedGroup 6 0x121421e824f1d2e18ec6ce80831b72003c68f8005008601047508e9511020864708832106823802127c0831b72003c014824f00fe0c84111ce6f1d25020e11186271c86020c2e08e9a8107390c111862704b23a8c0418ead004a01b400780290d7e3a9c288808501ee3a8417482e505d611943198e968447390c12c8ea304463a5c31680831d5a0094036800f0052170474d86bf1d4e144404280f71d420b9417584650c673a6474f92e51d523cd471845c184b23a8c0418ead004a3a4c0368029005a0b7c2578ea701ee3a9421e84f908d614742008eab089217748b388430a524e742dfc0552175088e12c8ea301063ab4012806d00520ba465d8e4301ee144475382230d7e433212cc0831d5a20fc74d8259022e2aa21fbc053238109660418ead107e3a6c28d80251d2601b401480f705860ba417282eb1d2e3a6474f821504b2189c12691830fca396c74a86bf1e62479a12cc0831d5a20fc74d82591551020e04186270c523a8c7bc8259822e3e4a041c0830d723a9c04292e51d5209641fb8ecb1d290fde35c8ea701063a8c28380851d4211941fe8449105a449c12c8e97022e1aec74d83f722d63a621fbc2d91ce909661fb893f01063a8c28386b91d4e0214750846507fa1124417811700d63a4c9ed8e9905a216fc760878f0c7e3a6c16d93d504b60964ad682fc8b7f4f6c74c8f6b1d163a6c15b8e95051a2bb21fbc0831d46141c35c8ea7010a3a8423283fd0892459c035868d004a3a4c036800f005219141fb8053043200e430386410d5e1c0c74788812c6e44640ea8e9b1d323a7c31f8e2a87ef1a3404186450d723a9c042951704b244b47b843a9859645a212cc6b91d4e021442e8e9501063a8c2838ea108ca0ff4224882722da045c01280291d32371c109921505b6142c75282fd05160892041c0830a1a3de2041c0250052020c74b86bb1d36045490a40839ee2096475583a91d3e1ca474981d90a120094041806d0052045490b8e9922d6321c3e6843d101e3a9cb13865f1c263a921d4c02500521aec74d82dd1c7109667b88025010601b40148115242e38e474c82dd1d3e096419183a884b345ac3e28833022a0fdc12c87c70b7d09661ec916b0f8a45b410a839f04b10fde1fb85bf9d2216747528503197a44921a2c345034d12be28b82df1c71120627c846124b10fbe7518e97058e10f427a86bd1d5a14747558de104a618b4b1743a983ba3a3a1d3c1e303ca3a1a199c7bd066600a4a0a4367805214641b382db066650521b3c5191d36117401b8cbb1b810d26014833324290d161b283a686730d1476083211d3618fc007802919a23a7c1ed836706923a7419b8339065a3a3c7078c2d27ad0d9e74f8e9901363a44a67836712450d261a28ec1064218fc0078365061a0e9c405880d0ee2457c70783491d1d0d160bc8e0a86673dac74981191d4e0b8674e8321066e0cc474789891d3d09ce163863f001e00a43b8918300fe21849cd832102e1098628f82c70c7e189c55286331d49094674781e1153107fe2ff862283bb003c42b41a585b6257209dc47326e903660ec93c0819f0094014888b1ee1018e0158eab0a0a3a8c2808ea5081613d496a8e931b7205e475485db144d00b608c848080573a4c6dc8179005a00ac74d83330196035c0388e971d3a03b406e8d1f06464b3c74a82fd055a0fba016c0250052018c16f922c805705e406580d5001e00a40388e97110e3d9c01583211d3e01fc83e877307b21ee478d85d30059018e7498db91d3600440bc80cb01aa13d401480f700c63a5c0678e9f07b6036419083a90276174c2f2921f041a3aa435a80050f6e18f43b88ea308e60cba09dc4f50052174206ccdb9002205e445340cf9d2636e40318e9709ea00a4008873f0ba23a4c6dc8179005217948478ea9251218f475184732ca1018e0bc80cb01aa035c0078029110e3d9c1908e9f20fa0f6401685d31e364a243dc86271c3d00b639f84f50ba1004617482eb1d2e3d9c74f400f83fe3a8c06c8e91001e141427f81dd1d55003e0168e97001e3aac0ff8ea300c610f431f80111d4e3a6c07a885f05be0b647568e990c623904a49813a80c7018c74787d5068a00b474b81a5064209cc74f81ff1d46003c7558251019d09668da828b05f5033e0168e9701b23a440318e8f00ce033c0198c87050a3a64108837d26de4dc474a93a505160f643f08e9a84a3189c3188e88834b09cc74f800f1d56094412c8ead034a147439f8e3b04c109ce0ff8ea300c63a3c0168e970646094412c8ead034a18b4130c0cf005a453c74b4259805a3a5c0ff8ea3019e18c41a2914e84a3003c75580d91d2209cc0168e9700c63a3c03380cf22d2460c1288ead05ca486c74c425183fe3a8c067863104a100b60078eab005a0b8474c82e91d5a025406782db1d3618fc0318e8f00ce0b9c74f81e10f1e20e409dc0d91d2207fc751859d21863a92016c02d00c63a3c130813b1d5a09648c0413b81b23a4409d81390066347c3ae4261805a003c755801101b23a4409d813900c63a3c067811d0066347c2578db91d26075412c8ead06e60694130832122990966031803304b237d46ed44af80c63a3c0078eab0022033c08e8033068a1e240f08e9f006625721a2c00f1d5603641398e90805b003c755801101b23a440318e8f019e0474013802d0066)))) (q (q (ReplayFast.packedGroup 6 0x58c8d7879f035220341a240ed8642077474781e1002203e40418db900ca20c48b487b322a603b40ee8e8f03c2004407c80831b72019400780291d4e04647498e9b10120f6c9828e911c6627b2076c0830022147c076811a821b086470840ed81060aec6dc407383ba3a3c74f81e1002203e40418e7b1b7100ae2418e4a802300440158ea7021a3a8c03980ed03ba3a3c0f081db03c63a7c7488eab01364a9c6e0401180563a9c008810d1d4603b41298e97058e020c6dc863f04a23a84021847923f227a404b888484a3098474c809d00220434751807301da094c74b82c7010636e431f80650052100c1289169012e3a9428980f705ca3ab4139862713d20a1622f90c484e7094c74b862b127d09460868ea304a2433c0158ea7021a3a8c076851b1b8109860158ea70022043475180ed04a63a5c16380831b7218fc0328095190e45a4313877104963a842018251284e3702128c0831b7203b41298e9700563a9c3b8824b1d420434751845f091609ca125c04308f23672015c011021a3a8c03980ed04a63a5c16380831b7218fc03280290a1a0ccc01280f705ca3a6404a802b22d2321c3b88627261242a4750402b8666043475180730a1a00a401280f705d62562008c10d1d4601cc07682531d2e0b1c0418db90c7e00a427a81dd002209449cd8e9f271e3a640158ea70496098475690a91d42010c03b876d227e18ac8b5402b80563aac07682531d2e0b1c31f80831b72077400882511d3e0434751807309fa13dc7568ea5013e4a9a130c029021a3a8c039824b1d5a140c75284f501da094c74b82c70c7e020c6dc81dd0022094474f938f1d32189c8b590c5227e1db4565424b80563aac07682531d2e0b1c31f80831b72077400882511d3e04347518073004a4a9a015c0ed04a63a5c163863f010636e40ee801104a23a7c0868ea300e600a427d85090a023a9c7568ea505d6455a008c1dd1d1e0434751807301da020c6dc802922b63ab40158eab09f614047538ea522ae0044749402ba2b63ab40ee8e8f021a3a8c0418f951d42092c0158ea68497020c6dc80d5021a3a8c07682531d2e13dc23c8ea504c258c2086c00f0052092c06a810c8497020c6dc80ed0c7e094c74b82c7027b18b42e0410d82d6043475380ed04a63a5c16380831b7218fc747824b0c4e04f475685c10a0a085209ec0831b7203b41298e971d1e043475382c70c7e3fa4283813d08be11c42ae8ea91d5609b62f290b484973a3c07682531d2e0b1c0418db90c7e01941258ead0c62141c09e893f050a453c418800702be4892125ce8f021a3a9c07682531d2e020c6dc862d08e624fc73c9161042b00ac755410d887e03b41298e97058e020c6dc863f005204341f7846d09f23ab43ac8627042a3a6404e82e501ee01bc747826d115e0194418916923f245e43b69183000e01fc0af824a84db07841a48e9e842b094c74b80831b7203b416384f90c7e11b43ac8627021a3ab421f83ef001e09b474f82eb042a0d2474792c501363a440ef91cb1d550d260f1866c842b094c74b8215012a13e40418db908da03b4163863f00ca003c014883122d245e43b6918300fe092c0af8e3084db094c74b8215012a13e40418db901da0b1c31f8065001e00a46ba9169230609b4125425384a60ba4199cead0d7603b2129c07100520ccc75391571d4a0d241298ea286930ccc7538071005214341a4425386663a9c038802904a63aac2878349804a03da129c3331d4e01c407680831b7200a401280f70a223ab431482cb04a6458a199c0ed05da36b2076c0ed1d350b8629e90930a8109b6190832304d90aee1708e92846b08440208d9d046a1f043ba42598d1e2e72076c0831b72003c014802501da189c15d8e9706924f5412c8e9500820ccc751862908e63ab403d85170a3a1db47528eab104a580474e855d1bf63992199c2db010636e419985a8857703b401280290c5618b47568ea3049f0b7c15d40ed849e03b449e42d580823a02076ce9d049e0b5407691c485ab020c6dc80711d2e01bc4448e8f001e00a474f95dd03c2088ca48424f849e3ab401280831b7200a434e83a71d2e191416a865f242e03dc74c843705ba02548b58e9f230644fc3b6843d00fe0774747939b03c20c8c8ad879c887b020c6dc847f090e3a847548f9522b64a3c75543a78d3a093c7568025010636e4014921509ea18cc7518269087a3a9c285850f19aa3a9475583a711023a54444844c874f020c6dc809708e60e9c444875e887b020c6dc8473004a003c68f843d089a3a5444082190e0638447508481008620bc3bb8d9c8c670b6c01280290c651a7601280831b7200a434e8e9706920b6c9ea8e9504b21134751888b06663a9a226c0831b7211cc02084f5001e00a487b807b1d4a1db428a88251d56113488a8e0b1cc91a761278ead010636e401482d50cbe485c74c843722d644fc3b6869d1d46141c2e0469d810636e479580831b7201fc03d804303ba3a849cd84030916115a32fc2d5004a020c6dc802901ea13d412c85c11d4618ce4458f788b8311cc3ac4259810610da127c025010636e4014802d05be3a9c07b843d090a13d428d85171d463a94901882d105e449c3bb825921ee010474a93d5049e3a5a12cc029004a00b475380831b72145c752851b1d46480c4178777105a449c28e8eab09ea) (q (ReplayFast.packedGroup 6 0x1f2c3ea8393039e04b428e859d254a05548d28021277a4dba10ac2eb03e21cfc3e587e110121f2417581f10e7e1f2c3ea8393039e04fc28e83ad0b3608543a992890e4a1c0cb2292f70dc20cac1fc8fb7023219fc2fa94710ac64d7c4058b91165e3e6c5c9480b8ca620f2404c7d50726517c0e747e1833e0f5a3eac2eb03e21cfc3e5819f07a51f360ea82088f97072cb3294808f931cfc0f882eb0a3a4a9c9c7809b2cca4ab23e3c18124ed1f160c0926a8f8305fcb0447bd8282051455b41b38bfe077434281ff2812086c02c82a50365172637f85c90d521d023d5c42b2d051e763a683f288331e7420c8b608f3f02841478edc881f103c867441988321e7420b8b508f3b32d420c4791aabe50423c7c9030f1e050c0a38a3e8f1f298c0a08bf88f1b1a44aa643f785360fda227c5050aba113a065c58910a2214c41287b7088e035406582088f1314142ed8557088e5ad42c447858dfe1d123afd25d0e891d7628085db0b751d6623e95fb22fe0cba393c18124ee44ac93546af82421e4234ec501095519b60e580570391198e02e80590399197e98896008c7f0994a82463b8cc63ed41b441878282061caa289948c6718cc326865116a118ce5a98655171d01ce65b80728b83171cac945a98d02521a143c03705020a1c17288ea8b0b18340ee457b809203f40d68527a72a064227ec053011111369998620887f1a0c13e838d057d10f62fe9522886f0e540e443a991a20ea42c0858519950ea646883a919d50fbe29884f2875323442bd8cce86cf0d9c5388a650aca29b21d3ccfb1bf10d9e1b38a6914bd0d9e2bc8a5c86931b5c36f834e868b1d4c1c983f286730e4c1c581a686671a2429e407180e20432166c2cd190d0c8e7cc89fc8577490c18c429d8d0e188a139ce7d2c35088e1c7822284c3049c8e7425384ca5a12128c6810dfe1b5cb12933f03320942111d33d044655ba128d68f0ba1088ead39502842b07c42e841e18d0609f433d41dd89764ae20d9c0bf01c2044c2a18282834b1a248d841938dba1b541a640ed8d1e17ec0d940dd82a6518a067c109075103161c983f481070144966400989f6040426581910f5e1eac41c877f09560024055407f82164b1a039ccb1195d018e02d8c5080531ab435a85170cf50046088829f2751003e26f80c4800b1a049834003801e0c840148e9703ba3a3c0018011000a220474a91311d790016007832100523a5c0ee8e8f010636e474981790006035c00880f91d36046c16582c5000a3ab474c8ea318da372c313863b1d4a4c04a1c8bb6801f00a474b81dd1d1e020c6dc8e9302f2000c00880f9001e018c74d82c50592001474c8e9f1d460884239807f00561db48a08e9080c700a474b800303ba3a3c00880631d3e01cc74c91311d2a08640d2407380c63a7c0148e9703ba3a3c0418db91d2605e400880f9001e08840158e91240200ec0208e95053608ea031c01102323a9c0148e9703ba3a3c0418db91d2605e400180d701a603e416b89bf1d5a01dc3b68a67291500a674e81dd1d1e020c6dc8e9302f2004407c80291d2a010400182d31d3e0b1c74d83e7059a3a6400782fb053a0d6419092011d22073c9d8402980060b4c74f82c71d360f9c1668e36800b000c1648e9f058a3a641658ead058e3a5c66890908007000c04180290022046c0028ea500e63a8c0ee8e8f01c2431429b80cf00c63ab2002c1dd1d1e020c2818501000900a6076800301aa0774747801101f203840418db9005204646748ea71d263ab427d80dd02f23aac74b8e9d1ce2524474f40ed800603540ee8e8f002203e40418db9064203b474b8e9302f21f2a076c0731d4600440418db901ba3a9c08c8e930672088407695d91d5903b600880dd1d4e04647b840dd80e63a8c0418db909f613f47558ead0c7a0d9a039c1dd1d1e020c27c85070a0a3a9c002c2151d59000e0ee8e8f010636e488e81dd1d1e1f5403980031d2e03740ee8e8f002203e40418db900ca451c0028041229a3a5419080ec81bb0044007809501263a64748822100574ec4519936e8007077474780831b7244740ee8e8f002203e40418db901ba0f6400187730f723a4c0ea89ed0b5e0832001c01101f2020c6dc80770326000c01540dd80e6077474780dd0faa00aa0c9c1dd0faa3a3a015c02b1d360774747801101f2038c0418db900ca20c48b4914718961db48c1800700fe093422f84450c4e116c75140dd83ba3a3c00880f9010636e404a8093019a3a6474885270f9500ae03981dd1d1e004407c80831b723a4c0ea87cb1d3a0c841f3802b012a024c634402b83ba3a3c0088e9303aa046475380f901c6020c6dc80651062451c3b6804300fe00ac750846d1d524c74751407383ba3a3c00880f9010636e474f81e11d2605e403994911d2d01ce03980831b7203740208e9501db08640c940dd80e607747478e9f03c2020c6dc8065002203e406e800f0052088c8a340dd80e607747478e9f01ba3a5c191891e81bb45f4039c1dd1d1e3a7c0f0801101f203740418db9001e0c840398e9701da025404b800d1d323a9411082511d42583c74a8e9302f2058c89791d684a303b400680030642077474781e1002203e40418db904a23a6c08c8ea71d2611e40bc93d700f1094607680931d22003419081dd1d1e07840418db9001e00a4749817907b6) (ReplayFast.packedGroup 6 0xbb4a024ee39d863b865a58ed58b562d3a765c01b0dfe1724a2b4ec38b2e24a2760c01b0b8a4b4ca4d83bd0a5a575a629c7f927d5313e6278c5285130a24b3982e30e853af61c996169d671a24a4e4eafa2160bc493c4cfb8d0233ea756c689017a0afa755c6c506d13aa6089853c957b16c455e4735871a1cd22efc27d0bbe0782753c673070d3a96752837d2c493a9634084bb03ba19e430292889d434cfcb4886db1d413a8e28e85d09d4312ec0ee96610b493a7e00d86372c2600e274ecfe7297219ac7de4e9b954208bc5624e998dc23a5e00d92469d2b152c6e589449d271aec1ee4e9185e22b8272dc69f1fbd25162e2937e92633deca76492d8d3e504a495c4bb0d024cfc2d2909d0a9a069a494c5c52b8922ee341872484f3006c7de933d04f218da037c3312c6d01b612a9566804f3c340b5401b917624b4498892900de01b4013801b0ad605546f449299256396c494493d9d663aba49bc3fd2bd524ae4a28929125a16c4495893d0ca624da49ed4370c9e24f2747c75307260fe2745c1451e153a2634186769d0f05e40b98d049d0b057c18394c29d030e3ca3e4e7f824e064273dc4f9088d39e62a385549ceb030c0e340178a0a005a739c39b2b5231ba738c1c920a6071a737c395017a1a241604e6d872a1a1ca324e698e9654ca732c1d904110e9e2cb83a69cb7163ca234e598b521b6c99f4e53882a1552726c6df0c6e09fe13f83869c97017ca9447358d0609f49a183850da61b7418681f10e4a1cd49964a0da5f204cc9b981e71419391e370837f2cc509a636e86d90dbe191ca9c8268996b0b8c65a4e438c06086430f4e41839e1c8c2794e3fa9b22c0271ecdd924821d8a71dc7190e420fe26fbce3b0ca637da71dccb916ad38e61468ed49c6f10e421a868529290f361e6943b07ad38ce2d88c94821b043427e4e3189a6012423083fd09025aac2104e238122025c7614e1f89ee132c29491a70159386604a8091012e3b8a707cb690b622dda1b3c3a906cd096634982588f1315443c444238aa2012c2114e0b8e96571a6fcc6e10c6f15342a580388c6b014c12085fd2c79043602990bb01c24f3408682190c6e18d4b1e46378c6e58d402990bb01c24f3410c8e07048118de02990bb01c24f3408682190c6e58f21f7c68907dd043602990bb01c24f3410c8e0b00a642ec07093cd00da086401296351bf21c0c4cf810d0a9a1b82705c5fd048137e61888df89c1315a42bc8b789c031aec8204dfb95de0bc45a24df9a80609026fac5ff1be32a9c42b4de183c2145c9964ddd80b209026edca272b6235ea6eac6830c1a09ec33b4dd380f62aa401f80029b9f0e3413e92069b97145caf44dc7813a3e826e2c09324090dee0f4837b1185370e1c583809b833224845945c9b7f472c1aa4dbbaaa22c2a6dcc5b50b622afa5ffc055087529662da8a5897fb2ffc2b48bfc9b5b0f3ca7c93529b3b0c3cadb4d7b807e040c0bf80769103025416291688d1f22043474d75812a02447704d3b84fa57c268fc6d90dba190a680c395152133fe3808cfd8b8a3852002c4bb000933ee34f930695af2ddc5cf857d16b127760bd8dd287a70bac1e948fd91fa277456b814117f933ae9f6881299d308b4a4a4aa78d464c1a520c0fb258528465088aa7028605045fd4a1194ca28440a38a4086d70e6c1b54cd5a0b240fc35e905c99a316cc5474ccf83f6029a665c6dd0622549a65ed2e509e532de7a88fd702e63e42167c2d3059e4012551caa30b410a8e2ff87230c3e4d3c1514cb58db21b4c36f8228996304d484f4caf874a4402124c1d30491241e40789068f83074c3e0475980861d62651c1f11c31327e25b96c481ff03fcb2e4c87871a59f2634c0952d19294e0198a5298970e4c9de4c2d89fe4f0a608c4851ba92ede08c8860971f1d4c2f8491d89f224725a9c63d200d12be04f84ae95a704649594acb8e7e3eda3f1c6050fc52ade07d9654955300f4b3c4aa58a2e57ca0bbc1772c092a662ab942c944f06acafe40318062289a374c7050dd129c63a793b68b931d2c2e448b9893622e2536c67f256929a6048964894cf044cb534a6380da44120aec46102b9297e1c78df094bb1bec3214a53803e4322521c10521ed28fe0bb8e22944f0074a8746e98dce1ba222ac75326c5113e862845509dd092607e8e5280d301a4513844f0492451a513c82f0eee01da4fec28f2ccd27b62858f6893d307a49c743e587ca0fac39242e585ca19c499349ad88ca26b24dfd47f20d126c63428531085613aa4c4c2e704bd25761cd88b0920f241caa049598ff60c92483c6892841240e10d967291d71beca159443292a0ba47b748d78162046a1cbc4a524d2128a100c201072d23462fe9443241e1902458c30b27d522be3a9839326b20d12453c13f2a9d227e64882c091131a2499748858b8a4b72440c6910d2633f2347ccff0d1e34020c6c18d1cbd218e7f08f9d02f239b2430c5110a81217e42f80f70b9e515a42fc5cd0d4a50ea42ec6050c120a2242bc67b0cea0b9435a483f907e15d42c08c9e907f29442b48a52907b02548c4483780be10e2416c15f030d20a67e78f8502f238d2407c681284107fe33f81fe901b17dc36193ef0ced202e0ee86db2c49202688693388fab15b445847cb873e46623e4c59d09dd085610a871f10121f2417581f10e7e))) (q (ReplayFast.packedGroup 6 0x10bc07790bb091a424407080e31c0e39f435940ef9c161b942fe838910c20094866842f084e0c3c38285950946114c88087030c863824077906dab5a37e2077ce0b0bfa1c0c37283c10e0a1654012842f084e0c3c1a883631cfa19fc60b94372a2631642cf906907c65a8c0b580df20da4f4c07790969c131c0c3c591fd004e5a8a1e0ce09078144060128e0b10c243342178427061e17f438186e504aa37e2866ce0b071221842fe87030e0a29b43108595094a2b2602990bb021a462c32148619c1617f456486870c3a218421490c890c3382c56485fd2d2a08e4ad687030dca009443043e99f2a23421f1c3e307d12b265648e0b0d0a432632c8c96a18717f43818e4300da146ca214ac99c1652542fe861d00c21c0c11d87fd214d0e2670585fd0e061b9401283890d0e56b4b4a8239159236e66658df8959317f4b4a82390d0e1874ad687030dca009429c842910c30c3c6fc43899c16430c2fe8861286e0e24391867f0a7e03848c581131b72381c2448621237a073c56450c38a1a1444703438990c217f438194950c3a0e24217961d2885218629c8685292a17f4b63806109b608eca89806d2316218285ccb690b6a2a4a85ac5b3152542a62e385f2a14f390ca734c71804a31c4852ceaf0c39427ea95951ea12f2a2c2d58a86a1231234086944287a707a41e9508f950616cc5a54f798dba3de2845c4fd2b7e1892843c0250c4a10a46394f79a63e187a666c7010796172c3a24a6b9ef229ac6664cbf8b6a32fa836c393033219b406196649427284c5145069aa1258cc2524cc581be3312831c60904570954036909904554186081930087832dac2b68b6c877f0efc1e080f6a0bb100ca7250398ba207ac2d350299f2e05e473350078c8a190c28c95cc9bbb0ae46ee82bc9fd314342074fe183e203da705c6531c153f768f4953a9f734f9428e8f6c9f6f147416f80f69f6b37446104fa18bea17c42e388849ef315d42b48a609c17382c6494e81a32e4d948d94e0b8e0a59b43818f9b0e0a00946fb8e811726382c7d74e8196f61bac7408b6f0e0a28a49af8e8b19e62cba740cb7b16822dbc2b48fa11ef22cbc1cc8e809f5f17146558e15079622127d0c39f1ef13e762e185a12d7e575c25e84bf295d3e6e7bd8b849f3343041aa4f938a3a3b027bdc5ab16dd3de699c889510323a4c6564db98e06190c61084530d650ede1db80f699272dbc2d98a8c983f0e34aed4c1b983e16ac60d4abd957a36e46494f7182e653ba745c5811d1532260af8fb88f1b09943c64ac18ea603123b5c5b315810c962d98aac859b0e9418586e71b8232248d0888f111a22543b581d910021fbc40c85092d0a0c948d9810905993da64509354915f23144578b8e95832b0455f46a18d421a8c07b482d83fa15bc4164f67acea1d0a79ac1971d353cc697983f29deb3cc477a84cb098e3bc277ad06109a63bd2798cef720da133c831495f8772257c6694f2b86be3a3a793c13f26c1382e1e48e0a9d0b1bdc74247f7873608143fb88b099f712ec67d4ead872a3ab2726d0c103912b1eb64840e940f17cc91380f68a6b07a478d85f309ce5a2221ccb4b087214d455a472b8e7a281a21cc72b126210e2560cac70ad22b02498c5c51261006e00d8e4c9b8f006c6e34df9803637e231bc01b0c6d367600d8d9c9b5b006c6d64ccb8036332a4f4c01b13d122be00d88ae90bf006c42f444d803611326e8c01b1ba13c9600d915680c7006c0314e1180363842771c01b2c1d00b600d802c9dab006cb604ec180365aca60bc01b182d3abe00d933291ab006c46a496f803625ba74ec01b2a153a6e00d95d099a7006c6694a5f8036297a628c01b18a13a5600d92aa8a5b006c296430f80360c3a64cc01b28d931fe00d94f898eb006ca7e4c7380364cea638c01b28052fce00d921697c7006c9c74bbd80364e7a5dcc01b254d2e9e00d92a8958b006c91a4a3b803648b207bc01b01ed221600d908e8073006c01c46b78036421a21ccb4b0d6e10e439588850e921b8c4838ba68d6f14d455a853508721d24371872b157a22242d986b71542171474d82f1293652b41cc927b15591cf60a38143147514d621c85350dc61cac3a48907192d14d621c872b0e9214d42e28e9c8a6b1b8c3a489070b8a3f9ca839572887314d455a8535192e1cac1c7819f2a8610e4aa08543817a072a21cc5432c4a392c2a584388a6b2b1429a85b30ca62b1a29ac01b0e961cac1c7873d120e1b4c366902929e214d429685970e9617d239ec72b071e171439e819f2ac23f9c74a8fae958b2ee42d98ac497731d2c39585b119321714ab09691214255025d9c5c52c4631fc2d24ba78b6231aa55ec5b315792b0e99889448ecb07ec0a087648e571cac5a545438d0212eca7b85428e573c7c771872b1daa23bc7604ab58b6616ac561472b8e563b5252ac4bb0b4922162d98ab48e573b8c78f8b250e5616cc3268a830df2171470a8399110a1a343a486e304d62e9c57c8a1f028a295486b8eaf17712e9e5d98be318e60c24b498c750bf2099431d4a5580361be42e28e1507324b4c4778af90612514c3fc8813195622c41ee852d05e20f2c5d3472b8df2171470a83990e921b8c6388a550b662b141358bbd05e20f74409872b17e53c8e97585a49e3f2d2c2d88b489e37594c2f94f0d8d12434a785c3dd04c6) (q (ReplayFast.packedGroup 6 0x52543428c968c931964192861b804a2ad455e85c508aa3b2a2c0c6e52a2e561471b95c100b63282217c15300050c96192857d077210bc2c3861b29fe3cec2c0461b8afa15a43f591770b62186c64a86e50d0a0d0a30dc7050b0632a45dd954104a6313a2c3c06d162116062b4857d292a1a14719442f864a15f4382876a864b10bc1dc85fd0dca196419285810b0e186c1a186178b562fc22c3d6c70ae91606116806d0fda2c42192c06d045a53fc3f68324885f0ee4a4a86850cb210bc2bac5b117d510be1dc94950d0a196455e806d0b62326c64e8c190d221b9c1838cad1e1e0e9409f94551899109e3f587ef21c50f26ab48afc878316cc2d58a8a87731c146fb434f8dda0c1c0a285811e1d0d264ca934902e6526219ec5870afa298212ac6db0b8a2a8c4a24193872a3b22038c4292d8d01b6036834900e20e24012825507921c047d7407180e201b412a83b903261c0470586e50e0a00942fe834f0d0e56b46dc85fd0d0e1874ad6833c869f1c0401287fd04760c3c10c836306a10d267038e0b0bfa0d24ad6868700e201b438086e5004a36e4430433d8dca0094404833d1bf10d26703819300e208ec10c80251c16316475787fd00da1c04a73811ba86e427a038c06d04aa0f2c1e48193004a008c030805300e20e24703874b110a127c94c85f280e3382c0c9806100da17f4b63909f1252158c036825507920f2c012819307720f0c705823900c229b42fe96c7213e172407b802121d20bec02980590e0a0d8c0388885023501c6382859700e240aa12ac06d0e0233f4703806d0e0233f412a432d9d360e441fa42559c1617f40c9806d0e021b9438280250782165421383490aea1874196836304aa56b4217937b1c2204dc1a7442f9c16009466590c884ab08ec98f825506990cb62fe80250aea187438086e527ca10bcad683910f3a36e437292d7065a2022217cc5904764c7c21745758e021c6c343874518b21ff411d830f085f09546df43498bfa1c043728025286e5b1c404842904aa305c11d8039026e0d247868362884f382c2fe862700da1c04382801f0046016411c806100a629b430e96c70e361c8c3a195c70d524c9ca6d8427094a12849e3853f07ea263406f8cee884f382c53686110a72433c03890351dca40f47189036872f2fd4580422b80b201740e7419380da382c012822b07121eac0c983c90796427c4428caa832708ac1c48e0b1cfa01b438086e50e0a0094468842f084e0c3c0c9871b0c2e3d9c32480f1004d064e115806d0e02382c382861f0c060e5c1b18e0703261d2c2ba43979c1608ac1c4870500da23442178e7d0f561c043a68fb927ca3d9c07090bb0b8a1acc1cb48d19cfa1c0431086250dba1c6c3918f670e860b7c17491c7069908ae7058e7d00da1b9401285fd2a2e5a5488a843d084e305c18788d1078608ac31b48d19c161b942fe8025222a10f40369517084e305c18794950e461c6cb4a8e7d0e021d1438080251bf2166ca6e9062901317f4a21840329cd1ba632c8b4a8c931c047b3874305d20d522baccbb0e850fa6342908686871d4c84d42578c6e1682038c65915c22d541328b2480db382c03683892202425c8668581028a1ba4324822d0f56193c5b885b116c501b6705802507d201c4036867f0d0e1ff4077825700b20c3c11d82551011095e0388e0b07d201b433f868718b24694a1b870504ae0d8c65083430aea20262fe87030dca510c32184531c1115d670583e9045a01c4a1b806d0cfe1a1c62c83430e460cc44eb8381217256044048b2686871c0c36f830d065a510ca5396c284af01c470583e900da1c0c2fe868718b2469439194370dca15d49bd835104ae0d0c5428a95039a521486083488687382c1f4806d0d0e31648d28ca11c1601b41f4868718b24694381867f0bfa2b24372835121220d0ca3185ed944616cc50045759c160c341f48071286e08b4ac08b271012383a077c0ef16d615d451140ef8ad21604512406d8e060fa47058071280e01843728025084e0c3c2fe80ef0e0a23441b1875320da501c03085fd0e061b9411d8e4300da430ca21848909160cec70495130b3217b2468c70307d2382c038940700c21b940128427061e17f44688df8a14f288c2d88a2091a30094a03842700c20c3c2fe87030dca390c1a843a78b662a22038c3e91c1617f407786e50e0a009403883630ea60e9c39186850d0e44943fe8c59192254ecb4380590be6166c60b43a781de1c1403883630ea60fa470585fd0c3a01841d3951504760e4476443a787d2382c2fe861d00c21c0c3728025068310a418783a71bf101c670585fd00e25b1c8864071aa1a0fa427e8e0b0bfa1c0c372870500e2100ca3d840928860d04a3143a78bfa1c0c8534071804a01841878703182e449c4688071026e0e9a468c70329cd0fa6705870301de4454a8b88d1092a0fa2893c1312a110fa6a4a871b2a2e39f42fa83e90be5449632c8abca23b16c45ae4a85950a2d6c2da8a86950b16cc2d88a8491a3525438d95171cfa17d42f8848911a1445670594950d0a443632c8f1ea20b196459b40ef81de381a638c03718e144063278b04a19b193c51550978c9e2dc2638c03500461ff43438c70a1231c8c38d83f2872f16541cb4e078c9e380e5c385ab16e11ace07080f50a7d0e2632c8e0281df21843818e0b219a) (ReplayFast.packedGroup 6 0x3b565b085b116dd3a763368c7e84af314412b47418e961d0497d85f29c3f0c347cc8382989b040470f483b989a17d21d6c3ad2b2d0d2e41d91cb069539d68709509039d2f16185836e96d316c45b44bc3978a2f0a43bc4bb0b52077413d80390c6e169c99f813910ed26364c6805b087d39ce0f580f69caf151c5444e338ea61c92718d4f307ce0e02716ce7d01dd32f688f8cbc9c4732642514e0b988a5042704c69f2be132f63919133197937f689990db057937e62ca95709793144428787468d4b1a9c35280f697872f242d68bc29b7f58dc7c34db99ed60312181c0590605352625d96250b4a1b6c39985a89a3f1b6c33a4c45988a42ea67fc3bd034d33f653680ee99eb1aec14a4cef8a5a13ba41bc533106d33b601080be99d34b4c3584ce59e2e5182122d099048a1d0a670c5cf2b25337e0b98dfc99a7147442b4cd186d632fc637480b84c6202a666c5ab18c1332e0938a24997f098c0c5880a997716dc3468e58907f4bc441f4cb58b8203da658c605271a408c32143d587020f54654c38103d20e1a26ec3770bca13742d04c458a6e17d2553c605154e4e8c33d4c1398260e941d08c449827302c1cf8c12993b40b47fe82911df1326e0cf8c978a9613042d34c9581ea527a5e5cce317963172646cc8d0d22337a63ecc7d20e611dc83d42878c160a1c25c4c9381c2038c35a49598de61cb44ac88a2991b33846724c158a0a418243ac875182a0e7c1d08c0c990705ec7c84c818c2638c263ec46b08ca41d2389c74f0e2512e625c92b884530adc1608683045114d60f885348c93334c3244c7998f238d263dcc7b0c5618b48354c7ba02618a480e4c79a02611b480b4029805219da639d19d27160fd262ccfeb1db20a44802429b8536546262ac03f007a000a627c1030419313628785f09837046497449bf937e306ca468e6698772c540af8b6a983b2b2c8c885ee979709945e54c1ba8ea11847304c1981ea45d2601c3f907e64d6c16e92e287872ad438083c30b8a2514791851709862ecc600c035034d0f0e1e18cfe97f31c044a24bf5a6fa374460b4bf19cde3ab416c822897df505c71a4beb882a0fba5e7cbcf18f216b46404bcf8b5616c463d4569979a15a45e74be199ba15a467643258e960c925efd54b15d12f162d585b117892f06aa48c00977f2f7c2d58be0977b1714a224bbb80ba08fa5dacb15174716cc53e4b63963216ac58a4b3f960216ac57e4b11967e16ac59d4ad794f616cc57e4ad194a6556a550c2bf291e0b023ded4172822073a39ec7bd14391cae39e872b15411ace2d986b2948b05bc9b9910301be39d20cac16d032a05ba2bac0fb14890be617c857492bf0ecc4af4279a7f209e2566c3912b0527f607d89fc91e3042c4784ac980e231ca55ec7530be9177e1c685de94a700d45294ab58e963332038c60100e12ace0498e22955f0de465a433f867e32c2034c50500d12ab60329146954701949c2407d8a0e01f254ac0991da9291602492bc944b077cb0c415d820205723cfc2ed0f3d1d760ec875c8d5f060c3574a09821238b203fc1d900fd1f9e08487e68013077c004498d8d062912478c4f92545006604b801891a319fca8944d98d061362430d4fb1d3920feb3986448f3b33742d58cf48dd330bc2d58c3a8d53158c2fa836687930bc48d943c78b662aca1e2c3a51161063e1e383c51779046e650812d2cc903be036864f01de2c7403680ef031e046ca1b957c823703bc329806d163503be07786530e0a2dbc9af834f145103be0c780ef02360f2221ecc030b562fe21e4ce0701df063c3ce94370bfa1aa4376806d0e0a0d7c077843d0e12225440c83c9045a545cb4a82fb107e2bf4572953114461ba4841904302fe126472b483f8b6228841a78afa87931fb4ad583c88f3b425c880834f21991dae0cf9352887b50dc1c98e8f0ed6525421e9367039e599409681548ed73244115830385560c0a3afd22f07e51c1ea988ae48d531aa484b864f19a11aa60c786a9286e2a12374cae51a922cea359c5b114111aa63298c928c93570c1fa461b8a1e14441e646178dbe1b643c08d1e8347068c30b85a50dbe569a30bc1a30b4d09a636982688b0f316c2d88c548b0332342d58c828ae315c42c04583a94e2e8c2504581997e2b422becc7d0736315a2bbc5ad0b56308a2bac38f18fe4e822b8c5b30b622b321e0c3c1184616d455843c18b6616c45574389878223c45b6418f831e0e2212ac6d504a9028e0518f1487731b9c396418f877217f40c794ff0cb25a54116806d162220fc3f6418f831e1ba2192c1990b8a1d7a0c7c6590afa15a45f7857d0ad21c1c1dc83250cb215d4036854f031e3074183831b0fd6442c8448813220a15c42b189288ae315c45df8bc107424d522b8c70505e2559456b418f8e0a15dc2c1857117765504178818f189d15f6a7f83b9064a19642ba85b10b0e1bb43f694bb0e1208b409f888f112a525440088190e461a140e48bb518d6067c7398c4c8aeb1c14036876b0aea16cc55045758b662af4556868519d21fb2192c3b9064a1d342ba8581072615f42b186e50e4a1a144948c968b0315f430d45758c9219641dc86e50b02185c1a186850ae916063248659064a0ee4372806d0d520d0c3428581045a1fb42d88c188b031b941a186850dfe59fc2c046a98d5208b43f68c1a8d53)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeaca08808b01123904071802308ae31f43de8723211610e464984190f1d0c3e11d911f0e160204899858f126e1c8c1ca839306b2311485d80db01c223e4a3d963323360c3c01988be91f344cc0e390c114ee043447c4a778c4a29da622c393072a1c8c899805300a218940e390c114ef29dc79a4c3d861e0d524dcc4810c9a108211dc23b0dfa020489989b90e1d24de49b81ce94ef38fc102884a93731c747f88937839604b4b19423b810244cc11d90d9065a0d623c7d0470d7641e2196c751018908ee5059373038d020611d874f22661e3c38592e5223e163ca08808b011229dc07080df0042007c63e825b02d602041aa830d11863afc54140818116037c044801f02d6038ca088359065a02023c7c23b0e9e1c3c37e8c3d13ba282c0288c4484e7400c0c08f3e8477239c1ab81531e26239c1ab815304763cdc010825d00a601543a8913325ca277479a827307220fd41d5849328961e3c7a28f6100063d747af862d19011e3e3c7901f11fd0ce67a28f5d1ebe24dc7b2427382a6239c11d8f3700a60d5c4ee8f35004201543a889b90c4207fcb4186250db61b7439183f523ea38c40d382728103014c02a8023004244cc07080df01c6045404083f508ae1c8c1c5833921160a0475f88e302b93cde3a88357226642ec06d80df022a05c41fa8a0b0e460e4419c911f1d7e3cdc852823c9e6f11344718f359e7e05cc7c0423b8ea20d5c8998033003e42ec04480e1022a045c1fa872307220e2c11d82811e26447c4ee84930c4a05744dcc8e303fa38fa0aed0011fe63ffc76b8f811ffa26e447a815c9e2727745054c3d81160224a0880df003e05c4505ca0b02e605ec7b14a0b9e2606047d2480da6861b740f047cb8d8e282c40644ef91521f2a0d1c38f0d0212ec79a969103461b4436d90ab09dd30d661e85ab1869182e94a860b274512d621585ff286e1a1442b84b5209d37be3a99334958f2b1c867492b9e2e24aa6f4c05920a65a1c15a90aa9baf134c858848096db11cc32d4a3f89ee131c8ac490d8f2e20942ae8505121a3d3a4fac04300f22b540818fd093bb05b40b7801f01be42ea352cde913ea1a9451f81811bdd1a964fa89dd1bad15be2b5856f16d9172ea4d90250b961a92799c277057d3bce84691e4881f103c7f490a095d303d490447f795d22b9c56d8adf0fee2b72778d03d16812de658c815f16f1372679b8e2102ea3df253bc45b08b2038c79947138dfa1c4a537cef31b92119c7784a578e9e1b8cb1d92530185111652b8a77088a29ba838c6bf20e10d4636b8350a153404c282901a95d70bc457550a18a3217ca44fc395113d33a667492dca12f1a1c0ff8aa0a0c356b401c823915910eb61c8961507e20eb41da90608c071a1c30182370c454246371874904d5421e25d88d0a0e71bf43a78710a0db19fc1a140298bfe00a2835c42908620c3a67bc38d29b9338e67185ab19ed2e2e5c585ab16e9418e1598228a0c302d407b503d9676106c59b4e4d8c2238fc2d58bdf045e2bf267cc68d0009339e81e8a14991f47547264c85804e43c40b543ad857a0b0410d83ac980b1c6c39183f8885b33e42d58ce6817310b405c940886a31b6c36f835097f730142d58bfa978732142d58c8e89e3431422784f0872f0e5c1178bc2a0874cfc2d481dd2c4a33140f58dc699a71a0499f84bb19a5332667c85ad199140f61178a16a06f56945c6503584f63a7a42ec85d25e2308205dc0bb085a0fba816d59725e20d32453d10b1002229a51dc0bd072a4d8451d81caa05702e49cc44ef8d0213bc33a92b90166371a0cdc19b070d0a1e64d828699a7334c33a5023817a3f761ca8c909f7302f41ca86811d5a39bc9b081cb04ee09ec965812d060213bca0f84f29d4746e45544d499a920e3c79a86db1d453526340838f1a9252dc79a4d49833e352274fd1e91d3d3e7636b8f9c9f5f1734aa344b58d0212d428884ea9f3344d41f94f93a19e49f428c95d68f931a249f183930e9a43ac85080bd2cca3e4c3e483f49f2716a439f933e9f231d341d994f129da3e4c3a14289a80a0a247374dcf839e28ee09695088f934f143a2874303d60b7c51d87c8983f307c6e7478b8f1600b48ff81a49ecf07c40f48fdc9e77045c889483789761a040598ca1281220dc2774f35897655ba751c4bb0b525a440d18ea29e371a0425d85a91e2e1a8442b4f17897606642d24c0386be300a752c1f107ae0b8c175938c995300dc9e44a4d949a3a52453d0d7114e579a00dc19f267a19b400d42b38566324254ac1eb1e350a2610d828890c308f476a443f900233420f1c681071a09f421f80bb016a078c04c8c7f10c232a40c786a5096a19e246dc38d04fa236c21f81e3013202ec63f8861192a2a52750c1b7280132eea2e8cbb21010f5613e83d48bbf12ec0f085df0db63a826fac27d1fbe1a8c1ea4a598c0a305a505c2632b0d1ace3598a591415182e33f8df489731d4c85441e38c1612e2034c1e300d10cb606d832c8a6b1c6c29a4e9fa7f23a7a750cea51d4137d607a8df48af7074c2bd4a9582222a52600cc01295d2b3e567943a9cd31a7c7344f158b662dda5afc5ab16bd32d64628f9d19693c3e8ca96888ba3569c2e84c1f84fa177c70b8c1f0a2e3cd276ace2d1da93b963298b929dab194c76a4ccb8ca62baa5e6c50919952f1e5e385b11799) (ReplayFast.packedGroup 6 0x1e742ea8cbb18c210fc45048f581de0e246a4860300da33ec6328c070ca623d41cd86e8843f087c5ef47aba04e1eac2c94a5d833a1534b1245859a92550210fc389213e2dec1c4909f21220d4c3018395154232a47698b010712427c301909106a62a8457586e30436087c10c821d280a16148d591b70f1629745b186fd190a0d52550c0bd0d120e545504aeb8712427c84880bd0d120e545bd8aeb15433ee49b0928715412bae1c483530c060e546548ed315d62c06115803895d70e245bd8aeb045a2cb410d940505da2c44abf8b0096f70e540cf854295d716ac5948b110b560c8443a838911ea2bf255fc683072a0b0492a80b7206929de2fc93410d8a18ea3c5c90305be1e2a481ce6f1206501252cc6f3074a1cb445088012d0a32fc8c94a3d845a38b21a0c6850dfa1b8ca0394370bfa10c41a04a3b97ca16ac5f34a0b8df6165a4eec6fb0e1d1cae3958a51157e05045f649b9950e2bf40a08a22931b120c9304933834a2b142d04603a0460e542a180bd1476180c0cf909691f31cd47de48f5a6c204fc86b87eb221645dc4098f0b2505239e64c81a480531a1c13e8028917f1b94836485d820644da3fbc2b304791e462c795c48f1f17143a586d10d9a168c4a2874503d20bac2968caa8f030ffc267869d2aaa02aa386c50f1fc11a6604a92ae8cc31984239846b1c4119867f284851c3918d66f682148c133abcb634567805a14742f944c98022073a24ec3930dca1d34926448183e22f8a1cbd0fd21ad0dce37d8710867317fca37827d03fe07744c643118bfa1beca738f6f01ea0ba4867942a861f099451e90d684e71b9499742698d0e1b94869423b8e0617f403896c70862539cb0e8e36840b1b042648660826311b409841fd95d62d020aec239046e00e209bc3590dfa0d8a098cc5500f10206035809709fe45a2019c1fd026205740408033226604dc11d92e520ea3bfc03684d7040908ee0fe813105da0574040803304d2045c85d91f700a608ec139806d0c262e44312940f06c509a609b826920fe05ec8cd8fa2840b0bb48998b67197a096c8e341fd8262447c04281fd0d7e09a20fec0552176036cadf848d010a447c0ae8081006604dc83f907b02f601b47d18337025640843168fb5172d04de35f8131826e07f402a90bb022a04c20fec13702ba020401981fd21b2045486d8a0b011642ec19b845f04e608ec1028269092201b43098b912a2e29b45848b7525fa051419c4269a0fe06047b042058476057413980332266147c10294a4847741dc0c08f5c840b01b43098205172213149da8a6d294d08163098b912d062d9a0fec137026304c4826818123363d3209bd13325ca447c102845f092604dc86d810d20963bac8239049201a042c27c862d1bae12040fe9537104d04de1028493223e0204972815d226604dc8008ed71fee3ffc7fe90d909a63cd479f8fe3066e1df47f691670c5a1202102c3ab2822022c0448f4d01be007c0b9816b1f1904de88f808125ca05740198493026e41d483d904b00da184c86c8f6102e63e8c19b90210c5a2e44a8b8b96826f05740368137010200cc1b14137a23e4b9489981370f5632f412d83f521b2081411d425b8e3613ca102d11f25ca00cc8998e41040a096a09bd11f006644cc09b871b0e460fd486c81cf04d2284400142698066096c2698b6684b700cc7ae81b5152104de88f8081006644cc3128136847700cc8998ef9040b184c5c84137840a04dc7758d2907d908168238d9907d90576040803306bd04de30984d3198d04c6826817b1f1902068998eef02624b9488f905920aa01242698081196e3d447f1877d22ce208409b808b0112037c968413788be124c82b83fd13710206972905900a242ec08a815c8067020401981318262416c0c0919b1ea100ce040823b022e41648998205022a567c7778ff9223e415497684d30efa208401994110926415c1fe89328067020411d8117022a037c07086e3196e27740b58033062250cc09b825b06e6335211dc08122663bbc1028ff9011642ec02a805120aa3d440c0905b25ca124c82c905707fa58fa102c08121b6014c85d811720b2057635f903e8263320c82d4081810204c4029810d09fa42ec07080e302ba1bec88f848d204e4bd20aec0532176045c06f80db09fa557c08686fb02ba1c3c24e871d0ea211444738c8f187a0d620aec4fd021a1bec24986470c1218d2098c23b25ca447c10281310756057480086bf1fed057630990470d7e41d2098c20504d20d5c040823b223e4b9401286270dc644ccaaf8493061e01448fb90d902a6466ca3d963301c200cc098812d14be2964b44885d1e760adc1cb815c861f0c3c8008ed71ffa3ffc79f84d309024c5c7f1430f8c260c3c86081c711cd08161348357010208ec88f95170ace557c5a082051709159e040823b223e545c972856718fa2d42134c23b13ba09a479a911f061e184c040951716062c6c1838b6f16f6514c629430f9f3e05cc7ae426984762774040911f25ca1c3401286fb0c4e44cc3c8941100a247dc86c849301c209a43c086470c8a18143048dd1025a3b1471282b702ba0c3c3fb869907e91e0637d86e30f0204c4b19430f91ea3274818902f19023b7a11dc0810df61c3c38e91330e9e1d444738ff123ee045c0e5812d20d25042040c23b223e4b940409133061e)) (q (ReplayFast.packedGroup 6 0x406c48691d51f090c5e08b82659c6a3f3c06f823e83eb045c71a81131db200f47e780f904ca0da480d81f527fe0c5c03c8353905205fc8e68f42862f07d4809850706d2406c08c900b0596045c71a806502263b640488fcf01f21db418b883103a63efa0fac1f520320da480d82652022046480582cb022e38d403281131db200f47e7848f06a6431480a8503099e452c7df831714810da67e781d902263b6408b8e350a1204648058265202201943d6877126110d4e08b80e301be4a7c4144287956e08fe414817f050d07d613290110232402c16581171c6a01940898ed9007a02447e780f908fa0cbc3b681f5203614240ec883083eb03e408c811702263b647e78265202238d401e847d065e07d43b7877b030a402c07083171f7e06b42ba89fd01521abc80a900505163d0c993805d0ce619ac30e823e862f1dbc3bd876d04ca404408c900b0596045c71a806502263b6401e80911f9e03e418b8a091062403c0ea8f85026602b41a0c4cf057502b605680ab051e06a49d89004862f140c15dc59d202907d63ba87e90ede1dec3b8900b059638d40328feb1e8e48f414984cf035a0bcc80a8fbf03ea1eb42ce850920350a5609980df01b605bc19f83471c22166c8634265acb2404c283811920160b2c08b8e3500ca044c76c803d01223f3c07c80df04ca1eb43b88aad1af620a4143d1d51e8509967e7825183a60754122cfbf048743047c2421f9fc63d0a004ce432a35001610f83890516090caa082bb000a2c4410f824300120bc4b37826504a1090e10f828b213e0e242c28243001203b415d4243800a2c420eec22d1cf903b6178839b0ffe3342004cb6301da0e2484f821f0516161400482ba82530a1c73e40098712427c10f828b0b0a00140d4903716220e7c17883dd1026205c40887db100221bc3b390890bd2380c38181dd04a20994348946729be0d4c14b936b0d8204a400441dd873e32c4302868d03ba51641318eaa81db01b45c58243048a0e2484f821f051616140028e0305762c4432682f101da09448438f9a848b427c11687ab0529090e0368025213e33ec12183411715090e7cd8317043e08bc1c4909f05161614036800504862f0c1b48ce305e20a22121c701000a087c1458749048a0bec11e8b110576090c128431780da0094380909f000a087c145838917f61b8c3a4890705f62efc18b82f107d22c1c1228265093a10f41a08295047a3fba24ec06d17f60fa4583821f062e0bc43718389213e1d244838bbf0c9a03b45e0822d0f550fa684f821f0516421c67d8bc10c9a10f21d6d253281202840e1880b1eed0c5e51d8005800a427a14ac21f051639347bd8e3e800b0a540368004850f12ec305400589e20e2410f828b0b0a0c5c38d849d0976297455383e909e21274002868d052a194c14386e9075a1e7218bc2950ca60a1c278838907264cd4374879d075a1a340028691062d0a1e1c4821f05161614143849d81de0a52143c74d093a0a1c34084bb106e24ac875909d0cea19eca248dc689e3381c14a43ed84ca0d4a1d6c389043e0a2c2c28a13074a0a541dc8a5911420c5c4008252852b0a5459f4369843e0a2c1c48cc10b0a160214ac29517160e2437283930ea2493484f4295852a3e6a1a9c69106d218ec40386c3179d0c5e66c8cf0852b0e241c9829526ae2e2a14acb8b213e087c117828b0712161434082bb06120944132829507324a0214ac389052a0bb419642bb965a16ac59442958612087c11782bb05290a2614a89830fb909465b985ab1711087e1288bdf213e087c1c48cf305120c5c7868f6d0da20d4c481431785120e24128821f19e6427c5ef80bd0d120c5c368889f06a702f4344839305ee0bd42a18c91033224cc25993be862f0d4c144838904a2087c679909f17be02f4344860307260eb418b86db0dba1b545f890c7205a501417a9665126606741158bf50c1d0c5e1c4821f17be427c34480bd04a20d4c67982890f16180c47c831701ea03cc25988e700e613c43818640862f0e2410f8bdf213e1a2405e8251075a0a2418b43ad87da227a18bc3530d120e4c2a183ad03323a6a144c38904a2087c679909f17be02f4301839309762974a0487c9034a0d4c2168511062e18340ee82890cdd0c5e36886cf20850a2613d93ca84a3427c5ef8389043e0e4c14484bb1a9206943e48353085a144412886d10e321b3c99f94491d4a3b02128c4bb034a0e4c6a487c906a610b428880bd28122974344860d03ba215c13d82510cde0c5c708466f8d1212ec6f881a5017a39bc6259665158a3c6a306c6dd0daa18343378e111d5910b605e940914ba12ec34485a91baa19e436d86dd0d9e1b5413b9625126638441144289a13e2f7c344821f071210b4786874d27c61b4436986cd1f5e33847c88e9b051110b61c4909f17be180c47c8aa10f3a194c2164aa191f22a843298c350de6338c5808581074a2bac0c59193100e2f3e454935496030e240cf8aeb8712427c5ef821f0726150a550c389213e2f7c30188f901de336a509cccd18b523e65ef909f1d66087a47ac19f04fa23e221fc22d06dd087e10f843f17bd17565098cda887f10fc5c5436f9e4e435c3f5917706120e54756826306de062c2a1458198ba16ac631443f871210fc5e786030ca6160221fd09f01de01b41c4860311ea194c1c48d490dd2) (q (ReplayFast.packedGroup 6 0x1674802901509ee2202015c1a90002404407f8fcf044e1b7436c80ad202e03e406f8d71022a043c8058ed90092134c89c833b0efe1ee435e901d0c6a403c1ed82c90416148401381b90f85000607f8fcf044e03ac056901701f200ac71a8115021e01548058ed90122000480c8f950932404c03584f9008e04d40ab8f43038e011419d80a90ef20944418900f0596085480e41578932504209acfcf005638d402a810f1db2000480c8047093203ac5414047835206b40da8fbf02ae3d0a000c02b1c6a043c76c8115201603fc7e7822701d602b480b80f901be178c02381a9035a10f47df90150676230c27b8c4d06ca0dfc00080070fae4012023c135005638d40878ed901fe3f3c11380ad202e49dc3dd8845043a011c20184052026405426588f0843b02b480b81351f9e03fc11392770f6a1dec2f1802b1c6a043c76c8115201603e494e80ab043a132c2029014844f075c0ea900f067e3e12023c10f1db203fc36c86df01b635c402380451fd63d0c0978a62826b3f3c07f86dd0db2037c6b8817b004e3e12015cfcf015a405c03a8265026a3e140ea802b2032178c17287730eee1ee4422924b0352089c80a843d1db213845424227815a405c27b8316819f1f047df402b9f9e04d47c281d500ea099403280ff015a405c07c8f95202613e4143811120160aec3b88881200a089c0158097012640547df813900c500ae07f80751f9e3e5480982870222402c03281351f0a0754056901709f203e413282bb0ee2220480282270dbe037c1cd900f019e407455783791c8a04e40ac802a873701d47e78f9520260a1c088900b015a405c27c826500ca28243b682e4826b03fc09a91ca843b03fc07080db05160a4c1478feb200a08740308c7f05010cee07f86dd0db21b7c0708d7105160a3c19d43699b7a405219dce4720090b9671a82bb81d6476207fc0ad202e03fc172416189ee405207fcfcf073638d401e81612032135407580ad202e178c19781850ede1dcc3bb877b0f7221141248fbf01fe132c15d40ff81d602b480b80f9015614a427b80fe82c302b480b84f102c10546028815082c312740b0901309aa3f3c143ced91c6a02b480b84f901d603e4143821f0f6e210c19d85290492132c1a9c2bb1f7d0cee05685e1202d09461cc83db14120fc44d1421f9f9e0d4c71a4161815a405c1728d7101c613547ca9011015a405c2698251201604547e78e35043e1ae480e81612a7a1ce48564161a02202b480b84d30142135407580f901be35c419d86390b32405427684f70a52174c66290e50d3e1cfc2cd80ef069a3efc6619419184e15ec0b08f84843f3f3c42188410ee21dec1b4821e89ab02b480b901b09aa17747e744d5a036127476c84d51f9d13c608a829489ab135471a839b822a0e6a26ac0ad202e13ec07580f9050e210c26a8528850f01d407580df0ee20a1a24ec11107370944805436980ea03ac06f8ab723aa20a218bc0eb015a405c07c852909960b9676c8111052b1afc8054251815a07d635f901681d702b480b80e308be03ac80c847508d2404493a90128373019c7c240ff887a4052075c0ad202e038c0758477263a4042075c45f015a405c63c901308c256fc80840d384a21e1a056c113022e3b6471a83171482045c71a80ad01d6596406940eb9c6a11cc80940d388fe4042056c76f0ef61db48c381f5203a045c71a81131db200f47e78119201603e46b880eb01a607640eb81d303aa406c8078fbf1f0a085497c8c37026616741b29005015a40549c084cf1fd60a5480840eb8ee61ee43b7877b0eda1e9418b81171c6a3f3c0898ed90232402c07c80e101fe3d0c0da80eb21f2081c4fe8feb05160f6c80293a30436403c1b2936f24923efa07fc3690ede1dec18b81f5203a045c71a81131db23f3c08c900b01f20e6c07f82e5098a06e43b7877b0ee238d403285830ce2401444089fd215210f60d683e98b3a3efa0dcc1192016044c76c81171c6a07d480e83170ede1dec1cd82e506d240643b987b91f9e131429c85d30372492a172c9731e8e0a2c1478feb05ca401207fd0c508161dd43f4876f0ef607d480e81171c6a3f3c0898ed90232402c29b85331b9640144fe80ff03520f6446f439b8ede1dec08b8e3502263b6408c900b202a0fa4809839b09124044267930328ee3d1c145828f0c223fac5dd9004873740541f4839b20250fa61b490190eda20940fa901d022e38d403281131db202447e78119201613fcb0096571412155c313900f2512406a1cdd01506d21dcc3dc876f0ef60c5c08b8e351f9e044c76c811920160e6c2e98c4f05e24c0cb2c9010873740640fa901d27562d3431c8715169e15b45ab4369862e07d480e8fcf02263b6407c80db1ae20e241cd8f4306d2123c21e901507d2406c2f28f952022539491d8cc5099e008c21c8609169110f607c81131db23f3c0fa901d062e0e241cd8f4322aa0da21f4cfcf03ea40741c480f90232402c0898ed9022e38d418b839b1e861dcc3dc876d00ca037c06c82c9058a403c80283e9040e06a40d68fbf025a4eba1f4c11905de402a1cdc7730f721dbc3bd81b5250a3f8a1c4c1d903ae406c651900e86d3404c3b987b9062e07d480e81171c6a01947e781131db2046480580f901be0da427f90a9202a328c2ce900f1f7e0f6c96443698eda0244504900f1946) (ReplayFast.packedGroup 6 0x3efc0e981c5000a06a42e980eb000235c40238e350086040c10487b70ee201e422f847d27fe4064286853d09ce0dda023c0271db2015c00092b1004e3b640df81c5000a35c4809804709be139c85585a4808f020c80883fd1172406403580271db23f3c0df8fbf03a6024c0e28057035200140008d710186055c82882ab276642ac7f59005203601341098a99104e1d6c43c804682af0a2c2e980eb1ae2402c08482090f6e459c3df8a99203637a48558feb05520134802821324dd020e0138ed91f9e06fc7df81d3038a015c0d48005010659640ab8161810a38d20abd0130ba603ac6b8810304121edc3dc877102ae3faca34816708e2402c80c905106ed055e90584e51ae228dc1528de9201640148548c688107009c76c8fcf037e3efc0e981a9000a174c0759017021608243db87710106055c71a8c7923b1055e80b8083202613e47e780050ba603ac0d4810b0002055c80c846903b5020e0008083194a38d2041c0271db23f3c0df8fbf03a600142e980eb0352405c08582090f6e1dc404191d8824f131427081610a51020e2429016804f00140d485d30142009c80880831c6a3f3c130901704ca117c0938c790e36100c22795c084cb03ec0758ab704ca1dcc80d87b91cc909861308fbf03823f3c0418e3501f6009c80880050352174c07580011ae20cec80c84950bca0ddc80d84e303b2596421982092026184433f87b70a7a03bc432851118f62db219dc09b01f606a42e980eb000259648098471156e1dbc3b9877b0f720824afd81d72036403c28789e9174e40144fe900a84c33f3c0418e35007a03ec0139011000a06a42e980eb04921edc3da87710ef62adc055845f098a572a093c5f50be63e5463c40839f9e049c80b8005004e4044041800102ae40640d485d301d617bc0d6901308d213e40edc16510f23e120b2c1d50f9a156c0b287b2835b12349464127804e02b60429010810704040429016804f009c07e8fce804f06a400285d30002049c80c80ad1f0a06b445c80832b92405c809845f09f2009a0d6c1a90ba603ac71a8fcf0f9a1edc3b891d2815b00140d485d301d6000409591cb203621e471a8fcf03b208243db8771015a2ada093c001024e3e140d681db1f7e00142e980eb08fa2adc3b987b904923f3a0d6c1271f0a06a40008fcf035a404c2318261099e405443c8e350eb20c5e2ce901a84c30124075800105ca076e43c8e34835b3f3c0938f85009206a400285d301d606b426280ab0efe1ee410481d72522403a0d6cfcf013601240d480050ba603ac00081ad01561de43bf881b0f72082406a81d903ae406c80785190b3a27a45dc901527fa40220d6c4d3099e405c0d69014824f01240d480050ba603ac13085592036049c7e787cd0f6a1dec1a080aa824f3efc09381db009206a426b852684c300142b188af009206a4075833b10561dfc18b91390156404c80b84c5099e40540d68fbf03b609820d6c50d035200042ce901b1f9e1d640d6853c867706a400285d301d61ee43e68fce862f0ff423180490ba603acb01844b088e580480b862701aa141c80a901d1f9e4a741458ad320160a3c728900485cb2adc07d92ba85770b0c07b42878a1e010c809802500ce03ac000810303aa597c8e993010eda31ec3d2883119460b0c80780f7073a07ac9c98fbe82cb20943cb8447002a0592132c10b01d62adc3b787730ef61ee49cb824906a5094608580eb047f4874421421f9c6a03ac90e421d860e109c4ca41b981d62b543bb8845147e06e210ac64d0c9e29ca0dcd0c5202906b62488e3481d703ac7e74151acb2404a09ac695203903e61458c4c81d700040758e3501f23e140b991f71e8503fe00090ba81f343040758e35000203e47a1818101fe4062097c00101ff4adc88f90111f7e3d0c0d591cb203603fc22f849b0926405c854810b0bba009c8998ed881ff000404540f981d638d4000887881d701d410f817f1e8620a4075815303da04ac0b68c772b2503ae03a823e815b04aca849011007a01d422f93ff08f2431480b927d202a42f40d48780805746e4976400180021352013c4d32aae44e2000c0ff01d602b480b8fcf044e000480880271c6a09944fa80430eda1dbc3d2877b02a23efc01591392bc604d476c402b81f23b647e781511f7e06ac7a180ff025e00ac91f41518002404407580ad004e099471a89f50eda206c80b810f8b3a0da207cc001202203ac056802704ca38d44fa876d10363f3c80b843d06d1009e0158fcf01fe043c76c8027035a06d47df8f4302720542013c001202202b480b810f1db200ac07f8fcf044e44e43bc87a5004e0cfc1bd8f851cfe3efa013c0ad202e043c76c8001202244e43bf87b9022a402c01580ff1f9e089c36e86d901f2037c6b8900f07e20f6c55c8207004e0d2c7c2815f155500ae000901101fe3f3c11380eb015a405c07c81a900563efc0dc8115021e402c76c96890092134c89c91130efe1ee435e901d0c6a403c1f883db059226941058c6b2296178c27c90190926404a0dcc02b1f7e06a4000901101fe3f3c11380eb015a405c71a826513ea010c877876d2bc63b643d281358222402c1ed900f067e0644023c1271f0900ae0d48001202203fc7e782270dba1b6436f80eb015a405c07c80e11ae200ac71a826500ca27d487787711db20444058900b1c8e)))) (q (q (ReplayFast.packedGroup 6 0x3f3c067901b07d23f3c0138f43036a005409081d303221e4c121824e819f129c06780271e86406407580fd03b206d42ed8015041209843db901122ce2a6412440cf9c6a03ec02ad019202a009c7a18e35007e03ac02a90170906176403c876d0ee6209442a80f9019e404454c9013094a06e207cc5d9202a009c7a180eb0a26404c2ab854f0b11033e80c8055202e176471a848309f603ac0138f43007e01e43bb88450a5213143b6879702ee3e143b98855013e019400080ab01ee0b0c6e28fbf0266033c2199515218a3b8c8098e2d0aae162a067ce352032405c24180271e8603ac01f80790eda1e5c0bb8f850156071425140ab804e3d0c0f380cf1f9d015680c8e350002142c02a853f004e3d0c01f80eb098a137c26d8ed9202211f417280a1836a3f3a03bc47d0aa2294202ac5d30b6e40640138f431c6a00fc07580770eda1dcc3cb885910aa05dc7c28055202211f42a8858d00da4dcc03ed5350b4501562e990191c6a16dc04f80271e8600fc075800113da122480990a90aae01f42dd901d03ca493c807401581d6091400a806100aa38d4050900b12f20a2c1ce40a180aa0914098828b0142117c63c84032422433a050c0551c6a009c7a180ab02423efc80b804501d60b9426590150b3a406c1328fce80ab091400a8061004e3d0c055811f1f0a04847df81e7202e0114000808708be12647e790190bc61ae435f901d201612bc16f901501f20bf200ac0a100023fac00a828b18b20a4c9d4900a802b405c08080271e860114054877d22ce09141b48055015604847df809b002a03ac000808708be12642468fcf2032404c2f1929d09f211240eb81d918f6403c5dc901a86d30da41bf81319c6a009c7a180ab023e3e140908fbf048a0284075889b08be31e42018459219e4dcc381921115d228341ca81ce8157091480b80271e860114075813120320dec2028285015638d4172889b098a0e6c1bf8061094610d21cdc0271e8601140759017048a04c480c837b050a02ac71a889b05160b9426294a706fe018491986190736402c1cec28f238240121cdc67f000256f21bfc28b014200041b493a918b102ae1228001194a405c1bd8245080a02ac2628bff0d721afc80e900b0a2e130c86d8e7c8157405c8098131203204040138f43008a02ac3c1884511e23f3a142c469050a404a1bdc1312032091480b8101004e3d0c02280eb0002405426580ab0efa1e4c0a5837b1c6a0dfc22f808c86ff091407580271e86011480b9019202a132c1bd8e35020202ac3c1884509ee0004294856528e63294809437b89060b92098d0170202009c7a1804501d60dec71a8131202a3eec9cb413186f638d412290170202009c05080eb06f2404c63c81310eda1e947e79017004e3d0c132901b0b3a289c7df437ba23e091680b80271e860114075901122721df43c982450aa6052a122c0271e86047c090824486f3122c862434b86963f3a1b4ce351fd603acab6900a86a7136c0d88fce84cb009c7a181b50bba09921a0c0271e8657543cc877b09a23f8a19fc4c509b6137c19f90111db21df43bd809101fa454c1a98fbf1c260d021a9c0271e8604842bd43418b3a404c03580271e8603ac000901b215207640ab87872b360b0c7c281e71e4906c62858001036238d424d853c836306c4809850b004e3d0c075800100ea040c1a0876d0ee61ee41a981a9036a3b640608a671cba008c2ce93ff0986406c4868f8503ce4be49b98f2504fa0e342eb43538a16000429f834b81d6174c2f2820903b2406a1a0c103004e3d0c01f850b01d6000403c845f0a7906c60138f431f7e04840d581d3048606c471a8103004e3d0c7df81d30356142c07580010412174c29d845f0f8106c67df850b004e000424d94410a76406c0d88ed9009e39c4060424f804e3d0c0d5812101d64064127926b1c6a0984808433f804e3d0c26284df06773f8c76c4191804e3d0c09081d303210c0607582df05d6402c0ef900e84c3101402a84971d05093e0138f4303a61f1c80b81032bf61abc80d90112bfe404c23887c083231ea40c842499c26404a0efc109245506c60138f430ba603ac09081df03623f3c12482438f6a1e9c0c8423f953254b493541578aba090a033c00100ce329403390170806055ca72901d219e146407a80010d7a402caeb830082af405c71a8107004e3d0c01f80eb08be122c03c87730f72055c0e2c02500021afc35c900b049e40720abc5d30bde020e0138f4301d607bc0f58f851f9e3efc0d587cc80cf019c80b86bf0106402a033d011004e3d0c2a990171f9e055c0138f432022174c0758067203613ec0ec81c51c6a124c8629015098e23640edd4171db1071608585d301d62b543b987770f722114104915903521314542406782ae40442e9901701d614640338f85038a38d40b39015218a163c532806d2c950716249929e82cf2b548f78a3e80cf146480b8fcf0216009c7a190110096000403381d51ee206a40da81ab1db23efc9f080f70586167480a816708f238f471a4167812e13dc26390ae82af009c7a19011203215440758a2281ff010c1974083897246aa023c0eb08be123471a8107047e049a013c153000a174c07581a9004e3b6402b81bf1f9e3efc0e980832022011c80b810b04121edc3b88ad501fe38d2023c0832022009c76c8fcf037e) (ReplayFast.packedGroup 6 0x403c1d1924881f3406c03f80151db2016c04c8067169a01648098055202a13fc20080eb004e3d0c0678e35007e040c03c876d104a112437a806b0ac6025c0008d7103de034c0e9822703ae3efc807813326e62ee41a3901d081218bc01c820f0eae048c09286cb0a91034e04c8055202a13fc2008825089201ac04b800110620b0c07b851d0269033e03f80670002023200ac0271e8606d400a40a181fa040c5f78ed880ff000403f850f00ce033c2a0407f80aa405402c901309fe10040339011019e01fc050844900d6025c80b810b098e034c31380271e86012c02a901505861a5480e851d0d621ad432e84390c2220d2067d01100ce015480a8059202613fc0138f4301d6174c2f290170216131c0b385291c6a21043bd8fe303b502860338055202a0164809840109fe209c8b3884300fe174c2f290170216131c294407f9066015480a800103f2405c287853b098a12aa033c06708be015480a80592026100427f806b012e009c7a180eb0002125424c90171c6a042c01f8079004a087c3b687a9104a1e5c2248c7b1772403c0eb8a091c5640146e381eb03de3efc7c2812103564924b2f966f02c5019e22f8055202a016480984ff00d6025c0138f4301d6000480880670a1e126c71a81032602474c0128c7b0eda0e2441882c301ee07ac0f78fbf1f0a06ac143406780b2404480b845f2026019c7df81eb004a000435f86b920163edc80e4067804a015480a9017098e042c0138f430096100427f806b012e000409081ab002a3b6435f86b900ce402c80e8feb05be2ee47948613201e207441a913d0eae1974802820f053e0a0a033c0010d7e1ae4805901d05be467a02cc055202a025c0138f4301d600047ca901100960ffc02c9017021613dc263806708be124c71a8ad528f21db430987a510363fac256810f0d7e19747df900b053604840e99249155a2a8c133900480cf000402c80670a32433c206929700aa164481c874906e5016628c85e523c501560138f4300aa3f3c03f8ed9036a00548aa807f1db23f3c0138f43036a005402c90110096015407581b1098a0cfc71a93ff05c901fe03f84df202e3f3c07c901b0bba13ec06790130216131402a80a1218a14a424982511c6903e606790131f9e01540138f43218a167422f8106819f3f3c03f84df202e009c7a180eb02023efc04981d3035604bc09880cf01f2027c00082c301ee07c480782d7059e0b2480e900b0ce20a7c67682828263009c7a18fcf02023efc0d581d30126033c07c807f09be405c02c809f01d60004a4181c9071e04bc16180f703e2403c16b82cf203a19c484c412f89f201ac08585e1226d04062ce80cf80fe137c80b80592022118427c8fcf021613140138f4301d6406c06781d90bba082429481ab10863efc8b38157123903e6259807f9f9e016480880eb00fe405c08580f909ea144c28a85172026406c067901d03b2177410481a91bb238d456a93010eda216434985bc81f303e403f90171f9e01540138f430142040480990c50b3a041e2498fbf0f8238d2080c1011c6a56cc6ec80f9004e167421b410180fe405c7e785e101d601fc80b805920222b543b987b909f201ac07c8fcf0216027c0138f430002020c07b82c307d2024c0e981ab10b903e67e7807f202e042c0138f4301d6406c0ec85dd112e033e02c901100aa03ac3db877115aa38d406781692025033e3d980a101d6016480887b70ee22b5471a916720363f3c02a8027123a055c48680cb825e3e12050c0592022117c23090c5202501fe7e7805522aa06c2031cf4f0aba1e8441792a080b3009c7a180591db2018c050801480c701541bc835280b31014270805b0876000427093d32b5a018c02d80c1033a032a02ac07f019e3b640138f432032138480885510096137c80b8475098a01547df812101d601647f580f924d61e544118613084903e60138f4303563f3a02cc07f019e3b6402c80bd09be405c8b8829480b3009c0678ed900fe138480880011e8601547df8121098a137c80b805901f202fa02cc0271e8640642a8804b08ea03ac02780591c6a3fac56a876f103e44a42129563029901fe0138f4300fe404402a8fbf019e3b6480c8101009e38d423e87c11f9d040603f9011019e3b6400080c101f306a47e780271e86406402a8fbf024203ac93587930321032e013843680ff01540678ed9004e00049e984372635015618b8131202e033c76c9019094e009c7a180eb0bb201540838fcf03b2032c08582090f6e454c42981771f0a079c099807f2022138414280f9013e000407b8101098501fe08585d901d6076410487b710a61e4c3d9809f094e009c7a1800108ea1f14005800d01f20aec03f4107819e3b642538131202e015480c85d909f6009c7a180eb0352376426284e12022012c2a88475020e14a4421882110a61094329858c820f04c480b810b1f9d015671a810700a904c60678ed9094e137c2ce901b026206a46ec8e3500aa040c7e741318b3e033c76c859d2036137c80c81312b2637645338fcf1c6a1d6480841318002033c76c84df1e4a2a140678ed90b3a406c26f850b2032027c25391e91f9e076406584c3020238d4081805482031974161804f2b6600e41458277041e3754802826f2af20c02065c5db004e3d0c07583fb080a102c80890130aa2118c2ab80ca819f)) (q (ReplayFast.packedGroup 6 0x9c6bd8f42808b002c0138f43008a3e1403395d521961dcc0428d7b1c69019e2ae8150808b5964809808500fe3efc0418055202a019c0428e350206019422f8045001614040ec809701d621743c385d3106630b42628538810704cc0f3809b004e000416180f70a22407416582d705a2402c807900525964ec41c984c880ff38d40138ddb1e85019e0338fbf013601fc0f3816100aa40540058501004e3d0c075800100ca00fc08180790eda209440d80d9058603dc288850d203a404c20096570d3612c203fc00b004e3d0c0758f85010a38d401f810300f21db4486815080cf009c7a187c102c1016601f832f22fe492a022c0271e8606a40da8a671db1002e02a90152036002c27f84f72026405c02295ff2021011680d805900aa405400584ff202613dc80b8503203a011480c80271e86019c71a803f065e1dcc3dc876f103e1db48c380d509ea00042a883ff083e131426784a91db21f0404c8fbf03d6371c07b802d200a0c0480581a926ee52cc7f54067a036016402a9015001613fc80984f7202e011480c80271e86124494690110aa2019c0f7929724fa42fc01a8ca700da05c2033c0271e8640642a88055202a03ac7c2811f282e03fc76c4045a032117c946847b2021002e02c901b001601140339016808b016480c800b090e38d40568059203211ec005c00b203a01fc80781d700b2406480d8055202a025c0138f430002021c71a803f02060cbc087876f0ee60b24167877b0f72402c6e38045010607ac76c85e31f7e0a7c80b81ab0d5e482c80840878016407403f900f00b2406480d8055202a009c7a180010182034c04382c9059e402c6e383f703d63fac7df8121035603e404290110c260ffc3e2842310461e5207cc0271e86406c005901d000201fc80780c101a6021c1678dc703d63efc0d5812103de3e140eb8059203203ac80b85e30e4e059480881ad2025034e02c90192036015480a80271e8601ac80980d3202e06b48088551098e0402069c06b202640640138f432bfe124480885511369030680d80592032009c7a180eb021603f408490171db2402c04c804f005a41440f5929b010a3fac31290110c2615445304087a036002c80e851d00fe403c0eb80592032015480a8097004e3d0c075800122d21e1c41888210ef61ecc0228ed90132013c06981a9035603047df84c503d603dc16f900b07b608342e985e3010e405c8518497202657dc80840d383ae015480a80970f0e1dec41887b3008a3b648b4882101d644dc0ef92770ba6402c80b8bb7092e034c808404583ae009c7a180eb036a005487c81df040e0a2c80583d915a5002e03f900f03ae016480c8055202a025c0138f4305ae002c80880f91db2011407e8015020e0584087c065021d041e07c8ed9002a002c80880592032406caff846f202503e6005901100b2406c0008d7101f2117c03390170a1e482c53384e5020d03e603f900f05ae075c02c901900aa405404b80271e8603e471a8065007e040c087d11b065d03e6005901100fe403c16b80592032406c0008d71035a404c03580f9202e143c9058a6709ca125c083c395066642ac29d40f983ae015480a809701d6000408585e32cee44dc42280138352049c98d400b80fe403c16b81d700b2406402a9015012e009c7a180eb0aa2033c71a8013001601ac80980ff1db203e408084c7202e12444da410180aa40541ff80271e86012ca1440ff899e3b3a009c055202a025c02c901900fe403c0eb82d7019e38d40138f43002603e476c80fd099e5ab43c340f988be505a009c055202a025c02c901900fe403c0eb82d7019e38d40138f430aa21054009810b01fa042480b8ed92016013c82880d3103a20944d69013092242cc7f586251165034e02a901507fe009c7a185510096108c20f8613098a0c0c7f5401380aa405404b81d705ae033c71a83ff004e3d0c2a8804b01d645a43c393210f2620848b687b3083e13142678ed9009e3764ad981a90516077c935900b00264ecc1129004819f019423e8103223603fa03fc0592032406c02a9015004e3d0c00081f100fe143c5f19005019e4044025855107fe034c71a847d01fe1db43b7881b103e107c2678ed901322ee4873901c81a7009c7a180592032033c80885512036015480a80eb0002034c80e8ded17723b6404d84cf1d9e04847df40d3804e3d0c06790110096406c0f8800100fe143c5f1900500aa405416880d3174e026c04c8fbf038e283c76c88ad099e452a069c6bb2015033e03f816100fe016480c80cf08e20542067c103004e3d0c01f901b03e2000403f850f17c6401402c9019065e1dbc3bd80cf1db206d405489fd0516402c16e92e0819f1dbc894876d230e1dc408180271e8600fc03281f10002143c5f190050732015480a80eb0132482c5338bb90e1a2e9c14581a9203a4ff4161900b044a1a6413893770026074c0a4407fa02e000480d80151db202645dc86b92039019e80c845f08ea11a4808928d2025016680d805900ce01fc067801503b631e2067d01b00ce0004136407fa036019c0138f4301d6000403f80cf1c6a00fc08180790ede1dec069850f0bca14ec26284e50675034e07580271e86406c0678e35007e040c03c876d0f4a1e5c02a901500b2404c27f806b012e005476c80f91f0a047c0ea81631062034c0f581f11f7e) (q (ReplayFast.packedGroup 6 0x163c00240d9ab4248e206ac6f90b2d034e60092ea81a305cc6ff40cfab3a187a065c6010c4503261d8944c81832bcc56d822f163502fe6dd8b92815b339c51440ab8e4a1b4c1c040a1a206065204dc6a11fbd021e508842e810b050c0a08bd480ff072c336811300fd020e0f887e081030f3403ec6d7196901e6ad9893680ef17fc0f0823704725af4260803880eb0e2c13a83af070901ae082937700821f4a033c687280e5254475806123c101961cf86910de25162031c3a128b101569b9964b00f9012e0d19540808f174c0024045808a4d7c0368653163628a41a78b6e808b37ec11e94d705f60d8c7fa40278b8a25141758e1480330e4caac40158e461c6c7988c0480271a4c3488b948017038416f96b680033f3c00c80151db2004c000806517dd00060058019202e17740858055202a14040ec8097004e3d0c0758001036e44da000c0452022004c0238f850002012c82e901d0596018c805404b8026006400a8ed92026012ca0b8c788097015480a84010ee2459c00c90170216009c7a180eb1cf601d4ac78e348003006400a8ed9008a404402d80990016405c2ee810b03b216dc02a80271e8603ac00087b7041208340d481ab05de02fc7df900b053e0aac0998257286a1682023c2c30032002c80b85dd021607640758001008e402c031901d0096454c3db8df28097009c7a1811f008a4044009800b01d6012a031c2c30032005476c80452022016c0008d7105ae0b44807900527660a7c27483e505fd012e7a7905d2025011e00c81f4808b004c00c80151db2002c80b85dd00aa4054075816717dd004e0058019202e17740858055202a14040138f4301d6117c0099013008a404402583ff098e059c2948e351086124c41095f520310116009901308be006400a8ed90016405c2ee81d9004e3d0c000848b091a406471a8059008e0112009c45f0032005476c800b202e177408581d900aa405407580010802019c80880632032155c73d882b22ce1ee4421801324ed019e02a90150802002c00c90170bba042c28080eb098e059c2948e35108601d48b38e7a80c7117c00c80151db2002c80b85dd0216076407580010932087c3db884300260822022c1a92635006600581d900aa40540138f4301d60114808804b0032019c031845f0936123c71a9013020601e43b8808080c701dc03180670032015480a804520220ffc0138f430096002c28081d901d6021476c808320260284040806b22ce1dc441984ab082e01e4b0080751c69020e02a80011ae2020a042c3ff099e232c7f14083a4fa103401180350a1a01fc2f5871d0386593499780be80ff139c199935080d7006402a9015001614040ec809700d602843c3407780c6015480a804520220ffc00580271e863efc51387af10721a7426784171db21f045f74063804e3d0c0229011009603ac03b8fbf024206ac031814a80ef019c02290110016076402a9015004e3d0c0758d7100fe174c0428ed90106040c0848e352016013c8288377055e01da041c0eb004e3d0c02a901500160764022901100fe174c0428ed900ce37ac0414085899e2362041c019004e3d0c02290110096015480a800b0a0207642db809701d638d403291690ee201e42d093ff0a9649f203fc0670032015480a804520220ffc0138f430096002c28081d9012e000429c8541098a1434809806b014245a43c388210ef6107c7f193ff1bd63b6203bc1c30ec5019e02a9015012e0114808800b0a02076400c9019019e38d40138f430aa2176c075807710a201fc22f80670b1101fe80c807710a2009c7a18055202a002c02290110a0215442ed83ff01d6000403f875d0b12216c2318833202612ac286922080ff16dc02a8557202649f420685a080ef015480a8097008a4044005850103b200640678e3507fe0004412881b10b22a64255875d2026131403393a680c73dcc51340198016000400c80631c6a019c03a8f39202501d600580270aae055c2ae80cb2031019e248849b2026155c80c406381920b0c0138f43008a40440258055202a002c28080eb00ce018c22f80790eda01d48099301121a3e1403f80ab201600940168c7a80eb117c0138f430002123c286901902ee00947c280ab01ed018e022901108fe011403a80770192009c7a19011009603ac03c87730f72164c1a581a90e55006606480452022006471a806308fe2d3203bce352022009c7a180eb00ee4062031c0271e860114808804b00aa4054005850101d6117c03c876d0ee6209442a92a12026123c80c85db2711006602a9015008a40441ff800b004e3d0c075801908be124424d90130f12406200cc0631f0a009c7a18019023a0484a178fbe8033018c7c2807f201642cc7f580d101920114808800b03b2015480a80271e8603ac0008083200a0b3c1688213201e407400c924f176e1ee404d80990ba63ae4104408380c63e1403f900b05860114808800b00aa40540138f4301d60274041901d05ae403c0f6888b2026021411f90191bd63b642678fe3262e26b2042c0271e8606a40da8a391db1020e02a9015001614040138f43005a2edc0f385d31f7e06ac512407f80020b2416282cb201e401480e809d249d018e02a9015008a40440138f43001657540338e3506823b64a0b80271e86047c02a90150a0203ac22f849100c6404a033d0cb0ee6) (ReplayFast.packedGroup 6 0x26246e14085940a02145588145153907064c48db883730b0478782b6836f44cc92f82c0836b3b4c8d241b18ea242da0d6c5b314f5050e0a18a1683572a242d98b6a834f38147c3848d0c5a3eb20cac653172d06462d98a7882ef2b8c1788b3882e33394242847719be378a0b4c433004e10644e34167975a194c5d74165872a22ea097d0f3147a52fa033c067025d041e2fe810682c712ec81c933e82c30e9466b41599372050c0a28a7a82af0c8c013c157004e052c002874f0bda288c2d88a210dc609ac0568a15142e28a44838a1b06120c643f887eb10ce1f7c844917702b228b43408ebd075a287420a839f0f9618520acca17144616c451080270bda052c37180050e9e241c50d830904d602b418c87eb22ee2854ac88253143a51c450c41579462054600b8004829728bc01386531451009e8538027145e052c0a6c42b19f9052e0138a2f00e3196400c402782962884511800527e60534342800527e601c4013823b0b6639b4500414d80321944515414b8b62288a03bd6bb00ed04e609c948882931a0c799413588be18ca099c3952b0504c66388ca8801f044c007412f8bfa5a52093c1a31a9104860288e0a81e70bac60e4019800a03cc5ac8019024103ce0798af9143e423c090874f024e2c943718b4b028a435c2d887f1169221c4929933504d62d545a8878d15c103ce57c8a1f211e049c592830907260e5459b8b4b28a6204c079412782421b8c8478ee10e9e241c78f40a7828a029a090c1211e3d049672d91c11c11048609081250c06423a092cb5701de421c6fb4123947a5332090cb510c2237da079c0f32365019e188807100ce1ff208fc39326ad0476a328004821f0f3c1c683d482171a3403141078df620243104101aa4a387a07fc2ed289901de03b833881f30bc45a340f39d222cda039c07120c1009e1889494802f00644948597002e14c46554017803217143a580170f0a24a45de86ab125a17244778bb303d2041c6554019802e17242e2874b125a2ef4355802711de32ac2968bb304aa24a42c786e30f0a1bfc00c90e500e6067c192832b0662103c3234073802e439401388ef177a1aac655852d0b8a1d2c496801907860d62013cab50032554a00bc5c5002e526c96989290b1e23bc65580f919d2009c29680730c66526c2c7867f28ca0dd41514073802e03fc2e28cab01f233a42d286692c4623bc96989290b1e526c013852d080e18ca013c1e914aa594a00bccab125223bc00b8ab50e02009c0834017802e588407f401780320d7400080ff195603e403989290b8a040407880df0b2e125424d848f0d6201545369463002e1cec0f4810b010210dc079410b9eb2377c7a98f551e5e085460a401783e606640408f111eb2377c7aa80171ea10406655892911de0404083c8850b2d040600c835d01fe01cc65589290d4e03bc02a85970936518c51740ff8b8a1d2c3a38bf90032251436b962326e21b5496e835d0b4258c44c48c7b172e03bc74480450b8a4b745fc801906ba1d2c3a389450dae588c9b881e90b4258c4655892911de57c40778597172e22141738c7a81f317142858511158501ce0a98929195617143a580730dae1b3437c85a12c46142c0e084dd278a03e4a3d84c281f300643a5867f11760112039ccab0b8a23bc013894501f21684b1185c1038222143a0866924a25194372807281f332ac01385c50e961d1447786d101f207040f48725110a1d0433f863281f31b7c3688cab004e1714b4085a50e8212ec07c85372b9e46940ff863281f3009c65585c50b4a3c9436d874b0e8a5a04a8491a525ce3d9cb4483950c4603ce4a280191956144401385c50e823c5c29e87910089035607d93911ba5034e42485548103284432988fe80fb1cf454f4019810217143a589291956006496e874712be14dc2cb4019803232ac04089310b8a1d2c03e80df08aa035449680d3176503562e28019126201f406f8f2301c2020465586b10cd214dc22a811712524f9402a81530b2e1b8ca4d83e328c61aca03ec5c50102257ca4d807d07e24f941af407d995603e416f92e0803332ac2e2874b00322b0470a874705be046403e4019995602042e293e512be0464747801925ba0d7a00cc0811956257c29b873b1d860e4c655808112be044c0e580d50b3e171422a825523d24f9437180190dc20084a4440d5995602044af8537125223bc1dd83930e9617141de8a0708aa572c12a91e927ca168406a947b02aa46944a294e500421adc3108632810317149f289310e9603d407180f31956142c5e4851101023c8a07cc5c512621d2c07c80ff02021684083850b1955041e2e2874b126203e407f81010b4223bc0858391020e22ec3668027128a217c33882f71956044c90340ff81f217149f2893111de575c0cc80ff0776043c74d8e8f023a1be41af411d8b8a047447795d701f2066407f83bb07221d2c49893e5021e281c74d8e8f02b20d7c3a586e320c5047647785c52bae03e40cc80ff07760e443a5893127ca043c5038e9b02b222148f486d10dae55d456382b302aa1d0415b8021107d043e7ce861a82171e3c78641078b8a1d2c49880f9020216841c884c3006a069c06f84b91d961922080c6d70a9a33fc3a240f9872217143a596230b4a2b3c368854b212a145c07c84c281ff1d2c5608bc91d3503e61c888ba81d7))))) (q (q (q (ReplayFast.packedGroup 6 0x24f475b41f9812215642ae8f031e023c1c77d858f191a32cc394841b13e507d64e085b1139d079676d8f090c623c12094c1f30251075e3a7963910763aa20e0c36b12cd04a60eb838f125e04a44b5894f12d2024c0488095052e1f648bb934d002e25f2094c097012202540fa81450382254c4c7801703ca268414b85b10fb2264443681290cca266a0fac091012a232446088c71f5620143ef829683af1d3c371891b03ae24bc2d881f91182233c99a925303e907e60a281c112a6264499a81e483eb07d40f2c091012a05149ee81c11331075ea32874f0dc6246c0f2895703ae067c0fc953b13aa19fc52941e586ca246c04880950b6207fc4aa88cf03ca051433f93dd138907fe929950083e700143a989470dc6001c2c781f303fe082c4ab894f118205140e089530b62241c4aa420b8dc639b4135820b136e19544ea420b8b6226cc32a89c483ff00144a381ff03e6082c75982078b62081a105c5b311d1081e2d988fa83ff00144a381f312ae24042da8eb3137907ce0f9892e83f3024c0488095045e4f74994813f28aa264a0ebc681266a27640eb89d483e7246c2d9875303e622dc1c994650b62233c340933503eb23840eb88dc83e716cc1458091012a05149ee8145038216c40f988f3121623ec1c58dee83e70e4ca3281f313322714340950083e70e4c3a988bf266a0796a80899083c337840edc68304fa29320ebc091012a4c949a38f7683a755d4369932a838b3eac4bd41c38b26001a0e0d3451f5506c62d785ad11f506ae48885b313b5069e637887d2bbd05be34685b705da37541ca8abf04563a7a0a7c3b5076d04f66728dc882434724160411f807231fcb4d40fda8c6009a079c00706bd02a674a838280f3074c0a94049a18a49f42764007800a441c3a881ab000e012403c8153004e05645d1802702be015478c4079804e05640a98c3b1e32592c2f84049804e001c0ac81ab220e15cc2b58019162a2bf44ca87eb2112005c5bb955f16e2508c2db8a711509001e01381ab0ea20e4c0038573003215bc9f98b8f157a14dcaaf804928f6048494c807902365424250407980ae4b9c52b8a528093441c1c980a1194244cc35240078ea227741c980270356441c0038af3160a057c0e0804903ca3e1c78c862d0c5651ec7d68fb30a362262024c393220e0282003c1ab220e01240548b29000e2c5401390d70fd6409c3f783c516ed001e88383930ea2001c0e280270326015403c9598815302a409f94548153441c0d88751000e27740e1804916e2009c61d86e3204e1c3c36b86d9015218ac84d822300aa57b433f80f31f6502a67c391031e9101262d881c5004e06ac8838afb16262d6c18386f702be151ca29884d0abe16dc5c78b5e800f0e4c88380a101fa071400381ab03b63dfc57d83070dee009c5ad8547028a514c3d187f9109a06249f583290abe158408182d30a0a04f2003c393220e028407e81db072606a40d880270356441c1ec8f7f01520e641f38f8f021205bc0038f8303ae44cc702811f05523e243e882331162229c3fc400787b2441c0d881c503b60f9c7bf8f8f0212001c14581a92232497c7c38e05023e0b1c15a814e800f0a2c7c781a901c202c475a81d71f063dbc7c382c722ba0bcc01d8007009200f43f282411f52460c93981a70499075e75a8f8f045a47cc6df82b682df076c0d880a907ce3e3c0d4910707b208f40eb8f8302de044c75a91eb23e60b147c396371f1105be0ed823d1f0602a40b785ad1c7d05be0ed81b1047a3e0c7bf83e71f1e04240e287510dc60f645c7883b068607c45f1868b1f1219743e740a983b60e4c19680a903ae04640b7913323ee073a0b7c1db065a02a48fa93e903ae00b47d981c5183648449e3955f023208f47c180270d4a047c345816f0b962bb43498af083af08f47c18abd1f62149471f416f97e6502c7c481bf05223ad2054c32d05ee02a489991f7194102a60ed832d05ee05bc1458f7f1f4a075c0d483d91c0a040c08f82b11d6a02a43bf87b90b5a082a0b7c03b21763814020803d1f060aac75a40fd83b607141c9910715e62c6c0f080a102de0cb407e82311f060ab49ab416f83b6441c1c980a1038a078458985ad163258ec49480f3163e2c843488fb281fb076c883839301423dfc0e281e1051605bc58d81a9065a4d5c1588eb5039e03f405491f70efa38143b886551551078611e80c11f0605b400f8a4482df076c88380df02de078411e80c11f05078607180df01c207148838b1327d21d440f941dba7d2071401381ab0ea2441c0af8b1303b608f40f080e101be038c0f9cec10b5a2c645c7892901062b320f0c1db1da6009c0ad925f234a1a920edc1ab004e4fa40e28751220e076c55e883b03e60784b1d892903ea0cb417a8fa10a7907d60d89107004e056c1c983e7037244cc05b8a5302aa1a920f9c751157a2e3c1c9910701c2046408983f5039624a404141db8356009c0af9107038a076a0f0c15f02b603047178fcd23ee05cc0f0414f829e3ad20edc57716f1071600281c503b61bec9f9863283cb04fcacc9133039d078611e8f191e82077e0af80c083b71d4438741d58726074e8998936838b0e4c3a893348357009c5b581c503563af45bf8aff028a441c58b87510dc6241c59590d70fd63acc8bb8ae704a6409c5c141c5a23a2daa0e1cc6d1d1a) (ReplayFast.packedGroup 6 0xe4c07883b1032e03240e481cb21ea4eec70b40938de64afa048ccf5061d023e13e860501360784abb40598e4613a46e79688801b003403681b10cba003404786530c9e24fc302809112c2024c71680cf024a252c04b891f00b2024c048808f114206c4a2e868d1a76245a049c091001a025c48f80590c9e24fc329808f114206c44ad8e5b1fbe53044f94091801a025c48f8059111e193c49f8653102606c4178956507ba0e6404889f31cd206aa048c00d012e247c0488095052e1f74097891a811f023c49080590ff206c4006809701261bb4aef824712961f8c327893e8127259c04a8093265208b40068e2d0ca6261a047c08f0126025404b800d0dce0db402c80cd90261aec8d9408f80b2025c4bf88a128ba204c35d956480b30034036808f045a06cc02c80cd037a2a12066c1b1012e0f640f188da80b3200404b809300b203340e08968819b023c11680cd10023eac4c9408f811e442c02c8971297e2602047c0cd036606c404b83d9011e047447a8206823b033404788010b6204a2047c1b3011e0472066c1b3019a06cc40081b1012e0f6454285b1029106ce3ed8097012202540d9892f045a003471685b1037d06ce14b910b001a253ca5f806d12a106ae4f387d513c104760d885df10020034329811c829323d4094c9911f5625b2066c1b1012e0f6425d85df019a04a405e8e6f072a06940a492ca819b200404b8093012a25a49a680cc811f180c11b8239036217fc372808f0bbe06ac64f88770c6e06cc835937b19a506fe49781bf0fb6024404a81c51eee246a0e2c955129e20040d88fab0b66254c09388e8837f1f6c04b8091012a0a5c4ad41bd8362025c1ec88f4836303bc0064097801a016404b86ed0dd6261204bc00d124a194c04b8093012a1c2449c891b1c5a1b940d8822d265224bc4908579071638cc49a41b1801a19fc077412990023eac094411d92ee3eac4cc4097911e2004492800d00b2194c08e8097036209a40de41ab9002024c04a81ab12ce2f144b441bd8e9a0a2c4b0839113de25dc7d58999076609f405541b1911e047404b800d0ca622348448801011e06c44c389ef13e61bb40e2899904fa06fc0de8399183e074c05e89e70b5a27120dec72d261e06f20e2c093012a0dc20dfc90b0b6627520dec68d2d4224fa0d5c8011f5606aa0d8c11d014a001204bc391001a194c4378097012a19940a889f31d921d4c4f585ad139a180c2d78912825316cc479411d801a194c08e895b12a238b4447910b045a52fc4a7411d801a194c44787db0122025414c822d1c5a24e202cc06d001b0474094800d00b216cc4ab4129801a024404a82f1052e1f7c40b83e103f622f2006c00d11c903360a8897c80b3016400680cd02a2244a066c15100b216cc4ef405980b207cc066800d0251016606685af019a016400681bd0bbe06c20dec00d019a23cc0de8905100e13ba08ec00d03e60472066c00d03e6033408ec8f70b6626a2066c0590d060334006811d071a177ca3289c30b6a242208ec00d023a06ae47985b31325047608e800d11ca0e7c3b285b311a504760498095269a201c45485e9127e0164006897511da1bc42da836d19f225b202cc11d00b206aa0dec00d03e6024c04a88f3269a23da02cc097012a19944398807001a024c02c934d037a23ca02cc1f300b106f604b80950cca21cc40387b1012602449a68969004e07ec0de41ab801a243c2d989d8823b003408e81ab037e243c2da89c8837f003404b80950cca21cc3d881bf0b6a23920dfc00d0126024447d88cf03f6246c0dec141037906ae08e81f3134e07cc00685b511ed04a62d788f6823b03341c68689023903360d5800d82521f64436917703e600344d780050126025c04a801713fe4d344ce866513f6068c06689ca82530034094896303e64d2c4d74129800a00340f98093012202540948017033e23d44ff89fb037e3aec5598aa50d223b1a0dfc00d025207cc47a89fb037e21c44528005002e27fc0d48d01135e023c05b80b104f216dc2e185c7210203dc4c582750bad06fe00681a91a02001404b8095264a27c437286870cca49444ff4129801a06a4680800503e626bc0478097012226740e2880510e2005c4ff839f0252272c05e860313e24c944fd84bb085a3bf41e98ab282530034066c5b113b500360068004818f137c9a84059931e3eac4b5400d8dc606a40f980c7001a03340498097012a174c3a78129072a09aca3281e5055207d47e281bf1e963f4c0fc81d7207617d422f818100b2082472787b7092e1e4c3e2903283eb58ec371874f04d6529c1ca9465055239b4049809514a607d42ce96290b8e05ac7ba8fc3012a024c7e0801703fe557c2c786ad1f923f2c2ad8c8d0b6227020ffc093012a596c7e3941708c2383446689b302fa26ec7e441f58e9e17c42f9858f2cb50796371874f2c7609ac7368091012a07945348e19294e35d400b819f0b3a3b9c8608eb10aba26ac4f0899713ca278c1cf869114ed07963a781f50e9e17c4048809703ca2acc1ca9465054e0a84776828b0ba606a40ff8efd0fce3b420ffc6e30b360b8c9b8837d0dfa08a20f2c39503ca072a0fcc74f03e907960cf80170332167c2ce9337218258ec371874f04d6005c55292f11cda0794a5881f58b1e082a0f2d4a7012253ac2618413294224fc0f281f503f2)) (q (ReplayFast.packedGroup 6 0x3041cc80aa81831b943718cad0ca6059c1d28bb0817f1b8c57740bb8006033c6928d21051a348a056c48f0dca1b3c36686e30159028624786e50d9e1b3437180a1015b1904b3640a18bca123c04e8025003a000c37286d30e421c64371871f19460ba41fa80990142373402282c10572044c11080971c49028628786d12322058c93f409d8dca1b3c36686e303fd0256368850b0a1e1682040cea31e8d0136001810501f63492017c02f1a260134685401d813a0072021cb750b6607d200ec0950dca1b3c366801d0102010c04c864723b602ec6994043812a007404086e50d9e1b3402180a11a09020600186e50d9e1b3438c86e32cda02043239145018a0d8a050d1db0c8e0262021c6e300860d7a04cc6e5037d010e0ad802702ea05e469a804302a50146313966c808701b401286e50d9e1b3436986e323b64694028864706aa04b40998b97124e144493682eb079603da00ec0ad003a025400186e50dc6123c68d8d8b1b42041498487750fd2010c6a091db234a01446bc812b05160b1c6a582f307b20d8419088871aad010e021845f0dca1b8cb3680810c4e02646a58175004d02660018d8b0e4202ec0508d7906420262056c027017e02b468281811a1102fe37281b5004e06140c18d348177000c37287210e3e086419b96371bba08f2056c6e50369007600c801d0dca143465490ce812b02546c8809d80c2000c37287210e3e08f4654930b0876139409040958dca08f404a8d0e81330b1c71495ee812b000c6c0828b0dca1b8c984876f0ef6025404c806d17222dd420e85b316ce220c54880bd1a4d026637186e51bee0014298809917222dd420e8b668133000c6c086bb1b2e1b8c372966d0da61c840a880ef1dca1a8c6fa908d021e363a04ace3b0007000c005402f808601046b0401d803a22d468a401d88ca11cc689400b8dca1b8c6fb40038006007404e802f01324a4c79040038016000c05686e50d9e1c7c07795a101ee0304b3540878dc60822005c0030dc646ac10481e88007002c8d58027015a1c8438c81f3010e000c1f981ed0381021e37286e316ea009c9af81452cda46ac36987210e320d7c1f380bf2d46021c03c815303c202540fc90d70fe6211c05d8d431a1205f408a40bb8dc6009c0a281f921ae1fcc42386e50176341c0c2811597222e043098e7881771b8c01386d102f605e468d85c10b29021e37286e316ea009c9af81450e4234d4699817b1d0e350444990bb0b7e4b9449b8595010e02ec69e8d3f09a6079205fc6d103ce07bc2d1400b8dc602b437280bf29ae002c07b966d018302b438c86e308a6531c28885671bf102fe05680bf001603dc37180270e3203042b1883b0751002e36786cd0dc603d416d82f500160d8c0e240c18dc6009c05686e50e4203dc06091a91da6497c8d28c9102d6074c50881d681831b9438c86e31ad259b42ca84530ace531a05fc1f3015b1b8c372871901be038c08a81190d52081c17b81e3015a009ca6b8d4d1a1607640bf91d51a6d02b637186e502a2082c05f80ad2672223c885935f00da53440a289950181082e3718d5d041301b41af4207822a037c01386e306c6354448c817f038247544a441ff8c8e59b20fcc6e3166507a639087190da20fcc0f881e90b4507d63718a9083e71b9436786cd0dc647d490882fd001659b20f2c6e316cd078e3728ecd1d3608f20f0c6e503c2341c6848d0b23b63a1a0f0c6e503b2350c6a6817523b634d20ecc6e502fe05e469981b51a8907060e08d4683af34140bc8d3483a71b9437180811a65071636786cd0da61c8438c86e30e3e0b7416c95a105be0d341c0874313f21a3c6cd41c19a1e05e46a841bf8dc659b20ded4d71a6d06de37883a521f506ce2d98b3a83630bc4add40d19bce03420d5c6f3074a229c7b44169862609fa094cbb105e23122084c9bf0031032676e80c91c723ba2034c02700d20062068d45d210214241d0830710321fd43b483dd07be52fc871810903b204a2034c13d0cc2121423580d11bc900360068068829300348fc4129801a22aa07cc0f915e1049617382db07e10476343827281d703ac00340f1aaba001206ec38f28c9033e0678291052635f2067cd59051e356a064cedd0f3e0a447fa409b8816104c3254051909e4692001c00322660e441d584fd180a0b02001c029029644cc04d82f721b603242df90bb00a24d7c00180cf028a03c49b08158819f3cf47a9861317223b54298800480070e4401280cf07e6037479e8f5300063d5c30986b909a63d6c5b08bb907de4bfc5c240dd8296051406e80f19daa2dd206ec68920560562067c25b1fe22a1204dc025019e44cc1c883f907e230141608e3b036e0af43a6810d00a6038406f811701364bdc8c5827d07ae30841a88451182d033e01483912cda1a1c06483f9036e1d3408b8c930135032617b90db0b7e512a014c39121ca1d4496d93fb000e51c436a856307f20fcc17b83990052033c43d90db2d2a009c7cd864d0191033e8f396950c6500a61c8875128e2001c3af80290b1e3acc01381691cda0372014c3910ea251c43af83f307320fe4003856327f6439401480c9004d00a67b580010c56009c326886300523e6a064cb1d17322df45c3815f191216e4364872e8137026c838904481371ae470040298d5a49b417580291831025e2878e72812b) (q (ReplayFast.packedGroup 6 0x16e37983a5195e06dc8c9872d179a0c9a029c38f28a1013629180188087106c00c40418006222201fc653007a322c55d8be9221e2cea01ec03d02a23b9201ec64f07420c84077865d0ca61bb4382803f008200f48408201113a228445188010ff659b40fe8b8505161a0c026969f008641f464381a7165d0136131827d18de2cba01ec0ef0ca6010401f803d275a16dc5c283a10d7632b4021c7051bee158c2f78531150900f61d086ed102254bc01e40418dda516c031868d007b00fc32985b7007900fe3298a8c807b16d472c8b60805f0c6c015c7eb221642244098e930e59007674086bb21fd003e327800f10fa54444ac87fb0d764422007d2832cde201c35d88a90771002eb1b969e8007003c37287210e3e000c029823d2616086c6fe4003800604fc00e800b0dc6284400786e3226632841b14003801e1c8403c871f00061c8401582c1003a1b9437181bc805744cc007401d810e002e0018d8100161afc6c9400b801e1b9436786cd0dc6002c24881ff001e002c24b8d9109363654086806b1ab9003e01e800f00061b9437180990c4e00740158d0d1afa35bcb5c916b227e1db465c80030dca4b7c03d8d5b007600fc76981551a7100ae371801d0132189c01e800f00061b94390871f009a08f4769828b1bba0084107802f2d721afc6bb82c72d5e460c89f87e50eda0bcc1ec8cb900f600fc0aa8948803b01048e1800f04364c2c030805d00761b9411e828b0056007438f84f30dca1afc6978d9f1a7e106422f81bb01a900ae0018d891a1a34946c1802b0495010604c8627007a003c00186e50d9e1b3439086e30e3e01346c48d0d1ab635bc02082110c8e010c14582c11bee32e4608823508a21db43298613227e2dd45c08d83049a016c24580d70876362c262856513190136007801d007a003c02686bf1aed013604c86e3009a010431386e52d6244fc3b68cb92bdd013600786bf1acd010e04c8627007a003c00186e50d9e1b3437186430c8e32e402186bf1a3235dc6b396b905aa5ac2021c6e30dca37dc001871f1ab6535c0a888610ca62a94275804d0916362a01ec6e50dc659b4001803d1a1a003c6c4848500321ae46c6863d09460204371800306be0d8c2ca806d06622b0402140818006360401ec627001e00bc35d86bf1b6a18f46d384730032127c01e8061133d00f600196b90dca1c84371871f1ace010487b8daf12ca34bc16082931996535a017c00f003b1afc68c400f803a003c01e802f1a3602ec026402f801e00f400e8003005e362c6ad8d8300d7184c026c6e50dc62502017c00b007a0074017845f0dca1b8c082807b0eda44fc026806b2cda189c1b385311daa2e445ba8b67083a3584b588d7280d70134005845f003a00f4017810500f61dd4435800f0dca026431396110d7635b46d1861314d6196a028c64d03290136005845f003a00f4017810500f61db489f800f094235a40268db100a2020435d8db716a6394432e806b1afd0206b0886bb1b6d014600e800f1ad21b943718d792cda189cb58404d803a003c6b4803d1b42184c005845f005e041403d876f103e0ffc2668420807b003c01e8051009a36c2028c96509b602ac542404d8016003c01e8d1b0006362c00e8d69008212240288da8807b002c2448003012a020401e80bf0206353a01ec721003a00f40058489001e5a940d481130dca02b491b8081012a0274050845f004a013402095ef00a21dcc3dc9509012e36acafd8d52812f025c0e4404d8912358c028803f2a1234da01ec0ad0102025400e800b0912013405f80c11ac6348401e80508183117c02095ef0ede1dec0288d2b247a06a454240518dca1b8c0288a42817f007400186e50dc636146ad804100a243da056c081012a00740058489013a028422f800f004a000c37286e3098a14c429584e51c4601340e880ad1b0a356c02090f70c9a1752056c04d015a358c69084ff007a0524521865f05960b2431385571ada357c9448d6a815b0104af7876d0ede206c3bd8f471a56290c27f84010c4e18a425695e51a61020604a800b08be007400180ad098a136c2728d651b0e020469640ad812a00740058489013a028422f800f004a000c37280ad02265a944b2805b035236946b28d8708760104af783fb0eda1dcc41287b9027636cc288853f01ee174c0e8924b1aa902b604a801d0016117c542804d000606a40558d651b0e34b496f91b9247902ae3728721080a506c0e740958016122404e80a10dca1c8404a8d17080a259426d941b039e2a12050c6cf0d9a0ba43208098812b02840018d0d0016003c2448095004a1c6405581132d4a482c29f80f703520a2c2e98d090be21f9c0f88d108157028400584891a2a007468580031a1a117c37286e31a062a140d4923d0efa459c02896568143002c2448d15080213fc04a801d1a16000c686809d08be13142728d031e8e1df43bc916710364dd4b2b84ad1a3a189c32e82e90d61003e37286e31bee007400187210e3e1b44247809d014202b42888099001e0b0415c811301562a942d040bb9a16184c68940ab8d9a1b4c39087190e8a37340c792f0801f123c04e80a101321b34368800f13ae50e42d0400f891e027405682e90a221a342b18025003a1c8438f8151254a02ac05d8113001e031c07b81990cd902ae39087190e3e02fc0368af1195a) (ReplayFast.packedGroup 6 0x3d607a8df0821f02fc0688004821706c41cf86c507d903eea6a936d26a902fe05f85b300d903be32a801881db0c540cd400980122e4206cc009172d035e0048cc8819b00245e540cb80121a3a05fc009152102e60048b9e814b0024599407b80122d9a03cc00915dd01de0048b0880e300245a2406d80122dd202dc0091735011eaca80f6807b00246208691188500be342842901950076b1b825d13124c62004c0470011006e05f8a7a801f0e3c33190de801301b4004800f00360074002839302a21c143a98c02803b0074038814d150900763298705005d006e004801b000a029403c801c803701ac004400f8012194c00d803d035200b40078b84807b006c004807b0009007632985708037002432987050036001400e802f805e2c0a00ec38b1bde2a1200dc009000a194c382801b003a00be58d8b6f069e052a00ec8bf01dd006e3298b03117e5502007c00f28de03ba007c009014a2a2a004c00f007a006c077800f0cfe00241ca860328de38b411680050176136477982631c1e0074579879b16190076327865d003a2bd402d80b902c10076373802b297d0026007800914f629f409788a302a22a4c09186bb28b9002600d800f01de1c141ad81511e2a1b9c0048af300ee2c3451e801c80130a2c32e864f005e2c14004800110fa016c6238dc080b71a34066805a805f0e84183812f005e2054750401b81ae006c0078bb515ae054406c870702462dda06cc30701b22bc453c83a1028e00ba06cc2f1024642d206bc01b03662a0200dc00f003600f657b8b0f167638b41168a4b0fd9006e007801b162a193c58e8071286e55ea007c0ef0ca61c145818b85163601141838653168200f4376865d05160e54001874b17260e84b35802b001e181418c8b2f045a09f434182b901b20afa05fd0d714fd028e1c980fa80e70bbca74403f8642304c2be401b81de197401f83a10c9e006c039818b017244442db85a30db61974051868d019a0e8432780b9222216dc00282cd0ac602fa066c6bb2cdd02fe13186770e3617c205cc6ed1142228c45488010ff62064a7a81a681470c2c1d0864f0dda1cb40d88959114221f4986401b81de0544002803f00361bb432980250cb200645938a5d097602e429889b11d2e06942c38129021616a2039c09323262004066401b86420e3c018819f1936006c2e38e9d0ed5006e1c7801a807f00140a880ef0dda00fc0d188f519362f1c096881511221c243298be1025e2ff201fc653064203bc01f807302a2383a039c00502a21bb452e8f1d19a203b440188910e1215a40398be0807f054462f85b118ae194c25d8c670c0612d4305803e805f1b9c017405980321c8c4628059068a3a3c29a87bd01460b742964099a8e2001c00c86850e4601643de80a309ce073c08d947b02aa49f401080d70d6e04d2035c005005b02940ea806b15820264016803b1d1e231405f850f021d02fe04c85c3017d02064628080821f14dc04040bf80d6235c56088c5029e01ac016803b1e550266016806b00762b0474788c52bae14dc2978081829e0d7a035c02d05ee0bd41c980990562072c4628199196a22142cd95d68077163c003402d872600b46fb803b05624d5a01dcac11bee0e4c3de8019010210cc051802d00760d5c00b80b100d602fc5688c1880773a3c1588098805b020420c88c501021d4c1c981cb152a046c6fb800702d63284a3d8f930f7a006421980a30bca005c0aa803b0042043c14581a907b204ec1ab8c73005a06e4560402d805a191409a413b9fb229bc83289c7088504ce34883dd28b2204c40b86c310de1d9c102412d85e2067c1c783dd073219b417c412780f20012090c5471705045600b8b6881471d3c2f9845f022a028c945947b0242009a08ac45f239600d408a4121827a05c424284771c3501fe391807e823305644a14115a516028a001c00302c9043e00187f6821b000c207410580063a6207dc00324a5035e00184dc81ab000c30b40d180060d0a067c0031b39031e001880e8183000c48340bf80060b8205dc00324a102b600196968157000c13540a180064f4204ec003265d026600190d0812f000c392409580061b82048c35f1f31021e72a8fd502f23e2a031c5f921ae1fc43ef822f0121016e69d8af4807f38b400c865702a2016c00c833d00c6302402d8019067a018c5ec805b00320cf40318151010e225440c803f012a55941788ba4812b016c00c833d00c62fa201fc05b00320cf40318be900b600fc00c833d02a2021c44a8819111a4224077956528ba05bc840406382a2021c44687ef111e442c0778063012a1b9c04c8097185e0d2459d4099810e2254446908914920344527409782a2021c447910b1d1651ac60785b1024e309204ac1510129016e00c935d0ca6054402d8095987e29d41a78cdc80b7000c329833d02a2021c447910b00c60e4c02d8a610b62296c002875324a603ba02dc653067a194c0a88087111e442c03181a9111a1fbc8448801000a174c04a8c2f060e420c02d813f28aa316a04ac6e702a2194c043888f22163a2ca3585b1181e30940d180ee80c723fc0318995078d021e99c89f680b3000c02c83428103000c3a9826a80f72a1403cc003212501ae001957480c72fdc4ca8c2e80171d4c00240098cfe0024005403380663f5a030c0271de6063202ec6510031)))) (q (q (ReplayFast.packedGroup 6 0x4fec00183930ea20fe4908805900c6306c0094059800603ac00180590385019eac080030ea22b5c1c98063266a014a02cc00307260164a32406381d6000a017c06300061a14a389495005e0c42031c00328e2019a02dcddf02763d52029c0ef1605013e00180070e16158c1ab8a8714fa2a2c53d8307002e55745498a890de6057c2a394530f4621340c4812d0ac101160978129028e39da009c45b0211002e00186fb06e62024b0f4009802609645cc400380ee02fc004806b00050026029800b009e016c0018079014a01ec08780630d0a002201bc0110009002e001807b0016028a001c0bf00f601c402285ff006e1a040a880030976182c30f4045808a00de01b8077017a3f741b74071806e016c03880770c0602f41848009000a10fc4e88beb01dd01c602d803702a201c405c80790d22042a01bc0a50007000c01b40398bfe4c4c25d80f5209e19ec13d8087011a59342a58038811b15340d085a119de02d46e34087992e169c2a680388107020c730813b20bd020e0a481351cc501a60348f5280eb1cb4360839901fd01b60bd8fda80a700dc001807a80a3037c0cb940a8007000c3409540805f1ff40174047871e04cc1cc93a0807b0bc41c3838304c60e648424037833e00dc01e80db01ca039c074803101a2235201ec38f012e00dc01e80d1008e05a464b80510a9a19b401c4051871e014464b81690006168c2d385e70976072c0e4866d2b66030c52f80392ad604ac067815680a31b6c36e8ea70b4d011e001838f008e1b6c36e86d50141011e01e838f0006011c2d386df21ba000c068861f0089011e01e804701a20e3c01b800300a2168ca7181cb0cda014c1c3808318fe038425b80c280a70e3c7d390ed096e2f8c63a405180065482023c38f0006170c2d18fe70dbe12fc25983871f4e072a01ec0370006550401e84bf1fce169c28e8d1e807b000caa08c97071e05a43368a5f18fe00e41c391e9198a120201bc38f0119000e0a88002805b0e3c0cf83848007067c1c781cb000600b4018838f016e02c401e85c3006e171c0234037800600b401880b7007a170c058838f03e200dc1df806d1b5900f68f485a30a96047a01bc003005a00c40298b7b00120e3c39a85c32a3a2b2c0f894a7077e104c07b935305ce1b64325805080072dec02980090006016c2fc819f010e023ca5a8c3901220e6401b8fe70b4e16dc2a286df10d24354131934100ee0c1c01e403781220e640cf808f00ea2b34a5a800300b6021c253809f294e47fc8918e9501b212f428a803723d21b5c36d811f287a192a048c08f0006016c0cf8087071e389c1c186df0b4e168c01b84a70b6e1bbc06c408f833e0e3c3aa809d011e02441c2408f8006067c043838f011e024615481ca811f0e6402d819f071e0e1c36f86d90dba0c342d385a3094e529c041907d22460b9c32580d88007067c1c7827d101a000c1c2809f097e076c3aa403780ea2b341c7808f296a169c2d194a723fe547428a80370c0e53242e8408781ae0304093875481070e3c1c3838503e24da2029c08700a600c4a37805b071e067c0418ec90b6e1d542e385c30cda072c05880f704ea03b41c38385023e1b7c36c8acb05ce169c253809b01b21bbc05c4053810e0e3c016819f010652d47648e4900a614542d386df0a9615341c1815d023e0fac05b81b880a7020c016819f00ea2b34724838f01ee02a474a80530dbe1b7418a8313070a19b415285a718a20a72046c0bb0009021e03b946f00b6180c1c7819f19ee3b2404185cd0b9e1cdc39987311c4e0e141c1826304ea1b7c18286dd01ee169c05884a7294e58a40e6969d053a04fc06c822d063a17ec3334083833e0e3c7f391e90b46027c36d84110d0e047c0ae8e4b0c45020622e9269006a008c226406d8a96169a034cddf027a3d5200ac0151ea6445c7aa812d028e377c7ab81170119005609481231eae59c47aa4011823204fc008802d0ea60e4c65085f30226034400a84e701860084011804f00760d5c29e927d18e61444322805d004e2dc40a28b04809f009c036814500ed004609f8393039232843a9801101c2044406283f9009e005c1ab8082809f0e4c3a9813f1942004408883f906be00b409f839303921d4c6508011022203141fc80d1016602bc46283350656166c04a819d020a3abc34540118b8604fc1c981c91942004402790c12266009c0409462809f0e4c6508753002a00ec1c9804f0bca1ef40e490c1118a2ee43a983570e1601a44c480ad05ce035436d810d2839004609f804f0bca0e4c0e4802d19421d4c1a283f521820bf416d82df22660044385803b00d3401c94b8068802300b43a9839307ea0bf409f81c903d648440a882df05b6328400883452182009c4b7859d01961b5433e80910e06021a048c393039207ac04840cb827e0e4c0e481eb07ea16740088091004e0d5436e86430cfa021e0658077010e0514066407b80f616c4036404f87261d4c07983f519422af41c981c901a24144027802721821a92079cca1157a044c3a9883b118a053c07988ae802b0fe404b8111056200520a6cf9702e63f6a0a5c59714161c4200cc441003105262308018828f11ac00c413d88ce006209dc46d003104d623c8018825f121400c412d88e60062094c4770031048e2328018823715fc00c40a9871602a2076c38f01d9) (q (ReplayFast.packedGroup 6 0x6c0498007005a054457389150a8e1bc40158add014a007c18490d7072e07dc10194530fd6204c450876100e64d5439682170d2e20f2015c0c72a81006e049801b0156006c0038025013e16c4033804e8037024c016801b00560104542402b9512333c595401b8126001c01686f1150a16cc020801b14fe0e7c0154007805a001c0188ae5165200fe67583c880630014014802d0062024401f800500760e5404c4007800a00a401680310122001c01f8003007500fe343803980c62dba019cb5b008e2dca003c30d0122027c05e8035000e000c1c7867f00020e641ee88131022442c437908906361b1c36280fb16e5001e00a80068063054461580390de200c4001803f186619fc019403f807e2eac1788039071e000c049865d00921a146118047033e54fa024c03901821a2a01fc03900ce00ce0268c2e80630284606839721ae098c3f5910b2112204c3969355261e0f243468c3318625a845d5402d82a2004a014c321003100060808000804b02dc000402380de0002003c0071535007e0388013004e007c56c4021818e32c200fcadd014e2b9200ec15116ed006602c8000802f0bc456c4015800202dc08c8027000a027c145803b0b66017400a8a8f0bfa2a14b638685101210c48c69494802b046c14585b3151a29ec47180431cae034a006c001070e0e14195805880030004058800480030154000400b986205145ed4001800a01f400080950126052a000c00b023201f40058153012a008c03e800b02a600047a880171e5e0254057845b1eaa3c4402d80691bbe518c0128103142e11142f28a671eb231542ae803716fa291c10e80190019000603e800b02a6025400b801511fa02141d080a90002050c046400b80fa025400b809300164b94a0b83ab0116447c27e80890f7a50442f981c71c82038404e8a3300420e3c2ce82811dea032401f80331469002e03e8095002e00a40168025003e00b4012800b00fa0254049814b003900b6014807d004e005c00985e5031a39ac03087290006218c7f3802d0a2219a48fd400b805201f404a80170016007e059812f1cbd002e0148017002601f404a803101fa4a1ca3d8a5f003e017c02b807f0106116428c851b0092002c20c90668053005c03c802880ff01f404a947b2a12433c0414079802e01e400180af00fa02540cf807e80fb025c002403f807e02b46144001800201f201fc001007d018600080608007037400140bd80021c1a05dc00102ed02e60838002816f000409b40b580023bc2059c0011de502c68398002815f000464a40ad8002304a054c0010e79029600092288147000442540a1800221d204fd55d000500c60008030813b0004ab5409b80024d4a04cd4650005025e38b8002812b163c00140938e9e000a048c6fd0005023e37d8002811b000459d408780022ce2040c001150101ee0008a9680f300041e7407780022d0a03ac00117a101c60008ade80db0004591406b80061bf407840679cda000a031c0032aba03ba026c00301de1934026405980020d62026d55f186100ee0038a868073001c558403780022cf2017c00115ed00a6001874f0be600041e7838f192a55ac0f88481005203b418981392a7500a600083cf071e1daa012c027000200947338fdb02fe40a47ab812b25224694973802923aa41647fd8ef7035246acb4590408053009473381531fb605fc7ab4025800a000c012858f282202240458f57003e037c0b5814c804b000c8378713004a3d5c881806d1f2d00960c08fda80272ddc00985ab1719004e707800100061d3c58580250052004c0138b77028a00bc5ce85b3152603040558b3515e203e414490d7045a1fc4a4a88710c7e2e62017c013210e000c009874f004a00a44a68e6d008200e2009cb0b00262e4a014c68500b100969f980028027009c5bb90b500062ddc0a280050e9e030459a90d70fe6004c4238043023604842aa40138006163c001874f018202ac0008003166a0c245a38dbb06321fac3f7874f1706257459086fd0e1d0046001874f0239001e57e8153004e001454280010006050459d81fb002e1d3c5bb8ccf1652010417d87071e5900060028037004e000c003802500760044000801706ae019c3a88b77162a2dac5ad86f3132a01343f887eb150a1d9c84487ef117e0f145b98013164d001e001803b0022001c00080170ba600941ab80670ac61d4401b9335005e1a141c58029004e30ec5bb8b1516e22ca40c38693035e024a01bc0030076009401ac0ef16dd009601b80050b5616cc013803501a2009202cc0ef172500d600185b1000a00ec01a804f0b6603bc04c8a8c809f03bc5b040358006001400380010b6616c42d5835700ce158c3a880290e461a1433f8115004e2a145ae8b1316ca151c37b83071d0a06ac34894530b6e2c9c43f88a12bae147c03a402981a2009c012c04f0001004e3488074800300dc001806b0026054c0318067004e01c403b803b00b20004012802900f218b43158f551eb624ec28d8035026205b479e808103be3c4203cca8f170e20b458e40778026054c031801480e351c4001405980c60162035c06b16d5008eadf92e5011602247a98f5701c6008c0a484571ea901ae00983a680c74fec0014059824a097a009c06b00061d441c983f307f20b741e880030ea20e4c1f983f900b2018c8908e750006) (ReplayFast.packedGroup 4 0xbc00b85b128b22bec34686930d222c140108b0680132bf400395ab012602ac08c40078012001c57e85b115f6001457e8093015606b2004c009001a0012004c009000e014a004c019000e00bc03580050126001c0a8801700262b6457e8aff002a16c457d800929c22c1c0328af48003000c1c7867f00010036012809e800f00140498007001a02342d885b3010e02ac040400d800a0064048809f000e023401b856b0a8e003c00680150b6601ea007c08d014602d4069400d800e02342d880050032024404f80370ad6151c049802d0012021ca70868500ee01c4036869121ae0c3c3f985f7108e394c30e400991a219fc84385ff269d001e0028007005a006c004802b0122007c04f85b101762d7457186f1007e2c9c001838f061a067c00695ed007a003c0118399045e51645b086930d2219fc05c8b948057002400d8007005a00a40a8802b007e16c45d4402b878216c4605819f00060e3c028953f01350026004801f8036001c00a81908013006c0498007005a007c00c8091013e046c015803f02a2248c59586f100620c6c18f94bd0d8e08b45978ac90d0a39f42a691e9033a525459885b70b4e0024253940c80632cac2a3809f05e2024c0a887f10fe61d9c4238555082a010c597868514da3de48459407021a011400486c0803f))) (q (ReplayFast.packedGroup 2 0x64c01c4009800e00040a2801c8003001400c802d0012001c048809f0732014c08c802f073e2bd4008830d00010026014800502a2001c0048aff001a2e845ee8075010a2f545eb82f128b216c434686930d222f4c0058b070096023c658400d800e003c0a880130de20032007c01513a50036048809315fa) (q (ReplayFast.packedGroup 1 0x27c005800f017a00d4049808d15ca0034186800329c219fc019400d811a2ca4501830907da3a040ee8b728017006404880050126001c00081450076) (ReplayFast.packedGroup 0 0x4e001c0a88001028a00640488009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36100 : (runProg 6 (evenMask 217) (s36100,get4 s36100 0) p36100).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h52 h56 h64 h76 h80 h84 h90 h106 h107 h109 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s36100 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,Z7534,(R u1 Z3 1)⟩,⟨Z774,(R (R (R Z4733 u20 20) u76 76) u84 84),Z774,Z774⟩,⟨(R u1 Z1672 1),(R Z5397 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),Z6758,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z180,Z3829,Z7798,Z180⟩,⟨Z1070,(R (R Z4908 u20 20) u84 84),Z1070,Z1070⟩,⟨(R u52 Z1835 52),(R Z5610 u106 106),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u126 Z2806 126),Z6864,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4083 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5081 u20 20) u84 84) u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u7 Z1992 7),Z5871,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3057 121),Z7009,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z559,(R Z4331 u106 106),Z559,Z559⟩,⟨(R Z1495 u125 125),(R (R (R Z5163 u20 20) u84 84) u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2258,(R Z6494 u28 28),Z2258,Z2258⟩,⟨Z3378,Z7206,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3635,Z7600,(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1735,Z5452,Z1735,Z1735⟩,⟨(R Z2610 u116 116),(R Z6788 u80 80),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z247,Z3882,Z247,Z247⟩,⟨Z1106,(R Z4940 u90 90),Z1106,Z1106⟩,⟨(R Z1868 u116 116),(R Z5665 u106 106),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2863,Z6893,Z2863,Z2863⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4135 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,(R (R Z5101 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u56 Z2038 56),Z6046,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 Z3206 126),Z7059,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u109 Z638 109),Z4419,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1560,(R Z5193 u90 90),Z1560,Z1560⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z6614,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3430,Z7258,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,(R Z7692 u28 28),(R u1 Z38 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4797 u76 76) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1768,Z5504,Z1768,Z1768⟩,⟨(R Z2660 u116 116),Z6814,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z295,(R Z3983 u76 76),Z295,Z295⟩,⟨Z1128,(R Z4993 u107 107),Z1128,Z1128⟩,⟨(R u109 Z1914 109),(R Z5715 u106 106),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z6925,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨Z452,(R (R Z4172 u20 20) u84 84),Z452,Z452⟩,⟨Z1381,(R (R Z5121 u20 20) u84 84),Z1381,Z1381⟩,⟨(R Z2081 u120 120),Z6154,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3258 u125 125),Z7091,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z684,(R Z4519 u107 107),Z684,Z684⟩,⟨Z1591,Z5257,Z1591,Z1591⟩,⟨(R Z2427 u45 45),Z6717,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3495,Z7335,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R Z7742 u28 28),(R u65 Z71 65)⟩,⟨Z969,(R (R Z4862 u76 76) u106 106),Z969,Z969⟩,⟨Z1819,Z5566,Z1819,Z1819⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6840 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4035 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R (R Z5061 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1957,(R Z5782 u106 106),Z1957,Z1957⟩,⟨(R (R u121 Z2964 121) u125 125),Z6975,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z509,Z4239,Z509,Z509⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5142 u20 20) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2213,Z6370,Z2213,Z2213⟩,⟨Z3323,Z7140,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z722 7),(R Z4599 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5333 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2469 46),Z6739,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3545,(R (R Z7452 u28 28) u80 80),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3608,Z7577,(R u1 Z7 1)⟩,⟨Z780,(R Z4740 u76 76),Z780,Z780⟩,⟨(R u65 Z1695 65),(R Z5407 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),(R Z6764 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3840,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1075,(R (R (R Z4912 u20 20) u84 84) u107 107),Z1075,Z1075⟩,⟨Z1845,(R Z5618 u107 107),Z1845,Z1845⟩,⟨(R u126 Z2818 126),Z6871,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4095,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1997 7),(R Z5970 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7035,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z570 u28 28),Z4352,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1499 u125 125),(R (R Z5174 u20 20) u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2264,Z6514,Z2264,Z2264⟩,⟨Z3385,Z7234,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3645,(R Z7633 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1744,Z5463,Z1744,Z1744⟩,⟨(R u52 Z2619 52),Z6795,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨Z268,Z3886,Z268,Z268⟩,⟨Z1112,(R Z4951 u90 90),Z1112,Z1112⟩,⟨Z1874,(R Z5671 u106 106),Z1874,Z1874⟩,⟨Z2868,Z6897,Z2868,Z2868⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4142 u20 20) u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1365 u28 28),(R (R (R Z5105 u20 20) u84 84) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2052,Z6066,Z2052,Z2052⟩,⟨Z3231,(R Z7069 u80 80),Z3231,Z3231⟩⟩,⟨⟨Z652,(R Z4431 u106 106),Z652,Z652⟩,⟨Z1578,Z5211,Z1578,Z1578⟩,⟨(R (R u109 Z2347 109) u125 125),Z6638,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3445,Z7268,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,Z7698,(R u1 Z42 1)⟩,⟨Z935,(R Z4807 u76 76),Z935,Z935⟩,⟨Z1788,Z5515,Z1788,Z1788⟩,⟨(R Z2664 u116 116),(R Z6819 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z3999 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),(R Z5002 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u46 Z1926 46),Z5752,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u57 Z2947 57),(R Z6934 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z461,(R (R Z4184 u20 20) u84 84),Z461,Z461⟩,⟨Z1387,(R (R Z5127 u20 20) u84 84),Z1387,Z1387⟩,⟨(R u57 Z2099 57),Z6206,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3291 126),Z7103,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z4539,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1597,(R Z5270 u106 106),Z1597,Z1597⟩,⟨Z2435,(R Z6721 u28 28),Z2435,Z2435⟩,⟨Z3503,Z7339,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3795,(R Z7749 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1038,(R (R Z4869 u76 76) u107 107),Z1038,Z1038⟩,⟨Z1823,Z5586,Z1823,Z1823⟩,⟨Z2748,(R Z6844 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u71 Z326 71),Z4055,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),(R (R Z5066 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1969,(R Z5796 u107 107),Z1969,Z1969⟩,⟨(R u57 Z3020 57),(R Z6982 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z519,(R Z4259 u90 90),Z519,Z519⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5147 u20 20) u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2245,Z6386,Z2245,Z2245⟩,⟨Z3339,Z7152,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z745 71),Z4668,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1639,(R Z5346 u90 90),Z1639,Z1639⟩,⟨Z2488,Z6744,Z2488,Z2488⟩,⟨Z3550,(R Z7479 u80 80),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3614,(R Z7589 u28 28),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R Z4749 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),Z5429,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,Z6772,Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3860,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R (R Z4919 u20 20) u84 84),Z1082,Z1082⟩,⟨Z1851,Z5652,Z1851,Z1851⟩,⟨(R u56 Z2827 56),Z6885,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R u71 Z363 71),Z4115,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),(R (R Z5090 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2013 71),Z5994,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3119 u116 116),(R Z7043 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z621 u45 45),Z4379,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u126 Z1541 126),(R (R Z5181 u20 20) u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z6538 u28 28),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3413,(R Z7248 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,Z7655,(R u65 Z30 65)⟩,⟨Z884,(R (R (R Z4767 u20 20) u76 76) u84 84),Z884,Z884⟩,⟨Z1757,(R Z5468 u106 106),Z1757,Z1757⟩,⟨Z2632,Z6806,Z2632,Z2632⟩⟩,⟨⟨Z287,(R Z3939 u107 107),Z287,Z287⟩,⟨Z1118,(R Z4956 u106 106),Z1118,Z1118⟩,⟨(R Z1897 u45 45),Z5696,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R Z2874 u120 120),Z6905,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4154 u20 20) u84 84) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1372,(R (R Z5111 u20 20) u84 84),Z1372,Z1372⟩,⟨Z2067,Z6098,Z2067,Z2067⟩,⟨Z3243,(R Z7073 u80 80),Z3243,Z3243⟩⟩,⟨⟨Z657,Z4464,Z657,Z657⟩,⟨Z1582,Z5229,Z1582,Z1582⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6658,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3458,Z7283,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3725,Z7714,(R u65 Z63 65)⟩,⟨(R Z942 u20 20),(R (R Z4839 u76 76) u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1794,Z5525,Z1794,Z1794⟩,⟨(R u56 (R u52 Z2672 52) 56),Z6825,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4010 u76 76) u106 106),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1145 7),(R Z5015 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 Z1933 46),(R Z5768 u106 106),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u121 Z2952 121),(R Z6940 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4195,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1391,(R (R Z5132 u20 20) u84 84),Z1391,Z1391⟩,⟨Z2151,(R (R Z6310 u28 28) u80 80),Z2151,Z2151⟩,⟨(R u126 Z3303 126),(R Z7128 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z705,(R (R Z4556 u106 106) u107 107),Z705,Z705⟩,⟨Z1602,(R Z5314 u90 90),Z1602,Z1602⟩,⟨(R Z2452 u107 107),Z6727,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3519,(R Z7418 u80 80),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3806,(R Z7762 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1047,(R Z4887 u76 76),Z1047,Z1047⟩,⟨Z1827,Z5592,Z1827,Z1827⟩,⟨Z2761,Z6850,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z330 71),Z4064,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u56 Z1197 56),(R (R Z5072 u20 20) u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z1975 u110 110),Z5839,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3030 57),(R Z6993 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4275 u90 90) u106 106),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1473 u61 61),(R (R (R Z5152 u20 20) u84 84) u106 106),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2250,(R Z6410 u28 28),Z2250,Z2250⟩,⟨Z3353,Z7158,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z751 71),Z4687,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1653 u80 80),(R Z5356 u90 90),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2503 u80 80) u110 110),Z6750,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3568,(R Z7502 u28 28),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R Z7593 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1724,Z5443,Z1724,Z1724⟩,⟨Z2596,(R (R Z6783 u28 28) u80 80),Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3868,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4925,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1859,Z5657,Z1859,Z1859⟩,⟨Z2836,Z6889,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4124 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5095 u20 20) u84 84),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2021 71),Z6010,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3200 126),Z7049,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u109 Z629 109),Z4399,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1553,(R (R Z5186 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u109 Z2332 109),Z6570,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3424,(R Z7253 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3670,Z7672,(R u65 Z34 65)⟩,⟨Z909,(R (R Z4784 u76 76) u90 90),Z909,Z909⟩,⟨(R Z1762 u106 106),(R Z5479 u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2656,Z6810,Z2656,Z2656⟩⟩,⟨⟨Z291,(R Z3976 u76 76),Z291,Z291⟩,⟨Z1124,(R Z4982 u107 107),Z1124,Z1124⟩,⟨Z1903,Z5704,Z1903,Z1903⟩,⟨(R u56 (R u52 Z2884 52) 56),Z6919,(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4167 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1376,(R (R Z5116 u20 20) u84 84),Z1376,Z1376⟩,⟨(R Z2077 u120 120),Z6126,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3254,(R Z7078 u80 80),Z3254,Z3254⟩⟩,⟨⟨(R u46 Z667 46),(R Z4476 u106 106),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1586,(R Z5249 u107 107),Z1586,Z1586⟩,⟨Z2407,Z6713,Z2407,Z2407⟩,⟨Z3472,(R Z7298 u80 80),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3750,(R Z7736 u28 28),(R u65 Z67 65)⟩,⟨(R Z964 u84 84),(R (R Z4849 u76 76) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1815 u107 107),(R Z5544 u106 106),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u56 (R u52 Z2683 52) 56),Z6830,(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4022 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1947 u54 54),(R Z5775 u106 106),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u121 Z2957 121),(R Z6961 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4216 u106 106),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5137 u20 20) u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2196,Z6354,Z2196,Z2196⟩,⟨Z3318,(R Z7134 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z714 7),(R Z4575 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,(R Z5321 u90 90),Z1606,Z1606⟩,⟨Z2459,Z6735,Z2459,Z2459⟩,⟨Z3527,(R (R Z7445 u28 28) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z163,Z3823,Z7775,Z163⟩,⟨Z1054,(R (R Z4904 u20 20) u84 84),Z1054,Z1054⟩,⟨Z1831,(R Z5598 u106 106),Z1831,Z1831⟩,⟨(R Z2769 u125 125),Z6858,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z334,Z4076,Z334,Z334⟩,⟨(R Z1229 u84 84),(R (R (R Z5076 u20 20) u84 84) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u7 Z1984 7),Z5852,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3045 121),Z7001,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z551,(R Z4294 u90 90),Z551,Z551⟩,⟨Z1484,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1484,Z1484⟩,⟨Z2254,Z6434,Z2254,Z2254⟩,⟨Z3372,(R (R Z7192 u28 28) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z769,Z4708,Z769,Z769⟩,⟨(R Z1658 u80 80),(R (R Z5377 u90 90) u106 106),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u57 Z2512 57),(R Z6754 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3574,(R Z7522 u28 28),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,Z7535,(R u1 Z4 1)⟩,⟨Z775,(R Z4734 u76 76),Z775,Z775⟩,⟨(R u65 Z1689 65),(R Z5398 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),Z6759,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3830,Z7823,(R (R Z188 u76 76) u84 84)⟩,⟨Z1072,(R (R Z4909 u20 20) u84 84),Z1072,Z1072⟩,⟨Z1836,(R Z5611 u106 106),Z1836,Z1836⟩,⟨(R u126 Z2807 126),Z6865,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4084 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5082 u20 20) u84 84) u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u7 Z1993 7),Z5954,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3059 121),Z7018,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z561,(R Z4332 u106 106),Z561,Z561⟩,⟨(R Z1496 u125 125),(R (R (R Z5164 u20 20) u84 84) u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2259,Z6502,Z2259,Z2259⟩,⟨Z3380,Z7211,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3641,Z7613,(R u65 Z23 65)⟩,⟨(R u65 Z851 65),(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1736,(R Z5454 u106 106),Z1736,Z1736⟩,⟨Z2611,(R Z6789 u80 80),Z2611,Z2611⟩⟩,⟨⟨Z263,Z3883,Z263,Z263⟩,⟨Z1107,(R Z4946 u90 90),Z1107,Z1107⟩,⟨(R Z1869 u116 116),(R Z5666 u106 106),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2864,Z6894,Z2864,Z2864⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4136 u20 20) u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1358,(R (R Z5102 u20 20) u84 84),Z1358,Z1358⟩,⟨(R u56 Z2042 56),Z6054,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3208 126),Z7061,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u109 Z641 109),Z4423,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1564,(R (R Z5198 u90 90) u106 106),Z1564,Z1564⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z6626,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3433,Z7260,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,(R Z7693 u28 28),(R u1 Z39 1)⟩,⟨(R Z915 u90 90),(R (R Z4798 u76 76) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1770,Z5508,Z1770,Z1770⟩,⟨(R Z2661 u116 116),Z6815,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z296,(R (R Z3986 u76 76) u90 90),Z296,Z296⟩,⟨Z1129,Z4995,Z1129,Z1129⟩,⟨Z1920,(R Z5723 u107 107),Z1920,Z1920⟩,⟨(R u57 Z2939 57),Z6926,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z453,(R (R Z4176 u20 20) u84 84),Z453,Z453⟩,⟨Z1384,(R (R Z5123 u20 20) u84 84),Z1384,Z1384⟩,⟨(R Z2082 u120 120),(R Z6174 u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z3259 u125 125),(R Z7097 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z686,Z4527,Z686,Z686⟩,⟨Z1592,(R Z5258 u106 106),Z1592,Z1592⟩,⟨(R u109 Z2429 109),Z6718,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3498,Z7336,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3757,(R Z7743 u28 28),Z88⟩,⟨Z1023,(R (R Z4863 u76 76) u106 106),Z1023,Z1023⟩,⟨Z1820,Z5570,Z1820,Z1820⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6841 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4042 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),(R (R Z5062 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1962,(R Z5784 u106 106),Z1962,Z1962⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6976,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z514,Z4247,Z514,Z514⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5143 u20 20) u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2242,Z6374,Z2242,Z2242⟩,⟨Z3326,Z7141,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z723 7),(R Z4607 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1633,(R Z5340 u90 90),Z1633,Z1633⟩,⟨Z2472,Z6740,Z2472,Z2472⟩,⟨Z3546,(R Z7461 u80 80),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3609,(R Z7578 u28 28),(R u1 Z9 1)⟩,⟨Z782,(R (R Z4741 u76 76) u106 106),Z782,Z782⟩,⟨(R u65 Z1698 65),Z5420,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2550 121),Z6766,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3854,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1076,(R (R Z4914 u20 20) u84 84),Z1076,Z1076⟩,⟨Z1846,(R Z5619 u107 107),Z1846,Z1846⟩,⟨(R Z2821 u120 120),Z6874,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u7 Z343 7),Z4099,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5087 u20 20) u84 84) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2007 71),Z5974,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3107,Z7037,Z3107,Z3107⟩⟩,⟨⟨Z599,Z4363,Z599,Z599⟩,⟨(R u126 Z1530 126),(R (R Z5176 u20 20) u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2267,Z6518,Z2267,Z2267⟩,⟨Z3386,Z7237,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3647,(R Z7648 u28 28),(R u65 Z27 65)⟩,⟨Z859,(R (R (R Z4763 u20 20) u76 76) u84 84),Z859,Z859⟩,⟨Z1750,(R (R Z5464 u106 106) u107 107),Z1750,Z1750⟩,⟨(R u52 Z2620 52),Z6797,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨Z269,(R Z3895 u76 76),Z269,Z269⟩,⟨Z1114,Z4953,Z1114,Z1114⟩,⟨(R Z1893 u45 45),Z5689,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2869,Z6898,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4146 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1368,(R (R (R Z5106 u20 20) u84 84) u107 107),Z1368,Z1368⟩,⟨Z2057,Z6074,Z2057,Z2057⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7070 u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z653,(R Z4435 u107 107),Z653,Z653⟩,⟨Z1579,(R Z5212 u106 106),Z1579,Z1579⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6642,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3446,Z7273,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,Z7700,(R u1 Z44 1)⟩,⟨(R Z938 u20 20),(R (R Z4828 u76 76) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1789,Z5519,Z1789,Z1789⟩,⟨Z2665,Z6820,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z306 7),(R Z4002 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),Z5005,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1928,(R (R Z5754 u106 106) u107 107),Z1928,Z1928⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6936 u28 28) u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z462,(R (R Z4187 u20 20) u84 84),Z462,Z462⟩,⟨Z1388,(R (R (R Z5128 u20 20) u84 84) u106 106),Z1388,Z1388⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6218,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u126 Z3293 126),Z7112,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z4547,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1598,(R Z5275 u106 106),Z1598,Z1598⟩,⟨Z2437,Z6722,Z2437,Z2437⟩,⟨Z3505,Z7342,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3799,(R Z7753 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1041,(R (R Z4870 u76 76) u107 107),Z1041,Z1041⟩,⟨(R u52 Z1824 52),Z5587,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2755,(R Z6845 u28 28),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z327 71),(R Z4058 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),(R (R Z5067 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1971 u110 110),(R Z5800 u107 107),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z3021 57),Z6983,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4263 u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2246,Z6390,Z2246,Z2246⟩,⟨Z3341,Z7153,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z746 71),Z4671,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1641,(R Z5352 u90 90),Z1641,Z1641⟩,⟨Z2497,Z6745,Z2497,Z2497⟩,⟨Z3563,(R Z7491 u28 28),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3615,(R Z7590 u28 28),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),(R Z4750 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),Z5432,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2576 52),Z6773,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3861,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R (R Z4920 u20 20) u84 84),Z1088,Z1088⟩,⟨Z1853,(R Z5653 u106 106),Z1853,Z1853⟩,⟨(R u56 Z2830 56),(R Z6886 u80 80),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z364 71),Z4119,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1279 121),(R (R Z5091 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2016 71),Z5998,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3120,Z7044,Z3120,Z3120⟩⟩,⟨⟨(R Z625 u45 45),(R Z4383 u106 106),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u126 Z1542 126),(R (R Z5182 u20 20) u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z6550 u28 28),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3415,(R Z7249 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,Z7661,(R u65 Z31 65)⟩,⟨(R Z885 u20 20),(R (R Z4768 u76 76) u90 90),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1759 u106 106),(R Z5469 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2651,Z6807,Z2651,Z2651⟩⟩,⟨⟨Z288,Z3966,Z288,Z288⟩,⟨Z1119,Z4960,Z1119,Z1119⟩,⟨(R u109 Z1899 109),Z5698,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R Z2875 u120 120),Z6910,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4162 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1373,(R (R Z5113 u20 20) u84 84),Z1373,Z1373⟩,⟨Z2069,Z6102,Z2069,Z2069⟩,⟨Z3245,(R Z7075 u80 80),Z3245,Z3245⟩⟩,⟨⟨(R u46 Z661 46),Z4471,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1583,Z5235,Z1583,Z1583⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6670,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3469,Z7289,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3727,Z7723,(R u65 Z64 65)⟩,⟨Z943,(R (R Z4840 u76 76) u107 107),Z943,Z943⟩,⟨Z1797,Z5530,Z1797,Z1797⟩,⟨(R u56 (R u52 Z2677 52) 56),Z6826,(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4011 u76 76) u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),(R Z5016 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1937,(R Z5770 u106 106),Z1937,Z1937⟩,⟨(R u121 Z2953 121),(R Z6942 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4199,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1392,(R (R Z5133 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u46 Z2154 46),(R Z6322 u80 80),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 Z3306 126),(R Z7129 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4564 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1603,(R Z5316 u90 90),Z1603,Z1603⟩,⟨Z2454,Z6731,Z2454,Z2454⟩,⟨Z3521,(R Z7428 u80 80),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3809,Z7769,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1049,(R Z4892 u76 76),Z1049,Z1049⟩,⟨(R u52 Z1828 52),Z5593,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2764,Z6852,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z331 71),Z4067,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1203 u20 20),(R (R (R Z5073 u20 20) u84 84) u90 90),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z1976 u110 110),Z5841,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3031 57),(R Z6994 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z547,(R (R Z4276 u90 90) u106 106),Z547,Z547⟩,⟨Z1475,(R (R (R Z5153 u20 20) u84 84) u106 106),Z1475,Z1475⟩,⟨Z2251,Z6418,Z2251,Z2251⟩,⟨Z3355,Z7163,Z3355,Z3355⟩⟩,⟨⟨(R Z754 u80 80),Z4691,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1655 u80 80),(R Z5357 u90 90),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2504 u80 80) u110 110),Z6751,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3569,Z7503,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R Z7594 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1726,(R Z5444 u106 106),Z1726,Z1726⟩,⟨Z2605,(R Z6785 u80 80),Z2605,Z2605⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3875,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R Z4927 u106 106),Z1103,Z1103⟩,⟨Z1862,Z5659,Z1862,Z1862⟩,⟨Z2838,Z6890,Z2838,Z2838⟩⟩,⟨⟨(R Z386 u80 80),(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5096 u20 20) u84 84),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2022 71),Z6014,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3201 126),(R Z7053 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z631,Z4407,Z631,Z631⟩,⟨Z1554,(R (R Z5188 u20 20) u84 84),Z1554,Z1554⟩,⟨(R u109 Z2334 109),Z6598,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3425,(R Z7254 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z35,Z3671,Z7674,Z35⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4787 u76 76) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1763 u106 106),Z5488,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2657,Z6811,Z2657,Z2657⟩⟩,⟨⟨Z292,(R (R (R Z3978 u20 20) u76 76) u84 84),Z292,Z292⟩,⟨Z1125,Z4985,Z1125,Z1125⟩,⟨(R u109 Z1905 109),Z5707,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 (R u52 Z2885 52) 56),Z6920,(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4168 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1377,(R (R (R Z5117 u20 20) u84 84) u106 106),Z1377,Z1377⟩,⟨Z2078,(R Z6130 u28 28),Z2078,Z2078⟩,⟨Z3255,(R Z7081 u80 80),Z3255,Z3255⟩⟩,⟨⟨(R u46 Z670 46),Z4491,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1588,Z5251,Z1588,Z1588⟩,⟨(R Z2423 u45 45),Z6714,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3475,(R Z7300 u80 80),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3752,(R Z7737 u28 28),(R u65 Z68 65)⟩,⟨(R Z966 u84 84),(R Z4853 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1816 u107 107),(R Z5545 u106 106),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u52 (R Z2690 u20 20) 52),Z6832,(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4026 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),(R (R Z5058 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1951,(R Z5777 u106 106),Z1951,Z1951⟩,⟨(R u121 Z2961 121),Z6968,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z493,Z4231,Z493,Z493⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5138 u20 20) u84 84) u106 106),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2198,Z6358,Z2198,Z2198⟩,⟨Z3319,(R Z7136 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z716 7),(R Z4583 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,(R Z5322 u90 90),Z1614,Z1614⟩,⟨Z2461,Z6736,Z2461,Z2461⟩,⟨Z3528,(R (R Z7448 u28 28) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3824,Z7777,(R Z164 u20 20)⟩,⟨Z1056,(R (R (R Z4905 u20 20) u84 84) u90 90),Z1056,Z1056⟩,⟨(R u52 Z1832 52),Z5601,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R Z2770 u125 125),Z6859,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z4079,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5077 u20 20) u84 84) u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u7 Z1986 7),Z5855,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3046 121),Z7002,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z553,(R Z4307 u90 90),Z553,Z553⟩,⟨Z1485,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1485,Z1485⟩,⟨Z2255,Z6446,Z2255,Z2255⟩,⟨Z3373,(R Z7195 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z770,Z4715,Z770,Z770⟩,⟨Z1659,(R (R Z5380 u90 90) u106 106),Z1659,Z1659⟩,⟨(R u57 Z2518 57),Z6755,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3575,(R Z7526 u28 28),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3594,(R Z7568 u28 28),(R u1 Z5 1)⟩,⟨Z777,(R Z4736 u76 76),Z777,Z777⟩,⟨(R u65 Z1692 65),(R Z5401 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2544 121),Z6760,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R Z189 u76 76),Z3833,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1073,(R (R Z4910 u20 20) u84 84),Z1073,Z1073⟩,⟨(R u52 Z1837 52),(R Z5615 u106 106),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u126 Z2815 126),Z6866,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4087 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1235,Z1235⟩,⟨(R u7 Z1995 7),Z5958,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3071,Z7019,Z3071,Z3071⟩⟩,⟨⟨Z564,(R Z4335 u107 107),Z564,Z564⟩,⟨(R Z1497 u125 125),(R (R Z5172 u20 20) u84 84),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2261,Z6506,Z2261,Z2261⟩,⟨Z3382,(R Z7217 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3642,Z7614,(R u65 Z24 65)⟩,⟨(R u65 Z853 65),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1738,Z5458,Z1738,Z1738⟩,⟨(R Z2612 u116 116),Z6793,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z265,Z3884,Z265,Z265⟩,⟨Z1108,(R Z4947 u90 90),Z1108,Z1108⟩,⟨(R Z1870 u116 116),(R Z5668 u106 106),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2865,Z6895,Z2865,Z2865⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4139 u20 20) u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1363 u28 28),(R (R Z5103 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u56 Z2044 56),Z6058,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7064,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u109 Z644 109),Z4425,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1566,(R Z5202 u90 90),Z1566,Z1566⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6630,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3441,Z7261,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3696,(R Z7696 u28 28),(R u1 Z40 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4803 u76 76) u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1773,Z5510,Z1773,Z1773⟩,⟨(R Z2662 u116 116),Z6817,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z297,(R (R Z3988 u76 76) u90 90),Z297,Z297⟩,⟨(R u7 Z1132 7),Z4996,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1924,Z5736,Z1924,Z1924⟩,⟨(R u57 Z2941 57),Z6928,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z456,(R (R Z4182 u20 20) u84 84),Z456,Z456⟩,⟨Z1385,(R (R Z5125 u20 20) u84 84),Z1385,Z1385⟩,⟨Z2083,Z6178,Z2083,Z2083⟩,⟨(R Z3260 u125 125),Z7098,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z695,Z4531,Z695,Z695⟩,⟨Z1594,Z5261,Z1594,Z1594⟩,⟨(R u109 Z2430 109),Z6719,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3500,Z7337,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3763,(R Z7745 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,(R (R Z4866 u76 76) u106 106),Z1032,Z1032⟩,⟨(R u52 Z1821 52),Z5572,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6842 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4051 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5063 u20 20) u84 84) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1963,(R Z5785 u106 106),Z1963,Z1963⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6978,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z515,Z4248,Z515,Z515⟩,⟨Z1447,(R (R Z5144 u20 20) u84 84),Z1447,Z1447⟩,⟨Z2243,Z6378,Z2243,Z2243⟩,⟨Z3333,Z7144,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z725 7),(R Z4619 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1634,(R (R Z5342 u90 90) u106 106),Z1634,Z1634⟩,⟨Z2485,Z6741,Z2485,Z2485⟩,⟨Z3547,(R Z7469 u80 80),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3611,Z7579,(R u1 Z12 1)⟩,⟨Z783,(R Z4745 u76 76),Z783,Z783⟩,⟨(R u65 Z1700 65),(R Z5421 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2551 121),Z6767,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3858,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1077,(R (R Z4915 u20 20) u84 84),Z1077,Z1077⟩,⟨Z1848,Z5632,Z1848,Z1848⟩,⟨Z2825,Z6878,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z344 7),Z4104,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1274 121),(R (R Z5088 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2010 71),Z5986,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3116,(R Z7038 u80 80),Z3116,Z3116⟩⟩,⟨⟨Z602,Z4364,Z602,Z602⟩,⟨(R u126 Z1535 126),(R (R Z5177 u20 20) u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2268,Z6530,Z2268,Z2268⟩,⟨Z3388,Z7239,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,Z7652,(R u65 Z28 65)⟩,⟨Z864,(R (R (R Z4764 u20 20) u76 76) u84 84),Z864,Z864⟩,⟨Z1751,(R Z5466 u106 106),Z1751,Z1751⟩,⟨(R u52 Z2623 52),Z6799,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z270,Z3898,Z270,Z270⟩,⟨Z1115,Z4954,Z1115,Z1115⟩,⟨Z1894,Z5692,Z1894,Z1894⟩,⟨(R Z2872 u120 120),Z6900,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4150 u20 20) u84 84) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1369,(R (R Z5108 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2058,Z6078,Z2058,Z2058⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7071 u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z654,Z4452,Z654,Z654⟩,⟨Z1580,Z5216,Z1580,Z1580⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6650,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3447,Z7274,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,Z7701,(R u1 Z45 1)⟩,⟨(R Z940 u20 20),(R (R Z4829 u76 76) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1790,Z5521,Z1790,Z1790⟩,⟨(R u56 (R u52 Z2667 52) 56),Z6822,(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4003 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),Z5006,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u46 Z1929 46),(R (R Z5755 u106 106) u107 107),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u121 Z2949 121),(R Z6937 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z464,(R (R Z4188 u20 20) u84 84),Z464,Z464⟩,⟨Z1389,(R (R (R Z5129 u20 20) u84 84) u107 107),Z1389,Z1389⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6294 u80 80),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u126 Z3294 126),Z7119,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z703 u110 110),Z4551,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1600,(R Z5276 u106 106),Z1600,Z1600⟩,⟨(R u109 Z2441 109),Z6724,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3506,(R Z7407 u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3801,(R Z7754 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,(R (R Z4874 u76 76) u107 107),Z1044,Z1044⟩,⟨Z1825,(R Z5589 u107 107),Z1825,Z1825⟩,⟨Z2757,(R Z6847 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z328 71),(R Z4059 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,(R (R Z5068 u20 20) u84 84),Z1182,Z1182⟩,⟨(R Z1972 u110 110),(R Z5806 u107 107),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z3022 57),Z6986,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4271 u90 90),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5150 u20 20) u84 84) u106 106),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2248,Z6398,Z2248,Z2248⟩,⟨Z3351,Z7154,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z748 71),Z4676,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1643,(R (R Z5353 u90 90) u106 106),Z1643,Z1643⟩,⟨(R Z2501 u110 110),Z6748,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3564,Z7492,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3616,(R Z7591 u28 28),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,(R Z5433 u106 106),Z1712,Z1712⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6780 u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3864,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4921 u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1855,(R Z5654 u107 107),Z1855,Z1855⟩,⟨(R u56 Z2832 56),Z6887,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4121 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5092 u20 20) u84 84) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2018 71),Z6002,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3121 u116 116),Z7046,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z626,(R Z4384 u106 106),Z626,Z626⟩,⟨(R u126 Z1546 126),(R (R Z5183 u20 20) u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z6554 u28 28),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3420,(R Z7250 u28 28),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,Z7663,(R u65 Z32 65)⟩,⟨(R Z887 u20 20),(R Z4773 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1760 u106 106),(R Z5471 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2652,(R Z6808 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z289,(R Z3974 u76 76),Z289,Z289⟩,⟨Z1121,Z4979,Z1121,Z1121⟩,⟨Z1900,Z5700,Z1900,Z1900⟩,⟨(R Z2876 u120 120),Z6913,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4163 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1374,(R (R Z5114 u20 20) u84 84),Z1374,Z1374⟩,⟨Z2071,(R Z6110 u80 80),Z2071,Z2071⟩,⟨Z3246,(R Z7076 u80 80),Z3246,Z3246⟩⟩,⟨⟨Z663,(R Z4473 u106 106),Z663,Z663⟩,⟨Z1584,Z5247,Z1584,Z1584⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6686,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3470,(R Z7295 u80 80),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3729,(R Z7733 u28 28),(R u65 Z65 65)⟩,⟨Z958,(R Z4843 u76 76),Z958,Z958⟩,⟨(R Z1813 u107 107),Z5536,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u56 (R u52 Z2678 52) 56),Z6828,(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4012 u76 76) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R Z5019 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 Z1939 46),(R Z5772 u106 106),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z2955 121),(R Z6949 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4211,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1393,(R (R Z5134 u20 20) u84 84),Z1393,Z1393⟩,⟨(R Z2160 u58 58),(R Z6326 u80 80),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R Z3315 u120 120),(R Z7130 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4567 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1604,(R (R Z5317 u90 90) u106 106),Z1604,Z1604⟩,⟨(R u46 Z2455 46),Z6732,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3522,(R Z7433 u80 80),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z141,Z3821,Z7771,Z141⟩,⟨Z1051,(R Z4893 u76 76),Z1051,Z1051⟩,⟨Z1829,Z5594,Z1829,Z1829⟩,⟨(R Z2766 u125 125),Z6855,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4068,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1210,(R (R (R Z5074 u20 20) u84 84) u90 90),Z1210,Z1210⟩,⟨Z1977,Z5842,Z1977,Z1977⟩,⟨(R u57 Z3032 57),(R Z6995 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z548,(R (R Z4279 u90 90) u107 107),Z548,Z548⟩,⟨Z1476,(R (R (R Z5155 u20 20) u84 84) u106 106),Z1476,Z1476⟩,⟨Z2252,Z6422,Z2252,Z2252⟩,⟨Z3357,Z7176,Z3357,Z3357⟩⟩,⟨⟨Z761,Z4696,Z761,Z761⟩,⟨(R Z1656 u80 80),(R (R Z5363 u90 90) u106 106),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2506 u80 80) u110 110),Z6752,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3570,(R Z7512 u28 28),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R Z7596 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1729,(R Z5445 u107 107),Z1729,Z1729⟩,⟨(R Z2607 u116 116),(R Z6786 u80 80),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3880,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1104,(R Z4937 u90 90),Z1104,Z1104⟩,⟨(R Z1865 u116 116),Z5662,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2851,(R Z6891 u28 28),Z2851,Z2851⟩⟩,⟨⟨Z387,(R (R (R Z4128 u20 20) u84 84) u90 90),Z387,Z387⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5097 u20 20) u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u71 Z2023 71),Z6026,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3203 126),Z7056,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u109 Z632 109),Z4415,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1555,(R (R Z5189 u20 20) u84 84),Z1555,Z1555⟩,⟨(R u109 Z2336 109),Z6602,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3427,(R Z7256 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3675,Z7678,(R u1 Z36 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4793 u76 76) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1764 u106 106),Z5492,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2658,Z6812,Z2658,Z2658⟩⟩,⟨⟨Z293,(R (R (R Z3979 u20 20) u76 76) u84 84),Z293,Z293⟩,⟨Z1126,Z4991,Z1126,Z1126⟩,⟨(R u109 Z1908 109),(R Z5710 u106 106),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u56 Z2888 56),(R Z6922 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z436,(R (R Z4170 u20 20) u84 84),Z436,Z436⟩,⟨Z1378,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1378,Z1378⟩,⟨(R Z2079 u120 120),Z6138,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3256,(R Z7085 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R Z673 u30 30),(R Z4515 u106 106),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1589,Z5252,Z1589,Z1589⟩,⟨(R Z2425 u45 45),Z6715,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3489,(R Z7303 u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3753,(R Z7740 u28 28),(R u65 Z69 65)⟩,⟨(R Z967 u84 84),(R (R (R Z4859 u76 76) u106 106) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1817 u107 107),(R Z5549 u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2719,Z6835,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z319 71),(R Z4027 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),(R (R Z5059 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1953,(R Z5778 u106 106),Z1953,Z1953⟩,⟨(R u121 Z2962 121),(R Z6972 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z500,Z4232,Z500,Z500⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5139 u20 20) u84 84) u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2207,(R Z6362 u28 28),Z2207,Z2207⟩,⟨Z3321,Z7137,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z719 7),(R Z4584 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5326 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2463,Z6737,Z2463,Z2463⟩,⟨Z3530,(R (R Z7449 u28 28) u80 80),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3825,Z7778,(R Z165 u20 20)⟩,⟨Z1058,(R (R Z4906 u20 20) u84 84),Z1058,Z1058⟩,⟨Z1833,Z5607,Z1833,Z1833⟩,⟨(R Z2771 u125 125),Z6860,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z4080,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u7 Z1987 7),Z5864,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3048 121),Z7003,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z555,(R Z4311 u90 90),Z555,Z555⟩,⟨Z1487,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1487,Z1487⟩,⟨Z2256,Z6450,Z2256,Z2256⟩,⟨Z3375,(R Z7197 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z771,Z4716,Z771,Z771⟩,⟨(R u1 Z1663 1),(R (R Z5381 u90 90) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),Z6756,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3579,Z7531,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3596,Z7571,(R u1 Z6 1)⟩,⟨Z779,(R Z4739 u76 76),Z779,Z779⟩,⟨(R u65 Z1694 65),(R Z5403 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),Z6761,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z190 u84 84),Z3837,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1074,(R (R (R Z4911 u20 20) u84 84) u106 106),Z1074,Z1074⟩,⟨(R u52 Z1838 52),(R Z5616 u106 106),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u126 Z2816 126),Z6868,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4088 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1239 57),(R (R (R Z5084 u20 20) u84 84) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1996 7),Z5962,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u52 Z3079 52),Z7021,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R Z569 u28 28),Z4347,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1498 u125 125),(R (R Z5173 u20 20) u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2262,Z6510,Z2262,Z2262⟩,⟨Z3384,Z7223,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3644,Z7623,(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1741,Z5462,Z1741,Z1741⟩,⟨Z2613,Z6794,Z2613,Z2613⟩⟩,⟨⟨Z267,Z3885,Z267,Z267⟩,⟨Z1109,(R Z4950 u90 90),Z1109,Z1109⟩,⟨Z1871,(R Z5670 u106 106),Z1871,Z1871⟩,⟨Z2866,Z6896,Z2866,Z2866⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4140 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),(R (R Z5104 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u56 Z2047 56),(R Z6062 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3211,Z7067,Z3211,Z3211⟩⟩,⟨⟨Z646,Z4427,Z646,Z646⟩,⟨Z1574,Z5210,Z1574,Z1574⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z6634,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3443,Z7265,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3713,Z7697,(R u1 Z41 1)⟩,⟨Z917,(R (R Z4804 u76 76) u107 107),Z917,Z917⟩,⟨Z1787,(R Z5511 u106 106),Z1787,Z1787⟩,⟨(R Z2663 u116 116),Z6818,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z302 7),(R Z3995 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1135 7),Z5000,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1925,Z5741,Z1925,Z1925⟩,⟨(R u57 Z2946 57),Z6931,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z459,(R (R Z4183 u20 20) u84 84),Z459,Z459⟩,⟨Z1386,(R (R Z5126 u20 20) u84 84),Z1386,Z1386⟩,⟨(R u57 Z2086 57),(R Z6194 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3261 u125 125),Z7100,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z4536,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1595,Z5267,Z1595,Z1595⟩,⟨(R u109 Z2431 109),Z6720,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3501,Z7338,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3780,(R Z7747 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1034,(R (R Z4867 u76 76) u106 106),Z1034,Z1034⟩,⟨Z1822,Z5576,Z1822,Z1822⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6843 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4052 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1966,(R Z5788 u106 106),Z1966,Z1966⟩,⟨(R u57 Z3019 57),Z6979,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z518,(R Z4255 u90 90),Z518,Z518⟩,⟨Z1461,(R (R Z5146 u20 20) u84 84),Z1461,Z1461⟩,⟨Z2244,Z6382,Z2244,Z2244⟩,⟨Z3335,Z7148,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z742 71),Z4651,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1637,(R Z5345 u90 90),Z1637,Z1637⟩,⟨Z2486,Z6743,Z2486,Z2486⟩,⟨Z3548,(R Z7470 u80 80),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3613,(R Z7588 u28 28),(R u1 Z13 1)⟩,⟨Z811,(R Z4746 u76 76),Z811,Z811⟩,⟨(R u65 Z1701 65),Z5425,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2556,Z6770,Z2556,Z2556⟩⟩,⟨⟨Z194,Z3859,Z194,Z194⟩,⟨Z1079,(R (R Z4916 u20 20) u84 84),Z1079,Z1079⟩,⟨Z1849,Z5636,Z1849,Z1849⟩,⟨(R u56 Z2826 56),Z6884,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z361 71),Z4107,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1276 121),(R (R Z5089 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2012 71),(R Z5990 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3118 u116 116),Z7041,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z620,Z4371,Z620,Z620⟩,⟨(R u126 Z1536 126),(R (R Z5178 u20 20) u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2285,(R Z6534 u28 28),Z2285,Z2285⟩,⟨Z3390,Z7244,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,Z7653,(R u65 Z29 65)⟩,⟨Z882,(R (R (R Z4766 u20 20) u76 76) u84 84),Z882,Z882⟩,⟨Z1754,(R Z5467 u106 106),Z1754,Z1754⟩,⟨Z2625,Z6802,Z2625,Z2625⟩⟩,⟨⟨Z284,(R (R Z3903 u20 20) u84 84),Z284,Z284⟩,⟨Z1116,Z4955,Z1116,Z1116⟩,⟨(R Z1895 u45 45),Z5693,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R Z2873 u120 120),Z6904,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4151 u20 20) u84 84) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1370,(R (R Z5109 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2061,Z6082,Z2061,Z2061⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7072 u28 28) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u46 Z656 46),Z4463,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1581,Z5220,Z1581,Z1581⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6654,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3449,Z7275,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,Z7713,(R u65 Z62 65)⟩,⟨(R Z941 u20 20),(R Z4832 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1791,(R Z5522 u106 106),Z1791,Z1791⟩,⟨(R u56 (R u52 Z2671 52) 56),Z6823,(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4007 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1143 7),(R Z5014 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1931,(R (R Z5759 u106 106) u107 107),Z1931,Z1931⟩,⟨(R u121 Z2951 121),(R Z6939 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4191 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1390,(R (R Z5131 u20 20) u84 84),Z1390,Z1390⟩,⟨(R u46 Z2149 46),(R Z6306 u80 80),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u126 Z3302 126),Z7121,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z4555 u106 106) u107 107),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1601,(R Z5284 u107 107),Z1601,Z1601⟩,⟨(R u109 Z2443 109),Z6725,(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3517,(R (R Z7413 u28 28) u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3803,(R Z7759 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,(R (R Z4875 u76 76) u107 107),Z1046,Z1046⟩,⟨(R u52 Z1826 52),Z5591,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2758,Z6849,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z329 71),(R Z4060 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u56 Z1191 56),(R (R Z5071 u20 20) u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z1974 u110 110),(R Z5810 u107 107),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3029 57),(R Z6992 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4274 u90 90) u106 106),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5151 u20 20) u84 84) u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2249,Z6406,Z2249,Z2249⟩,⟨Z3352,Z7155,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z749 71),Z4679,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1650,(R (R Z5354 u90 90) u107 107),Z1650,Z1650⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z6749 u80 80),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3566,Z7501,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3617,(R Z7592 u28 28),(R u1 Z17 1)⟩,⟨(R u1 Z830 1),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1723,Z5441,Z1723,Z1723⟩,⟨Z2592,(R Z6782 u80 80),Z2592,Z2592⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3866,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4924,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1857,Z5656,Z1857,Z1857⟩,⟨(R u56 Z2833 56),Z6888,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4123 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1282 u90 90),(R (R (R Z5093 u20 20) u84 84) u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u71 Z2019 71),Z6006,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3123 u116 116),Z7048,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z628,(R Z4387 u107 107),Z628,Z628⟩,⟨(R Z1547 u90 90),(R (R Z5185 u20 20) u84 84),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z6566 u28 28),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3422,(R Z7252 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3666,Z7669,(R u65 Z33 65)⟩,⟨Z897,(R (R Z4774 u76 76) u106 106),Z897,Z897⟩,⟨Z1761,(R Z5472 u106 106),Z1761,Z1761⟩,⟨Z2655,Z6809,Z2655,Z2655⟩⟩,⟨⟨Z290,(R Z3975 u76 76),Z290,Z290⟩,⟨Z1123,(R Z4981 u106 106),Z1123,Z1123⟩,⟨(R u109 Z1902 109),Z5701,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2877,Z6916,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4166 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1375,(R (R Z5115 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2074,Z6114,Z2074,Z2074⟩,⟨Z3247,(R Z7077 u80 80),Z3247,Z3247⟩⟩,⟨⟨(R u46 Z665 46),(R Z4475 u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1585,(R Z5248 u106 106),Z1585,Z1585⟩,⟨Z2401,Z6698,Z2401,Z2401⟩,⟨Z3471,(R (R Z7297 u28 28) u80 80),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3732,(R Z7734 u28 28),(R u65 Z66 65)⟩,⟨Z961,(R Z4848 u76 76),Z961,Z961⟩,⟨Z1814,Z5541,Z1814,Z1814⟩,⟨(R u52 Z2680 52),(R Z6829 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4014 u76 76) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R Z5020 u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u46 Z1942 46),(R Z5773 u106 106),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u121 Z2956 121),Z6950,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4215 u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1427,(R (R Z5136 u20 20) u84 84),Z1427,Z1427⟩,⟨Z2194,(R Z6334 u80 80),Z2194,Z2194⟩,⟨Z3317,(R Z7132 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z713 7),(R Z4570 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1605,(R (R Z5318 u90 90) u107 107),Z1605,Z1605⟩,⟨(R u46 Z2458 46),(R Z6733 u80 80),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3524,(R (R Z7444 u28 28) u80 80),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3822,Z7772,(R Z162 u20 20)⟩,⟨Z1053,(R Z4897 u76 76),Z1053,Z1053⟩,⟨(R u52 Z1830 52),Z5596,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2767 u125 125),Z6856,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z4071,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1222,(R (R (R Z5075 u20 20) u84 84) u90 90),Z1222,Z1222⟩,⟨(R u7 Z1981 7),Z5848,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3034 57),(R Z6996 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z550,(R Z4291 u90 90),Z550,Z550⟩,⟨Z1481,(R (R (R Z5156 u20 20) u84 84) u106 106),Z1481,Z1481⟩,⟨Z2253,Z6430,Z2253,Z2253⟩,⟨Z3359,Z7181,Z3359,Z3359⟩⟩,⟨⟨Z764,Z4704,Z764,Z764⟩,⟨(R Z1657 u80 80),(R (R Z5376 u90 90) u106 106),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2507,Z6753,Z2507,Z2507⟩,⟨Z3572,Z7513,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,Z7597,(R u65 Z21 65)⟩,⟨(R u65 Z847 65),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1734,Z5447,Z1734,Z1734⟩,⟨(R Z2608 u116 116),(R Z6787 u80 80),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3881,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R Z4939 u90 90),Z1105,Z1105⟩,⟨(R Z1867 u116 116),(R (R Z5663 u106 106) u107 107),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2862,Z6892,Z2862,Z2862⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4131 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5098 u20 20) u84 84),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2030,Z6030,Z2030,Z2030⟩,⟨(R u126 Z3204 126),(R Z7058 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u109 Z635 109),Z4416,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1557,(R (R Z5192 u20 20) u84 84),Z1557,Z1557⟩,⟨(R u109 Z2339 109),Z6610,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3428,Z7257,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,(R Z7688 u28 28),(R u1 Z37 1)⟩,⟨(R Z913 u84 84),(R (R Z4794 u76 76) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1765,Z5498,Z1765,Z1765⟩,⟨Z2659,Z6813,Z2659,Z2659⟩⟩,⟨⟨Z294,(R (R (R Z3980 u20 20) u76 76) u84 84),Z294,Z294⟩,⟨Z1127,(R Z4992 u106 106),Z1127,Z1127⟩,⟨(R u109 Z1911 109),(R Z5711 u106 106),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u56 (R u52 Z2897 52) 56),Z6923,(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩⟩,⟨⟨Z440,(R (R Z4171 u20 20) u84 84),Z440,Z440⟩,⟨Z1379,(R (R Z5120 u20 20) u84 84),Z1379,Z1379⟩,⟨(R Z2080 u120 120),Z6150,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3257,Z7086,Z3257,Z3257⟩⟩,⟨⟨Z683,(R Z4516 u106 106),Z683,Z683⟩,⟨Z1590,Z5254,Z1590,Z1590⟩,⟨Z2426,(R Z6716 u80 80),Z2426,Z2426⟩,⟨Z3491,(R Z7322 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3754,(R Z7741 u28 28),(R u65 Z70 65)⟩,⟨(R Z968 u84 84),(R (R Z4861 u76 76) u106 106),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1818,(R Z5550 u106 106),Z1818,Z1818⟩,⟨Z2735,(R Z6839 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z320 71),(R Z4030 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),(R (R Z5060 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1954,(R Z5779 u106 106),Z1954,Z1954⟩,⟨(R u121 Z2963 121),Z6973,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z503,Z4236,Z503,Z503⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5141 u20 20) u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2212,Z6366,Z2212,Z2212⟩,⟨Z3322,Z7138,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z720 7),(R Z4587 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5330 u90 90) u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2467 46),(R Z6738 u28 28),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3531,(R (R Z7450 u28 28) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3827,Z7787,(R Z166 u20 20)⟩,⟨Z1067,(R (R Z4907 u20 20) u84 84),Z1067,Z1067⟩,⟨(R u52 Z1834 52),(R (R Z5608 u106 106) u107 107),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u126 Z2803 126),Z6863,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4082 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1232 u120 120),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u7 Z1990 7),Z5868,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3055 121),Z7004,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z557,Z4315,Z557,Z557⟩,⟨Z1490,(R (R (R Z5161 u20 20) u84 84) u107 107),Z1490,Z1490⟩,⟨Z2257,Z6478,Z2257,Z2257⟩,⟨Z3376,(R Z7198 u80 80),Z3376,Z3376⟩⟩,⟨⟨Z773,Z4731,Z773,Z773⟩,⟨(R u1 Z1666 1),(R (R Z5389 u90 90) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2538 121),Z6757,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3589,Z7532,Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36100 ok36100)
