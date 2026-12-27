import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s22360 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8486421108292781178934) (lf 155653) (lf 155653)) (node (lf 16040452263) (lf 8191147093527231856678) (lf 16040452263) (lf 16040452263)) (lf 972894631594852500) (lf 1007675)) (node (node (lf 5436088337) (lf 9150566961834990714964) (lf 5436088337) (lf 5436088337)) (node (lf 102816283967642) (lf 999910174259544138) (lf 102816283967642) (lf 102816283967642)) (lf 14832803997) (lf 3440941)) (node (node (lf 51129505521685) (lf 101166881308680) (lf 51129505521685) (lf 51129505521685)) (lf 125908377182341) (lf 108203214755541699262988326) (lf 3506553)) (node (node (lf 1876101) (lf 7969714097152671875092) (lf 1876101) (lf 1876101)) (lf 59928820162573) (lf 16175194343) (lf 2031736))) (node (node (node (lf 4630585349) (lf 112162668904506) (lf 4630585349) (lf 4630585349)) (node (lf 1080961229026328720) (lf 972868785957175334) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 66526963769429) (lf 3449251)) (node (node (lf 10403111059) (lf 125359358771296) (lf 10403111059) (lf 10403111059)) (lf 860289795624386718) (lf 53332690018337) (lf 3162439)) (node (node (lf 1302559) (lf 891820483057057800) (lf 1302559) (lf 1302559)) (lf 126457663258823) (lf 57731273498697) (lf 123155772080156)) (node (node (lf 7046750217) (lf 828753600967917590) (lf 7046750217) (lf 7046750217)) (lf 5436465227) (lf 132507192107185) (lf 7822338307344378200092))) (node (node (node (lf 9887797121271134814221) (lf 123158724870216) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 1515669) (lf 999903583229689918) (lf 1515669) (lf 1515669)) (lf 104576584816600607743361050) (lf 3162383)) (node (node (lf 14295408773) (lf 101166881923120) (lf 14295408773) (lf 14295408773)) (lf 13624713411) (lf 1153045214564941984) (lf 3391829)) (node (node (lf 12819095707) (lf 5682263784414951669772) (lf 12819095707) (lf 12819095707)) (lf 48933166948361) (lf 7584161865) (lf 116561655005256)) (node (node (lf 11068316686594672508940) (lf 6494001599448057430048) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 53331750395977) (lf 1859795) (lf 125354795368476))) (node (node (node (lf 1216014783430770704) (lf 116561923440716) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 9076653869361651925142) (lf 8191327250706466537534) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6241869901) (lf 3195163)) (node (node (lf 120409073885339) (lf 792716001010696200) (lf 120409073885339) (lf 120409073885339)) (lf 97926681115943860034904068) (lf 59930162520133) (lf 3539301)) (node (node (lf 2886000675) (lf 7969714092754625363980) (lf 2886000675) (lf 2886000675)) (lf 120410416455883) (lf 7315693613) (lf 136353669906516)) (node (node (lf 4228259887) (lf 855771897110446112) (lf 4228259887) (lf 4228259887)) (lf 14295916691) (lf 16577781943) (lf 8855355984270085161004)))) (node (node (node (node (lf 548899) (lf 119858981978166) (lf 548899) (lf 548899)) (node (lf 401455) (lf 891813892429758502) (lf 401455) (lf 401455)) (lf 6376071191) (lf 761917)) (node (node (lf 11879587985) (lf 9150593983432754987092) (lf 11879587985) (lf 11879587985)) (node (lf 499757) (lf 118754235842640) (lf 499757) (lf 499757)) (lf 6510338139) (lf 3522871)) (node (node (lf 88521223397517) (lf 999895880608120840) (lf 88521223397517) (lf 88521223397517)) (lf 8412670170696942895236) (lf 135805726941383) (lf 3375485)) (node (node (lf 6912663591) (lf 7010555462912068419604) (lf 6912663591) (lf 6912663591)) (lf 121509793849541) (lf 16040911055) (lf 8412490002516081475612))) (node (node (node (lf 10000375941) (lf 125356808634426) (lf 10000375941) (lf 10000375941)) (node (lf 3959873587) (lf 101166881767472) (lf 3959873587) (lf 3959873587)) (lf 136903762026697) (lf 3383707)) (node (node (lf 14161240211) (lf 8855473108646722584676) (lf 14161240211) (lf 14161240211)) (lf 105015575691422) (lf 12986944728738600517712) (lf 3162443)) (node (node (lf 6375612447) (lf 108857020432392) (lf 6375612447) (lf 6375612447)) (lf 57729259987013) (lf 7584161895) (lf 1277980)) (node (node (lf 1400875) (lf 792716004769005590) (lf 1400875) (lf 1400875)) (lf 5302214727) (lf 132507124990128) (lf 8855355975473992138780))) (node (node (node (lf 112711552868493) (lf 125357748158536) (lf 112711552868493) (lf 112711552868493)) (node (lf 11437512784544503578662) (lf 108863999836230) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 122610245066955) (lf 3293455)) (node (node (lf 12215050386) (lf 96765278486576) (lf 12215050386) (lf 12215050386)) (lf 14161600707) (lf 6913040483) (lf 3359067)) (node (node (lf 14966841503) (lf 6493920523659648335884) (lf 14966841503) (lf 14966841503)) (lf 57729796874249) (lf 16040878251) (lf 1638472)) (node (node (lf 11068532865974057410572) (lf 747685506053357600) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 101553310987325458780586000) (lf 991349) (lf 7527091331768779194412))) (node (node (node (lf 1433759) (lf 119860458373196) (lf 1433759) (lf 1433759)) (node (lf 16711622839) (lf 972885277557784644) (lf 16711622839) (lf 16711622839)) (lf 6510321693) (lf 3178785)) (node (node (lf 120409073868947) (lf 792721498568917000) (lf 120409073868947) (lf 120409073868947)) (lf 117111747289283) (lf 13134604257418382426180) (lf 3342703)) (node (node (lf 1859747) (lf 7010510422517748121612) (lf 1859747) (lf 1859747)) (lf 14698520779) (lf 1941709) (lf 126458870415456)) (node (node (lf 7449468971) (lf 999887084515360800) (lf 7449468971) (lf 7449468971)) (lf 1744981) (lf 1693419988264583272) (lf 116559775957036)))) (node (node (node (node (lf 1597573) (lf 8486529194683838267446) (lf 1597573) (lf 1597573)) (node (lf 7583703085) (lf 999900283486847014) (lf 7583703085) (lf 7583703085)) (lf 12618104422856315781142) (lf 1941725)) (node (node (lf 1812111379) (lf 126458065109076) (lf 1812111379) (lf 1812111379)) (lf 4228341815) (lf 123160269373646) (lf 3350935)) (node (node (lf 88521223348365) (lf 108863999754248) (lf 88521223348365) (lf 88521223348365)) (lf 6912811079) (lf 1108016365720846534) (lf 3473789)) (node (node (lf 127005875364007) (lf 882786896194338836) (lf 127005875364007) (lf 127005875364007)) (lf 121509793800333) (lf 62129856946257) (lf 7527091322972686172188))) (node (node (node (lf 13221666949) (lf 8486421118188385828936) (lf 13221666949) (lf 13221666949)) (node (lf 1466515) (lf 891809490222497840) (lf 1466515) (lf 1466515)) (lf 136354476007636) (lf 3260681)) (node (node (lf 10182981046450943836164) (lf 131956697071716) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 175926021685280) (lf 123710025212065) (lf 3391821)) (node (node (lf 4228112407) (lf 972888576092618760) (lf 4228112407) (lf 4228112407)) (lf 44535120453641) (lf 66528037642341) (lf 123156845821996)) (node (node (lf 102815948431523) (lf 82470352060438) (lf 102815948431523) (lf 102815948431523)) (lf 7449862223) (lf 1007735) (lf 8486457122796149047324))) (node (node (node (lf 112711552966797) (lf 9150666034429723279432) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802505339063) (lf 12348883024) (lf 135802505339063) (lf 135802505339063)) (lf 999920078253867210) (lf 3227925)) (node (node (lf 50031738724379) (lf 101164465094664) (lf 50031738724379) (lf 50031738724379)) (lf 8338874188302428700867) (lf 15369789635) (lf 3318163)) (node (node (lf 123705863954589) (lf 7305577262904345001996) (lf 123705863954589) (lf 123705863954589)) (lf 118760746303684) (lf 130857723248810) (lf 126457528238156)) (node (node (lf 15906218155) (lf 792721502327144480) (lf 15906218155) (lf 15906218155)) (lf 101553901350691461164236816) (lf 8121147495) (lf 7822257251347178405932))) (node (node (node (lf 1187857) (lf 8855464088253328293964) (lf 1187857) (lf 1187857)) (node (lf 94905178124558541550665770) (lf 909835981749305414) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 15101305051) (lf 3326241)) (node (node (lf 981886983818403986) (lf 87966299193352) (lf 981886983818403986) (lf 981886983818403986)) (lf 125907840344261) (lf 129757741859012) (lf 3391859)) (node (node (lf 12013887651) (lf 855785093665898508) (lf 12013887651) (lf 12013887651)) (lf 1679437) (lf 16175177901) (lf 126459138850916)) (node (node (lf 11879702699) (lf 972865487422292000) (lf 11879702699) (lf 11879702699)) (lf 119311307530437) (lf 141303956299961) (lf 123156845821996)))) (node (node (node (node (lf 106663500726404) (lf 126456051843126) (lf 106663500726404) (lf 106663500726404)) (node (lf 132503030833297) (lf 855775195645329446) (lf 132503030833297) (lf 132503030833297)) (lf 8120901717) (lf 17248952545)) (node (node (lf 10134659219) (lf 123159932829786) (lf 10134659219) (lf 10134659219)) (lf 4228309023) (lf 123160269275294) (lf 3522881)) (node (node (lf 990879889489084564) (lf 882809985133166600) (lf 990879889489084564) (lf 990879889489084564)) (lf 127007486189767) (lf 1108016365720617126) (lf 94568469331996)) (node (node (lf 126456052433063) (lf 1071938082557460500) (lf 126456052433063) (lf 126456052433063)) (lf 1062970472097464460) (lf 62129454063665) (lf 7822257242551085383708))) (node (node (node (lf 42334217805837) (lf 9150539933640156676168) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550824099) (lf 8191327243009885143088) (lf 12550824099) (lf 12550824099)) (lf 1794139) (lf 3244301)) (node (node (lf 14295408787) (lf 792710508485935116) (lf 14295408787) (lf 14295408787)) (lf 4765294659) (lf 123709890961569) (lf 3244369)) (node (node (lf 10805829783) (lf 999917870841004040) (lf 10805829783) (lf 10805829783)) (lf 48933703852101) (lf 8121032805) (lf 1409068)) (node (node (lf 12550758563) (lf 7969714100451206758426) (lf 12550758563) (lf 12550758563)) (lf 14966972615) (lf 111830139851395718072385586) (lf 8855419025868775440412))) (node (node (node (lf 918828892453732493) (lf 8265096220299510841420) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 105015642841239) (lf 882809987549134910) (lf 105015642841239) (lf 105015642841239)) (lf 999919527894007962) (lf 3227927)) (node (node (lf 10404369013426501148690) (lf 792714901499052040) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 55531042054213) (lf 15504007331) (lf 3391845)) (node (node (lf 123156108132508) (lf 8191020978444014092300) (lf 123156108132508) (lf 123156108132508)) (lf 1663051) (lf 7584194661) (lf 123159530176596)) (node (node (lf 1062946280693907596) (lf 101165808025632) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 745555) (lf 7986798647) (lf 109962706092076))) (node (node (node (lf 5435957261) (lf 131955086458956) (lf 5435957261) (lf 5435957261)) (node (lf 102816351084699) (lf 108858631127110) (lf 102816351084699) (lf 102816351084699)) (lf 15101305045) (lf 3522857)) (node (node (lf 18143888236557) (lf 855775192826560520) (lf 18143888236557) (lf 18143888236557)) (lf 125907571875973) (lf 57731273252903) (lf 3408249)) (node (node (lf 1876131) (lf 76972793921548) (lf 1876131) (lf 1876131)) (lf 59928551710733) (lf 62129856897071) (lf 136354877866086)) (node (node (lf 11745452199) (lf 828759099599880230) (lf 11745452199) (lf 11745452199)) (lf 121510599237781) (lf 140754200477880) (lf 131952938975276))))) (node (node (node (node (node (lf 548869) (lf 112162400469046) (lf 548869) (lf 548869)) (node (lf 16040583343) (lf 792724800862027814) (lf 16040583343) (lf 16040583343)) (lf 990909030104334484) (lf 1007725)) (node (node (lf 5436219409) (lf 119860995244116) (lf 5436219409) (lf 5436219409)) (node (lf 499771) (lf 972888577166475338) (lf 499771) (lf 499771)) (lf 14832738461) (lf 3457325)) (node (node (lf 33537319477261) (lf 855780690384781320) (lf 33537319477261) (lf 33537319477261)) (lf 8412670172896167502018) (lf 131407143526599) (lf 3539321)) (node (node (lf 125355869618308) (lf 6494001592850987663380) (lf 125355869618308) (lf 125355869618308)) (lf 51132458639373) (lf 16175194319) (lf 6862963500321660567580))) (node (node (node (lf 1409392645) (lf 116560715481146) (lf 1409392645) (lf 1409392645)) (node (lf 131953275027600) (lf 999890383721447462) (lf 131953275027600) (lf 131953275027600)) (lf 66526963769417) (lf 3482023)) (node (node (lf 12013723795) (lf 126458870415456) (lf 12013723795) (lf 12013723795)) (lf 105015844192430) (lf 53332689952801) (lf 3211591)) (node (node (lf 2214846491) (lf 107757508788232) (lf 2214846491) (lf 2214846491)) (lf 126457663250626) (lf 7047274597) (lf 125354795368476)) (node (node (lf 7046832137) (lf 747680008495218710) (lf 7046832137) (lf 7046832137)) (lf 5436465223) (lf 141303419363505) (lf 8265060165114212745244))) (node (node (node (lf 112709673787525) (lf 8486529204579442917448) (lf 112709673787525) (lf 112709673787525)) (node (lf 12349489300) (lf 104465953521726) (lf 12349489300) (lf 12349489300)) (lf 122610379350171) (lf 3211535)) (node (node (lf 954848892909928580) (lf 855780694075883568) (lf 954848892909928580) (lf 954848892909928580)) (lf 14161584323) (lf 1153045214564909216) (lf 3424597)) (node (node (lf 14966579355) (lf 5903624713299868942348) (lf 14966579355) (lf 14966579355)) (lf 57729259970569) (lf 8121032777) (lf 119860189937736)) (node (node (lf 11068532865974057410602) (lf 828753601639006240) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 62127843418185) (lf 1859763) (lf 126454307012636))) (node (node (node (lf 1302673) (lf 8265123241897275113548) (lf 1302673) (lf 1302673)) (node (lf 9076626847213796245654) (lf 999903577860980798) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6241869853) (lf 3244315)) (node (node (lf 102815008776339) (lf 82470351585288) (lf 102815008776339) (lf 102815008776339)) (lf 112713432342723) (lf 107598678076773038304280644) (lf 3457383)) (node (node (lf 1368227) (lf 720652913172807692) (lf 1368227) (lf 1368227)) (lf 13893214411) (lf 7315497005) (lf 1736788)) (node (node (lf 7449485359) (lf 882793494874718240) (lf 7449485359) (lf 7449485359)) (lf 14698569923) (lf 136356019617974) (lf 112161729380396)))) (node (node (node (node (lf 1161964990027153412) (lf 8412724203990356328502) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 7583703087) (lf 909828290939273254) (lf 7583703087) (lf 7583703087)) (lf 5973270551) (lf 14020074998952721350716)) (node (node (lf 96767761850508) (lf 123159530176596) (lf 96767761850508) (lf 96767761850508)) (node (lf 499741) (lf 122052770775120) (lf 499741) (lf 499741)) (lf 12913153249393756454942) (lf 3359035)) (node (node (lf 121506840682651) (lf 96764002959368) (lf 121506840682651) (lf 121506840682651)) (lf 8412670172895966150788) (lf 135805726941351) (lf 3391869)) (node (node (lf 10847144912193109418018) (lf 792714905257377812) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 112713566560397) (lf 16040911023) (lf 9150359765465805717532))) (node (node (node (lf 1155205) (lf 126456320278586) (lf 1155205) (lf 1155205)) (node (lf 1499315) (lf 855780691592855600) (lf 1499315) (lf 1499315)) (lf 136904298930377) (lf 3178761)) (node (node (lf 7748434236364146507923) (lf 9150621013826612281444) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 860289795624386718) (lf 12986944728738600517664) (lf 3195211)) (node (node (lf 2080595991) (lf 972886377069330440) (lf 2080595991) (lf 2080595991)) (lf 40136939708425) (lf 66527500755017) (lf 109962706092076)) (node (node (lf 10994520702001000833058) (lf 101165136936982) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6375989323) (lf 1153054011731837104) (lf 112160655638556))) (node (node (node (lf 95118293049477) (lf 8855473093253559795784) (lf 95118293049477) (lf 95118293049477)) (node (lf 101717107957927) (lf 108864000032838) (lf 101717107957927) (lf 101717107957927)) (lf 122610245066907) (lf 3326223)) (node (node (lf 12215107735) (lf 666609712007053320) (lf 12215107735) (lf 12215107735)) (lf 15235342531) (lf 6778806307) (lf 3391835)) (node (node (lf 1318945) (lf 828743704692031500) (lf 1318945) (lf 1318945)) (lf 57730333745161) (lf 16040681643) (lf 116561923440716)) (node (node (lf 11879686315) (lf 7010555469509138186272) (lf 11879686315) (lf 11879686315)) (lf 101553901283135817486237712) (lf 958565) (lf 8264961094718503436332))) (node (node (node (lf 1695903) (lf 8486511192379956658252) (lf 1695903) (lf 1695903)) (node (lf 16644513974) (lf 107759119499332) (lf 16644513974) (lf 16644513974)) (lf 6241820749) (lf 3211553)) (node (node (lf 837756402579759250) (lf 101165807435784) (lf 837756402579759250) (lf 837756402579759250)) (lf 125907840311491) (lf 13134604257418583777348) (lf 3408241)) (node (node (lf 11476983971) (lf 747674510937079820) (lf 11476983971) (lf 11476983971)) (lf 14698537163) (lf 1941677) (lf 131956428636256)) (node (node (lf 4228243495) (lf 87967910199328) (lf 4228243495) (lf 4228243495)) (lf 48933972254741) (lf 1693419988264583256) (lf 119858310889516)))) (node (node (node (node (lf 1335443) (lf 8855464076158700388406) (lf 1335443) (lf 1335443)) (node (lf 401425) (lf 101166210678822) (lf 401425) (lf 401425)) (lf 1777753) (lf 17181802716)) (node (node (lf 3422724115) (lf 131955623329876) (lf 3422724115) (lf 3422724115)) (lf 4228341807) (lf 1008928926708908190) (lf 3375425)) (node (node (lf 121506840682637) (lf 12348686344) (lf 121506840682637) (lf 121506840682637)) (lf 12027736546106405347394) (lf 1108016365720846502) (lf 3506557)) (node (node (lf 100067236438178) (lf 909808493958610964) (lf 100067236438178) (lf 100067236438178)) (lf 1062970472097464516) (lf 62129856913489) (lf 8412535038512355262492))) (node (node (node (lf 1613957) (lf 112163608428616) (lf 1613957) (lf 1613957)) (node (lf 12550856883) (lf 7969903263730184568880) (lf 12550856883) (lf 12550856883)) (lf 136354006204616) (lf 3326217)) (node (node (lf 1243039678052057092) (lf 9150666050922397696102) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 175926021586976) (lf 141302345490649) (lf 3490125)) (node (node (lf 6375596055) (lf 118753162035208) (lf 6375596055) (lf 6375596055)) (lf 57730333745223) (lf 62129454227529) (lf 125355869110316)) (node (node (lf 11611234467) (lf 972859989864153110) (lf 11611234467) (lf 11611234467)) (lf 13893198023) (lf 974947) (lf 8855392004271011168284))) (node (node (node (lf 774704907479523460) (lf 131954818023496) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 101717107859607) (lf 118759604682840) (lf 101717107859607) (lf 101717107859607)) (lf 999920078253867162) (lf 3277077)) (node (node (lf 10404224882845128286226) (lf 855760899175186440) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1613893) (lf 15369789603) (lf 3440993)) (node (node (lf 123705863938193) (lf 7453151215494289850380) (lf 123705863938193) (lf 123705863938193)) (lf 13490503876) (lf 130857723052202) (lf 131955086458956)) (node (node (lf 11879686285) (lf 8781442900588476366880) (lf 11879686285) (lf 11879686285)) (lf 1728595) (lf 991351) (lf 8412553061706957799468))) (node (node (node (lf 1140957193) (lf 125358016593996) (lf 1140957193) (lf 1140957193)) (node (lf 94905178124558541550665754) (lf 8191264204709729747014) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14832853205) (lf 3227943)) (node (node (lf 981886983952621714) (lf 87967909806088) (lf 981886983952621714) (lf 981886983952621714)) (lf 112713432342661) (lf 1892455) (lf 3506547)) (node (node (lf 15235113123) (lf 855760901994168332) (lf 15235113123) (lf 15235113123)) (lf 44535388921925) (lf 15906676941) (lf 131956697071716)) (node (node (lf 11879702695) (lf 999887085186564128) (lf 11879702695) (lf 11879702695)) (lf 119311307530389) (lf 136905775325369) (lf 8855464070661142249516)))) (node (node (node (node (lf 1089541) (lf 131953610063926) (lf 1089541) (lf 1089541)) (node (lf 97318457409680) (lf 891803992664358950) (lf 97318457409680) (lf 97318457409680)) (lf 6510288969) (lf 141303889133792)) (node (node (lf 10403094675) (lf 125358956118106) (lf 10403094675) (lf 10403094675)) (lf 34638576148527) (lf 122610177917086) (lf 3547567)) (node (node (lf 990879889489084556) (lf 104458973855752) (lf 990879889489084556) (lf 990879889489084556)) (lf 113263121064130) (lf 9076870067985174806694) (lf 102265050841116)) (node (node (lf 1035927981531652258) (lf 6125012669280108625942) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 8707854107422429315212) (lf 13577312605488510992464) (lf 8412553052910864777244))) (node (node (node (lf 9887652997286160605188) (lf 116561655005256) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 12550824083) (lf 972874283515314224) (lf 12550824083) (lf 12550824083)) (lf 52232909840411) (lf 3260685)) (node (node (lf 10537312389) (lf 855760903269236748) (lf 10537312389) (lf 10537312389)) (lf 5033730115) (lf 141302345441441) (lf 3260753)) (node (node (lf 12819112095) (lf 118754235842568) (lf 12819112095) (lf 12819112095)) (lf 57729796874309) (lf 7047258185) (lf 1490998)) (node (node (lf 837765199746654370) (lf 828753601236353050) (lf 837765199746654370) (lf 837765199746654370)) (lf 16040714439) (lf 2023651) (lf 119857237147676))) (node (node (node (lf 918828892453707908) (lf 8412670172889455689804) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135802505322647) (lf 972881979022901310) (lf 135802505322647) (lf 135802505322647)) (lf 1810525) (lf 3277079)) (node (node (lf 102815008792731) (lf 855765297221763080) (lf 102815008792731) (lf 102815008792731)) (lf 55531042086981) (lf 1859779) (lf 3424613)) (node (node (lf 123156108132496) (lf 666609717644263436) (lf 123156108132496) (lf 123156108132496)) (lf 12175256455500821782594) (lf 7584194637) (lf 125358553464916)) (node (node (lf 1433647) (lf 855771895499833376) (lf 1433647) (lf 1433647)) (lf 679955) (lf 974903) (lf 7822338316140471222316))) (node (node (node (lf 2214731785) (lf 136353133035596) (lf 2214731785) (lf 2214731785)) (node (lf 104466155454634) (lf 8191327255104513048646) (lf 104466155454634) (lf 104466155454634)) (lf 15101305037) (lf 3162411)) (node (node (lf 15944730714125) (lf 891803990382395400) (lf 15944730714125) (lf 15944730714125)) (lf 125908377247941) (lf 61029808365639) (lf 3424633)) (node (node (lf 1417349) (lf 972854492306014220) (lf 1417349) (lf 1417349)) (lf 51132727140421) (lf 1648379043718479918) (lf 1884262)) (node (node (lf 12819226795) (lf 7010555472807673069606) (lf 12819226795) (lf 12819226795)) (lf 119311307415701) (lf 136905708208312) (lf 136350985551916))))) (node (node (node (node (node (lf 286739) (lf 116560447045686) (lf 286739) (lf 286739)) (node (lf 1450033) (lf 855785095410728998) (lf 1450033) (lf 1450033)) (lf 990910679573102740) (lf 893021)) (node (node (lf 10805715085) (lf 8486511196778003169364) (lf 10805715085) (lf 10805715085)) (node (lf 4094124077) (lf 1071967769371410506) (lf 4094124077) (lf 4094124077)) (lf 8265136760400524181660) (lf 3522861)) (node (node (lf 51129505521677) (lf 891809487940616200) (lf 51129505521677) (lf 51129505521677)) (lf 7822338331541218279556) (lf 131407143526567) (lf 3187075)) (node (node (lf 1368103) (lf 828753600833699860) (lf 1368103) (lf 1368103)) (lf 100344827939109294114947140) (lf 16175194287) (lf 7527046286976412385308))) (node (node (node (lf 4630618117) (lf 119859250413626) (lf 4630618117) (lf 4630618117)) (node (lf 131953275011216) (lf 855785096081817648) (lf 131953275011216) (lf 131953275011216)) (lf 123709622493385) (lf 3514795)) (node (node (lf 14161207443) (lf 131956428636256) (lf 14161207443) (lf 14161207443)) (lf 105015844192414) (lf 53332555735073) (lf 3227975)) (node (node (lf 2214846487) (lf 972885277557686280) (lf 2214846487) (lf 2214846487)) (lf 1646665) (lf 66528037642343) (lf 126454307012636)) (node (node (lf 162734700625958) (lf 828759098526138390) (lf 162734700625958) (lf 162734700625958)) (lf 6376005711) (lf 140753663541484) (lf 8412634117704157593628))) (node (node (node (lf 95118293082253) (lf 8855464086054305038408) (lf 95118293082253) (lf 95118293082253)) (node (lf 1499191) (lf 107764488208452) (lf 1499191) (lf 1499191)) (lf 121510733439179) (lf 3244303)) (node (node (lf 1252030385236402194) (lf 855780694478536752) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 15235326147) (lf 1153045214430691488) (lf 3490133)) (node (node (lf 12819095703) (lf 6124985642184786214924) (lf 12819095703) (lf 12819095703)) (lf 57730333810761) (lf 16040960171) (lf 123158724870216)) (node (node (lf 90673421238059478307651596) (lf 7010510433512864399392) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 62128917192781) (lf 1728691) (lf 131951865233436))) (node (node (node (lf 1433745) (lf 8412697194487219961932) (lf 1433745) (lf 1433745)) (node (lf 9076653869361651826838) (lf 891820483728162884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6510321749) (lf 3277083)) (node (node (lf 120407194820755) (lf 101165404733448) (lf 120407194820755) (lf 120407194820755)) (lf 117111478853827) (lf 13134604257418583777378) (lf 3285391)) (node (node (lf 1400995) (lf 6494001588452941152268) (lf 1400995) (lf 1400995)) (lf 120410282221763) (lf 1974509) (lf 1785946)) (node (node (lf 3154468903) (lf 891800692518862880) (lf 3154468903) (lf 3154468903)) (lf 14698569875) (lf 2039929) (lf 8412670155297269645356)))) (node (node (node (node (lf 1204357) (lf 8486511180285328752694) (lf 1204357) (lf 1204357)) (node (lf 401453) (lf 101166210482214) (lf 401453) (lf 401453)) (lf 5570617367) (lf 2105581)) (node (node (lf 1204243) (lf 125358553464916) (lf 1204243) (lf 1204243)) (node (lf 4094009373) (lf 999917871512141912) (lf 4094009373) (lf 4094009373)) (lf 123710025195727) (lf 3391803)) (node (node (lf 86322065875085) (lf 104465953177608) (lf 86322065875085) (lf 86322065875085)) (lf 8412670172896167501956) (lf 131407143297191) (lf 3416479)) (node (node (lf 100617059360931) (lf 855765300040679444) (lf 100617059360931) (lf 100617059360931)) (lf 121509793849485) (lf 1080995317645164718) (lf 94568469331996))) (node (node (node (lf 13221601413) (lf 131953878499386) (lf 13221601413) (lf 13221601413)) (node (lf 1532083) (lf 855780693203468336) (lf 1532083) (lf 1532083)) (lf 1117015867454554312) (lf 3211529)) (node (node (lf 1220629) (lf 126459138850916) (lf 1220629) (lf 1220629)) (lf 4228259873) (lf 12986944727638820388896) (lf 3244363)) (node (node (lf 4228112411) (lf 999907975236206600) (lf 4228112411) (lf 4228112411)) (lf 48933703852103) (lf 8121032807) (lf 112161729380396)) (node (node (lf 1342104577880973346) (lf 855766399552307222) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 6375989319) (lf 140753663541424) (lf 8265096193911231774748))) (node (node (node (lf 112710479093893) (lf 9150620998433449492552) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015777091751) (lf 1071965575314260038) (lf 105015777091751) (lf 105015777091751)) (lf 122610245001371) (lf 3178773)) (node (node (lf 100066162565266) (lf 747674506507681800) (lf 100066162565266) (lf 100066162565266)) (lf 14161633475) (lf 15504023779) (lf 3162463)) (node (node (lf 6509830173) (lf 7010429357724455305228) (lf 6509830173) (lf 6509830173)) (lf 119310502125765) (lf 15235375275) (lf 123158993305676)) (node (node (lf 97318390292621) (lf 792721500716531744) (lf 97318390292621) (lf 97318390292621)) (lf 101553901350691461298487312) (lf 958549) (lf 100067101294636))) (node (node (node (lf 1695919) (lf 123158993305676) (lf 1695919) (lf 1695919)) (node (lf 1531963) (lf 972885278631592004) (lf 1531963) (lf 1531963)) (lf 6241820701) (lf 3244321)) (node (node (lf 981871590655615122) (lf 855771894291628040) (lf 981871590655615122) (lf 981871590655615122)) (lf 125908377182403) (lf 15369789637) (lf 3457393)) (node (node (lf 12013854883) (lf 7010555458514021908492) (lf 12013854883) (lf 12013854883)) (lf 14698504387) (lf 16175177957) (lf 136354475212896)) (node (node (lf 7449468967) (lf 1071944679627030560) (lf 7449468967) (lf 7449468967)) (lf 102762974726248130400632900) (lf 1693419988130267224) (lf 8486511174787770613804)))) (node (node (node (node (lf 1597587) (lf 125356540198966) (lf 1597587) (lf 1597587)) (node (lf 925745) (lf 1071957877524906022) (lf 925745) (lf 925745)) (lf 6510288981) (lf 17249018097)) (node (node (lf 5570207763) (lf 136353669906516) (lf 5570207763) (lf 5570207763)) (lf 4228341791) (lf 123160269373598) (lf 3408193)) (node (node (lf 121506572181645) (lf 118759604551688) (lf 121506572181645) (lf 121506572181645)) (lf 113812943986883) (lf 1071983720075411622) (lf 3539325)) (node (node (lf 126455515504802) (lf 81370840432660) (lf 126455515504802) (lf 126455515504802)) (lf 990904631520952460) (lf 62129856913457) (lf 8486322014807327686684))) (node (node (node (lf 1188989885118226436) (lf 8265096218100487585864) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 12282388643) (lf 972874282441506864) (lf 12282388643) (lf 12282388643)) (lf 136354476007624) (lf 3178765)) (node (node (lf 10537312403) (lf 131956831289446) (lf 10537312403) (lf 10537312403)) (lf 175925887369248) (lf 123710025179297) (lf 3178833)) (node (node (lf 6375858207) (lf 122052099571720) (lf 6375858207) (lf 6375858207)) (lf 48933166964745) (lf 7584161893) (lf 131952938975276)) (node (node (lf 12550774955) (lf 1071939182069088278) (lf 12550774955) (lf 12550774955)) (lf 14966972619) (lf 1007715) (lf 116558702215196))) (node (node (node (lf 918820095555379332) (lf 136352864600136) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 135802102669479) (lf 122058139566174) (lf 135802102669479) (lf 135802102669479)) (lf 999920078253801626) (lf 3326229)) (node (node (lf 10404368998033204142098) (lf 76972793364488) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 46734412161093) (lf 1892579) (lf 3490145)) (node (node (lf 88521290514576) (lf 666609716033650700) (lf 88521290514576) (lf 88521290514576)) (lf 14497161414) (lf 129757540335786) (lf 136353133035596)) (node (node (lf 15906250925) (lf 855785095008075808) (lf 15906250925) (lf 15906250925)) (lf 696403) (lf 8121147447) (lf 102266124582956))) (node (node (node (lf 2214731789) (lf 8855473095452583051340) (lf 2214731789) (lf 2214731789)) (node (lf 105015911276715) (lf 972886377069412422) (lf 105015911276715) (lf 105015911276715)) (lf 14832853197) (lf 3309863)) (node (node (lf 1286173) (lf 792724797103849480) (lf 1286173) (lf 1286173)) (lf 125908377215173) (lf 61029942616135) (lf 3252619)) (node (node (lf 1417379) (lf 882782499758440460) (lf 1417379) (lf 1417379)) (lf 44535388921869) (lf 15906480301) (lf 1867876)) (node (node (lf 12819243183) (lf 1071944679627227168) (lf 12819243183) (lf 12819243183)) (lf 117112149942421) (lf 141303956054201) (lf 125355869110316)))) (node (node (node (node (lf 872488965) (lf 136351656640566) (lf 872488965) (lf 872488965)) (node (lf 131953275027628) (lf 7969903258232626429990) (lf 131953275027628) (lf 131953275027628)) (lf 8120967257) (lf 3162371)) (node (node (lf 12013707411) (lf 131956025983066) (lf 12013707411) (lf 12013707411)) (lf 105015911309487) (lf 1843297) (lf 3195205)) (node (node (lf 990878240020267148) (lf 999903577189629960) (lf 990878240020267148) (lf 990878240020267148)) (lf 1035941177416278210) (lf 62129454243941) (lf 109961632350236)) (node (node (lf 3288653833) (lf 6125039690877872898070) (lf 3288653833) (lf 3288653833)) (lf 1062970472097415308) (lf 13577312605488510992432) (lf 102265050841116))) (node (node (node (lf 9887797112474236461060) (lf 119860189937736) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1515699) (lf 999895881279586352) (lf 1515699) (lf 1515699)) (lf 104576584825608357357961290) (lf 3293453)) (node (node (lf 117108525670533) (lf 101166210785318) (lf 117108525670533) (lf 117108525670533)) (lf 5033746499) (lf 1153045214564942040) (lf 3342673)) (node (node (lf 14966595743) (lf 122052770775048) (lf 14966595743) (lf 14966595743)) (lf 44535120437257) (lf 66528037642313) (lf 1523770)) (node (node (lf 1417261) (lf 855785094605422618) (lf 1417261) (lf 1417261)) (lf 16040845519) (lf 2023635) (lf 8412724189696705167388))) (node (node (node (lf 253969) (lf 8486457149184428113996) (lf 253969) (lf 253969)) (node (lf 7010591510958326464662) (lf 999903577189777470) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6510321755) (lf 3326231)) (node (node (lf 102814874558611) (lf 81370839941128) (lf 102814874558611) (lf 102814874558611)) (lf 97926090784102505085681668) (lf 1859747) (lf 3457381)) (node (node (lf 123156108116112) (lf 8781316788803793485836) (lf 123156108116112) (lf 123156108116112)) (lf 1486230763086635074) (lf 7584194605) (lf 126458065109076)) (node (node (lf 3288719403) (lf 7969849211738563002400) (lf 3288719403) (lf 3288719403)) (lf 14698586323) (lf 16712130791) (lf 8265060173910305767468))) (node (node (node (lf 5435957257) (lf 8265123246295321624660) (lf 5435957257) (lf 5435957257)) (node (lf 104466155454618) (lf 972886378143219782) (lf 104466155454618) (lf 104466155454618)) (lf 15101304989) (lf 3195179)) (node (node (lf 18143888187405) (lf 972868784883023880) (lf 18143888187405) (lf 18143888187405)) (lf 117111747289221) (lf 108203214782563847118798918) (lf 3449251)) (node (node (lf 1876141) (lf 1071933684510949388) (lf 1876141) (lf 1876141)) (lf 59928820162629) (lf 13503521126143398363182) (lf 136355548954736)) (node (node (lf 16040452267) (lf 7305703377987562766374) (lf 16040452267) (lf 16040452267)) (lf 990910679573217476) (lf 140754200232120) (lf 102266795671606))))) (node (node (node (node (node (lf 548883) (lf 8412697182392592056374) (lf 548883) (lf 548883)) (node (lf 3288719405) (lf 882806693175001126) (lf 3288719405) (lf 3288719405)) (lf 6376071239) (lf 892989)) (node (node (lf 11879456909) (lf 8855446078252865290324) (lf 11879456909) (lf 11879456909)) (node (lf 4094124061) (lf 999917870841004112) (lf 4094124061) (lf 4094124061)) (lf 1826911) (lf 3359031)) (node (node (lf 88521223397525) (lf 972874282441244680) (lf 88521223397525) (lf 88521223397525)) (lf 8412634141899923931268) (lf 127008828350631) (lf 3219847)) (node (node (lf 6912598055) (lf 747678908983590932) (lf 6912598055) (lf 6912598055)) (lf 100344827939109294114897932) (lf 132507192058063) (lf 7822194192156302082076))) (node (node (node (lf 4630683653) (lf 123157785346106) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 972878686393663536) (lf 1466419) (lf 1466419)) (lf 136904298930389) (lf 3547567)) (node (node (lf 12013756563) (lf 136354475212896) (lf 12013756563) (lf 12013756563)) (lf 105015844126878) (lf 53332287299617) (lf 3342663)) (node (node (lf 4228128799) (lf 107759119400968) (lf 4228128799) (lf 4228128799)) (lf 44535120453701) (lf 62129454243913) (lf 131951865233436)) (node (node (lf 162734700625928) (lf 7010555464011580047382) (lf 162734700625928) (lf 162734700625928)) (lf 7449747535) (lf 1153054011731837104) (lf 8486421093999130017820))) (node (node (node (lf 112710479126669) (lf 9150611991234194735176) (lf 112710479126669) (lf 112710479126669)) (node (lf 34638307581975) (lf 107764488405060) (lf 34638307581975) (lf 34638307581975)) (lf 121510733373595) (lf 3260687)) (node (node (lf 10604437650) (lf 972874284790382640) (lf 10604437650) (lf 10604437650)) (lf 13624729795) (lf 1859683) (lf 3490135)) (node (node (lf 14966579351) (lf 6272559594774731063308) (lf 14966579351) (lf 14966579351)) (lf 48933703852041) (lf 16040878283) (lf 131954818023496)) (node (node (lf 11068532865973856059404) (lf 747685504442744864) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 62128917192777) (lf 135255098540210) (lf 6863008545114027376684))) (node (node (node (lf 1695889) (lf 8855419052257054507084) (lf 1695889) (lf 1695889)) (node (lf 9076653868811560468630) (lf 891820485338775620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6510321741) (lf 3326235)) (node (node (lf 120409073901723) (lf 747685501624123400) (lf 120409073901723) (lf 120409073901723)) (lf 125907571876035) (lf 13134604255219359170628) (lf 3309935)) (node (node (lf 1466531) (lf 828753600296828940) (lf 1466531) (lf 1466531)) (lf 13758980291) (lf 1941733) (lf 125359358771296)) (node (node (lf 4228243499) (lf 891800694129475616) (lf 4228243499) (lf 4228243499)) (lf 981901281160872082) (lf 13872496543863466164312) (lf 8855392013067104190508)))) (node (node (node (node (lf 1335429) (lf 123157516910646) (lf 1335429) (lf 1335429)) (node (lf 7583703085) (lf 972878685722574886) (lf 7583703085) (lf 7583703085)) (lf 6375923735) (lf 2105565)) (node (node (lf 1543675923) (lf 8855473099850629562452) (lf 1543675923) (lf 1543675923)) (lf 1564735) (lf 123710025195679) (lf 3440955)) (node (node (lf 121506572230805) (lf 107764488110088) (lf 121506572230805) (lf 121506572230805)) (lf 1630279) (lf 135805189808295) (lf 3441021)) (node (node (lf 127005875298467) (lf 7453367392674450538516) (lf 127005875298467) (lf 127005875298467)) (lf 130305886871693) (lf 1974385) (lf 6863008536317934354460))) (node (node (node (lf 1220741) (lf 136351925076026) (lf 1220741) (lf 1220741)) (node (lf 1466531) (lf 882802290967740464) (lf 1466531) (lf 1466531)) (lf 123159866671304) (lf 3227913)) (node (node (lf 1243008891726479364) (lf 9150666049822886068324) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 175926021685296) (lf 123710025212121) (lf 3342667)) (node (node (lf 6375596059) (lf 108858631045128) (lf 6375596059) (lf 6375596059)) (lf 57729796874311) (lf 7047274569) (lf 116559775957036)) (node (node (lf 11745468587) (lf 882787997316579350) (lf 11745468587) (lf 11745468587)) (lf 7449731143) (lf 140753663525040) (lf 8412670146501176623132))) (node (node (node (lf 112711552835717) (lf 126457259802696) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015777091735) (lf 122058139484240) (lf 105015777091735) (lf 105015777091735)) (lf 120410684874907) (lf 3195157)) (node (node (lf 1269787) (lf 792710503452475400) (lf 1269787) (lf 1269787)) (lf 15235375299) (lf 1876195) (lf 3244383)) (node (node (lf 10625756950164884652048) (lf 7231790286609372577804) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 118760746303684) (lf 130857723248842) (lf 125358016593996)) (node (node (lf 11611234445) (lf 7969786161343779700768) (lf 11611234445) (lf 11611234445)) (lf 101553901350691461298454544) (lf 2023543) (lf 7527109346167288709164))) (node (node (node (lf 113261375897744) (lf 8486529206778466173004) (lf 113261375897744) (lf 113261375897744)) (node (lf 34638576050203) (lf 1071964470836527172) (lf 34638576050203) (lf 34638576050203)) (lf 6241755165) (lf 3277089)) (node (node (lf 981886983952629915) (lf 891800691847462920) (lf 981886983952629915) (lf 981886983952629915)) (lf 117111747322053) (lf 15906676933) (lf 3482023)) (node (node (lf 15235080355) (lf 792710507210866700) (lf 15235080355) (lf 15235080355)) (lf 981897982156300482) (lf 16175177933) (lf 1835104)) (node (node (lf 7449600047) (lf 8191327234213792120864) (lf 7449600047) (lf 7449600047)) (lf 102762974726248130400632852) (lf 141303956299993) (lf 8855446056262632734764)))) (node (node (node (node (lf 1597603) (lf 8855473083357955145782) (lf 1597603) (lf 1597603)) (node (lf 132503030849709) (lf 8191210143922015158310) (lf 132503030849709) (lf 132503030849709)) (lf 5973385289) (lf 17249018081)) (node (node (lf 1812127763) (lf 8412724223781565628506) (lf 1812127763) (lf 1812127763)) (lf 4228309039) (lf 1008928926708908190) (lf 3440961)) (node (node (lf 720662262378037388) (lf 12348882952) (lf 720662262378037388) (lf 720662262378037388)) (lf 127007083520195) (lf 1108012517094375590) (lf 3383707)) (node (node (lf 126456052375714) (lf 8191327227616722354196) (lf 126456052375714) (lf 126456052375714)) (lf 1062962225558880396) (lf 62129856716849) (lf 100066027552796))) (node (node (node (lf 1155085) (lf 8486457146985404858440) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 96764003221552) (lf 12282388627) (lf 12282388627)) (lf 1117015867454554312) (lf 3195149)) (node (node (lf 117108525670547) (lf 136354877866086) (lf 117108525670547) (lf 117108525670547)) (lf 1597507) (lf 141302345490593) (lf 3211601)) (node (node (lf 10805829787) (lf 6979977224) (lf 10805829787) (lf 10805829787)) (lf 57729259986953) (lf 66527500738633) (lf 136350985551916)) (node (node (lf 12550791339) (lf 6125039693076896153626) (lf 12550791339) (lf 12550791339)) (lf 16040714443) (lf 811091) (lf 8412697168098940895260))) (node (node (node (lf 918828891648401540) (lf 8043735291414593568844) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 135802102669463) (lf 882809985938522174) (lf 135802102669463) (lf 135802102669463)) (lf 990912328639266970) (lf 3162391)) (node (node (lf 10404369013426501156891) (lf 747678904554258440) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 55530505183301) (lf 15504007363) (lf 3514795)) (node (node (lf 1008894837821505680) (lf 7969660049559096819724) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 14497161412) (lf 130857051963562) (lf 1671244)) (node (node (lf 15906218125) (lf 972878685319921696) (lf 15906218125) (lf 15906218125)) (lf 6107603027) (lf 974951) (lf 8265042159511796252716))) (node (node (node (lf 3288473613) (lf 126457528238156) (lf 3288473613) (lf 3288473613)) (node (lf 105015911211163) (lf 999907975236288582) (lf 105015911211163) (lf 105015911211163)) (lf 14832853149) (lf 3457321)) (node (node (lf 18143888236565) (lf 101166210138120) (lf 18143888236565) (lf 18143888236565)) (lf 117111478853765) (lf 61029942616103) (lf 3375481)) (node (node (lf 15369347235) (lf 909804097522712588) (lf 15369347235) (lf 15369347235)) (lf 42336231399437) (lf 1957999) (lf 131956831289446)) (node (node (lf 16040468655) (lf 828755801064947750) (lf 16040468655) (lf 16040468655)) (lf 121510599237829) (lf 140754200477912) (lf 126455380754476)))) (node (node (node (node (lf 1409359877) (lf 8486421110491804434490) (lf 1409359877) (lf 1409359877)) (node (lf 1080961229026328720) (lf 8191327237512327004198) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 8120901705) (lf 3350935)) (node (node (lf 14161191059) (lf 136354072559706) (lf 14161191059) (lf 14161191059)) (lf 105015911309471) (lf 53332690018385) (lf 3342661)) (node (node (lf 990879889489035404) (lf 104460584468488) (lf 990879889489035404) (lf 990879889489035404)) (lf 126457260597442) (lf 66527500755045) (lf 116558702215196)) (node (node (lf 7046832167) (lf 6494001593950499291158) (lf 7046832167) (lf 7046832167)) (lf 1695823) (lf 13577312604388730732592) (lf 9150485866255372320796))) (node (node (node (lf 9887797121270329483268) (lf 9150593976835685220424) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1466517) (lf 104465953325118) (lf 1466517) (lf 1466517)) (lf 104576584825608357357961242) (lf 3326221)) (node (node (lf 14295474325) (lf 101166210834470) (lf 14295474325) (lf 14295474325)) (lf 13356277955) (lf 1013431976714764448) (lf 3375445)) (node (node (lf 10671579287) (lf 5534689831825006821388) (lf 10671579287) (lf 10671579287)) (lf 57730333745221) (lf 8121098345) (lf 112163608428616)) (node (node (lf 26941055131661) (lf 8191327230915257237530) (lf 26941055131661) (lf 26941055131661)) (lf 62128917192783) (lf 2023603) (lf 123155772080156))) (node (node (node (lf 647215) (lf 8855392030659290234956) (lf 647215) (lf 647215)) (node (lf 9076653869361651925158) (lf 104460584615998) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6241869909) (lf 3162395)) (node (node (lf 120407060603027) (lf 747680004065902600) (lf 120407060603027) (lf 120407060603027)) (lf 97926681079912863791333380) (lf 1876069) (lf 3506533)) (node (node (lf 1335331) (lf 7969687071156861091852) (lf 1335331) (lf 1335331)) (lf 1486237360290619458) (lf 7315693645) (lf 131955623329876)) (node (node (lf 3288719399) (lf 8191210140623480274976) (lf 3288719399) (lf 3288719399)) (lf 14295916739) (lf 16712130743) (lf 8412634126500250615852))) (node (node (node (lf 3288604689) (lf 8855419056655101018196) (lf 3288604689) (lf 3288604689)) (node (lf 104466155389082) (lf 999907975907491910) (lf 104466155389082) (lf 104466155389082)) (lf 14832804045) (lf 3391789)) (node (node (lf 33537319477269) (lf 999890383049900040) (lf 33537319477269) (lf 33537319477269)) (lf 125907840311429) (lf 108203214782563847118798886) (lf 3473785)) (node (node (lf 15369347205) (lf 7969687075554907602964) (lf 15369347205) (lf 15369347205)) (lf 44535388872717) (lf 1648378493358686254) (lf 1966192)) (node (node (lf 12819226791) (lf 7969786164642314584102) (lf 12819226791) (lf 12819226791)) (lf 990910679573217428) (lf 1007707) (lf 8265060179407863906358))))))
set_option maxRecDepth 524288 in
private def p22360 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ef62c684d50aa92eee2c1806e97731c1c1844bb7877a2e525dac25b04b2171a561c20315852ece26785549763135428b4baf8aca15525d6c145175702640634ba987720c6a5d3c65f01a92e961bf803c9747129c0a74ba1847a171a5cfc06500c60a9a0ebc1d70c252e7615f83049737005c1834b999592060a589c64116252d9e3208b66972f0fac0584b95840616322bdc6490da215ea5c9c2bf06452dbe0a280ca96d313cc1914b6387760afc18e4b5985720c4a5a8c3bb00dd2b2e2ac86b08e2b015c24181188e2715a430947118146090a363c5730e1116e636385b88e1b18e432880ae8e170afc1844707858a0b0c2e34705825e1902132c2030551097612e85bf04c91bf603e8b6e8deb0e945ac46ef81222d42374c12516c51b9e1d18b688dcb0d1c56544e78b96139a274c5cb09d10fbe2e683ee8bd317242f444418bfe110221fc5ff087d09ce30082728bdb17242f643ed8b9a0fb236dc289152113ae2e584ea89c7172c27144e58b96139236bc6fd0db51ac6386870a8d531c34358467f8e1a19fa328c6f50ca11906382864080171c14005469b8e0a1aa234cc69b0d311a1634d86848cf31a6c33c46d58dae1b52363c6d70d8d1b1636b86c48d671b5c35946e38dde1b8a36ec6ef0db91a4634886e88d7b1a4435e469f8d221a7a368c6d10dcd19be372866e8d3b1c1c34e460b8e2a182a387c7130c151c2e385860a8de71c44305461d8e1e182a2dcc6f30b71002e30e800a962b025c58a4b8f82462e3a57bc5dd15ed2e462ee8aee958f0b1c5634b8f812203dc0694b8d89b600625c5c6190b5d2e2609c80ca970f15d41c944b9897212ec3094157827a12d40ab4b85896a05625c1c4b5170304f424c4b7f8ad60762357c6910d5d197e382865e96c7023c0624b1f827201ba323c1630305018632380608cb32c7c01f4653815e1b94329464580c2191437a865916c603125bec59707952dee2c9857c96f31a843154b778d361a6415a4b75857a0d7a355c7070d552dce0f8806e843308640374b7183e601ba5b7c33d07912db6033822296d7007401f4b6986620c4a5b3c6b50795192e325806096cb0fec21b4b63848a064a558c4a315611bc631786b88c83190403046758e1a1bc42dc463d8c7a19d25b0c49d09212d7e148873c96bb00841a1803496b701a45804b5989460f3a5abc09904852d560a380c68d4f1a443534b1f963e0182321c64300c12ac603083cf156219025a9c1f70b492d4600f807b01ee2d3e01a8b4d8c9e02ba5a5cb3305692d26043821a968f01cc01d8035168b18bc31c4b43891222825a0c141167f07d41534b3d834a2cee33b86fe96730a2410682b48d1b1c343464b378d7a1a4431f463d8da218f259ac08703a6086a590c08703a62c82599c6c10d2d187e30f86bc966307cc0c94b2f8bd22cb630586f90e1a1c2a33bc6ef0ced189631286c4965707cc5804b298da612aa365c70d0d951bee10a82ae8d831bf437d46498c920182345c70d0d8118a615786290d150aae0a082aa964f147c5534b17810a2c5a327c64f0e0e18b233dc7050cf519ce37a8672964b19b4317c6f50c5d2c8e03582aa8c6f1c1c31b4b218056014a33ec7070cf92c7e32087050c69187e030861f0c952c7632280608d4b1bd43524b199632018258dc6f50cb12c66323865b01892c5e0888b048caf1c1432b4b0780c22c1c31546658dca199258ac12b0189198638386608d431c143504b138cd2053a588c06304352c3e3358b0d8e0e193a585c00d0026060a584c0a101e52c1e3828640960b00a40294b0383fe2c060b1819295ff09a42fc4afd83fe1bb60b181948c47188c37642a58772126a151c2a500d20a8a57dc06b054d2be6177868988fe0ff2313c6270d1105be0b6816f0b8d2bde21485f68c4b18943804af5808e0e72579c5d10a56179a571cae30d15188637d86210d2e0aba578c22b04852bae0a48aeb054d2bbe30a85f68d272b2400c46298c521a4a576c2150fe51c5e0b2802b03051a1e38b868695d701b424c4ae9829a0ac22f5c5c90bd52b9e23a86128d871bf43614ae5814e171a364c02f03051afe35f87170d912b8e38b86f695c3022410d4adf83f606ea56ec60b0e1e188436d84e495b7109c30b85f695b315a423a836907251b4e37d86fd0da52b5e278861107f92b56006801506092b4e0b38ad182ca0a02495c3b915791256163849486670ccc499832f12550cce5658937066624a2567c06300ce125a566c3b9028e124a565c345065a24ba32dc6e50cb52b260b381690b8d2b1e1d9831a958b07dc561c3bd00dd2b0604f83e6957f11ec1cc4abd827a124a2fdc5dd0bf52aee1d083cc8d9b1c143664ab98132030a0aec47b073905660ae806302b12ade21585fc956b15d43094ab38112088a558c7050d692abe0fb858c892b0ecc1b74491892a01ac2484aad8c160abc385870d0d292aae0c0817900311c262418612887b10f430586c90e2e1c22554c16b03752a9e2e485e909ca2a9637c86d98e1a1b62551c5ff08c2158c341c1c30c161a0c3778710954315d454fc47b0c252a7605480ec953717042de85170a2208040c94887883a10644434a998b9217542f54a9787be0f8400c4a958aba08442cf42718c0208a4148828304e12a4e22e85ff09120f6421e4a91842215740e14a8f831206922f3c5c90bcd) (q (ReplayFast.packedGroup 6 0x7f40374d3387722fe2698c425097934be36085e89a5b10941ee8c489a57148c2b08c4e9a5307cc0cc40b387d602ca693c24b032d329e0b1819698c331842a849b98b3e318c2f64961845a09f20b0c161194d1e66141879892bf257c4b089b89a4b11e41ff453d811212fa299c5e1063d149e29985270a7a22aa691c33114c9338e2f084cd0a2129d629f852910990cce53a83328dcb29d449b86e5127529d66718a749a4323cc46a88e317ea237268fc5410a7e211a68ec51d0a6614c44264525908e14944214d1b82ca060a68cc3dd08a5311e0a18c468cb301e41d386589a2f136400c435b85760dcc1ad4cdd876a337268ac56909b60d9c2a74d13843615c41114d11811205540ad821b0446343e23e8d0d8c323382685c1f3032934260e68d07805a014a682c55f09c5328e2e884c9194617a2681c55f154d3406241811e99ff11fc2014cfd8212015267dc45f07ae0fb267cc567060d188631085ec892710e42494cf7889a03b267ac3e70b8d257e07e80f712bd33ce2de85c504cd33c609980c494cf084414482b494cb299419e834314f12996532834914cd33be23a839899d703f46754ced839e014a675c075007924a619d892886530cbc1944ce98dfe17b2673c61f079933962e985ea99c70cd41988337151133862b88612997f038465f43ef88be0fba53aca75068e0d2453e4a7594ea0d2c53c43298652248a28cc4c909c50cae1958a6a8a2b14642dd8514936f04944db4cdf86d2153a66ec44d092d336e2ba80510739336615e835a99af11cc3094cd58ada13c216fc021006a0b7c34e862c99a715842754cd187aa0fb2667c21505692de615c8b78999b1a7416e4ccb88ea1c4a474c47701c20462473c8e7033e23a24e0c1a103462702664c1cb0435331e23b861291b3262c46c81a1130533160be821e9987133428b4cc18a9615342884cbf846609f265ec13f018d32ee1dd831c997327440ce89c8996f01ac033815a996b162426a851099670e2c658c2c106dd32be0b7819281b310ec06c4cad82661922655c2cf0b8d32a62268494994f07940c545ad80620c1c18583fb06a916a62d4860d0b5932960868c4699471be436c84e283f704ec0fd4ca18c22046c08c802900ad327e1b4839a993b13342784c3189e200cc6184c9b85ce0be400c4c998ac20a2410681c8992f00b402d49a5934a27e41238a248b370f0c2cd4c958bba17e2649c5c504851c3e38784aa992315b43094c8f89060e62646c42507f915f62be86d10c913006600861c965b17245968bbd8a7e17a21f7c3d707dd1bce37986dd09c526f65de855292e325c44de46278c4e1c0a5a2c01d006a2d145b54c15982a1872645c5c90bce1be44eac6d90d6216d4272496181f625824b8c97101f22752644c1f902d60652643c1f30dd93216016805682e705c40b985c699070eac3204c818346284a63fc087039a015a63ec14104ee03aa63dc089027601ba63cc08918ef04f40374c7587760c82639c1f1039631c60b281ba98df14dc298884a8a4b1494295851f108931b629884eb154a17a2635c033177131a61ba8373129d319e1448211155931962ce8c638c461bfa630c5570ad20dba62fc01d06ea00f2069c12b012e034a62ec1f505511c3e36a870e972f009c5cb41fb83f601ba62dc5690aa1193e1a083eb006a193c0584c598066006262bc4d718ab17842e34c53827e02840664c37876630da56fc27715bd08960438056843b0894032821c98a3120c028811e8f330a2c3cc4c4f89921392626c3d5082a0fba625c4790c25312623c83fc988f026c0754c4585de1012621c3fd0b8213c257cc3dd15f131060fd82a8987f0f741fe4c3d8c2a30ee2b2861298730ef42c64c37858e0c7261ac6150c250c362b685ae86070c0c008830c986700b41c58c3185820c12617c6170c2530b622e84aa985711cc1ee83fe98531a2c36c84e30b6e0fb2613c2d315b130961ee84029847038408e4c218b8213c401982c30609307e0da8280983b133c2a74c1b88ea0da42284c1988ee03842294ad785ea2b5a60bc6c50e0217aa60ac6c307dd304e0fd82a6982302f42014c0f89a6134400c4bff87ba114210cc21704312cce22f8bfe82a72ccc158415182a6054403741c584220712606c1b50aa1302e59685e6981306d413d4c07836a3016116827a980710a45774c018d8217aa5ffc3d708810aae0fd827705552ff6042806e97f711d422b4bf9857e0d3418d4bf7805a01525fac02300ea2fcc374c6e90cae18d25f9c0fd00752fc626a854e97df11f408f4b7980420cac1898b7900692fb609f80a101d52fae2ba839a8897112c54e44c380ce13545ca44bf8986183c25f4be9814e08b40754be780f200941bf803e9767159c5d94b8d81d603bc054845096ab04ec0ad4a8189ba2e32539c09916a929c653983a5075a29c2539ca81074629ca5f2c015013a027c19185038a0614242e34be38872126a5f0c4810c250b2e16582c90b8d2f7e383830497bb07d45704bdb874a19025ecc01d067a0dfc01a8bd7968a00f25eac14701992f4e0fb82210ade168c3094bd18ad215525e7c4cf09e12f360fb821a979707a458e4bc980d205525e3c56f0c252f161d3864084df11fc309400584de079c32f867b178600140d64bc384de04b40694bc1855208cc1404bbf8ade1c22561c1491585) (ReplayFast.packedGroup 6 0x38cc0be8e23005a38d418280470e56120c59a8bd300da1e8a395ce3302fa388c71a85a90b0e0c6c3954e35857e1caa3d1c31b0f4538ce711843705f605f464280871c6316042d44b538bc2288c2e34b498b5e2d4c5a44e25816a090a711ce23037a13b40bc8e2518663762712c02d09020bec17680bf190a36b40338087003216a406f836f1c4938be00f80349c5b158c0e44e1f8a5a213a6ecc56d1c3e30724efc41d13bd375e6eb8dd89c57098c714c0a50b8d388e016856d02fa388c043805704360bec175806d063a37dc21b872b86661caa713c32f06922442711c17d005a15b42d485af0c1e388c61982c107160edc65980bf1556037c6d64e258ada133c2aa81651c3d388e2b6817d0b5205e42768e1e9c4336ac3fd4e1f8aaa16140dd4e1d816a006270dc22f04620062511c23514451fae3f884890fd5288e11b801891c3067c4704a01945a247c0ce8a1891c30684482840f11c1242651188ff921228040d188fe9213067c0d08908944724f451e819d1445386610081949c2f0ef42d44e1588ce38526efcddf1b2938561e084ac9c27037c22b4e1188ca119c4304dd1922e28a40ce8a129b4f120454b8019016e0ffa6c0c4191b4d12a637c87010d161b542548cfb107621846c0888a895322644348dd109511d0620a87409c1f12243b24c8f80a2323a617c47d185d35ce04e809f0b8d24066b989f9034224026efc13d023101061ae8ddf008138362418bea9c170f942294d73833e068c47b4d6b9ad635ca704c02b00ad087e0fb821e9c0f0ee41aa4e0588321cba701c5d51035380607084569bff019403182a89bfb0afc18f45218a4222ca6fdc5bd0a2d37e62f085129aa3172c6a84aff8c2e2bfa6fbc61908fa184a6fac5dd0c2e10ac2fb4df380ce126a6f8c48107fd37be2e083df1b1d345e26b8d169bdb15bc17783929b0f361c00c4deb81c209f26f4c2e90805379e0198307002e060a6f2c6bd0ce133a667484e49bc719fc34a4de1966e0f226efc69b0c6933a636e8ce89bbb09ac1214ddb84d217ea6ecc89908be222a6ebc46508ba220a6e7c4831b9d375616c88609ba7185457fc5df15fd37461e0883c89d30b4c2744dcf8ade30d227fc18909fd373605f811e9b9719fc0e14dc985960c8a6e3c2d319a90e161e183849b8b0804657474188361d0220bc4170e89370e1068a8e9b8314fc10a89b89b7f0a3c0d48c049b7b0f1429f820f137136ee1348af09b7310bc2fe4db79b5a36d6016811c9b670b4c67d4db1993613c2620c281188209f22cec2150b3936be108859c90c7058c28b485790c6215a6d6c119023a021402b4dab8fb214ac3fb487d801e005c182485790fa119c22e885690fb2164230887c9b53133462a48378a5a20da16ac86d05aa210241bc543106d302e2ae8c0a9b4f10744454a27841a0aba444c361072520e61da8498883f107c20a841d10710f5e22f83d6907f2a244f884a3151920d66cc827a883f107c20c883e883f222420f8834907f105c41f4915941e24540ce8a269073106c41c4da58baa174440c4da3818e0972600c5c91801368621a83fc9b3f18342784d9d9b2a09f46cdc13b023129860f88087043d29766cc827c93bf107c3a249db93b6297425389de93b7128424f89da94b7128c51a49dd93ba296c2518a609b3308e411d80189b2f01b4033821e9b2b046408e808502b5364e0588b0f029d36462b68c349b1f145c2898d8d87760c6a6a9c5731aa5362e3588695056936260f985a69b0f178426c85c69b0b11fc02682fd0739360e6c1845d08ce21a26c1c86d08c222626c0c3c10951302e2e48c0a9aff170c13d4d7d85a6100a2f3caa50bcd35ee2b68c9c9af335e4436846f0f7d35e623384690f5535de23983dd1aeb00cc01784029ae7220c23088609ae308cc2ef85c69adf15dc10285aa9adb15843584af589062bd26b5c45f08d621a26b4c033061130a616d8c2890c7117c235846510c5359e23d84bc978303b45e0827e89fb0c44295841f0bd61bfc37184fc964f13242e88b2696a72d4c2d74d658466358e2f082629ac310ac5774d398056016a655c4771a711eb61668caa8f4714542d48ce316551e863d18d610f42119c3d64d6188d211bc42c47a388d6119423687a2969705345a54d5f87ca03a42294bc181da2f026aec8091532227a6adc6f90d962a4a6acc14d0ecd355e03582a89aab05041534d518ab235425a5cb4b0bd51b1636286de859f0b3c16084f09aa70bc464e4c4d827e028407646bf95261afc6264d518a62353e35886f90bd91b9626685dd0a210cce19986e487af0f5c59986bf07d9130630c84c09a9b01a40ad46d38da617b26a5c69515d1352621584bc9a8f00cc1ce4d4585e60e7265cc13700dd02ce01380b29947147c65149c1938232e269dc07b029d2f961dd8be486530cdc19440d9825e036264fc475193d31be28f8c6e974b01e45d24c7b83ea31ea5f9c02317e52f6603c8bd88deb020437a4b7587522dd25a3c01d168d323623c8c8c9a4f11dc69d416d82da349a1adc3a106b533760a18cdc9a87050c67b4d09810e3422675c02319d5336e2418cda9a8304e40634cbd814232f269fc14904c931362328c4c96d701cc5b54ab78c2e2ada60ec5671839112e0a1844a955307e45544d3d8b6e110269dc0e108a934e607084530b8a0a0269bc3bd1a6b))) (q (ReplayFast.packedGroup 6 0x11a444c41b19d9206c441a4ec9803203a452e4beb85d20d945f54ec7946600bc6944ec5897a18442d24ec3889a2af2636c55918d9394603e8e509d8317540a94ebf88421da2707ce0f0edd39ee26a85509a5306d40dc818289ff176427f45a79cf634a42d34ebd942626ac1238a429d7718041418aac9d73097c13181451c56031a623cbfb188e11425cdc00f17353ade14482ae9d6b05f410e4eb38786167a723c3bd1c8d349e1b48d269c77050c71d4e5d83123972758c0fd004601d401d856319d5364e04781251b253abe238847d01d939be2408e6e9d5b22cc51e4eab80620ff21ebc4d507ad3aa624084029d4f16045f84ea5824e02043254e598bb2062472c4bb188fe10124c0cbb10b1925fe4ab897f01f22602459cea51165318e631859e9d4b14b429c853f115122ce45988af0a5222aa459c5230a6a22ca751c53b115d3a860ce896a9d3f06640ca825502dd3a7600e803a9d37025c06a417382e606ea74cc3b5089a32c274bc14104ee2e3274ac3b519613a4e21c80ec9d23007401a4ba3801a2e8a67cc015001a15a467c4273845209ca747c14301d52e8e00a83068c7f1a7c31f49dd81022e8a4edc9db13b93a360b581f903253a2e6ca813902313a261d982c706453a1e3b7814d0e513a160fb8b6d155d3a0e3ba8e658ace39922bfc3b10afd3a0628f85009cff0da45fd4e7d8132032273dc201033130b62448c2c8c4b18946724e7987420f2a73bc5310ab2322e2e58c8b0b6616c456e4e75817e2bc2398c3b506dd1cbe39884210e5d39ce23f839c9ce313542894e6f952e0ff2736c2870d6138e60198b4896fb020c5be4197803e024407b807b01aa38e401a416d82da0c8c6e4801704aa065a735c09102460352734c4a1025234ea733c0a11a85193e00f864e8dd31ba46754e65899e154268cc4731a31398e26a8c0c8823119c35843db811e0f6c2084e6186b2153a72fc4c91a05397611482489cb70bd466a4af388462ca45794c6398c617a272cc2290522092272bc233181130362b58c0c9cab0bd464e4e538a1a38626a4c47b1a9138ce23b8e3287af15941eb4e0d80a23832700c4771c0137b623f8dec993f15a464f4bf380ea2fca705c4771c1530fe2398c3e872f02646a04395872e18441ca4e51867a008401a4d6d8b9635b24eac5cb13a9393e230861c9c9b1b6427546918d2215fa725c03106093926118824282a7054c2f44e4783ee31e2722c02d0062045a28dc5511552146a721c2510b8d39062de85bf015538fe26882ed09e138f62e185bb04c138e6330862c8a17142c2e34e3782920a9a718c5e10a2d23866cc88e0808305f402048e18902238400c4d4d80ca3532710c13701e5384609d811697a7006406e8a5c8f4706043d14a7192c204ec6204a5b9c3a047a0e0c22b18ad01062b680411bee0702020c56d1bee107c020483784ae171a020c0410ada37da3fdc5ff0c022092020c04103832f4c0e080bf09521fec52d82fb106d296e254840310f70f845554837817e12a408f8aab110238cc65b836e8ff738e455544a985da0f7c20143d78b021542020cbd3038201042548d7b0b020f5c0c08179183a38e45a444a98ff6083442a88a717a6070445b852f095215b41ce820d05d610dc51d821b063a0cca254c85510f60f0452d8a3687af133c2b68581110215445548e2485ab3844445846b10d901067108e31099e2f4c0e0856d008213c40c0817911020b4c5a48359186e02d47198437023a033c199883b07ae20f2020cbd30ada133c71081c101ea08b471c818109e205e41698b4900320e6415b8707057e0b0c2e78e010bd6375c37c84a90d16121c16a8a71086e20dc51d897b15122a0c03b8375094638dc0204e3b829209f271cc0dd016a047271bc7030d322ce2256c465095938d6044815a9c6702d406f811c9c4b2b1c28a4e0b81be382a10dc06d043538865e981c10ada133c52d8e2315c20e641b3811b1c42047a711c1f103ee1542710c09b1555296e267856d0c26168c6188c1c906f20dc67d85431079273e52d89ce834f08340d34df380d22c4263ac2830fa92f4e23e8481086e120c2678bd3183a160463a8d5d86661d226a7c4cf0ada30ce01984f08437019c10d4ba5804a2e92519c22d048528760a080f292632874498819d14652f4e2b68c3096930b0400c4a71875629c253ec2cd06dd289e131825f028a031a4ffc289144d26ce0318df2922b07fc0ca49099072115a417c93b14760674510481d905e0a4440e48fd8b92353a0e0c1c10ada2f3a440c4cf1c491cae1b28392892f120c1b3839285ab226444582d519f50f661ec83d5110107060e082ed09021cac2b68df7005a366405f84971555238605b849781ba36720e0cc330382160460e41c198661cac2b68df702fa133c60e85830b0a15546448b49166a183c0e08437083e24520e0cb35005a09040e08305008e08b46ce80db00dd07061168c89035230cc16982bf05d60b0c3838c851c02173c0318085092e10dc19988e1083e00dc0e0883f147608343eb48e184ae107c48489b311c223f40d189fe936729f420789b2838338841448bd30d0208340e04bd38d821b0c2f58d5d19f62252395c56d0e5618640be8b488e5700b47198bd31c461cac0de8c33099a38960bc8dd88e5700b4719872b17a70bb40bc8da68f472aac70d8e248e57) (q (ReplayFast.packedGroup 6 0x7fc4a681310c961abc0cd806d0242126a0cdc19b128205844a88439089a2dd44a9401383ca24fc153805f011a004c3228131129a004c3394247876a3b0a0fcc1e5127e05842078950833707e44ae819b128a079449f812b02c2254402f808d054e25541d1840f16322564122850e83f30eb40fc819b128a079449f81f5129a091c153835e83f30a9c0fc43ad9d0225220fcc1e5127e066c4a2835f048e25340fc8f1886bf05844a883af03ca24fc095805f011a2c620fcc16112a20ebc0f2893f0256017c0468245054e2c620cdc0130a0a066c7748d0b1291066e067850503360d7c0fc81ff03e6251c4a6866712910d7e282835e833705844a881e5002604841cf83af075a25744ac8201033601bc11b80ab07ca26ca339ceed0325199e0b0895103ca24fc095808d00be102c4ab840f12b2190c3308bc301ea0ab45c289428a0b07940b080cf0cce0804282893f12a2005400680130242103c4ac83bd09360f945a981928ccf390476a85110b8202aa324c0a7015207b20b0c1e5127e05843248945048e2534465824502420aa40fa819d129119264658161048a004c598850a8a1f091c69f894c82c3079449f805f002a05841cf83b907660eec4ac895312aa25740998f0f0c961af420489570a1e0c7c192834d129e256c2c989828a1f05841dc895903ca24fc1cf813312aa3c3c02f86490da20eec4ae84f316f6256a0b0c8cb1e1625140b0850b8a1625220b0c01302c207cc287416183ca24fc02f80150cce07cc0fa81f1128a25344a3813102c20a9c58e466783ca24fc02f808d024201bc03880891286049458c450f9df62574286819482c319cc5b4816083cb0794740894903e63c32285c1a312b5036613680d883cb079478642a79e1e25520f2cef103c907b6283850f0b8d017e0ed801300be064c153895d03da254402f8121046e142c2c481df014a0f9449f849b1e0d142e02f81db06bf004c0ca42a780be076c009819303de0a9c4a641ed80be07b45ae805f002a07bc4ae850d1e050a9e776805e83db017c0ed81e58026064a0efc5050a15017e4a281e5128e07ac4a68b1b04ee0a9c0f6895d0242017c4ac8ed307ca126a02fc94503ca251c0f6895d0a96254c0f5894d163609dc4a0826d03be252415388cb18f6250c02f808d002a10ec06c86630cce18bc357835f00060af44a88d8d064a3c5a58dc945024207ac4a681e51826251a153c94503d625340ed8121054e07b44ae83b712a60eec4a882bd077a25640f2894703d6253402f808d04da09dc4a0843b01b2199c357835e9563068478a46a782522ac232ec1311e1e1974353862b0c5e1a8432b80c5000e3c6c4ae89c112a20e8c3738ef709e63a82353cf0f1e2600d232ec1311e1e000c00080c50cba2c6c64386a709e61b9c4a8850d12ba3c6e1d381ef163920de11b80a5106d3c6609082a89e2f01ec01a4f15990e2512789c34912b53c4635e83c89e1f01f44654f099e122512090c1211e1b2514785c8cb1e1306844ad4f07881e2562782c6110b5d2d76776894c8243256c465806300d2068c4a5894916021bb4129824d127e04844a18ae10446072c1eb4aaf8b1e2aba32dc47908050486465807b00d204844ae8b5d1602321c784824509e6254419b840f12b2050c4a08b150cba196c3538631006a000c373895496bb2d744a64121929a04845aec2ad12910486465807b1e0e25040a1895907623c1409080691296058c580840f190e095412589510a0e171c0548c59129e2c1c5ae4f0980d214343764f0782c63c1477d8097024201a43224f0583d207bc0f18947129a2524595829f18e53c0e1dd83229e0305140664eff8326004c0644ef987423be277ec0a31c512ac61d28ab09df70e9c4aa4ed38292152c769849a9df30aec1ae4ef783ce2c7262cc70718b13bd603280670b193bce0418599079d3bc6129894a9ddf07c46644eed849a252a775c3a312a93ba604189549dcf13545a94ee584b2032a740ce8112b53a8664489469d03068c4654045808a047a650c56f194139e601780c29ce31ccc2b1874e9ca715842af872c9ba320ac14888189a432054148882898d31f3414887d496bf2d7c39d473789923a02397c72f0e6d2d162418392932331a44c84993968a264c1bb8954968b0dfc1b9895293830eec729850d002e0c8a4d4c3a3094e0cb41e749a3811e2c624cfc0330615261e0398b4493070dcc73c496b80fa0d1c1e786f10069259659b83ca91eb177446ac5811ce1233e140814104f5233646a88f5119e067c46648f58342068c4b248d592de3a8446a48e79202374246fc8d711b2237c69088e7033a268a473c98312d5237e46f81a10346267c5fa896491bf239c0cf88df17ea2332473c8f5119e03f439248d99382239c47948d791b2235c46e819d130d268e4b78bf51351260e5fa89a291af260c0cf88d69dc7201414888229dc3041464c4edf86620c9c4934c4b98620c0a571c46d08de217254cca9915c609c24bfc6191895257e4af897e9dbb10946924edb8ade16924c1c1a10346260a76cc4710c253b5e2ba87089dab16fc2e1851098cf15746334a65866e299247ac90509f223d2769c49908e2115a768c0f9029d3b3e26a8e30988b0fec18445b788523112274c3d30b6e13a47544ecd8ae613c2765c57118693a3e00a83e317f63a3c22848998f76) (ReplayFast.packedGroup 6 0x22ae20c8cd08a3b132428e84e2909b171456882cc84ff00c46da4279836a307c13f85c3046605241328c0c82e7171c13c8172908f211c455853b1099211e2978523108d0cae5fa8937065629e2621c5c30b7e171428b8dc51da92fd66918edf125d2e1e1788ecc95af0bd421485f70c1a183c6214a558a462a3a4f1c481080926ae2dd85bd08522b5a2cdc55b0b35189e1488e5d0c4e3cc24caca551496103c4d5497988f62e1a428c9eb12f22fd44ca484590a214e468f8543108921464f18ea310a1278e29a8d1e92eb25d44f18bf5135d3d664f984a715153d5e5e78d289eab11241da8a7c9ddb14fc7764f53841a1fe259bc9b3097d00fe1d0837507922cdc01f4f51884a11e42024f4f952e100a7a6c5c7059b0f941f1801883830b340e04649862e192400c4f4b811208827a4c4c5027a12f24f6c4cf13da3bc27a3c3f515810e461c88bf6936f252c1db8c0c933b019c03184989337266c091812b1339266e4db899a9e8b06d45bf4b2f88321d7a437c5c9165d20c607483e501550b66418885d05b221ba4e6c9cd0f39128625089eb093e20fa250c4a1107d14862908a528e9711bc3a54f4186d63d027a1c2a31b323102721ca231c853d06238848d08a91cae171872a9e7f077458e4f3d8c3211ec2d78399010e341a79dc5bf0b86144a683c3991a0e0e4a79cc3b719613cde2e585591b413cd60a180ee9e1f15647874f3385e22f3a798c5d10a5a17a2797c3b706dd3cb62ad855910e527b62c58bf084e70a4413949d38f6a11a444549cd85221e5a2cac9d3139a16544f649d38b32164c4e94db19126119445242378b8608dc6d84f2b8e9e3ca62ac875283d707ac0f389f69e4f1dac0a687269e03028c78040eb81d6115a5e3c47f178d3b460918ed09b5f15746d74c298abe30a20cbc123032d26a604089a89dbf0cbc76f4e8f86ca3a3a39bc5d10e6d2df61d38b7c990306746404cd987523362792c3731df13c8e2ba8ae694c307345304717839e1c5a6f4c47f1bd116de23f85b69d2301cc7484e6b81ee39aa6a4c6171a912ffe2398bfe99bf044466f4d05820e34125e7c567179d3a9e2b28ea6961304fc5844e2b846e38aa6dec5631b7913f62e984fc8e5711d4395488988ea2222790cac7073134d62a78555077634d278fc08517ed33f60428cfc8d2700bc3494ed180ea3b4274ec1bf1d39371e01682c107160c1a153c1430136043c153457d826a15f26b3c479084e185c25e4ce58c32359a2edc3d30b82371c1f645018a76176c18884c9031214022ecc5d91cb92ca65948ce49e3b17743728cc31e3308045804f1586ae2e4c1aa46538ca6018260ac5cd1829319663285e8985311ac61444ff899213fa789c28d0aba1872787c28b0c393c361ee8d7717313c2e44e80d10f893c2623b80e11b593c1e26780411df70bc466a4ef18aaa153c3a0c1fd0b19105e3a084170eb131160188c449ddb0854514467587be21ea114c601045219d231fc3a30795009601282dd0c7e00f2775c9490b8239fa357c6af0a253ba642a841d10813b0e5408bae9d7f08ac2e34ea1824a053a2d0c5a30b42184a740c5c3046e08d4736cc9b19a9311e1ee8369188e100a3c1c28905061e0a075c0eb01e2050c2284e1185960c6a5e4c065179136863008e6c961f27745878b968c9f02443274d87805e00ac08e45b58c3a16d42714d3f845634760e08d869a17026c0764d05813604dc0764cdf810a3306014805499430b2c18f4ba18a7221224ebcba10bf122be1f283e3155514ae30c8c3a8a4f3a1c0ac89d68a4b386c2e345218a4a149c29085370a5622a2290c5270a4222ba647c56919bd148626f85270a41179e4a985370bcd320e00b81bb03fa345263ec4dd129131de2b88ca098df15bc30c8a9e97d7159475383d7092a330259ec53f177a085459e4bdb8b02398a5ddc58517752f0e16d8d0497630bf467f4b858b6a2a9a5bdc5690b023b6c5bcc60f07392dd61088eb696e33afc3ae4b69876a31da3b0cd810eda10543b04b5d9c3215425acc06903292d461778bb0966303744a64b1b8aee3992558c651016125762b381b919362f3a4adc5bd017e3aa44acc2d309d5255e2408da08e2b1c5408b495587aa0b6c23583ec907330647008e3b1071254e29b84ea92a30bbc21a494f851235b24a6c00d016a36b24a5c56b036a15524a4c36917a1251e5f5894582f6250e0ba80189283006454b82e91d5124fe307860d0725232e2ba8c8e8d5f170c2dd825e83f301fc0fc46738c1e047a333c1411c2119760408bda8a4b14946378d1d10a1192e0168b488c8b16341db85548a1f0d8c285c56917e1011613b8c7d15be03cc23b80448337072c10e401391963c240cd801300ca2c020cdcf0b03362512123c4b5048d066e46589550336142a282c16318b1066e0cd88ca875b0afc18d435f864a2b1a153c44301d9048611e8c588027232c4ad81a31292256c00984f31e2a004c09084f709f225744a881ff83ee2d42009c8cb002604840d081ff128a252c5b88b2b02c609541cf824b054e31644a7834306be2de44a8435f929e0ecc18c8395132620ca0b7c16f032907fe55888ca83f3078c58e41e587460c9c5ac419b92960914129824d127e19744a641618252320a009c16112a23bac0098f0c80bf113424d401383f22564009805f03e6252477481e5127e)))) (q (q (ReplayFast.packedGroup 6 0x16c42586490ace14fc324805b10a606040bc84cd09e217846a9822b1e9a0b4c449805b0ba60f5420c8c1719f60fb4235886690a7016c29f854310a50de61bc805b109714fc29688b489df150c2f28a750a5a212a1bcc64909de038c2f2864900b613bc218888710ba0be41738d53099a0d545a989970ace05f4457861b043a124442b84950c2612144af81130a7e23344988f530ba61fe443c8379118e30024afc21d12bd265e2f08649099a13bc42e82f905ce288c0c78f4d0bca10c41aa89c11aa6125460e48878a7e221a4afc53f11fe3d4c4e788a489df192411584ef02f2060454b8da889df08ac4ef85e5086a192426685e100b605e40c08f4d1b52124442e84ef0e0e31645ef8f470152186c38481591c1e26fc4f7899712722a1c1a486ee90bb2f3c3244725899a0c047df405b80b614b43bd405b8496016a293c00d0602149a2edcfa90805149e71f84f10b8216ec7d9424b8c323f1a02dc6490496016c071c2f5179d016e74f85e50c92092c799856d16e22f3c0c0817d02f20b9c64d843100b638747ec8fdb1c66362202dc5e50c92092c74f843102f22f3c64d817d03022dc4799815900b6038c7d2852d0e49038e324818102fa17941258f3300b63a7c0ac84cf0862174c0bc8bcf19360b9c5b8885d0a4e038c7ee8a331c8617ac05486f912be1a2c2ed87b481c7149c324817d0bca092c74f856d099e05e45ae8431179e326c74082671c823f740718fce8a4f179474f843116e209042934fcf9e2a0d540338fce9fbb2204744835496bb32245ae4fdb80ae019c78a4fd9996e3c526c4c4910ce636247078a1f034224e27d2ccbd1f4922162c18cb090bb2214296885c910b2214235852d10d53f5e78185a49b13065470c8d8896e314b45b848858a5a22127eac60110453a7e324824b1e663a042b68c9d0bc2133417c81791e9a2faa3b4c725029a1da2216c3f10b8d092e125842c9113222424c4e1f83e63a7a216c5431c3d092e324856d0bc235ec26680331faa1794324856d008235ec21689df086a00cc2f0830518420afc6618da90496149a216c5e50c9235ec01984cd0bc2010417d82eb085a107c6c78a23031e3d3400c84911ae636a405481591c1e27bc4cb89bf01ee150c38e4fd59c7e363c0c78fbe9fa70a2414587888ebb10643ae47a788d61e9a42ec46508ce21727e8c2e51b4d10462af84109f9f3a2469a4fcd802e00440c14fcb88de216a324c6491f9314e429688ac908714e42a188429f8f15942c085a497432b0c2d446498c922e847d08fc70ade11fc177839d0e2e0f5a7e3c5e10c9208ac26a8fc517d63e827e2c3dd0b8d3efe54b8b529ecb0bdc1ab46499f7e17942188fa117423f143248f651f423f0e2d48c7307ad19263248f6593820d52324cfc3031e08ac2f0851107ae3b1c7b2827d0c92003c0068c5906ad3f167d085e111a93f0e28383549f830a7414f806e9f7f3e842c08fa10aca3d8a5abc22b049e2d5c0634fbd8b82135c7ddcfa907fd3cf62b78f3c9f5303047d44fb9857e36327dbc4990286115a7dac5e11b1e38c41ef82bf18913abe23a8cef08a2010c16644c19d5e13023c1c28b0f052e862a18ba09db7186476d4eab9d560ffa782cf0509793a8e3088ea29f671a4c2014fb188321d8a7d7c41d0edd2ca622e8b289f4314e47d04c118902171451182f718213eb620e876a9f570b8c1c94fa9817200623adc4190eb51abe2f081f503ee1aba7d3c18f1c6134fe1668d3e9f4b02644af4fa38132098a7d0c53f11613e7e0a68b289f3b026c0614d2586da252a606c22d02f6307c06e8c0c909b03846988c4102922132270c2db09d508a6270822894ab02fc52a8d249f3729541ff4f998c361c227cbce8d1c493e562e985e89f2716242c5806e996b162465a83b317e13e460198a969f1f120461d4b29883a2ca2421c52d108530061448c009f1b131c0d489489f172a5c1ff4f8981562ec400c4f8788063e161f083df12893e0e5d18c589f03019c03581549eff120461583ff07c23886710811c9efb10d44f14f7b9b363652745ccbd1d15295605f8a549ef308745144d9b8282366a52ac5c51bb91b8658580ec8cf334ac10686e10cf22952616c14d18593dde23e852a9eeb05346674c0d95023032594c48916513dce5c684549ee30e941e44ae78ade2b9a28dc4d50a353dbe2ea886e9edb014408e4f6b9cfe03a460d83690aca09dc76185531586010c6774d7f836a35fc4a54239847206e413d4e97976e09dc73f4bb78ad20da44a4855309aa2eda60ccc1b1a4e170474b4bc3877a1262426c47701c22f0c60c80bb10993a5e23a836912923a5c22a4dc38a5a370a5e1c22d01c2349c6c38c1f1b59255654085c68d8b2f0c3628954963706a458d4f698aca16aa710ce21023d10f62ff843c9ecf04dc08381549ecb0934746468985d21a2270ec0bb1c393d8e30c85a49bf3063c6fc4efd9dfa031a7b0c2b905b930561ea8c149ebf157c455497786e60dfc4bb4f5d9c9a1be27adc56b0aa13b7e4b088809dab11c42954c2588e63092751c60f0b55397656d84270b7a3492727c8d901fa23326f5c43906dd371605f89e29b6b15ac30948ab8bfe393a312c4190c4a11b44554273850609ca6d0c129029d34c61168dea992702fc6498ea89a4711e46984d1f88f212f2568c4631b4129e664785c11835) (q (ReplayFast.packedGroup 6 0x9f252fcd6d0ab21fe2153ce3b054e31023ddc45f0f751df6597877c94af0fec52b4a59986e2d8c2a7491f923e296419e8a5e9e0327342318b71052220226f7c3ff0b7a37ba52bc87f1fc103060608d888e6738b42ac873286030c04780434386860d2452b4ff19c42015c03180f2892f0b8c2b484969fdf038423b83e306da115a6abc06d1aad3fb626d8c8399063e426fdc8270522203a26bc4d71bf53fae26484e69fd3224c2ae87e88f170a2c3c5485b8bfe20223f2c7e50abe15843ed42d186da0b4218ac2c7062a3bc23f2c7e50ac6216a075c01501d522ee30088bb0f3a208401c87d48f43116c38987a09fcf15a40ae4d89952e3622795cf2b0ab6157c3b94e1b845a386c6418fe695bb172c56e4fe78b863e4470d4b439686226a7f2c1bb0c8903ae1b680ea8aaf0eec1d985569f230d9c5e8490989b6155a438c90908a51fce30088288fbf1fcc2ae855b0ab21f7a3f9cf910fe6158c4384f918abe15843f047359c5a1cd2727cda50bd5227e4538489113d38b62ae85610ee532ee0ba817b132d29ae13e810f1875249e61b8cbb0aa5249614680391c5909be2b4826e92470ccc5ce833f924e24941a5833f068a248a4d7c4cf0ace34d2471c9af11c5235e72788d693271cec4c8c1890ef5263e6588ef0926f264c4c8898e924f24944938341067224da493c927068e29aa649c5650b5d2a2600a830885d30ba464949339fb60c0c5cd80bf1f220ffa492c92512660cec19e893a926724cc1a18a889fb7120424183029f2f01041814ee98b023a9c7cb83d6978f2f1c1834a4d80ce341a28dc5810a351d1e3a3873f078a1d124d7c9b1067a26ba1e3c3c70ed60f0c3a649df9a360f5a27ccfe511ed106e20d8ee889ef386c7ed43c787820f1c3a9441b93be106a27ac4f509ee13e452644f5941213d450a4a699a3629a27f2ca0906622832322c6450aa107f60fe81ba94d32a042a8492594da29a41a489249fc700c43244fe180620c227efc1a114123f664d0840f1421243e19e8a0c90ff005400880c2908308b47a6483d85960062195c83d09122102009c01f003a004a194c3290655218e2e085bd10c51f4e43f87d306920cec48747d3922e0cf452342e987f60ba43e9441b88361db2466c8cd122e29441988a4a914b3f644524fdd8b86135c26c8fdb9f52090a7ecc48911392c8e0368b22948b090c0178ab890ff2944489834314891ece43f84630f65220e3da846311051e1e3c3846f0fb53f3e11984d114452546615895118493f2e402846d0f2d3ed614587969f673a241c941418bd21be436086d90281366e0e78394912f2f4c6cd801890b30a4437d47bd912e118c3de441d883a21627d2c281119e342a7cdc2eb15553d467a881750f351f4e3e982429e8f120405f8f9a9a1b11c46864f43805e346a785cc9305da1e8a780c2ed1c35366e06e8d9b1e853b765818e8d18093b4e0ce8a2499b7336c5a488ca9ab311a447e47dd878e1f723e7c28305121f3a423c0811b251e3e14582830f1d1c8e6ac87228fa717143e946af83e61aba421c843108d189e2e886269d3b01cc74e4b858b622e126fcc4d91bf114762ac851c984711dc6114e8f83ea3d2a268c4751d1d0bae26882ea9bd3096478045b587be37a20a0c5cb0b6901160a08044928f11d44a34ec5877a3b4a5c2c6031709311e23a8c468cbb04a432e47798c323b123aec75d0ef139f65238a4b064e2942724ce7d1c9203223e8c28905061f4238dc28b05061c6a74fc28905161e12740c283104539562b8897e9c870a2c3e04dfb9bf60b4271fc76114a5389e0a8811898d334842b08c689b131e6c6464d7d900611bc3cb4d1792b2324a63ac2411e9d305e446846d0f8130061208d7d09d52ec654e8c4096e31e7423188249133223423288a088bb226422e84630f7d1ede22e84690f6d1f4e1178fa91762386a3cdc2f705ca3ea454b8edc8f130ff420283df1f510a1e5b9827a850b0a143cd828d0fa50a1614282870f112b8e141828b0f3519d605f86751d5129562128a54844b074c1124a9b8152221c5554a75862e0d4a443c01705922a6a432c88708de21923d8c87908de1f12312c2d30c491e9e3d88ae30f4d1ea63d4885f08de1eca132c14104c90aa660288cf0551299606d81b700dd24a61aa8357062e0c2a22ac0e7125211542e28e3a9253039c22b48318432072c46747af92521eba118c5c3045e08c473647af9f961eba3d8cae30f6108ee11d883093df02fc649824305ee0b9470d49cf900611ac40249c1852220824dfc87308d622324cbce1d1c36090a4afc28918e91f1e14482830f8d24c63a587b508d61eaa3a5c46d0e9524a6236846b0f4915f614582890f190ec61d8857c90c7218c54d487b829a2ce2254c481017e12a443d83fe92433c2c416432994ca0ca44948920919b389c48983371491231e04d8c40910f1edc23087a490cb118c432486784d61e8a3d4c46d08d61ea242ec46d08ca1efa075c47101d5039616680e517f5215e219833290a70a0c14487d29097345c289442d89da10b2392cf81097d0bae1758ecc8c9335cc061439980920e62293c02b005e047a277c2ed0e490de6166845080b7016c32483791096149c27782f5084a0d5a293c379109611e432484cd0ace2f3c4298e3f0a4e0fc45a94853899a159c5e78e551c7e3ed40c787249097) (ReplayFast.packedGroup 6 0x36942f487030d321be436c83850b96180c27f857b0ff61f1452f885916e115ee2b48ef5098e2a9a27fc8191a561f3214ccc07036a21dc6ab8b950aa607d41c68f44847314e414c82390b022f6c7e142399b4a17a437c86d90472181c627857e847317946d285e9070a0a6463782390e6e13fc38186990dee1a1c2bd85d91ba22ba43e145d98e061a6437b86870bb22734148814d165220922bdc57b11451cde40788090f2e1cae0a68b288bb30ac40a685d90f3915ee6fd85d9104d142e13584f689ff08b41d7cff71bb90a6611c85e509be0a642c083d70b5213f463942998472179426f829909fa1e0a14cc7951b4a17a438186990dfe1b8c37c82390b1e1174285872b0fe21fdc3c6818909fe053439b8ec1056a0ebc14c81ef042615ea3cacc6f07091cae2b089d48a17216c6b687cc89fb1b841ccc26b1d8d08e61c283691d4e36942f486f90d160e64285874b15b20b4c11c878f200a360442e8cd084730e142b4872b15b20bcc23a836905a61d2c6d285e90df21a3436c84df1a0e37fc3ca8c370afa3ff442e81410ac21f5411c8ec887330e141b48ea707321e3c3a48da50bd21bfc37186f90d1a0e1427e8c370a0220aa27ec7491b4a17a437c86d9103213241c283690ad213f42bb86df0a9d0e661c283691d4e36944f6880d070a0da47538f3d1b4a17a437f86e30fb21fc43fb838513be18143c684ff029a15dc1cc8af293db0da47538f3d0bd21c0c34c856113be1f0c43d88a293bf309c651480d870a0da47538f3d0f2b1f346d285e90e061a6437c86d91a562ce43ca814d10191d2e57c84250e95222626484fc90ef06d4154450b8c32332a268c1b910690e662438a7881cb13542b484750f1e1ec41b484d10a1625240d9801901ca0e647c948698c0611744e946038c06181452f47b1809e0bcc64f478f86d2252c6bf85c113d91d2e1b4856907ba0bbc5ff8e7f02862222375c1b5180e2edc60c46df898e2b6436ec2d309cd1b461698fea870b137c29c83848d6706d4731858b05510e162f2838502b23a1c13589d88aff0a2c3e1448d8da215fa1c2c539091a1acc1c2856b02f605d45c288030f5621e44db85d5051608545968b3d164e3194498818510ee15dc6c48e2517e11ace24683850ad6186440185d50bd21bfc33b86e31f8e21dc3598d6f151d12365c283851d3e1b7c3ef89d308b6200c3d588790dba17542318bbd10d21be436c84eb05a63f3424683dd191a300418d8e7d0e911b7e1c28e9f170a394c40187ab1ede1d2c2318b2710d221dc6bb89de8dbb200c3d5887912621f8c2ea828d16591ace40184ff10ed0e1629c87b10ad605ec3c781750abe340c6c4874905ae13ac36f86dd0db21acc37f86eb0bd217546d28e031afa13541c24d038abe24c44e98c6305b613ac36e86ff0bd217547da4c6385161ed23d8c78f0abe15f44e987b11afa175410a8c628f1f18642b28d2f19c234344bf845b0abe274c3c78d031e5217a23c7c5d51b4a2f6c3c74f298df2131c36c88cf09d60b6c3cc4d2f8aca25fc498857d1e51233e11681b5183e2274467801501d931b616d8e4c8d2f172434a86971a5e1ac2631c55f18c60dec6364f298abe274a3c3c46f13a51bce2af82db028317240a085b30b621bca3c2c78708d611b43c244ff8a4613fa072c00d01c92d5e0a28b568943159c2504ad789b63e42344c3df0d1126ae4d58ad69c4f16d47c44b6f88fa389a1d8c1ef07611a9e04086a696af2d5c5b74e9789b23ef24f6cf6b1d2e3062250c06d13d908de24384a0846b08d411b4e1f9c3e099a4dbc55f1e5122764a589b706dd1f1644e87c515a220b2730c5d5100938ee71d849893a72e144e9483b85b60b5c41d4a6b83721b824d9c22d14d5166e4d9853c8ab7156c3f1437996920de201fc079007d1236246836b17fd0e162cd83850aee3982442c4cf0ace15544428e6495f701b457d500b8902003405e8e20831b0634322455b8ac6156c3fc42f985f20b9c5e9500983722382803c89d19f6224a7b9c369191e11d44a58ef1077a01ac7b94d2f8b6234ba77ac369191e3bd46835005904622443138804a007186476c50018f56158c3c649d393a621ba28dc5650a353ff64488ffd111914562c083d71d4e3a3424a85149fff399460e81bb00da32c27fecd2b0fd137266e483529ff7202c7864ff98ada2e2a7cfc97b130e24ea70cc707133d077e0ef8e189e8f0d8c037416182c22a32785ce891e15083e2ae820e9e173c0c2a946e1845a0a0446786e09cdb361c6d6487588ee037c4a6422580560892405cf0b095219d411e842c85d309ac1748f46900f21d42af88a8842f15c410b85aa8f6f157c42f44f782f605d427b47938f6e202c3c98f9f100d29a66078e6c8f7b2c2c534420f841e31923dbc7b70f791cd671087351b6d3fde0da8fa49c0f381c78a4ff584063552168c2d100311d1e2a8855309b60dba1e3c3c70e8d3fce1768fa899eb1c1c67a4ff18052030a71fcc6f086238fa738cbbb0aa10b4616682d09c6f394c7384c839502320c00c4d559aaa38dc2294ec380320db47614e738ac21e124e9c5b315b9220e1de8ef08f7721744e947b9910611b43dd47b38f6611b422f87b8986f09cc61b82708e6b00b47f847338e661cd261bc1a9019e3baa3c5c2890f152d8e1778e7294bf17a437c8a5f10dd2cbe6298c41028a))) (q (ReplayFast.packedGroup 6 0x2d72454c3a106e61bf231fc3270c7d221e01080351ca201ec4e3459d80d21672431c2151ea51f9e10a820d0fcd21267b38a708b3b018c111440584d616742ee8241110e1014266823d10c621242e3860f0c2e2d6c54d8d94880b090413588870b3a10142ee823d123200cc45481830c8e05a442449199d520cac2e085f510c51016135859d0bba08f46358919085e101248cc26b0b3a185c48e41d583aa08721a1c91f0686246c19d8918910f09ac2ce88870bea247626a8863847a17744eb884910c62c040368e10910f0904135859d0bba08f42fb860f110e37bc19583ff02c600cc43183e11079221e135859d0bba17dc307860d047a221c3a48c6b067d221e11e85dd02fa327478e818117be2b1c5268e109093171c4438d8e854f11c415384bf1a0a29c241dc06d16d920ce424883b106522a611e803302ea22a42fa85f31dae3e0a454cfdb12660bf476b85f1177104de08f813702391c9671a806915651676180826b0b3a37f43a48033047a1c945dc85f306651c962ce83010e9237f413588a90e4a0cca454c26b0066060c0b483330bea17cc1f889d690fb0034544480b94ae0cca392c5f507ee36d2363c27b03ea0aa229dc5410a5e14ec454459d84d610142f9823d194212a61948748885b285c48e81a114c5101619f8748880311ec389432b880210142de860f0bed0c06135832b179e10b42f98301085e060411e8c6f17bd10b65e78dfd1ab90cae5e7826b085a0cac2fa85f30d8e202c43e8ad502410cae0be842d04d6159c61784cf04822f3c0c08179047a0cac30785f102421c1c2e3889701523f940348d94865706042548567185e105c3638cc70922248c19583c7150d10b65e7859d04d617d42f98301085e060411e894917bd0c06180842c8b3b05f42ce471d80c62fa22cecca70ace133c5e78dfd04d608740c08179047a09044d8859d02b21c947f280650666014c38e4725882e056410e8b2f0e4a3e6c11d84911c1e24e450f819d14711c9664b89230e3916762b384cf0c2e252476c8c4b131e167439249b1843a329c17d8e5d192e0564199871d91ae1c724aaca7d1de125262b98a9e922b1d24188877a8fbb1f741e083c30fdd1f763ee87e08b1b163463048b589220f1c7078a4e8f7b16f43de48a798262cfc0ec480d841a2bb22cac59513d627d42cb89d0862b080c73242d1862a0b4213fc5df04562bc40bc827e895b0534256417f8bbe20320bbc17702fe0062428c851136104de09b8e34900f11ec2128d231e92201c24d489b9d122ffa441c5490a963762434cdb3179d21762ff889a90b7058c5ae482d89b634947fb46df8bc21b7a208c5cb082120ae2f083d715522352412c6010fa91f160c787c4901b08ac4068af102ea09fa406c22b16161bb65138afd0dda098403480c684ff09fc48a8fa3144d09fe130825f16b22eaa05ec481017a09fc7544809914e119444a48078ad2019c1b18d068ffb0bcc0268c9e8f8b177c3dec5c10b8a3ae217ec6891b4e0bf405e84048f3b20ec6ea445d8ade39c45dd845c8f2b306c64789491cfe26740a18d36883b15a460d83690b39106620c841c8e6f3e4c28946eb8fe211943f446df9ac60264513451b9d4e2b1c28d46b395ae0d9c6cd465b8096402a301c1c11d4d13f67e88e6e8973156440342e984720ba42f288cb06ce12e2174c53905d215a411c84df09fa08b42bd8d290f7a161415444fd8bca08e417484fd0df21b642b484df054609ac2bd8d1b07ae290c6e88c69189d17666cc9009055112e61358cba85d312e411c85e505d115ee241804d1a8d12e67d884b88a33120c0268d448973179425c826b0c0512e611c85d90af615a425c85188bb308e42f282e90bca09ac2ec86038a72294a2ecc57b0ad208e42ec84bb0e1117662f2826b0af608e426f86030e92176446687d3009a1c2a301c57b0bca09ac2b482390906137c24b870909662c2c29387bd1c922a0470d8d1b12920f9c4aa85e30a123e844ca45d98ad2120c55f839d17de0d9c7f040478ad22afc2a78bd1008e34da2cec8830a9d15ee2b482390bca3e621d7c4d10b820eba28ccc51016a02ec1208cbb002e336a27fc56906c62d1218ac317062913f62f485d50e75138e68a8c5b03720062268c3691c0111762a781b71e8d0ebe2418369191e349c22a8bc2873313445e942998b82196a139c56115b908e626f82391f4217941c284df053209cc11686b309fa179426a8399129109ce1d7871b0472172c3fd845d0baa17a437c87030d1a1a6413985590dbe1ac2139c82d124209ca22ec71b0472206c3cb88090ab2118c4e943af8532135411c8385191e15dc2e985e90df21bfc346862308ba30dc1d7882c88bb206c1d7c5590b390a6611c85e5070a15a46d283af0c361174116861319960a642be886888bb0ebc11c8da50bd21bdc34386f9070a1c6c28c84e30ff6117443785590bb1138e2f28239075e186c1c284751e4613fa1d7c5e5047236941c2857b045a138c1d783850bca08e46d2857b09c6137c27e44e388f617a437c86d90ad21bac77a857d0c06131c61384e28af70e1423d82391b4a17a438186990dee1a1c37c86d90e3613fc28c857b0ff617642ac886f0dbf3c0437d45d9916a3964416457b8ad21b7c7b945198db2172c40d88190f2e1ff42ac85191e6e2b441698fcb188e202227fc71b0472) (q (ReplayFast.packedGroup 6 0xda42688ea70886119461b868f0dae34aa268c4431b62037c16a80510c120a4610882910c5230da06fc0df0dc9119645184651121037e06f8dd70f760b5438a85690e6a3e6206fcdd71ba6037a221c82708ca208a06fc0df00b6202206fc2d500a21eec22d86050c12037c4048899041a1e8437c8d810cfe33a47c681c281bf15bc02082eb09a23bec28c84d30886387406f8ddf1c151cd62ef826904562bc401787350dd91f161b484a08dd7320c0b28c7c80a3014416a427981c206d413c40519bae1eec375817b00a238cc0ba87bb19b61baa3d0c7610bd91e2e1668e1300311cd6134822b1a3a1f1469f471581be0f9473f46e5900a1194407439b827a38d217fc04d05fe0e6a363c2cd16a51b0e7c08bc919722c7c05546838aba319c6df86828d030a3c41a427984f232aa339cf07110a2f3a31ac0e91d85188643b8c09040630322f1c07b1625176640e82e91a4116de2ee85f68b4708b415445a1845a1b1a29ec61919ca347c2d0853d0b461d245e6817d06ae267c15f83548b470c945e6817b1245168630c8f048b37007401188dc878b1d5c3bf83c50edd15ee22687308a7f0fc418445279c8a1c52288c5930795110e6078ecc873b19ac330809701aa0c3621c849085fb110c24842cf99de2afc5674201899a17746c78b0100da080418d86e4841f09a4202415b8a7e083a009c331002504761ef83e107ba17142e085bd15b632dc0ac8481059e17dc195860d1efe047406d815b00ca0bf41b785550372316217ec5bd0bee18342408adb07be17042db8d8505fa363c0c785d8859f16f456d8159090232dc1ef83dd0b8a17041f884291b1e384428882cf196e38442888581073a184c2fa88b4859f08042de8adb0b8a056424083e107ba18342fc8e210a8a09ec12682a8846315b4167823106de2f3c0368067076e221466485a8846315b411885a90a8e160442d85270ada0b3c11885a90a8e160466a8033061a185445785e30a49149e2b682310b52151c66a8033059e160418686150a363a24293830508620d52293c51b04620c342d485470c2a33542c0857b1d120bd421a85268af708c42d48547061a185428d841b8836396c3b04527866620bc02d8854888f023c6784013802600d2118c231088e146c66e856d059e149c6af8aaa8a4f31cc11884470b423992222c5bb0b86387c71e4231899e08c212ec90d140a0684521423182fa149c2d1856d059e3f1c6438cd7186216842228cc70a361e840fb822519aa00cc52e820515c237cc55585250462166c720824104ba15ec5af89708c0723b40d089c48af71e0c4e688bb0e3e17342bd459b8132090c12b80ca8af7400455645278ada0b3c2678bcf0aa200cc52e8c728a3715b430c85a5076e151c66a90031961145628a851b125e067c47d451b8346067450d4515946224140d089fc87db28041f681a3034227ea1f6c903033e23e21ecc60d16f10c062408c2b1be2278c1f0873485b30f5c16c81b500350b6616c860307b2178426a830118223f1418e4301860213542f08ebe860317842c083dd0a36135418043d99d4e0d9c26a8581191e20ac180cdf90cb63efa16cc3d70b023a34174824b11aa3cec28a85bd0b5220e463940a58c3230ec30886190a4e006c16c816511ea2e2c7b18fc7190e15242bd84130b360d4c16980331a3629a4102822d08b606a46f983010b7a02945d882670e720a3c1ec805b0afa18821ecc3d90ac61d52180c22d08b606a42e387390602178c1ec805b0bda1be42be8dca87b30f643c581c30d021b0c1f688948b370d3478180111ead15ee2c186191f8e3c52293c2d9003630f43088527090a10ac5c5859b1ddd149e4d58f43135610a468d80330655107e02d89d2863b2fac2f0851485b315bc0c38d1b05e600ac1ca839d0a96183c2d241f19666223200dc01b02c215bc2bd8d1b030f133c77d416183e2346c01980110036058430c8fc70aca0c720b0c1f11a3600bc0158161184600cc00d81871f1e3aa433985bd0b8a32dc5f58dc8830f07c468d801b0022159401982d90c2a061c753831d9fae0d4a16cc1f11a3600cc00d843106ad05860f88d1b005600bc0b281bb11ea0194034861902c107c62b68df700362f3c0b281f105f231cc44185a883e3006c2b68165179e0b9c56f81f10b060b6430785af044a31ec70e811686031d5c2b1873885b32f3c4a68c9a83e316942d4860f044a046c09d8e3482c3056c339401b9eee006c180856f0af63c1c68d401b803616140f885a880370b6430783010082346c293802f00361c5c6f380f518e22b8461185a90a963df40b042d9860203d447a81b71f1e3e5c5e78f570e2e006c0178c2302c2061e2b2854b0b49058621b841f179e1c5c7538843191225ec536893b15062884039819d06ee28ec01e82d91dde37cc6888635030e2b3c0b089f08603185418e856d11ea2efc6fb8be1099e30846b88c311d4e0c046dc48f582ca06ec639891e863b346c0178033002236ec746891d00ce23d418e84a8923b3bbc48e491f8b0a3da248ec6151925011e02383ae9237307c2e1894a89a30bc4020404788ee0da42688d2708aa170402344a197661284638467585e2133c77d8d530ae63bc45d9806709fe0e540158cec8a831504759438385ea19d20e4c5cb0ac61b6433f86b119a60e0c0e44919884a2d420c6cc89031a) (ReplayFast.packedGroup 6 0x394431586310cbe19bc0a784a3142229cc4d0840d01a63a6c141843c816f10a419283fb140e0fcc1f4803b11ee284c03e80211ca218ac31686330cbe1a7435e825906fe0dcc4b38a0b19be00a46608495058e3a244e180f5021a02dc21c8ee7137634645ea812302e109663aa82e10a06147c2988a150ea216043a941dd87f6281c50683e903ba282456388f714160cf401082079ca20dcc15d820483bb0fec50383f9141a0c9c0ee4205999a18b20eec03b0e7e10d41e3837f12ce00a47658056837f12447078a10837707dc1db8b1e82e70d24509416780f2259401e40d7867a23da064c37f0c721ab435c8b6b16fa06fc50a89f70a963be450540a39a82268204bc3a7074a28547238a10804b0dfc0124085819210c42ef825e80e3152c50a403b80761442022c1dd042a1a9a01dc04514221eec4e18a0d09460e9419d8071010a0f2435b8637007600f400e88f68077025c4c287bb138600ec03180f501f20812042ca0d06fe02145034097941a011450887bb1386128c1d2833b00e2008c07e81bb140e02146f0803c810b00ec506806706e20dd46588a0a807710e401d8097137602144b380fb130a00bc06b84390076025c4dd808512ce03ec4c280451a3203d42e185bf0c91021606b8439012e26ec01d8085138603dc224409781ae00ec07a871c807728340228a11074a035c038809712ce059c4e1808911ee27e412c80a3134200ec74d8173137500ee00e86650c760184103803a82e702244fc88f7067605cc5a34259808a284406b812f026604d44dd89a1140a096462940a3814635020ddc37f1bc22e920b3c045142204a450684a300e2053c0228a110252283425183a50cd20276366848a812f035c0318087010a27e44e180971dca0ab45024097941a011450880851386128c03889a11d4219b431784d0808b035c19d8a0d00e206ec4e180cd008a281c47b88870c5618b4318865f0c6e19bc0b389bb04ea2e940a78967093a021c56789f908720ab406a8a05012e027213ac2750a21059e0228a07067606ec47b88870c561a6c0b380d7141a018c05380ed1a86134a13ac045140e0cec0dd88f7110e18ac34d81671386035c506806301f209d44dd8a0b014e03b421c835a82e3035404b89a082cf03d40228a07141a23dc5ec8510808b011447b40cd824e0494502809d9bd22682022c1bb1386035c5068063019a26840928045141e129c26886310c6619bc35e8d3b02e2282c13a896702ce027213ac0fd05a905c650683a10dad027606b833b00ce192c659809d014e10e44c2808b832e26ea022c0d70376270c6998a090116021c4fc80cd1342049450683a300e212943178f3f13ee05c42e2806305be28140fc8a1504ea3b140538ca500890b7e0dd89c31a6628240458087055a27e2066c0d700c6028c11580cc83770b7c503806700ca31e44fc806317fa259c47b80d70b7e171419d8a0d0c520dc41ba8a0b058215ec4dd81bb168e03ec4c2809d0d2506ee06b8065037a06fc4fb8167006636640dd46298676035c0328987037a06fc4fb8167045a06ea16fc06700ca018c5fe896711ee035c2df85c506762834038837f0c5226ec5ec898701f606f44c2809d005e1a4c5cc82b709be0b7a314c06300ca019c5fe8967141a0dfc63c89f911ee0cec0b9898689a710e4269417381ae170c2df85c500ca06f40df817289a70d6c505417382e627da268c8f7094b0cec7488510889308fc4c240d781ae1442082c3a11415035e367806700ca035c4e18c790c51035e47b801d01ae283c367833b141a129c78b862d0c6218cc31b866f0d7a3b444dd8449140e12941b883750209129619d8a0d00e2018c675803d079226141d084d0889323dc06b8a0f003a0cec78b86330d7a18b431b8a0d094e1b3c031837f174a22a467584d285ab0b544c242059a1626ea06bc6cf0e6a019c2248a0901162e0c4e1408b92ce23dc00e8a0d0746104c19d8071117e052c415808b0c72198c33686ad0d720814748862b0206281c06b83c91da20dc41ba83819376041674c8a0a81af28341d18071117a12742528acf087204141ba8381141611344dd80f90246035c32082931d750416038806319d600f466c84d282073a44316869d003a0e8c1bf8bd917ce33ac1e58f61020604142ae8c148e6b021c31444498892144640489668893019c3678a131a66281c19d8a0d00e20dfc39a89f911ee20bc2818a1508923a245058aaf1305140e1d385108893281c506837f006e1b3c19d80710a06112450583a1079212744ce482f90561ae2224c4491eaa3f9c56746cf8d9e284450684a3105d1b3e508880912ce1b3c417c9c30f77022431446cf91ee04a450683a5067601c4033882b0d721b3c1e4837106ea0dfc5058a070f7632c2415c33b0c5e3a42413c5931425207645486b70d563c92404c08711cd1eee21c848a8f4303e44dd4735840a239a36bc33b141a01c41e4837512ce021c36b89f88dcb197435a46d79de6284a314c8f7190227e219dca0d0676283c302c3451425134e4c284d185aa282a19dca0d00ce13e4509833b17f2281a232c9bb088732f44d0434b811e1c3217fc34b14250b5607a80f91376026c67b40df930e06fc2a589f680a30b543dd8051075e375a028c2d50ad201440de87bb08b6037c6eb83690e2a226417f86ea81bf375c06f82d500a2))))) (q (q (q (ReplayFast.packedGroup 6 0x76c59a8900808b02644d0809b137604ac15f803f141e000424e803b008a0c9447b8a13141a01cc74880d70c5603e44e18409142204f41dc8be500de28540ed8bc4808b02644d0803f04b2283a01fc001010a011401f80c9140e00c41fd82bf0e16392c23d85731e4103265068171007f00fc01d8001016e23dc0228967003a01cc042849d064a0d3401a8a0d1426281c319862f022a1af4064850307a227e450a858f043d00fe0228967010a23dc0de8a0d007e0c941a6898706fe281a01fc03f14162b1c042403f941a06f400088f7008a259c00e849d02e600fa022c001007602dc660847b160a23dc59081cf04ea075c4fc89f7142212ec50689c302e60112042c00111ee12745048111141a13e41d1807d021a281c1fd815706e20f2404286b884eb12bc25981d682af0434503807d016e000424e803b17ee392c4b382c11d22282c31983751e2104465048a0d0002109405b887f064a00ec47b849d074601f40868a070062284c04286b907920f3c77983710b1e164c4fc830b142a07dc662410d816e000424e81151ca21bc437e40b78002127407a80b712ce044408689c31376048c0ab8a07141a02040a7823f8cda18bc72888f682af23dc05b89670222270c08689bb0246000424e80f5141a02040a786710d7a055c13a810586e20e2c08283c882af05cc50640b7800203d424e80b7140e23dc0ab89c3141a088c19284f9068e0afc50787a31889088e0398e91044618c4508866f1b4107e64fb8e9d13f1055e05b8a0701ea000408389bb047e23dc24e8a0d01ae284a069c12b0cae197c3208b1501a6076c14d824504da0a8450240d782560074039834900c23a441b883750c5618cc505865f0d7a3a6c21c8cb11e720e7c50a8593079d02de07a88f717b22832030ce9100e62f5a001c8f71d22239c590896680030184000835501ad0006506800100c2283c25389c3016e000c508400180020e5c4d080b7142200040308a0f08162824001c3b91701000650689c302ae281c01880d7064a23dc000800303f2259a001c081007633041b8838b14160e841e486b90d6e18bc3558f1700060d72000c8f7141a270c05b8a1102ae281c0308a0f01ae0c9407a822312ce04344dd812313ba00041ce89a08447020400e8e910c5a18c431b866f007a317c76883710701000607a88f7016e28440308a0f141a035c192810d1376048c4ee866d0cd618bc3308f170002035421c8acd057102de0308a0f141a035c192849f074a02dc07a88f700fa088c4e18e690cda19c431786bd1d220f244b3837104eb08944734223844608fe1cb89a084470184102c409141d02de0308a0f02ae281c01880b715720b7a0fcc0b71f3a1e8439041e18d721b943178e9112ce082459089f882af0184169835701ad040e01d81f903c228545618a04810b284c18788f70d4a18bc748803512ce000c47386e709ea07dc59a4061941a055c47b8061140e270c04080d7064a394431986bd010a04540818a1109463dc2081c10304e9045601d837106fe33044b34103816e04945038e510c661af4040841301ae0c9402880ad007622fc08a810312ce2c14660814d02fa0dc43ac876707a20a2c2ac8c148207394431986bd0c5a18dc0408413064a22fc08180f9141226ec1dc814309310456728862b0cbe02dc056871f0e422f644b3802901863e7404689bb01aa0b5435f408580c2281c72886330d7a18c4337862b0cbe270c04080d7064a02dc056803b01ea2f644b3810d022a26ec091814f0946284453984311342081474d82230ebe260c35f4061938602dc15b80611342026411f8bad0109018606b834d14120e8c47b8081064a04942078a1100c2124421c812501ea199474d89bb0136050c0708aeb1b462d7c50242b781ae0d3450483a30062270c0408325016e00ec0618f9d011a027c04c89bb133626842078a11092210e415b866501aa03e44b38bf707162fea15bc8f700c318c403081db1d22259c59a88e682af283406b8325016e00ec15b8a0700620d3450482e102ae2ae47ec42e1941a23dc03e80f50222259c00e8e910c5a18dc01e8c5f06e2282c16087a30b590ade47b815901ea044415b42d58d363c9215bcbd912cd088e040803b11ee394431586310cde053c1df864103b6082c11189f8840b31dc61a40d781ae02dc20b8a0e81af10bc05bca0d016e283c06b8605040a1d1212cc409056d081612c8a09040a0afc50680b7141e035c24f82b797522842102c8f7141a02dc50780d704b228245038c3f040a077672886330d7a22a40ee4259816e06fe15b8a0e81af284c05b8a0f141a035c12c82f505aa06fc17083190676129c24f89c31702284219dc7670eda14c402d838505b23eb2170ca0f1e2a381c0358a1117560b7e20489a0837f17ec0df8e0711350b5605b8a0f0573282415bc4070816284413aca73134109665078a0d140e30fc1a7849514160dcc3a68205894e127c4e1892b1421035e05b8af9037d02de50683e907f60fcc50380b706e223dc06b807d0042394431686330d3a1af47b082dd14120adc15d8a0b14263a242818a1517ca142434941dd958e282a0b8c0d70e9102de1fd8a07141a0fa40ee8325016e282415c817111ee00841028e5082e30fec50380b7141200ec1bd837f06e60df44b38cdf1982270c07a810d137623dc0918081117a) (q (ReplayFast.packedGroup 6 0x33745b489bb03b604ac58e400780022614046808f0145000e00089850116001400489a1048e2844099803b141a001c03c80f5081e0e9450483b3158e32e419281db160e000a00ec005000226140868967022a282400380fd01f6270c4dd80091342103c1238a10801302846a04005800a00745084005800226140128967000a0e2c5038a0d001226ec0488001130a00fc5074005876a00044c28009137602440128967141e00ec0538a07000a016402b80f5002223dc5cb864f06de193402e8439174d001601289670056029c5038001130a00244dd8091004a259c507803b00aa03d45cb864d01aa270c089800481ab00044c28a0f001226ec0488123161e2832002c56b01ea3d541da89bb000200ec08c8db516d204f425b81af13ee00145028ac310e21d1a053c025021a259a004c001003a28442268143001203d451980ee80132834507802512ce007450883b5089a32cc5038339000226141f58027028600ec03780a71342023c5cb864d0caa19ec34f840b141212541b882dd0012035479a81091386129c42340d583b609b40db81ad13ed029e00e8a11028611341da803b01422c245ea8fc11b450076506835911ee01f400e4025800226140128061138500960008985004a022e4dd80fb000d00961ac8025142211340538a09076a001c07a8e67157a022c4d040a786b20094508813d007623dc00080d51376113400380f5153a03b405386c281ab0b1c000898501f60d7c06a408b881e284422684b71a8612c400a87130e6101ce000898500c303f4003402591ee01cc00e4023877212541b88001130a2b1c192849b0166050c09e81490cd219c44dd89c3140a1af407b8005141a27dc2a583c9074e285200eca0f141623dc506849f004a008c5038407003a2822012ca0b07660092011ca0f141a127c47b8347074a00044c2801f006a18cc35e83c906e232c421c801391ee283c50683470002261400f80350812268400986330d7a127c1d28023004b101c5044023816e284a009c001130a04e409f808b1385001e4738025000e035c0de8013064a13e415f8d970635004e06b81bd11ee00940198001130a004c04889bb011e26840468007141a01e4011803b00c23a441b883750c5e282c1608b490af6059450889f7074a037c4e181bb1d1e285450281351795035e47b8025000e2d1c19284f9057e20ec18d4013941a00044c280230026283c06b811111ee2d347484111865a0d7c50440d78026283c5068001130a008c505837511ee0d1c0304013941a01e40008985004623dc0098a0b0e1a317a009c8f7004a283403c8001130a008c01b811514122d340094025941a281c5d286390ca200044c28023015e00044c2808f01221192003ca0d00f200044c2802301ae283c0888a0706720fac5d280250c72001c558411181ae283c2c78a0d00022614011811114160dd41d0860502cd044606b8a0f0b1e2834000898500460444508849f074a04b2088c11106be035c5078a0d02ae270c253822311ed055e088835f057e23dc06ac001130a008c748806106e212542bd843901aa26ea088c0d7141e163c506807900022614011803714120cb41d1816706e20dd450582c10222270c0ab857b1d2a26ec21c88f701aa004a0abca0d14120e8c507858f1422127c096c96b11ed04461d18001130a008c196816706ea282c1b88079094e26a435d866f029e3b4409489bb0af6284206bc58f141a01e40008985004623dc5ec8a0702223a44030862b0c660dc41ba865f0d7a282c08a8a0907460f3c24e80d71422337474a89bb087239ac06a89c281af01e41d183cf0dea103c4e189a11a82028406b4115869a2b1a088ca0d02e623da086c03b07162fdc1608cbb1909037e000898501fa128c11140d58002261407d80910c5618b432f863701aa00044c280fb007604bc0968a11140a0ed40fd8c7b03f1035e03c8001130a26ec07d809100460f045a788f68193103c22140c386e20dd4182802d12cd02de01d83cf1de6164c4fc81ff142902ce0008985028e04f40a189a1138626ec07b8ea081331abc47340458772017a01fc8f71ca218b458680b2803b0d5c0ee4001800202dc01f801d140e011450480c3134202645068115019223dc06b8ff112cd032661f8397097e051c15240c3941a23dc061804514120074503810d074e2f9450a40c3803a281c01f8a0f01860d0447b40c381be26ec08888f713860074503803f016e000424e803b019218c43378ed112ce00a45828cc101861a2427b4111803a281c05b80010076055c50884b7141a045447b80d70222259a0abc03f040904465828aa11981037e00e803f016e037c6828c3f1cf1037e06f803f097e000206fc01d007e02dc000844b189239e2064c0211e2d007600e8a09008b00fc0df401d91ee28340648967003a011415f803f141e000424e83471d2218cc35e80d706e20dd450583b3092a037c4b5858f0222209c50a4111893a00ec5098ef313f207dc2ce806e81bf00ec1d283a7142228542478f930645035e01f8a0f068e3a4431986bd0c6219bc03980b7000212741e483a5074e0e845088a151416350c06f89bb13f23b4404b89c2819302dc59088e6808b0afc01f8a0f016e000424e803b0132026c4d089bb025601144b38cc1141a0964042c38b14160e8419288f7142601f408286b50c82) (ReplayFast.packedGroup 6 0x28544fb81e9091a32b200ec009077228444d0813311ee01f450a806b00da000c5058001130a0074315862f0cae197c78d8447140a091415582a101b226ea00ec009077228444d0813311ee01f42798001130a007c00589c3007638bc00e8a0503de0ec42c783c31b2e29840de865912cd0076035806d17ba344c0e688a71aca355a004c00b1386002400087111a81002647b801d09f200044c2801f0006282c50482bd0752283403e8009006900764d08a0d06e2000c505800b138600ec1ba837312ce281c0168f1f190a33f407a89bb003a020c022401d800226140018a0b14120ea400589c3081e284409e88f709f2007c01a80d30c55002e01d800b0252283403980810946259c0138a07004a0dc45fb80f5029e19b402c800b141a128c040807312ce009c503803b004a0dc45fb80f5005a015c00e814b0006282c0008985057e030c18383e90902046401f89a11b26007c47b403f814205da012c00b141a128c040800314160eac0948001130a00fc58e86431626339c33e80f501ee040407f89bb00b201cc4b38027140e00ec1c8802d141a000c0058487117a22fc15f8055134210240128a0f142a2fe42cb859100d627e45568b8d1a121a0202ac03b00e6259c0138a07005a014c0de80a1189a2fb400c81b104da09dc0af81ab13ed00fe0398967004e281c00e800b141a128c040800314160eac094805500b23ee450a81e303d227e44fb803f1a12163c07a83cd1bca053a02cc4f90c5e28340408001130a38bc47b405580e6259c0138a07005a002c50684a3010204a40018a0b007619b435c814f157603d41058053008b074c4fc4025804e281c00e8025001500fe0ed807312ce00ec0f489f7039a0882012c40f1f72282200ec00b141a128c0018a0b003a0114503401d864a01cc4b3800b141a128c0948001130a00ec47b801d010a0092013c0031416002c50684a30089009607a8bf6803b007c78b8b251a75002e0018a0b00160e84506400b8016283c01f8027142a007450281270016283c5088001130a00ec47b801f00f63c5c012863103d619bc69b80b3094e2832013c00b141e009c01fc2ff11ed009e00e8a0503de049c000898511ee007c03d8025960e3c5a00ec00b141e28440018a0b0002261401d8a0d00e6020425389671586285447b801f103a0d1c78b896b140e18cc2cb86bd13f20414112400b9422007427c8001130a284447b801f00f600d431986bd0c56197c32b862f004a000c505801d14120ea4506807312ce00b400589a1011e04940628641004e050c0a489bb140a0a6c5c7400b942200940398967005a283400e8a090006282c1d482bd0002261447b801f00f600d431586a10626175c31986bd0c5e104c01d88bd117e051c0138123019a049c4dd8a050142314c561825b142a1c1c27d801902be002c04980950b720f6a013c00314160ea415e86a1062600ec32081db020601bc4fc83bd142a2f2c2bc89f7007e0f2a012c0031416007450483a9057a281c02a80250d6e009c1898a0d0102260c02c86430246049423240598b1e13cc0ed85791872285202aca070006282c24e8a0d008b207447b40278006282c00e8a0907521a8c35286b9004a1274506808106e60f22012c00314162834355830d06b5008e01d85990b2627e45628a14803b000c5058d33140e0aec50683a106e623dc72880098c561a6c1ae40059f6e1242001c001130a000c4e1800500c2259a002c003138600145088129141a001401280f500aa283400189c3000a284425183a501020dc400483c903c223da002c0051412000c4e18a0d010200044c28ac7003a0c944dd88f7032e10e45b08022804b000c4e1808114220164251814e803b050c02240058006270c5068001130a007450380051376024409180f7004e017c02e803b03b601bc0a480251409009e1d18081004e194a002c05f00aa0e3c1c680050c2612cc66e405f941a000c4e180810002261450880590252128c0a780f7019226ea02ec055141a000c4e18081000226141da83611422016409484a3029e03d407b89bb081e31344d040558006270c00e8a070002261401d8a0d0102017c035839f076a284402c81290946053c07a80f700aa26ec47b800d1ca20174076405f80e2283400189c300022614004805f1412125465484391376065c47b405f91ee283400480710006270c000898500be127466e86ef1375017e506801d140e3944318866f074601c400189c3010200044c2803b016601bc0ed807900be26ea03cc12301ee178a038c00313862834040801d140e00ec50883a50252128c02c814f01ea015447b80111ca20dbc02ec62b0872027202cc01d047e281a004c01d140e0c941938ac71411000e00e8a070076283447b807d1ca218ac0018a09076600240378b69197204ec50889bb140a0e94382802583de01c40f54009807628340018a0907663a2400489a1003a281c47b8e510c5e01a450688f700fa00ec0128a050262239c04b8b731dee27da012cc7b11cd002609c80cb01322c7a001c01d140e23dc72886330d7a18ac350862f00fa000c4b3800503ca00944d08d41001204e400689bb00b204bc50883b5170501661d1801d140e00ec58e81db00de0edc50a8bcb0af2078c4fb863f13f200fe1b88c7e804b0e8c002801d140e23dc728862f00fa00ec2078a11096a))) (q (ReplayFast.packedGroup 6 0x36c11c41218472157c0a0886f05b6048208ac2e90472013414185d30bd21be409180d30229048e14180db0fc5045608a87e882431fa40418fd4822b020c41140db9042020e1168620809b179408a808305d2016c091847f0ac206f405f812b04561be436c84eb09ca013416984c70ad236747cc80db15ea117208ac1210e51020e2b081bd010608e46bc81148107020c094877a825b3664140412982460b642b084df1f4204a41698f5d02573ebc2f6412989be3e8409180bf0ac2371461284131b060a2464540838ac22c9a026c48109be02fc4ad8ffb16163884275804d05a637140418f7c811702fc0458300824b080c630412380a2158429c828913a5048607a823900b63e5437c87030d32039e0738b388227044c11c855f00b60484091828d0f0d048e08987bf0abe08e423381148243044c3c682390abe11bc08ac57d083d044e3fa88a10f8205341068b391bc62492004c0090edd044600b856b09ba06cc086407f80f601fc485410d8aa23cbc2aa41059912077c2a941038e4614d479341018202148c294877282031dc429a877681ff0664036816c800f001c3a040fb8d8a1d5a07cc2150ee503de7638c7281db085410687ee81d709fc011404b806608f4383820f15de300c6b0804b02f213b46c88f4d0909039e14485610cfe3b844ea40df8b962b2a06cc07709f9035e23c879b0f11035660e82a30461034e2af8c6c800b0da40028c1a819b25646e2402384d205fa00ecd7b003a008a064c6171bf50316161853e81470a2405140c387c603aa060c53d0ef102de12282e8816713647d340b18b12143a051c55d0389008e2b680a31af608041768022814f186443b8585042d028e1758200814318547e340558bba159c65a8054813b17a437c86ff0cfe188c36d8b1b1b5d02661738c9c812b0bec23f8a970bb50226036836e80c30bbc646842500c20f641ee8b05162e2cda043c22d043a16740438a3303a6072c0be82810b42211404480951a1639d41818a470fa620ca04aca33005e05d404d8019045a03844164089946608b4140809b02ea00bc66d8e79128e3e92043c21d037a20ec2ce822d04d6091404a80650112021c0cd827b05020944127817d108a09040ea885101320dc4680878f17822a7400a85c7098e130c26a8553124e1e0404e815d19fe2fd46c084371f3d02763c082d310fa0e241ff84130bda1be436c84e71d05026610e81bd045a167441d826b012a021c0cd817d108a022413d824f048a09040bd8175049a09440328099013a006416587ad1302242204ec851002a08ec1b78757126e25dc4ba4003933225f44fa89b500061ba204ccba30241025e1758176812b3f041434093898e139a048c5df045631aa03cc8ff147901de03b84290f0101de03b877f00f2038c04887750a3e0b643bd409180f2038c02d808d84721dd203cc07d00f21dd2045c429010b09ac4f7408385de11fc2128429017e191c585895119fe3a2c6798a1d1ef501e603c84130bda1be43658083010a2e1439487570516157c6ac408580f2104c2f686f90d96020c16c877b0ba6397c3ab40839bda0d641b48a930ec901f62678e5a80f310943b7407781c6104c21284290eea15642c7861b1b8209bc1e2406f83fa3ffa022c61908023fe428d84cf0ada388c30c8ea70aaa30742c184f118e6321c11281cb02c200cc5c9807700de022461d822d08e211e4052849b18422b545ef84c112c231045da8dd304a2265402d88b71fbe011203bc56d099e15540e58e23162101d6769890c80e73a1c4f8404380862b9c1b4893e809310d419940438ade0124573861900860ebc4ce803300a60da4677404388ea15bc1b4804314f211540dc8eaf177501c65188a1b033a24ba022c8eb11ca234448880f90089010e2b7847506d23bac63e8bd10aa618d407385c11776114402182ce809301d41b4847500e6012422a807100ee08645d08c0480ef0da403981d31c2e01c203ac369039e01ca038c07108ea11441f18073009e357c4a140738ade33ba038c4751abe0d944a24061884a2be4403405f9ea205d4060405d889e2a7202cc07500ee274202ac4cd09e22fe478e404b80660c1c214899e808b0c443cf403f851e301c690403b8ab21dd201acfa10bd900b677785a0804f012c0ec4025978e35a2011cc9d1e3a00cc5ce401d869a3c72009cb53195d002e5cf8266801308dc7ac883e800f0eec1a7400394de25f41bb8a848003000c0008a10800700945038a0d0006282c011837512ce00b41b8800b138633f44dd88f700fa007421d80128003002c4e1802306e200945038009000e28340018a0b06ea259c78f802d11ee0c940008985003e01f401a862d161a03d467e89bb012202c431986bd14260e8400e8a0f027a105405b402391ee001c1928001130a007c506807d006a18cc35e800314160e84509801d141e002c4e183c90796127c508813d0045009600e8a0f000e0c94000898511ee007c0018a0b07d6081c506401d800e23dc004800314160d345068a071ca20b54315400791ee001c503890f0e91001e00482bf06360ee45088a0d1b1a37f447b800b1386000c5058007003a32f45c487bd1376116421d8a1306921d0a00ec0090772284447b8a0d00fa28541cf84f3000226840998025003a27e42cb81e307622c64502824514662c8a012c8f700fa) (q (ReplayFast.packedGroup 6 0x26cc7f98f9c809702440be821b1be6317405a8881146602c4062804b0be63c5420240c585e2083a05ac61504620e2464840b382fa3b7a058c01b176502462b686150b5d007600e8b90810f357c1bc407f92e625a40d088d280e3185c1078c9480b309ac51440498aca000c6fb8238806b038478484771b0d00ce01980e3000500ce01984cd0bc2016c2f2822b02f2060421887611e9a12447078a8c806701140be8003043a354c0c08179045613342f081290df2016c2e48863119200cc01a857d0d6200962ad8563004900d61158da9000600441208d53030205e426685e108fa39b40548aab1e9a33d4164835280673d346b5403182521be42e486b10bfe1d92012c55d10f1004e02687f08023009400884cd0bc2144c6718df903220c5c26685131aa6159c60e8c3300260b3424a4025899a02cc2f08567179e08d464d8d730485004626685e1062e14347158aaa801b02d437640038e9200340018328801b003400180110bc200940188253198500c626685e1045636a4578822b0e0e0fd43d18fe2804b00442f08003045602cc0128c59025631aa012c033002200c4001800d04a638c41628025009100ce0088003001a08ac01888450bc21c1c01982531d9d00ce5258917066a294c6228242806317841158269012217ec1f88fdd0b8d004602c8023045600c402c853b001a01c412b870700220b4c001803318d60c1c23f807f02ea04e47c585c70826131c3c080350df21b64273877480ff00cc062407195e2004601880590a76000c0388a4b122e0cd4008852080e3003402c80030456095c3838c4506650166006807100b2095c0584071800609a4466403180e200c400680030456374c03f8843010e02fc5dc830304ae38fa043c0031ba6202c03fc04516ca0cca038c00d045601c4121825702f213b4115883718b101c60068af104ae374c001822b06661c1c012c4350c3200cc012404980060cca006c0030666016413480030482021c2de85e104a2095400680490b9e16ec169841308660fdc21a807100fe12ec389407f845609143c080f50e6638b40ba8c5118121074713807f0e2e072c46f40f58bce1dd2038c41305a61e0479580350bce1bfc3b9874f0c4603e42a04049866610cc21a8c6f1caa379a006c05904d2000c0068045009100360be805904d2021c2f08255043a000c006891500e1021e02c8269010e02c6058800310ad02c60bc84ed00660bb454b8524810f016413480b100660904001822b0e0e31ac18380f51b8e0ccc1f88b991592171c71385470a9a10d476d8b7f088a021c5a040f58162016413480330482000c07a80c59732031419940f5845631ac0198707060e11fc0ba81390aea3e2c21a8105157e074c48a8514816300cc11580b1177202c400180f5006602cc0c140f580b202c40198241045605d47c181390b6a3b9a058c17909de000c02c826910ad016600188cc80230fec219400d80b614bc45b400380060164058800d057e14cc11580331079003615f80110a6608ac00683ad1bfa2b1c033806b15f6099c2838fbf135e0c22058c003057e14cc11580f51c5202c207ac00309aa37f202cc00302d20162058c3ad00d6031a02cc2bf0636019c03583b3135e34d42b48b9a8023004426e83ad0372155a008c2bf0a6600440068cf900b229647df83ad01622e7202cccf9001a0afc26a84cf1a52249a008c22b18b1000e0018017002a08ac164801100b23474190806d032a01ac6d182cb0bbe0cfc219843508f231d202cc0030fa608ac12882ca8007000c033831a8007000c02c8fc107760cfc3e9824d04d214cc18f8433086a363c6fc8fa9053101660018afb0635000e19f831b00d61f4c1348533086610d40018efd17560a62001c7d304d210cc18d839f00d6019c563831f1b1a14cc115824504ce07b40c78343152e0fcc09c8181043616a442288e30056000c0aa80f510c628dc517896f17b2242a001c13100b2000c43181ef1346262a0a0c2a31bfe00b209fc3670ce903de07b8c04827705345bb413982f62a5a096c1890e7503c60e88d1a81df15b40708fef099e30cc00d812c81b305ec0ba80d880ff03c4077801500d201ac2c6405980fe01644b141359fde2aaa099c22d109904be540894a8257005427b8b0a8253016c7ca41238ae63c1c7cc40db8242179409580db04720ba409789570e9214dc094855f05a6174c09185e8825704a42af804d0472036c09082e902561f2c3eb85d50a6e0b5c2f48ca30dfe1fb431182d90fde1f7410a859e825704a402680db0242174c11c87d908ce157c240853705ae108c1e085e90df21c0435486d5070e385401b814b1b9904a602682e90fc608e406d812105d2137c2f2812f12ae2e8c5cd812b02521d22095ce39036a15ac6bf891b04ca154a094c23905d2036c09784810bca048409484351d5504a611c85e50242036c17484df025e255c095842317362e8c2b58b491502153c2aa857703522224094881f15322002094c0db047212046da85e5025104be2e083e107ba0f7c088889d0cb60062095c53705d2174c2f486ff0dc61ffc280823901b60ba42f284811b6a21ac094c2d90c35048e37c86d912a5048611c80db0bca021208ac28310b1036e29c811500a20ba402685c90ba617a437c868b024210643f180db0c0223f4401886119a20f5411440db85d2) (ReplayFast.packedGroup 6 0x2c2c7e68b2709ca1dec26385e10b8e0f9c02380348177090405d808b0456181c26f818302c62c9c36f877a8117137c2f2823904d6022c116813314663b1c7e6802f030605a4154883500da0492045c0750f8d00e6304860709be0104005808b01b6013402d81290df21b643658039017e256c2408f0d09d21d9473680cf0fd610fa045c5d30082181c21280b70a72022c2f48c3f0df20b4c72640b78082109406b408b8c0e137c00785e90df21b640668d1b0dc21e0a03ac53909be09142ea80b70092036c11c847d0a5617a437c87030db21a6403a808b0fbe13ac07a810d05b61f3c0a482ae821b1f443f382ae81eb091477182db138101d62ea8539048a08e406d84df0bd21be436c8049016e018403a8ee301aa270203ac5390baa02dc12280db047211f429585e90df21b6415189b709d601d41208a4280eb0b4c26f85e50a721754122804901b608e423e852b0bd21bdc343856b02ea05ec151826b1976090c00a84db044e0b441248e2103a601d2077c4df098e135425c84e481ab157c2704061884a0182037c2e7099e159c0bc8aab1c3a21d4086806f01ea0be2063c00b1eca13f400b84dd02ad02e60778090810f159c60e8e6501aa0dac11881b7010e169204bc2450266031c122858f0242025c4df82450b1e04842ea817d017209c40d48e650aee056c3f1846b0fd102e634686950171025e30485d50e2a30dc148868f0d8217ac70280970eb50486411846b10420ba41b4882902fa1282063c5d50a6217a43818699048a0ba409980b98c1202e42358859104102e642c8822812b1084255406391d21d92013c0dd036a04bc4a58553004e13547424061817e37c47c2830080bb172c787405387060102027c29f00b9010600180408053013c3c0802902521c0c34c871b0ede339425f814b199e1dfa027c02909be013a014c2390f0235243b7400b8052002c03087810242018c3a5805302f20604175809480c3109434480630016142c0304063801629541c1800b00c61d2c24880b90546031a05cc0b9113d031e13585d9148102e60908b4280c7018c05f82ef08fe002c20185b50b820f8405c8f4f07322b4c13284e2817315a428c40638ad211fc071874b05de02e47c380630dc102e611680e30e963e94031c71716c5014e01b8792809f376c011400b801615d41778053001615d45b1804f08fe0bbc7c380631f0a0ff2031c0b904560fcc68e400b801600a6177842906ad002e177847f0ad20e4c1b38b63001633fc0148ee700a5002e177800b07e60d5a005c00b0ad211fc17789190e26186c1eb805382ba0d4a005c2ef08fe15a40b0840307c2002c28c81651281002e23f82ef080615a41c98b6306ce057c005802b1e9d002e2de800f037205ac0298063018e002a0b0c2ef08fe15a41c9836702ca3ea20afc5c5144600a467f415d85de11fc7d940c79756031c1f0840282af059408641559cc217a202cc57d016901060aa804902fa17940208157043a1fe4106805882af012402085e502fa08741358eec82ab150c3a4415390c60aba0a7c7c90f2221ec3ff4149841a08543f0414790da21ec3f140498bca1d243ba853705d20124181814704d6291a0a3c79d0e9101263ba82e901b601244db87490a6e08e42f285d304d617a45528d16828715643db413b9aea2e62098c5df0bf1021e267856718660b343078bcf008a35540438d991c7503e62b38f1901f101c66fa80708113133c2b3810d003631c404484a08257000c20240a784663f0413d8a6504f901860308918814715c45c58f630b0e20c2025c3a516cd00fe73987a48073044c74f40378072091411c8e430f8200dc01f804b0fe900fe439846f09e6091405184f3048a175401f8fc9194e054c313818900020534414823d014e2282051c5e5116222cc7968697025500de12282391c8600e427985d50bca00dc05188b1116617a43818699025700fc37d40a3806e091411c87c11c8600e427985d5007e3f240958152806f091411c87c11c8600e427985d50fea00dc05187030d322ce4095c14d18de2282051c5d51f9217a201bc5690bca172445888b3042215742f48c650df215dc33f80b30eca0da42a98cef035200dc0514039848a08e409581310f8200e47d08ea70b023b6c1b488a10e561d9201cc24504721f04721812b026200e47d0824507ae16045ed81a9039634844148ea304e214ac3468d4b114100e612282390f8221cc2378e43025604c42e487f51c6e00e4342860b10ba044c76a8fa0807300e449281c7042206a41eb88b08263091411c88ac8257175412282390bd21c0c34c86ff0c461be4365812b1c861f0445682af056a0a3c6908297007e05344b087f51142033c09888b11b5e2a541d386911d4904c62b28ea71daa25fc1ac81f10ec904ae2ea8245047217a437c868d115a085410688b10fea0f5c5ed81a904e220a2082c045200637dc37040f99d1a39ea07ac0dd1bfe355c0fd8526818b083c2fe40b59b5e2c6c548404182fa000c7748040816717fc23186b081631b4c2554091803619ca020c045003a01040018ca701620a2404840b1800636ac3f887f70f9a1e340c4814d02b22722048cda5041a0244798804b0e061e5c09d880e8123213c45187c308462d2a025cdc316763cc200ecdd3179e02440be8df318ba007430a804b1a9e02d444080b302f2)))) (q (q (ReplayFast.packedGroup 6 0x9e406780271ad61d941ac8d3d09c900de74081290df2001c00281430db2016c62781290df2001c7ea85c90d823d7c3b2800502861ac4009817b0456050c09486f90db2016c00985e502ea13ac0778f4d06f61784447875d1b8100a60038005028604a437c86d90d82016c00985c9170a139462784c7005205ec0ba80371ebe1044358876511161e9c06186c6806f1e64014c05b000e00140a181290df21b6427284c7189e004c0bd81750ef6178442088ce800f04a437c86d90d82016c00985c9170a001c01480350abe313c01b805118c6187201bc22b02521b042e48d0d0eca22ac3cc80a30ef500d6014800510c100a602d81290df21b640028028800f016c09486f90db20014003802981aa1d5a003c05b02521be436c8013000e181c1418c4f10462f6c448400780b604a437c8b85000a004c43084111a1e222a002c0050082001c0098c6f0016179421886b300520f5c0e78b7a805300a42ba8035039e0f641ca854b0b5500d67858350805315d40e5835107ae3c2a002c04105c60bcc009800718de002c1748d810052010c23a8369006a1e2c072800480530104003801305d20b4c09486f90d161d9467d802906b2232c637800b11161c0436a8c2d0f6900a663780410016222c3b28d5b0251001e020800b00260ba409486f90db2016c2ba85e50052001c0ba8037007206bc0da803f05a60bcc025836306d20e241c58ab50c36013c026815114b5013e3ae851d0ef901363fd87650082002c17481290df21a2c67d87990f723544803404b802615d417481290df21b6402d80930a9d00fe01f8e0d12f2002c0ac8761086201ca01fce8906a500e62ba80071e163d6c26386dd06a500de2ba80070db23a14781803716fe0d4c169838b09ce131c5e840378aea002c0038f030a92152c1aa803f0861001e0058d1515ae0b8c01c8431000d00a6009817b00260104174822b0aea178426a85c702ea00dc005802908f600e456080190152307c7b6801309aa0104005822b0bc2171c0ba8037007e0d641e9804b1f621ee438d8e7680971d9409486f90d961ecc4908440807f15d45e881cf157d00e623d83671f5500a6174822b0bc213542e380130aea17947cc8029180e252c0278c1e8053004c2ba85e51f320104174822b0bc213540ba80370922002c02887650bfe016c3b0843100521c6c7438d51114a02c201bc7b11e99001623a8fcf059a39fc60d8795000a2fb457585bb00da05bc1334035836631f2010c4510ec9004e39c8539007e04a437f8623002636bc0104013807e04a438186990dfe188c39c804d093a004c01b837100820c9429c803510c63adc15a81ef024e008454a83a70102187c1e44021807e1ce42b0804d0042127400980370082002c0428035112600e4025876480bb34643b2404b8e2a1ff4375403f80261ce4026849d05d200da009c085007e004c24e804d0faa00fc009849d009a1e3401f8013093a137c0898041047204a438186990e021b54026858f006a11a4192849d0bca05340a382b50562002c1048213052a1fa439784ad0096025201fcf77011500f60948e4e806f004c01b803d02521c0c34c86ff0c461be429c803f10f2034c449403f80820c9401f87e31b5e2a545ba8a67074e02041e481ef024e187a01fc085006a034c7ea87e910c6072201ec08500c2010201bc5390bca137c0248a55006a00dc37c85ed0bd238142d985b1007a09ca01bc0370bca09ac01a85c9043a00f43588863118100f60428075139d00de2b085591eee1fe2009c013004308e401a80410042002c21280371ca604a437c86d900b6172427582d3187e02cc3b240378082008400584df006e157c01f40378b9200d411c805b02521b0437c86d90042010400584eb01ae1eaa010c05d09be00dc01a878d047204a438186990dfe19dc37c867f0db2016c2b08cd313fe34ac59c820d034e32645c284e50392070c0d2802100f600f426581e70c7a062a02ec23902521c0c34c86f900b6039c11c805d016e11b43f440b7810a209409486f9006a137c2e486b10fd238dc3128ad880bb017404287fb047204a437c80350f7235b43c6405d8eca118c04287fb047204a437c86cb0d8200d426f894f00ba00c43ea8e370ff21fa40688b3306b23cf2042c0850117013439c40858a7202dc23e852b006a033409486f901ea1d942ff808501be35b43fc4085806a02dc042847d0a56033407a8765008204a4381869908be11840458569092e14641cc828f02a5022e3ed808b10bd03d60708cbf1fde3d04569829d1c3a2dba066c0b7010a11f429585d30266137c17487df006a1d942ff8d6b10dd021605b85e509be03340428048819b043405b847d0a56137c3ef80b70082109409486f90db2033205dc7df006102de05d80f5016d0436005804081eb0f7423c823909be04ec2f081290df21b6402d80410ef61b4464640b78176137c53580b681af0b4c16b88ab0e9234b43b240bb847204a437c86d900b602ec5c280d70ac2313c4a787a70496022c3d440d78472016c5c281290df200d426f8e050f0a035c614872c81af1f9447e40bb8e7231bc11c80350ac2107c11c81290df21b6402d80bb0f66309c66940bb8472022e09487030d321be433f8b75051e30140d486da807310e422f8030806b257c2be808b02521be436c822b00b600e430384df0176) (q (ReplayFast.packedGroup 6 0x2122033c90d00ce28fc01d8a4280cf2adc002403395fe0012016c005041e00b403380331495019e002820f00ce00cc002820f005a2442033c005041e00b401c803b1491017e0838158805b04ac002822d146600bc0018edd00be17741908067005a239a02fc2cb194238446c6806b118e212a025c0050c1e17dc240806f00be11e42ee801308fe012c1aa8f1500da019c1dd82211d0e056418685950ed6056424483c513d101be002860f018a001430785f70bba18442d2835507763c5202fc17d0c1e017c030c5b70009017e080801308f20c340ac8008807b29dc543803d1269012e06280048043001c0104033806600e402389128067012c48b4031803600ca013c4810036001c0188ad3017a009c470405b81363a4a02cc6150009015e02b89e513d600e4478405780ae010402388f280af23bc01d89e68043004c010405385ee060a027c00700260ffa026c04d102e14d4408404d8a52148c409404b80822942024c13d0925011e1978748808b0cb43a4404186621d2201ec3350e9100ee1a4874880730cdc3a44037868a1d2201ac3470e9100ce22987648063115c3b2402786da1d92012c0e90ec9006e0708764802f0f943b2401588ee1d92009c4730ec900160028780800f0f743b24005809e004c0028015000e00cc45688150c4e20a200ac015000e009400985e51fda219a00ac007004a01040378bce800f004c01285e5000e159401384cf01223c1c00d8baf0aa208c423b88af1fe9001e00a8017000e004c012800510a626fc01a4017800a005401985e5000e04a4381869900b6004c01283710ad20104384832510a608744068f99093a28dc3ad8a3b097612cc4e88ead01020e941e486b50cba0abc1498828802b00cc00980150f8a1d947f6802509420d642b384cf031a001c09486f90d9608ac0c08179132e2aac70e8fe5106e00ec67980ab019e2ccc3b14015802600cc2b384cf031a00940c080310112005c00a8fe500d203cc032805700d200ec6d182411b5a045c23e8d4c8063004c250802506da21d45554007800e009a009c0250082009c2b3801308fa06040bc8031027e0bc427f8af51c3a029c44b4031804e0104012817d002605e423e80311662326a018cbcf004d004e012802700261d9401885670082104c0638d808027009c012817d008e004a018c0330bca0094013817d017200f437c868b0bfe00c41f7805300a222443f488930a5a17441448c0a806302b40188027006600f437c868b10d100c621c85e5004a009c0be80b9099e159c0198039006e048c0184037806e009201cc025007200de06e85e5004a009c0be80b90082014c555888b027e00da01cc0270bca00940be80b90232120c240888b006f1fa44308dbd112500c61168a3312c229c41288cb712aa171a012c037030201340bc8041007236240be80490f0a01140128031009608742e98d3902521be4345805b0afa218c3f18e050fd22cb44dc8cd106fe22e2024c045009600dc0be81290dfe188c37c867f00b60162022c0310efd00ee0348c13062900e6018803702fa013402581290d82016c2e4821d004a15f44318d7911921872012c031006e01340be8024806f00c402581290e061a6401b8039000a390a01cc00511621f047ba88a0806f00c4002804b02521be402d85c9007600e401b821d101a3f4c46486b0806f00cc02580450062013411580410ad600dc72b81b5053a19142dd84db1c323c2c1a94039806200e2022c03b0062001402581290df2172457187f30d6200e60028038807700c4026804b00b6010400287af009200dc40682411ef100c60278031009a00ec2f280310096016c02084cf00fa106c218815900e500c62b2804d0096010400280450a563b544bf845b014a04141428e37006101360268041030e009a027c005009d0136002804d009f05f43ba404d8082002c02581290d82016c002821d10c6013c60b88c90099013e2be804b02521bfc31186f90cfe016c39c80b50efd013600285c911621fd478987c0809702340be80331b4a010402588190f2e1f342968f31041a027437c8703103619fc34c8045030e24940a7404b8066329c01985e504d6264400040498f5e21942128c2a808734c43b2403f89aa3a340c9858b1eb500ce0198026806b00143ef81290e061a6437c85c901761ac43f980350fe900ee002811310e500e601d88b0806700cc07c803902fa179410e826b11cd00e66bd83d70b023a9c0b282c10082354c0198087063900de02f8040806b32fc14789fe804f00143ba401390ea04d2003c0e3008100160098005000e00d400384df0bca009c02480db14aa08e2013c0270abe001c02d81290df21b64020822b006e139462784eb098e0b4c646803918aa05643b489d88073001c013855f00b604a437c86d9006e13942638c4f0456300422d85c713a617842bf40378902300473a403587ba044409c402998ae3b9a013c0050ead001e29c8027000e08e400980db1a1e001443c8027000e08e40098005100617542f487030d32020c08a8820804f001c11c801301061cf4013846b0a720a0c37940278e7a14e400382830c02157c11c801301b6343c2e481550df21b043588f5f0eca201404b8892800f016c09486f90db2001c06a8034800f00144308005000e00a401b82330026050c09486f90d961b6402d856b183e) (ReplayFast.packedGroup 6 0x25846028019099e027a00cc95d00590026013822d005a006c00883ed1bfe00a403e802302fa13346a980450b8e382416588d71556006405480090cce17fc01a4023800a00446ab822d1c76006c46c80370ede3a1c0118063091228f201bc01b020623fc0198062805300a4080877b002204b40118a02805300441f68d57172a009c0148e64806b000443180070afa1c6439389310b9a1a0a014c22d005a00441558bcf12ba3ccc60e82e71bd60022013c01116be0a8c1f6402180021d8c3ab87390b9a0a24551401b801600443bf877b004614a40968a02802f032c034859d1dfe0fb2009c08b02b1003e0058011194d0036008819b0b41000e01880031311002600b80aa800f1d8c000c001000e02440174007801200340034009805e003c01a8009000201dc025808907fa3aac1ff808105ca3c540358d570732016c03b8001011202046ab89610011003e00780211d1200bc03b8354801f003c00680130772006c7438056803701dc7034013801208b471d400f804e0022006c0350012002c0098481005201d403b8cb7064212a41fd800f001a006c6ef400f805201dc03a800b196e0c840248033001d00a60098481006a00da009c035002600a401bc3fd008600ba014c07502b1004e0148012806b00042de806d0111003e007803714ee00ec496400f951624f40208a7e80130044007849d001201b401780431b8a0562004c00f006a12740044035805e003c1518b5f00ee276a007c00f0ede01d40058479000212f4051802f00860d4a007c0070edd00261868066800f000423c80750989000601a802f06aa001c0178035001e01c400880591076028c00080e3010e32dc06c800902062362003c02f0c1e00d47b2800700620ffa007c60f007200d40238e97009e003c11785c7000f021c003830d00b2087401780e310c6191c0198078809f00bc071860f006a014c3c44047805e0c5c307803502ea04e47dd404380620d54172800b0646025c65b400181fe000201cc085000100d603d80008053056401480948017000401a800b00f6104c0a5800502b2353401c8ae10086184422d84810906005408585af0022029c4b0895f0bfe1f7c02786b1008e1a546fd80a4809f172c2e6888c808f17fc3ef80330e1d010e00880051a9a2c0400580051a9a00e402180a71a9a2b840234043800201ec03e85a30c2613542a28512807300140ac80390022020a01cc0010016001403d8159196e00440538ed700861c9401c84d50ad61554746804796be0fb2021c001001600140ac8011014e01ec67085710b5e00541cd8b2b16be00f6019842c807301f401c82c718861eb201ccdeb002a36d201bc047007224d201ac00b0022015200cc07d09aa1cda005c001048201f404480870022353400581750326135428b817b00320c5c0174019801601f4044808702b213540ba817d0c1e3e2c2928019005e02a47b68928801700dc03e8089010e056405f807d0112021c01b8cb7170200f40ac860f013616d4005831b006900f6027805f00b900de03e8089006e021c0ac8043011a01440a5803d0fd20a2459c8695111a224c7f4853513a900f603e8089006e021c0ac808d1a9a3d2c00880a700a2052c01e82890e7100f603e80890086023439985cd10c600f46c540438002183c306807d099a2e1c04c8aab0482027c736403d8bfe23140218b5e806f004403e808d0112087404380a7005a218c04e803d145a00dc515409d920e28d401d8a3a8137026c1ff8db702120272056c59d18b900d60198034814f37fc5aa409f81522b92022c07d198500f604f84151dc500d601e8035125a011449c4035806a010453d40a581da0aca051c3b900e3012c1918b9307be0ff2002c071000902860508004803b0074002405580aa001204fc0c90009027608e800481370cac00240979cba001204acd670009024e6e7800481232bdc002408d97220012045c42b000902262fb8004810f185c00240858be20012040c5df000901f62ee800480f717d40024075884e0012039c1f300222c02037c0111db9019e033806d800a10a40174067809e00c61208000805f0014107800080533e0409e8be2802300141348000801b00540184003931a068c46d4001800a000407580050002000c00681631b7600bc11585df0022141453a8018802300140008dbb005e08ac04f8028801b0014000822b0bbe098c12f814517562bc2000c001160200340a088e6801b00040068b0104b90006008800d1486019c00081f3144a068c4864067830a0972019c4890edd008e10a877e80232c0c0fa88e6801b001414780330bbe08ac6e9800304be098400680111bb6063c0c88429026232f4306860f1b76291401783971756265c08d806b03821c5c4de4011800a00cc115828f0bbe09840028023001b0014001822b0bbe00444d58dbb001a2912019c03316bd01366a98ca680670014147803312c23014519822d005a026c7468165005e00640368b2f085239e400d810f061a01bc07b86c901e23b2c30985ef059631643d684d700ce01344ca406780ce3af2037c02d19362f3a036c005146600bc1478c0502ca258404d802d00da326c6078d9f0bf901b61478ec71809019e000819f134900ce0028ab700ce00cc0168b5e80cf00cc03382a31bfe28cc0368005005a10ac11680330c2e0a9c262406d845a))) (q (ReplayFast.packedGroup 3 0x44004806f16be0a8c0398ca7000a014400780030e7a002c43189a71186240c4e5896d011e007c07e80af0ca23aec31c8eb0801700446538163007d00260088009001600345af400b80123ad400880ad001604044c98a18801700c4004821d037a0044056800b03a601fc00a898d135a27842cd8bf301fa0d2a00ac009043a00c40e9800500163ad400880ad0b3a20ec24c803d0c06040c00a8136801300c40138009051e301400c871712c2006c010806317de047c17e803311fe28f415689f28043009c004828f180a006438b801b11ae1ca200cc28f180a06a44b0802d02fa218c00c85bb170e257401080248033) (q (ReplayFast.packedGroup 2 0x1cec33c8738800f0004006877f000b104c002876f082a001a006c77b0a4613243bf8007012603ea002c02f000a381c06040018b1e0002005c0a10001001600280608013169c002c0590001000e00e8001802200046298b5712c22d7c00b400180120004005802b00222c040328e090c8e013401740018002) (ReplayFast.packedGroup 1 0x2c0018775005e0004003877b0a4600443bf873b001a00142b881890012003c510808b1d0d003e01780051442004c4e4400d8022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22360 : (runProg 6 (evenMask 217) (s22360,get4 s22360 0) p22360).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h63 h64 h68 h76 h82 h84 h90 h94 h96 h104 h107 h116 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4045 u12 12) u63 63) u76 76) u127 127)
  have u67 := (R (R (R (R Z4046 u12 12) u63 63) u76 76) u127 127)
  have u5 := (R (R (R (R Z4047 u12 12) u63 63) u76 76) u127 127)
  have u69 := (R (R (R (R Z4048 u12 12) u63 63) u76 76) u127 127)
  have u20 := (R (R (R (R (R Z4767 u12 12) u63 63) u76 76) u84 84) u127 127)
  have u32 := (R (R (R (R (R Z4837 u12 12) u63 63) u76 76) u96 96) u127 127)
  have u43 := (R (R (R (R (R Z4875 u12 12) u63 63) u76 76) u107 107) u127 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s22360 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5459,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1174 71),Z7585,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2186 u122 122),(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z343 7),Z5766,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7834 u104 104),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u126 Z2393 126),Z3530⟩,⟨⟨Z665,(R (R Z6829 u28 28) u68 68),Z665,Z665⟩,Z1758,Z2637,Z3863⟩,⟨⟨(R u90 (R u82 Z910 82) 90),Z7078,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,Z1940,(R u117 Z2852 117),(R (R (R (R Z4903 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5541 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1232 u96 96),(R Z7628 u116 116),(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2254,Z3333⟩,⟨⟨(R u65 Z424 65),(R (R Z5842 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1600 u96 96),Z2461,Z3642⟩,⟨⟨Z705,(R Z6856 u68 68),Z705,Z705⟩,(R (R Z1816 u67 67) u107 107),Z2669,(R (R Z4744 u12 12) u76 76)⟩,⟨⟨(R u20 Z980 20),(R Z7217 u28 28),(R u20 Z980 20),(R u20 Z980 20)⟩,(R u7 Z1981 7),Z2908,Z5002⟩⟩,⟨⟨⟨(R Z271 u5 5),(R (R Z5692 u63 63) u127 127),(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z7738 u28 28),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,Z2320,Z3382⟩,⟨⟨(R u90 Z486 90),(R Z6495 u28 28),(R u90 Z486 90),(R u90 Z486 90)⟩,(R u65 Z1692 65),(R Z2504 u104 104),Z3708⟩,⟨⟨(R u71 Z745 71),Z6885,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1833,(R u20 Z2685 20),(R (R Z4839 u12 12) u76 76)⟩,⟨⟨(R Z1097 u18 18),Z7412,(R Z1097 u18 18),(R Z1097 u18 18)⟩,Z2041,(R u121 Z2961 121),(R (R Z5046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5716 u63 63) u127 127),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1390,Z7791,Z1390,Z1390⟩,(R u62 Z2356 62),Z3443⟩,⟨⟨Z635,(R Z6753 u68 68),Z635,Z635⟩,Z1738,Z2566,Z3783⟩,⟨⟨(R u1 Z823 1),Z6942,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1899,(R u62 Z2790 62),(R (R Z4866 u12 12) u76 76)⟩,⟨⟨(R u7 Z1137 7),(R Z7459 u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u121 Z2119 121),(R u121 Z3059 121),Z5265⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5487 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u32 (R u20 Z1187 20) 32),(R Z7590 u28 28),(R u32 (R u20 Z1187 20) 32),(R u32 (R u20 Z1187 20) 32)⟩,(R u43 Z2196 43),(R u62 Z3193 62)⟩,⟨⟨(R u71 Z368 71),Z5772,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u62 (R u32 Z1515 32) 62),(R (R Z7844 u104 104) u116 116),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,(R u43 Z2402 43),Z3579⟩,⟨⟨Z680,(R Z6836 u68 68),Z680,Z680⟩,Z1762,Z2656,Z3873⟩,⟨⟨(R u20 Z926 20),Z7119,(R u20 Z926 20),(R u20 Z926 20)⟩,Z1955,(R u117 Z2863 117),Z4931⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5576 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u57 Z1248 57),(R (R Z7695 u28 28) u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2282,Z3341⟩,⟨⟨(R u65 Z431 65),Z5854,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1604 u96 96) u127 127),(R Z2475 u64 64),Z3661⟩,⟨⟨(R u7 Z714 7),(R (R Z6864 u68 68) u104 104),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1821,(R u20 Z2673 20),(R (R (R (R Z4750 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z1023,(R Z7246 u116 116),Z1023,Z1023⟩,(R u7 Z1990 7),(R (R Z2927 u104 104) u116 116),Z5009⟩⟩,⟨⟨⟨Z289,(R (R Z5697 u63 63) u127 127),Z289,Z289⟩,⟨(R Z1363 u28 28),(R (R Z7749 u28 28) u104 104),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2332,Z3388⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z6527 u116 116),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,(R u65 Z1700 65),(R u57 Z2509 57),Z3733⟩,⟨⟨(R u71 Z751 71),Z6890,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1837,(R u117 Z2758 117),(R (R (R (R Z4848 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R Z1102 u18 18),(R Z7421 u116 116),(R Z1102 u18 18),(R Z1102 u18 18)⟩,Z2052,(R u62 (R u57 Z2966 57) 62),Z5211⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5731 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z1424 90),(R Z7808 u104 104),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u62 Z2364 62),Z3469⟩,⟨⟨Z644,(R Z6782 u68 68),Z644,Z644⟩,Z1743,(R Z2585 u18 18),Z3825⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z6962,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,(R u117 Z1905 117),(R u126 (R u117 Z2806 117) 126),(R (R Z4884 u12 12) u76 76)⟩,⟨⟨(R u7 Z1145 7),(R Z7480 u104 104),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2136,(R (R Z3093 u28 28) u64 64),(R (R Z5276 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5494,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1197 32),(R Z7594 u28 28),(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u43 Z2212 43),(R u126 Z3207 126)⟩,⟨⟨(R u1 Z392 1),(R (R Z5782 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u32 Z1554 32),(R (R Z2448 u107 107) u127 127),Z3613⟩,⟨⟨Z689,(R (R Z6841 u28 28) u68 68),Z689,Z689⟩,(R u43 Z1773 43),(R Z2660 u116 116),Z3877⟩,⟨⟨Z961,(R Z7147 u104 104),Z961,Z961⟩,Z1968,Z2881,Z4955⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5658,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z7716 u116 116),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R (R Z2291 u76 76) u107 107),Z3355⟩,⟨⟨(R Z462 u12 12),(R (R Z5861 u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2484,Z3672⟩,⟨⟨(R u7 Z722 7),(R Z6870 u68 68),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1825,Z2677,(R (R Z4777 u12 12) u76 76)⟩,⟨⟨Z1054,(R (R Z7285 u104 104) u116 116),Z1054,Z1054⟩,(R u7 Z1997 7),(R u57 Z2938 57),Z5016⟩⟩,⟨⟨⟨Z293,Z5705,Z293,Z293⟩,⟨Z1374,(R (R (R Z7761 u28 28) u104 104) u116 116),Z1374,Z1374⟩,(R Z2342 u125 125),Z3415⟩,⟨⟨Z609,(R (R Z6721 u28 28) u68 68),Z609,Z609⟩,Z1706,(R u121 Z2541 121),Z3756⟩,⟨⟨Z788,Z6894,Z788,Z788⟩,(R (R Z1866 u68 68) u104 104),(R (R u117 Z2767 117) u125 125),(R (R Z4854 u12 12) u76 76)⟩,⟨⟨(R u82 Z1109 82),(R Z7442 u116 116),(R u82 Z1109 82),(R u82 Z1109 82)⟩,Z2056,(R u57 Z3020 57),Z5225⟩⟩,⟨⟨⟨Z334,Z5740,Z334,Z334⟩,⟨Z1469,(R Z7818 u104 104),Z1469,Z1469⟩,(R u126 Z2377 126),Z3475⟩,⟨⟨(R Z650 u69 69),(R (R Z6788 u68 68) u104 104),(R Z650 u69 69),(R Z650 u69 69)⟩,Z1750,(R (R Z2607 u116 116) u122 122),Z3835⟩,⟨⟨(R u65 Z854 65),(R Z6992 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1924,(R u126 Z2813 126),(R (R Z4889 u12 12) u76 76)⟩,⟨⟨(R u71 Z1158 71),(R Z7484 u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2164,Z3104,(R (R Z5297 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5502 u63 63) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1224,(R Z7603 u116 116),Z1224,Z1224⟩,(R u43 Z2245 43),(R u126 Z3304 126)⟩,⟨⟨(R u65 Z415 65),(R (R Z5822 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u32 Z1559 32),(R (R Z2452 u107 107) u127 127),Z3619⟩,⟨⟨(R Z701 u94 94),(R Z6848 u68 68),(R Z701 u94 94),(R Z701 u94 94)⟩,Z1797,(R Z2664 u116 116),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z7172 u116 116),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R Z1974 u104 104),Z2897,Z4969⟩⟩,⟨⟨⟨Z267,Z5670,Z267,Z267⟩,⟨(R u121 Z1279 121),Z7727,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2295,Z3375⟩,⟨⟨(R u90 Z476 90),Z6059,(R u90 Z476 90),(R u90 Z476 90)⟩,(R u1 Z1663 1),Z2493,Z3691⟩,⟨⟨(R u71 Z736 71),(R Z6878 u68 68),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1829,(R u20 Z2681 20),(R (R (R (R Z4783 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u117 Z1067 117),Z7303,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u71 Z2021 71),(R u57 Z2948 57),Z5033⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5710,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1379,(R Z7774 u116 116),Z1379,Z1379⟩,(R Z2347 u125 125),Z3425⟩,⟨⟨(R Z625 u5 5),(R Z6737 u68 68),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1726,(R u121 Z2548 121),Z3776⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z6898,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,Z1871,(R u62 Z2783 62),(R (R Z4861 u12 12) u76 76)⟩,⟨⟨(R Z1126 u94 94),(R (R Z7451 u28 28) u116 116),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u57 (R u43 Z2095 43) 57),(R u57 Z3033 57),(R (R Z5257 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5751 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1490,(R (R Z7825 u104 104) u116 116),Z1490,Z1490⟩,(R u126 Z2386 126),Z3515⟩,⟨⟨Z654,(R Z6809 u68 68),Z654,Z654⟩,Z1754,Z2623,Z3859⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R (R Z7029 u104 104) u116 116),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,Z1934,Z2832,(R (R Z4896 u12 12) u76 76)⟩,⟨⟨(R u71 Z1167 71),(R Z7578 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2175,(R (R Z3119 u116 116) u122 122),(R (R Z5311 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5463 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1175 71),(R Z7586 u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2187 u122 122),(R u62 Z3181 62)⟩,⟨⟨(R u7 Z344 7),(R (R Z5767 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u62 (R u32 Z1504 32) 62),(R Z7838 u116 116),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,(R u126 Z2394 126),Z3531⟩,⟨⟨Z666,(R Z6830 u68 68),Z666,Z666⟩,Z1759,Z2651,Z3864⟩,⟨⟨(R (R u82 Z913 82) u84 84),Z7096,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,Z1942,(R u117 Z2854 117),Z4923⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5550 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z7630 u116 116),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,Z2259,Z3335⟩,⟨⟨(R u65 Z427 65),(R (R Z5846 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1601 u96 96) u127 127),Z2463,Z3644⟩,⟨⟨(R u7 Z707 7),(R (R Z6858 u68 68) u104 104),(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1817 u67 67) u107 107),(R u20 Z2670 20),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R u20 Z989 20),(R Z7225 u116 116),(R u20 Z989 20),(R u20 Z989 20)⟩,(R u7 Z1984 7),Z2913,Z5005⟩⟩,⟨⟨⟨Z286,Z5693,Z286,Z286⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z7739 u28 28) u116 116),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,Z2325,Z3384⟩,⟨⟨(R Z488 u76 76),Z6497,(R Z488 u76 76),(R Z488 u76 76)⟩,(R u65 Z1694 65),(R Z2505 u104 104),Z3710⟩,⟨⟨(R u71 Z746 71),Z6886,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1834,(R u20 Z2686 20),(R (R Z4841 u12 12) u76 76)⟩,⟨⟨(R Z1098 u18 18),(R Z7413 u28 28),(R Z1098 u18 18),(R Z1098 u18 18)⟩,Z2042,(R u121 Z2962 121),(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5725,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1391,(R Z7794 u116 116),Z1391,Z1391⟩,(R u62 Z2358 62),Z3445⟩,⟨⟨Z637,(R (R Z6762 u68 68) u116 116),Z637,Z637⟩,Z1739,Z2581,Z3789⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z6944 u116 116),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,(R u117 Z1900 117),(R u62 Z2792 62),(R (R (R (R Z4867 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u7 Z1139 7),(R Z7466 u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u121 Z2126 121),(R (R Z3069 u107 107) u127 127),(R (R Z5267 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5488,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u32 Z1191 32),(R Z7591 u28 28),(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R u43 Z2198 43),(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R Z5773 u63 63) u127 127),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R u62 (R u32 Z1516 32) 62),(R (R Z7846 u104 104) u116 116),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,(R Z2425 u63 63),Z3589⟩,⟨⟨Z682,(R (R Z6837 u68 68) u116 116),Z682,Z682⟩,Z1763,Z2657,Z3874⟩,⟨⟨(R Z943 u3 3),(R Z7126 u116 116),(R Z943 u3 3),(R Z943 u3 3)⟩,Z1957,(R u117 Z2864 117),Z4935⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z5580 u63 63) u127 127),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z7700 u104 104),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,Z2285,Z3351⟩,⟨⟨Z436,Z5855,Z436,Z436⟩,(R Z1605 u127 127),(R Z2477 u64 64),Z3663⟩,⟨⟨(R u7 Z716 7),(R Z6865 u68 68),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1822,Z2674,(R (R Z4772 u12 12) u76 76)⟩,⟨⟨(R Z1044 u5 5),(R (R Z7255 u28 28) u116 116),(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u7 Z1992 7),(R Z2928 u104 104),(R (R Z5011 u63 63) u127 127)⟩⟩,⟨⟨⟨Z290,Z5699,Z290,Z290⟩,⟨Z1369,(R (R Z7752 u28 28) u116 116),Z1369,Z1369⟩,Z2334,Z3390⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R Z6713 u68 68),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,(R u65 Z1701 65),(R u57 Z2516 57),Z3735⟩,⟨⟨Z758,(R Z6891 u28 28),Z758,Z758⟩,Z1838,(R u117 Z2761 117),(R (R Z4849 u12 12) u76 76)⟩,⟨⟨(R u82 Z1103 82),Z7435,(R u82 Z1103 82),(R u82 Z1103 82)⟩,Z2053,(R u62 (R u57 Z2970 57) 62),Z5215⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5733,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z7810 u104 104) u116 116),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,(R u62 Z2365 62),Z3470⟩,⟨⟨(R Z646 u69 69),(R (R Z6783 u28 28) u68 68),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1744,(R Z2586 u18 18),Z3827⟩,⟨⟨(R u65 Z849 65),(R Z6969 u116 116),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u117 Z1911 117),(R u126 (R u117 Z2807 117) 126),(R (R Z4886 u12 12) u76 76)⟩,⟨⟨(R u7 Z1146 7),(R (R Z7481 u104 104) u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2151,(R (R Z3094 u28 28) u64 64),(R (R Z5291 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5496,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 (R u20 Z1199 20) 32),(R (R Z7595 u28 28) u116 116),(R u32 (R u20 Z1199 20) 32),(R u32 (R u20 Z1199 20) 32)⟩,Z2242,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u1 Z395 1),(R (R Z5787 u63 63) u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,(R u32 Z1555 32),(R Z2449 u107 107),Z3614⟩,⟨⟨Z693,(R (R (R Z6843 u28 28) u68 68) u104 104),Z693,Z693⟩,(R Z1788 u3 3),(R Z2661 u116 116),Z3878⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z7158 u104 104),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R Z1971 u104 104),Z2884,Z4960⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z5662 u63 63) u127 127),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u121 Z1274 121),Z7719,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2292 u76 76) u107 107),Z3359⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z5866,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2486,Z3677⟩,⟨⟨(R u7 Z723 7),(R (R Z6874 u68 68) u104 104),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1826,Z2678,(R (R Z4778 u12 12) u76 76)⟩,⟨⟨(R u117 Z1056 117),(R Z7288 u116 116),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u71 Z2016 71),(R u57 Z2939 57),Z5018⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5706 u63 63) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1375,(R (R Z7764 u28 28) u116 116),Z1375,Z1375⟩,(R Z2344 u125 125),Z3417⟩,⟨⟨(R Z620 u5 5),(R Z6722 u68 68),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1712,(R u121 Z2542 121),Z3760⟩,⟨⟨Z799,Z6895,Z799,Z799⟩,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R u117 Z2769 117) u125 125),(R (R Z4856 u12 12) u76 76)⟩,⟨⟨(R u82 Z1114 82),Z7443,(R u82 Z1114 82),(R u82 Z1114 82)⟩,Z2083,(R u57 (R u43 Z3021 43) 57),Z5229⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5742 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1470,Z7820,Z1470,Z1470⟩,(R u126 Z2380 126),Z3501⟩,⟨⟨(R Z651 u69 69),(R (R Z6791 u68 68) u116 116),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1751,Z2613,Z3840⟩,⟨⟨(R u65 Z856 65),(R Z7007 u116 116),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1925,(R u126 Z2815 126),(R (R Z4891 u12 12) u76 76)⟩,⟨⟨(R u71 Z1161 71),(R Z7486 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2166,Z3107,Z5300⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5507 u63 63) u127 127),Z35,Z35⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z7616 u116 116),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,(R u43 Z2247 43),(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R u65 Z418 65),(R (R Z5827 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1564,(R (R Z2453 u107 107) u127 127),Z3620⟩,⟨⟨(R Z702 u94 94),(R (R Z6851 u68 68) u104 104),(R Z702 u94 94),(R Z702 u94 94)⟩,(R (R Z1813 u67 67) u107 107),Z2665,(R (R Z4737 u12 12) u76 76)⟩,⟨⟨(R Z969 u67 67),Z7175,(R Z969 u67 67),(R Z969 u67 67)⟩,Z1975,(R Z2899 u64 64),Z4973⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5671 u63 63) u127 127),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u121 Z1280 121),(R Z7728 u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2310,Z3376⟩,⟨⟨(R u90 Z483 90),Z6067,(R u90 Z483 90),(R u90 Z483 90)⟩,(R u1 Z1666 1),Z2499,Z3692⟩,⟨⟨(R u71 Z739 71),(R (R Z6879 u68 68) u116 116),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1830,(R u20 Z2682 20),(R (R (R (R Z4812 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R Z1070 u69 69),(R Z7322 u28 28),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u71 Z2022 71),(R u121 Z2955 121),(R (R Z5035 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5711,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1386,(R Z7787 u104 104),Z1386,Z1386⟩,Z2348,Z3427⟩,⟨⟨Z628,(R Z6739 u68 68),Z628,Z628⟩,Z1729,(R u121 (R u117 Z2550 117) 121),Z3778⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z6899 u116 116),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,(R Z1893 u5 5),(R u62 Z2786 62),(R (R Z4862 u12 12) u76 76)⟩,⟨⟨Z1129,(R Z7456 u104 104),Z1129,Z1129⟩,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z3034 43) 57),Z5258⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z5752 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7827,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u126 Z2388 126),Z3517⟩,⟨⟨Z657,(R Z6811 u68 68),Z657,Z657⟩,Z1755,Z2625,Z3860⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z7032 u116 116),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,Z1935,(R (R Z2849 u53 53) u63 63),(R (R (R (R Z4897 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u71 Z1169 71),Z7579,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2177,(R (R Z3121 u116 116) u122 122),(R (R Z5312 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5472 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1182,(R Z7588 u28 28),Z1182,Z1182⟩,(R Z2188 u122 122),(R u62 Z3191 62)⟩,⟨⟨(R u71 Z362 71),Z5769,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u62 Z1509 62),(R Z7842 u116 116),(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2396,Z3534⟩,⟨⟨Z667,(R Z6832 u68 68),Z667,Z667⟩,Z1760,Z2652,Z3866⟩,⟨⟨Z917,(R Z7097 u28 28),Z917,Z917⟩,Z1945,(R u117 Z2855 117),Z4926⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5565 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z7688 u28 28),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,Z2279,Z3337⟩,⟨⟨(R u65 Z428 65),(R (R Z5851 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1602 u96 96) u127 127),Z2469,Z3645⟩,⟨⟨(R u7 Z710 7),(R Z6859 u68 68),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1818,Z2671,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R (R u20 (R Z992 u18 18) 20) u28 28),(R Z7238 u28 28),(R (R u20 (R Z992 u18 18) 20) u28 28),(R (R u20 (R Z992 u18 18) 20) u28 28)⟩,(R u7 Z1986 7),(R (R Z2925 u104 104) u116 116),Z5006⟩⟩,⟨⟨⟨Z287,Z5695,Z287,Z287⟩,⟨Z1341,(R (R Z7743 u28 28) u104 104),Z1341,Z1341⟩,Z2326,Z3385⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z6499,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,(R u65 Z1695 65),(R Z2506 u104 104),Z3713⟩,⟨⟨(R u71 Z748 71),Z6888,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1835,(R u117 Z2749 117),(R (R Z4842 u12 12) u76 76)⟩,⟨⟨Z1100,Z7414,Z1100,Z1100⟩,Z2044,(R u121 Z2963 121),(R (R Z5055 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5726,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1392,(R Z7798 u104 104),Z1392,Z1392⟩,(R u62 Z2360 62),Z3446⟩,⟨⟨Z638,(R (R Z6769 u28 28) u68 68),Z638,Z638⟩,Z1740,(R Z2582 u18 18),Z3823⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z6960,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,Z1902,(R u126 (R u117 Z2800 117) 126),(R (R (R (R Z4882 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u7 Z1141 7),(R Z7469 u104 104),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2128 121),Z3071,Z5271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5489,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 (R u20 Z1193 20) 32),(R (R Z7592 u28 28) u104 104),(R u32 (R u20 Z1193 20) 32),(R u32 (R u20 Z1193 20) 32)⟩,(R u43 Z2204 43),(R u126 Z3201 126)⟩,⟨⟨Z387,(R (R Z5778 u63 63) u127 127),Z387,Z387⟩,⟨(R u62 Z1520 62),(R Z7849 u116 116),(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2429,Z3591⟩,⟨⟨Z683,(R (R Z6839 u28 28) u68 68),Z683,Z683⟩,Z1764,Z2658,Z3875⟩,⟨⟨Z954,(R Z7143 u116 116),Z954,Z954⟩,Z1959,(R Z2876 u127 127),(R (R Z4936 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5585 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z7703 u116 116),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,(R Z2289 u107 107),Z3352⟩,⟨⟨Z440,(R (R Z5856 u63 63) u127 127),Z440,Z440⟩,(R u32 Z1614 32),(R Z2480 u64 64),Z3665⟩,⟨⟨(R u7 Z719 7),(R Z6866 u68 68),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1823,(R u20 Z2675 20),(R (R Z4773 u12 12) u76 76)⟩,⟨⟨(R (R Z1049 u5 5) u53 53),(R Z7263 u116 116),(R (R Z1049 u5 5) u53 53),(R (R Z1049 u5 5) u53 53)⟩,(R u7 Z1995 7),(R (R Z2929 u104 104) u116 116),Z5014⟩⟩,⟨⟨⟨Z291,Z5700,Z291,Z291⟩,⟨Z1372,(R Z7753 u28 28),Z1372,Z1372⟩,Z2336,Z3412⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z6718 u68 68),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,(R u65 Z1703 65),(R u121 Z2535 121),Z3750⟩,⟨⟨(R u32 Z774 32),Z6892,(R u32 Z774 32),(R u32 Z774 32)⟩,Z1846,(R u117 Z2764 117),(R (R Z4852 u12 12) u76 76)⟩,⟨⟨Z1105,(R Z7439 u104 104),Z1105,Z1105⟩,Z2054,(R u62 (R u57 Z2971 57) 62),(R (R Z5221 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5737 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1447,(R Z7813 u116 116),Z1447,Z1447⟩,(R u62 Z2367 62),Z3471⟩,⟨⟨(R Z647 u69 69),(R Z6784 u68 68),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1746,(R u82 Z2596 82),Z3829⟩,⟨⟨(R u65 Z851 65),Z6983,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u117 Z1914 117),(R u126 Z2809 126),(R (R Z4887 u12 12) u76 76)⟩,⟨⟨(R u7 Z1148 7),(R Z7482 u104 104),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2157,(R (R Z3097 u28 28) u64 64),Z5293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5498 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 (R u20 Z1200 20) 32),(R Z7596 u28 28),(R u32 (R u20 Z1200 20) 32),(R u32 (R u20 Z1200 20) 32)⟩,(R u43 Z2243 43),(R u126 Z3301 126)⟩,⟨⟨(R u1 Z396 1),(R (R Z5788 u63 63) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u32 Z1556 32),(R (R Z2450 u107 107) u127 127),Z3615⟩,⟨⟨Z696,(R (R Z6844 u28 28) u68 68),Z696,Z696⟩,Z1792,(R Z2662 u116 116),Z3879⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z7165 u104 104) u116 116),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R Z1972 u104 104),Z2885,Z4961⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z5665,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R u121 Z1276 121),(R Z7723 u104 104),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2293 u76 76) u107 107),Z3372⟩,⟨⟨(R u90 Z472 90),(R (R Z5867 u63 63) u127 127),(R u90 Z472 90),(R u90 Z472 90)⟩,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2487,Z3689⟩,⟨⟨(R u7 Z725 7),(R (R Z6875 u68 68) u104 104),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1827,(R u20 Z2679 20),(R (R Z4781 u12 12) u76 76)⟩,⟨⟨(R u117 Z1058 117),(R Z7292 u116 116),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u71 Z2018 71),(R u57 Z2942 57),(R (R Z5020 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5707 u63 63) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1376,(R (R Z7766 u28 28) u116 116),Z1376,Z1376⟩,(R Z2345 u125 125),Z3420⟩,⟨⟨(R Z621 u5 5),(R (R Z6729 u68 68) u116 116),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1723,(R u121 (R u117 Z2544 117) 121),Z3762⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z6896 u104 104),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R u117 Z2770 117) u125 125),(R (R Z4857 u12 12) u76 76)⟩,⟨⟨(R u82 Z1115 82),(R Z7444 u28 28),(R u82 Z1115 82),(R u82 Z1115 82)⟩,(R u57 (R u43 Z2086 43) 57),(R u57 Z3022 57),(R (R Z5234 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5744,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1484,(R Z7823 u104 104),Z1484,Z1484⟩,(R u126 Z2382 126),Z3505⟩,⟨⟨Z652,(R Z6807 u68 68),Z652,Z652⟩,Z1752,Z2619,Z3854⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R Z7014 u116 116),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,Z1928,(R u126 Z2818 126),(R (R (R (R Z4893 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u71 Z1163 71),(R Z7488 u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2171,Z3116,(R (R Z5302 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5508 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1230 u84 84) u96 96),Z7619,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,(R u43 Z2248 43),Z3317⟩,⟨⟨(R u65 Z421 65),(R (R Z5836 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1590,Z2454,Z3633⟩,⟨⟨(R Z703 u94 94),(R Z6853 u68 68),(R Z703 u94 94),(R Z703 u94 94)⟩,(R Z1814 u67 67),Z2667,(R (R Z4739 u12 12) u76 76)⟩,⟨⟨(R u20 Z976 20),Z7189,(R u20 Z976 20),(R u20 Z976 20)⟩,(R Z1976 u104 104),(R Z2900 u64 64),(R (R Z4978 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z5686 u63 63) u127 127),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z7730 u116 116),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,Z2316,Z3378⟩,⟨⟨Z484,(R Z6409 u28 28),Z484,Z484⟩,(R u1 Z1672 1),(R Z2501 u104 104),Z3696⟩,⟨⟨(R u71 Z740 71),(R (R Z6881 u68 68) u116 116),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1831,Z2683,(R (R (R (R Z4825 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z1076,(R Z7353 u28 28),Z1076,Z1076⟩,(R u71 Z2023 71),(R u121 Z2956 121),Z5036⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5712,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1388,(R Z7788 u104 104),Z1388,Z1388⟩,(R u62 Z2351 62),Z3430⟩,⟨⟨Z631,(R (R Z6746 u68 68) u116 116),Z631,Z631⟩,Z1734,(R u121 (R u117 Z2551 117) 121),Z3780⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z6900,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,(R (R Z1894 u5 5) u53 53),(R u62 Z2787 62),(R (R Z4863 u12 12) u76 76)⟩,⟨⟨(R u7 Z1132 7),Z7457,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u121 Z2115 121),(R u121 Z3046 121),Z5261⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5761,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7828 u116 116),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u126 Z2390 126),Z3519⟩,⟨⟨Z663,(R Z6814 u68 68),Z663,Z663⟩,Z1756,Z2634,Z3861⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z7036 u116 116),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,Z1936,(R Z2850 u63 63),(R (R Z4901 u12 12) u76 76)⟩,⟨⟨(R u71 Z1171 71),Z7581,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2183 u122 122),(R (R Z3123 u116 116) u122 122),(R (R Z5430 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5482,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z1183 20),(R Z7589 u28 28),(R u20 Z1183 20),(R u20 Z1183 20)⟩,(R u43 Z2194 43),(R u62 Z3192 62)⟩,⟨⟨(R u71 Z363 71),Z5771,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 Z1510 62),(R Z7843 u104 104),(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2401,Z3572⟩,⟨⟨Z679,(R Z6835 u68 68),Z679,Z679⟩,Z1761,Z2655,Z3868⟩,⟨⟨(R u20 Z924 20),(R Z7105 u116 116),(R u20 Z924 20),(R u20 Z924 20)⟩,Z1950,Z2857,Z4927⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5571 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1235,(R Z7693 u28 28),Z1235,Z1235⟩,Z2280,Z3339⟩,⟨⟨(R u65 Z430 65),(R (R Z5852 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1603 u96 96) u127 127),Z2472,Z3651⟩,⟨⟨(R u7 Z713 7),(R (R Z6861 u68 68) u116 116),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1819,Z2672,(R (R Z4748 u12 12) u76 76)⟩,⟨⟨(R (R u20 (R Z996 u18 18) 20) u28 28),Z7239,(R (R u20 (R Z996 u18 18) 20) u28 28),(R (R u20 (R Z996 u18 18) 20) u28 28)⟩,(R u7 Z1987 7),(R Z2926 u116 116),Z5007⟩⟩,⟨⟨⟨Z288,Z5696,Z288,Z288⟩,⟨Z1358,(R (R Z7746 u28 28) u116 116),Z1358,Z1358⟩,Z2330,Z3386⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z6519,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,(R u65 Z1698 65),Z2507,Z3722⟩,⟨⟨(R u71 Z749 71),Z6889,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1836,(R u117 Z2757 117),(R (R Z4846 u12 12) u76 76)⟩,⟨⟨(R Z1101 u18 18),(R Z7418 u104 104),(R Z1101 u18 18),(R Z1101 u18 18)⟩,Z2047,(R (R (R u121 Z2964 121) u122 122) u125 125),Z5208⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5729,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1393,(R Z7801 u116 116),Z1393,Z1393⟩,(R u62 Z2362 62),Z3449⟩,⟨⟨Z641,(R Z6780 u68 68),Z641,Z641⟩,Z1741,(R Z2584 u18 18),Z3824⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z6961 u28 28),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,(R u117 Z1903 117),(R u126 (R u117 Z2803 117) 126),(R (R Z4883 u12 12) u76 76)⟩,⟨⟨(R u7 Z1143 7),(R Z7472 u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2131 u107 107),(R Z3092 u64 64),Z5274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5493 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1195 20),(R Z7593 u28 28),(R u20 Z1195 20),(R u20 Z1195 20)⟩,(R u43 Z2207 43),(R u126 Z3202 126)⟩,⟨⟨(R u1 Z389 1),Z5780,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1553,Z2431,Z3593⟩,⟨⟨Z685,(R (R Z6840 u28 28) u68 68),Z685,Z685⟩,Z1765,Z2659,Z3876⟩,⟨⟨Z958,Z7146,Z958,Z958⟩,Z1960,Z2878,Z4952⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z5586 u63 63) u127 127),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z7710 u116 116),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R (R Z2290 u76 76) u107 107),Z3353⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z5860,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2481,Z3670⟩,⟨⟨(R u7 Z720 7),(R (R Z6867 u68 68) u116 116),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1824,(R u20 Z2676 20),(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R u117 Z1053 117),(R Z7270 u116 116),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u7 Z1996 7),(R (R Z2930 u104 104) u116 116),Z5015⟩⟩,⟨⟨⟨Z292,(R (R Z5701 u63 63) u127 127),Z292,Z292⟩,⟨Z1373,(R (R Z7760 u28 28) u104 104),Z1373,Z1373⟩,Z2339,Z3413⟩,⟨⟨Z599,(R Z6720 u68 68),Z599,Z599⟩,(R u65 Z1704 65),(R u121 (R u117 Z2538 117) 121),Z3753⟩,⟨⟨(R Z780 u12 12),Z6893,(R Z780 u12 12),(R Z780 u12 12)⟩,(R (R Z1865 u104 104) u116 116),(R (R u117 Z2766 117) u125 125),(R (R Z4853 u12 12) u76 76)⟩,⟨⟨(R u82 Z1108 82),Z7440,(R u82 Z1108 82),(R u82 Z1108 82)⟩,Z2055,Z3018,Z5224⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5738,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1461,(R Z7817 u116 116),Z1461,Z1461⟩,(R u62 Z2368 62),Z3472⟩,⟨⟨(R Z649 u69 69),(R Z6786 u68 68),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1749,(R u82 Z2605 82),Z3830⟩,⟨⟨(R u65 Z853 65),(R Z6990 u116 116),(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z1919 u69 69),(R u126 Z2812 126),(R (R (R (R Z4888 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u7 Z1149 7),Z7483,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2159,Z3103,Z5295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5500,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1212,Z7602,Z1212,Z1212⟩,(R u43 Z2244 43),(R u126 Z3302 126)⟩,⟨⟨(R u1 Z398 1),Z5817,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u32 Z1558 32),(R Z2451 u127 127),Z3616⟩,⟨⟨(R Z699 u94 94),(R (R (R Z6846 u28 28) u68 68) u116 116),(R Z699 u94 94),(R Z699 u94 94)⟩,Z1794,(R Z2663 u116 116),Z3881⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z7167,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R Z1973 u104 104),Z2888,(R (R Z4965 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,Z5667,Z247,Z247⟩,⟨(R u121 Z1277 121),(R (R Z7725 u104 104) u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2294 u76 76),Z3373⟩,⟨⟨Z473,(R (R Z5868 u63 63) u127 127),Z473,Z473⟩,Z1659,Z2490,Z3690⟩,⟨⟨(R u71 Z733 71),(R (R (R Z6876 u68 68) u104 104) u116 116),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1828,Z2680,(R (R Z4782 u12 12) u76 76)⟩,⟨⟨(R u117 Z1064 117),Z7294,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u71 Z2019 71),(R u57 Z2945 57),Z5030⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5709,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1377,(R Z7771 u104 104),Z1377,Z1377⟩,(R Z2346 u125 125),Z3422⟩,⟨⟨(R Z623 u5 5),(R Z6735 u68 68),(R Z623 u5 5),(R Z623 u5 5)⟩,Z1724,(R u121 Z2547 121),Z3763⟩,⟨⟨(R Z806 u76 76),Z6897,(R Z806 u76 76),(R Z806 u76 76)⟩,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R u117 Z2771 117) u125 125),(R (R (R (R Z4858 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u82 Z1121 82),(R Z7449 u28 28),(R u82 Z1121 82),(R u82 Z1121 82)⟩,(R u57 Z2089 57),(R u57 (R u43 Z3032 43) 57),Z5251⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5746 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1487,(R Z7824 u104 104),Z1487,Z1487⟩,(R u126 Z2384 126),Z3512⟩,⟨⟨Z653,(R (R Z6808 u28 28) u68 68),Z653,Z653⟩,Z1753,Z2620,Z3858⟩,⟨⟨(R u82 Z897 82),(R Z7025 u116 116),(R u82 Z897 82),(R u82 Z897 82)⟩,Z1931,Z2825,(R (R Z4895 u12 12) u76 76)⟩,⟨⟨(R u71 Z1165 71),(R Z7568 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2173,(R (R Z3118 u116 116) u122 122),(R (R Z5306 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5537,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1231 u84 84),Z7627,(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R u43 Z2250 43),Z3328⟩,⟨⟨(R u65 Z422 65),(R (R Z5837 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1591,Z2459,Z3641⟩,⟨⟨(R Z704 u94 94),(R (R Z6854 u68 68) u116 116),(R Z704 u94 94),(R Z704 u94 94)⟩,(R (R Z1815 u67 67) u107 107),Z2668,(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R u20 Z977 20),Z7216,(R u20 Z977 20),(R u20 Z977 20)⟩,Z1977,(R Z2904 u64 64),Z5000⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5691,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z7736 u28 28) u104 104),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,Z2318,Z3380⟩,⟨⟨(R u90 Z485 90),(R Z6411 u28 28),(R u90 Z485 90),(R u90 Z485 90)⟩,(R u65 Z1689 65),(R Z2502 u104 104),Z3707⟩,⟨⟨(R u71 Z742 71),Z6884,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1832,(R u20 Z2684 20),(R (R Z4838 u12 12) u76 76)⟩,⟨⟨Z1079,Z7392,Z1079,Z1079⟩,Z2038,(R u121 Z2957 121),(R (R Z5041 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5714,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1389,(R (R Z7789 u104 104) u116 116),Z1389,Z1389⟩,(R u62 Z2354 62),Z3441⟩,⟨⟨Z632,(R Z6751 u68 68),Z632,Z632⟩,Z1735,Z2560,Z3782⟩,⟨⟨Z811,Z6928,Z811,Z811⟩,(R (R Z1897 u5 5) u53 53),(R u62 Z2789 62),(R (R Z4865 u12 12) u76 76)⟩,⟨⟨(R u7 Z1135 7),Z7458,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u121 Z2117 121),(R u121 Z3048 121),Z5262⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5765,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7830 u116 116),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u126 Z2391 126),Z3528⟩,⟨⟨Z664,(R Z6815 u68 68),Z664,Z664⟩,Z1757,Z2635,Z3862⟩,⟨⟨(R u82 Z909 82),Z7064,(R u82 Z909 82),(R u82 Z909 82)⟩,Z1937,(R (R Z2851 u53 53) u63 63),(R (R (R (R Z4902 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u71 Z1172 71),Z7584,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2185 u122 122),(R u62 (R u57 Z3130 57) 62),Z5457⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22360 ok22360)
