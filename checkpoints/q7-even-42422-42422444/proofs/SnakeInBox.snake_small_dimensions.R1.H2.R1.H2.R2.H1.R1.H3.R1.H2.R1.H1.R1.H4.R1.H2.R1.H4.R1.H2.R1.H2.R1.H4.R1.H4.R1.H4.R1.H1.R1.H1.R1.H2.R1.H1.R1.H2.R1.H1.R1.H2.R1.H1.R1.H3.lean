import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s18115 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 11543642156) (lf 90117) (lf 90117)) (node (lf 97318457409680) (lf 7010555458514021908492) (lf 97318457409680) (lf 97318457409680)) (lf 1585320401457348688) (lf 3391869)) (node (node (lf 112711552835717) (lf 15301738596) (lf 112711552835717) (lf 112711552835717)) (node (lf 117111747289221) (lf 7305793441184017317910) (lf 117111747289221) (lf 117111747289221)) (lf 16040681643) (lf 1106032)) (node (node (lf 117658348609670) (lf 125351036977210) (lf 117658348609670) (lf 117658348609670)) (node (lf 100344827939109294114897932) (lf 855785095410728998) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 892989) (lf 119854284357643)) (node (node (lf 123156108116112) (lf 13959602256) (lf 123156108116112) (lf 123156108116112)) (node (lf 120960574849172) (lf 127556637229126) (lf 120960574849172) (lf 120960574849172)) (lf 3473723) (lf 8264916049926136627228))) (node (node (node (lf 2483134469) (lf 14362001466) (lf 2483134469) (lf 2483134469)) (node (lf 11584834534455803985946) (lf 111060070252556) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 57731139018789) (lf 123154362793995)) (node (node (lf 1695883) (lf 8412616112101741101100) (lf 1695883) (lf 1695883)) (node (lf 118210990497987) (lf 7674611231267590848538) (lf 118210990497987) (lf 118210990497987)) (lf 15906676909) (lf 112159246352438)) (node (node (lf 51129505521691) (lf 1026930672914726976) (lf 51129505521691) (lf 51129505521691)) (node (lf 8707854109071898083468) (lf 108863060230186) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3449251) (lf 13690830872)) (node (node (lf 126455515504774) (lf 7305793433487435923464) (lf 126455515504774) (lf 126455515504774)) (lf 122610245001371) (lf 3490125) (lf 981870486714007580))) (node (node (node (lf 319495) (lf 116561655005256) (lf 319495) (lf 319495)) (node (lf 1564830) (lf 84672327663636) (lf 1564830) (lf 1564830)) (lf 56631493189671) (lf 7516389387)) (node (node (lf 5436219409) (lf 117653516009526) (lf 5436219409) (lf 5436219409)) (node (lf 57729259986953) (lf 8560226083593100328986) (lf 57729259986953) (lf 57729259986953)) (lf 62129454063665) (lf 7516667915)) (node (node (lf 990878240020267148) (lf 1026930673720262728) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14966972615) (lf 1071961177267748926) (lf 14966972615) (lf 14966972615)) (lf 3293455) (lf 109955995140120)) (node (node (lf 130303739125901) (lf 5682272791614206427148) (lf 130303739125901) (lf 130303739125901)) (lf 6241755165) (lf 3440993) (lf 7822338307344378200092))) (node (node (node (lf 221195) (lf 125358553464916) (lf 221195) (lf 221195)) (node (lf 46734412161093) (lf 114359142055956) (lf 46734412161093) (lf 46734412161093)) (lf 66528037642343) (lf 13422878792)) (node (node (lf 83418980732527781374738436) (lf 954875276826345526) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1663051) (lf 122056528871456) (lf 1663051) (lf 1663051)) (lf 974951) (lf 1008918476045942860)) (node (node (lf 14966841503) (lf 981902374027870294) (lf 14966841503) (lf 14966841503)) (node (lf 1008921229322190992) (lf 122058542137406) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3211559) (lf 10469507100)) (node (node (lf 11745452199) (lf 87970325725196) (lf 11745452199) (lf 11745452199)) (lf 6376087639) (lf 3441009) (lf 981870488190664732)))) (node (node (node (node (lf 286739) (lf 13690830902) (lf 286739) (lf 286739)) (node (lf 1515669) (lf 855785093665898508) (lf 1515669) (lf 1515669)) (lf 141302345490641) (lf 3506557)) (node (node (lf 7527046280383705464964) (lf 16643981424) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7822338331541218279556) (lf 8191246163922941165590) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15973564586) (lf 16643981323)) (node (node (lf 18143619768329) (lf 981896874993221690) (lf 18143619768329) (lf 18143619768329)) (node (lf 114912724082829) (lf 8781505954281794551846) (lf 114912724082829) (lf 114912724082829)) (lf 2105565) (lf 136348502524016)) (node (node (lf 1315075282931302404) (lf 82472499068936) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 12618104422856248672278) (lf 130857453863016) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3375425) (lf 85766202376220))) (node (node (node (lf 11074084997) (lf 15435874362) (lf 11074084997) (lf 11074084997)) (node (lf 4094124061) (lf 122055186694156) (lf 4094124061) (lf 4094124061)) (lf 107598678076773038304034852) (lf 85771235328024)) (node (node (lf 1433759) (lf 8412634126500250615852) (lf 1433759) (lf 1433759)) (node (lf 127008023109831) (lf 8191147086930162090010) (lf 127008023109831) (lf 127008023109831)) (lf 7584211023) (lf 123151745204235)) (node (node (lf 85837127663781805736280084) (lf 112157702848576) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7449747535) (lf 7453340386469849055280) (lf 7449747535) (lf 7449747535)) (lf 3383707) (lf 15033171992)) (node (node (lf 95669055742090) (lf 7674737322161552801800) (lf 95669055742090) (lf 95669055742090)) (lf 120960977551514) (lf 3391829) (lf 85769423634460))) (node (node (node (lf 1368199) (lf 125357748158536) (lf 1368199) (lf 1368199)) (node (lf 35738356162593) (lf 87970862596116) (lf 35738356162593) (lf 35738356162593)) (lf 131407277777095) (lf 10470121500)) (node (node (lf 14026940557) (lf 126450682773558) (lf 14026940557) (lf 14026940557)) (node (lf 57729796874249) (lf 7010555469509138186272) (lf 57729796874249) (lf 57729796874249)) (lf 13577312604388730732592) (lf 119852807749643)) (node (node (lf 2080595991) (lf 954875278705459276) (lf 2080595991) (lf 2080595991)) (node (lf 62127843434569) (lf 15570763880) (lf 62127843434569) (lf 62127843434569)) (lf 3211543) (lf 109958679560216)) (node (node (lf 1062946280693907596) (lf 6125012663782550487052) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 14832853149) (lf 3375461) (lf 8412634117704157593628))) (node (node (node (lf 1269899) (lf 126458199326806) (lf 1269899) (lf 1269899)) (node (lf 112713432342723) (lf 5903651740395191353366) (lf 112713432342723) (lf 112713432342723)) (lf 62129454227529) (lf 14227767307)) (node (node (lf 14295408773) (lf 1026938369496236086) (lf 14295408773) (lf 14295408773)) (node (lf 14698520779) (lf 7305676355290286866468) (lf 14698520779) (lf 14698520779)) (lf 7986798647) (lf 116555749425163)) (node (node (lf 53328528777241) (lf 8486529214475047567450) (lf 53328528777241) (lf 53328528777241)) (node (lf 6107603027) (lf 7674737355146901635140) (lf 6107603027) (lf 6107603027)) (lf 3195179) (lf 117658213859356)) (node (node (lf 16040452263) (lf 6272640659568023879692) (lf 16040452263) (lf 16040452263)) (lf 123710025195727) (lf 3359091) (lf 8486529180390187106332)))) (node (node (node (node (lf 1138821) (lf 15301640246) (lf 1138821) (lf 1138821)) (node (lf 34638307581975) (lf 104463000387596) (lf 34638307581975) (lf 34638307581975)) (lf 141302345375905) (lf 3408255)) (node (node (lf 81605370723245044590002182) (lf 1008900880973873196) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8412670172896167501956) (lf 127553416003606) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 7584194605) (lf 94561892663307)) (node (node (lf 120407194837147) (lf 116555749425210) (lf 120407194837147) (lf 120407194837147)) (node (lf 130306155323589) (lf 122056931524646) (lf 130306155323589) (lf 130306155323589)) (lf 210014640652382) (lf 85766202163224)) (node (node (lf 15369347237) (lf 90169080578056) (lf 15369347237) (lf 15369347237)) (lf 14430027926) (lf 3506497) (lf 1008892084880850972))) (node (node (node (lf 13221601413) (lf 14227767360) (lf 13221601413) (lf 13221601413)) (node (lf 35738356244535) (lf 8781695091172493295628) (lf 35738356244535) (lf 35738356244535)) (lf 129757943210148) (lf 94567060045848)) (node (node (lf 1140957193) (lf 981879284283686956) (lf 1140957193) (lf 1140957193)) (node (lf 8486466157489772093574) (lf 7305793443383040573466) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 131407076245678) (lf 136348502523958)) (node (node (lf 88521223397517) (lf 1035947767908483136) (lf 88521223397517) (lf 88521223397517)) (node (lf 7449862223) (lf 108863462883376) (lf 7449862223) (lf 7449862223)) (lf 3293449) (lf 16643981336)) (node (node (lf 24741897609229) (lf 8560226073697495678984) (lf 24741897609229) (lf 24741897609229)) (lf 6241869909) (lf 3359063) (lf 963856087936139292))) (node (node (node (lf 9740205138888510980100) (lf 116561923440716) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1441187619047604256) (lf 91269397528596) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 130857454854310) (lf 442379)) (node (node (lf 11879587985) (lf 112155286831158) (lf 11879587985) (lf 11879587985)) (node (lf 114912455614601) (lf 7453340377673756033056) (lf 114912455614601) (lf 114912455614601)) (lf 1666396741098553426) (lf 7516717067)) (node (node (lf 10805829787) (lf 981896876469731404) (lf 10805829787) (lf 10805829787)) (node (lf 62128917192777) (lf 8560172060188781084734) (lf 62128917192777) (lf 62128917192777)) (lf 3391773) (lf 981902372551442456)) (node (node (lf 7449485359) (lf 7453178237092054122508) (lf 7449485359) (lf 7449485359)) (lf 14832804045) (lf 3506533) (lf 8265096193911231774748))) (node (node (node (lf 42334217805837) (lf 125358956118106) (lf 42334217805837) (lf 42334217805837)) (node (lf 125907840311491) (lf 8560009908611962896406) (lf 125907840311491) (lf 125907840311491)) (lf 128108608659657) (lf 14630871130)) (node (node (lf 30238650343447) (lf 123152819290166) (lf 30238650343447) (lf 30238650343447)) (node (lf 1679437) (lf 96768029491236) (lf 1679437) (lf 1679437)) (lf 1693419988264583272) (lf 1026938371845161046)) (node (node (lf 87046200935750735069642768) (lf 909808496441638932) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12544308438262509879316) (lf 8560226106682844512324) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3178801) (lf 126454307012636)) (node (node (lf 62126769446959) (lf 8560036924712169029644) (lf 62126769446959) (lf 62126769446959)) (lf 1008928926708973774) (lf 3424633) (lf 109962706092076)))) (node (node (node (node (lf 106661890015364) (lf 524346) (lf 106661890015364) (lf 106661890015364)) (node (lf 2031801) (lf 108861046964236) (lf 2031801) (lf 2031801)) (lf 1153045214564843680) (lf 3539327)) (node (node (lf 1433745) (lf 1026915279751823404) (lf 1433745) (lf 1433745)) (node (lf 56630151028807) (lf 7010483408616565243930) (lf 56630151028807) (lf 56630151028807)) (lf 1941733) (lf 981879282806915083)) (node (node (lf 119857371897994) (lf 123152819290170) (lf 119857371897994) (lf 119857371897994)) (node (lf 130305886822541) (lf 8560081977201117233194) (lf 130305886822541) (lf 130305886822541)) (lf 17249009888) (lf 442392)) (node (node (lf 10846928735012479320070) (lf 855785093397463048) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 12765570287955625001034) (lf 3293511) (lf 85766202408988))) (node (node (node (lf 7231862348606289805445) (lf 15301640256) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4228341815) (lf 6125012668180596998164) (lf 4228341815) (lf 4228341815)) (lf 1892455) (lf 3892510731)) (node (node (lf 3288473609) (lf 4295442486) (lf 3288473609) (lf 3288473609)) (node (lf 57729259987013) (lf 7674755346455666966554) (lf 57729259987013) (lf 57729259987013)) (lf 62129856913457) (lf 117656804573242)) (node (node (lf 121506840682645) (lf 8412670170690432434248) (lf 121506840682645) (lf 121506840682645)) (node (lf 16040730831) (lf 891817192172601406) (lf 16040730831) (lf 16040730831)) (lf 3162383) (lf 7516635160)) (node (node (lf 90673421238057828838834188) (lf 6272559594774731063308) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 6510321741) (lf 3490139) (lf 1035913683047809052))) (node (node (node (lf 109960827576454) (lf 126457528238156) (lf 109960827576454) (lf 109960827576454)) (node (lf 13624713411) (lf 104463537258516) (lf 13624713411) (lf 13624713411)) (lf 1908841) (lf 1138746)) (node (node (lf 1812127763) (lf 123151745286198) (lf 1812127763) (lf 1812127763)) (node (lf 936859236700815496) (lf 8781505950983259668512) (lf 936859236700815496) (lf 936859236700815496)) (lf 991351) (lf 963882476215304203)) (node (node (lf 10671579287) (lf 8486529206778466173004) (lf 10671579287) (lf 10671579287)) (node (lf 123709085524113) (lf 8560181067388035842110) (lf 123709085524113) (lf 123709085524113)) (lf 3244321) (lf 125351842578456)) (node (node (lf 11879702699) (lf 8781343810401557757964) (lf 11879702699) (lf 11879702699)) (lf 6510338139) (lf 3309935) (lf 8265105201110486532124))) (node (node (node (lf 95117487743109) (lf 125359358771296) (lf 95117487743109) (lf 95117487743109)) (node (lf 125908377215173) (lf 96767089967126) (lf 125908377215173) (lf 125908377215173)) (lf 128108541542600) (lf 15301959780)) (node (node (lf 84022336846697872777953286) (lf 116553870213178) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 51132458639373) (lf 8560145024297365651492) (lf 51132458639373) (lf 51132458639373)) (lf 140754200363192) (lf 1117010364392734806)) (node (node (lf 1008894837821505680) (lf 101166881873968) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 121510330671253) (lf 111063962566726) (lf 121510330671253) (lf 121510330671253)) (lf 3522871) (lf 7379472334386467536924)) (node (node (lf 11216124826914795126800) (lf 93467883945996) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1004422578034032798) (lf 3539321) (lf 119858310889516))))) (node (node (node (node (node (lf 155653) (lf 475190) (lf 155653) (lf 155653)) (node (lf 11879694480) (lf 96766418878476) (lf 11879694480) (lf 11879694480)) (lf 1585320401457348640) (lf 3416479)) (node (node (lf 112711552966797) (lf 136354743648356) (lf 112711552966797) (lf 112711552966797)) (node (lf 125907840311429) (lf 107762206408726) (lf 125907840311429) (lf 125907840311429)) (lf 15973843146) (lf 917515)) (node (node (lf 14362534022) (lf 126450682822714) (lf 14362534022) (lf 14362534022)) (node (lf 114912724082885) (lf 12349390886) (lf 114912724082885) (lf 114912724082885)) (lf 761917) (lf 1026943867054456843)) (node (node (lf 2617548835) (lf 76974940848136) (lf 2617548835) (lf 2617548835)) (node (lf 120960574849172) (lf 122059750096976) (lf 120960574849172) (lf 120960574849172)) (lf 3506491) (lf 8412490002516081475612))) (node (node (node (lf 4630683653) (lf 14630469690) (lf 4630683653) (lf 4630683653)) (node (lf 1414164371814563866) (lf 8560199054298754662412) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 107598678076773038304280644) (lf 9060614155)) (node (node (lf 1302663) (lf 900814490990870572) (lf 1302663) (lf 1302663)) (node (lf 127007083520195) (lf 93468823470106) (lf 127007083520195) (lf 127007083520195)) (lf 15906480301) (lf 116557292929078)) (node (node (lf 15944730714125) (lf 109958679560256) (lf 15944730714125) (lf 15944730714125)) (node (lf 5436465227) (lf 122057199960106) (lf 5436465227) (lf 5436465227)) (lf 3482023) (lf 14227767320)) (node (node (lf 1400875) (lf 7674728314962298044424) (lf 1400875) (lf 1400875)) (lf 122060556427466) (lf 3178833) (lf 1008892084880883740))) (node (node (node (lf 581639) (lf 117661166649416) (lf 581639) (lf 581639)) (node (lf 12819218590) (lf 6272613642368306118676) (lf 12819218590) (lf 12819218590)) (lf 61029808136231) (lf 136348502523928)) (node (node (lf 9731940489) (lf 119852807700534) (lf 9731940489) (lf 9731940489)) (node (lf 57729796874309) (lf 8781587012478017601562) (lf 57729796874309) (lf 57729796874309)) (lf 13577312605488510992464) (lf 112155286831115)) (node (node (lf 990879889489035404) (lf 8043735291414593568844) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 16040714439) (lf 13289062470) (lf 16040714439) (lf 16040714439)) (lf 3326223) (lf 119852807749656)) (node (node (lf 130303739076749) (lf 6272568601973985820684) (lf 130303739076749) (lf 130303739076749)) (lf 15101305051) (lf 3490145) (lf 7896125283639350624284))) (node (node (node (lf 352267) (lf 14227996756) (lf 352267) (lf 352267)) (node (lf 55530505183301) (lf 8560226080294565445652) (lf 55530505183301) (lf 55530505183301)) (lf 62129454243913) (lf 13422911560)) (node (node (lf 10182981044251920580612) (lf 981896874993221686) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 13893214411) (lf 127554087092256) (lf 13893214411) (lf 13893214411)) (lf 974935) (lf 963886877550231636)) (node (node (lf 1318945) (lf 1026938370301657174) (lf 1318945) (lf 1318945)) (node (lf 1008921229322158224) (lf 127556100358206) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3227943) (lf 109961632350236)) (node (node (lf 12819226795) (lf 7010501415318493364236) (lf 12819226795) (lf 12819226795)) (lf 6376087631) (lf 3457393) (lf 8412724189696705167388)))) (node (node (node (node (lf 548899) (lf 14227767350) (lf 548899) (lf 548899)) (node (lf 1351829) (lf 7305766414088694906892) (lf 1351829) (lf 1351829)) (lf 123710025113761) (lf 3539325)) (node (node (lf 7527046286980976582794) (lf 94561892745260) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8412634141899923931268) (lf 114359276273686) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1941613) (lf 16644137080)) (node (node (lf 18143619751945) (lf 1008918473160097850) (lf 18143619751945) (lf 18143619751945)) (node (lf 130305886871749) (lf 107763280150566) (lf 130305886871749) (lf 130305886871749)) (lf 1941725) (lf 10469212184)) (node (node (lf 10773348923200854310916) (lf 8559964864919107715080) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 12618104419007622332438) (lf 3408193) (lf 918820090991263772))) (node (node (node (lf 13221568645) (lf 917562) (lf 13221568645) (lf 13221568645)) (node (lf 4362575917) (lf 130851279847436) (lf 4362575917) (lf 4362575917)) (lf 130307766132933) (lf 1105944)) (node (node (lf 1695903) (lf 918828889500385324) (lf 1695903) (lf 1695903)) (node (lf 7896134315035445444742) (lf 936849887898239002) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 13503521126143398363182) (lf 7516635143)) (node (node (lf 85837127663781805736280076) (lf 981901273039798336) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 6375989323) (lf 104465416306736) (lf 6375989323) (lf 6375989323)) (lf 3178761) (lf 15301640216)) (node (node (lf 1417261) (lf 108860778528776) (lf 1417261) (lf 1417261)) (lf 122060489179290) (lf 3424597) (lf 900805692213428252))) (node (node (node (lf 1630343) (lf 126457259802696) (lf 1630343) (lf 1630343)) (node (lf 1441187619047702576) (lf 8560009907512451268628) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 131407277777063) (lf 11543830572)) (node (node (lf 10805715081) (lf 7516667958) (lf 10805715081) (lf 10805715081)) (node (lf 12101532530700077023300) (lf 96767761055776) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 958547) (lf 123151745286155)) (node (node (lf 4228112407) (lf 8265123241897275113548) (lf 4228112407) (lf 4228112407)) (node (lf 53331750395977) (lf 15973417070) (lf 53331750395977) (lf 53331750395977)) (lf 3227927) (lf 1008918473160097816)) (node (node (lf 1062944631225090188) (lf 6272586616372495335436) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 15101305045) (lf 3391845) (lf 8486421093999130017820))) (node (node (node (lf 1400971) (lf 14362214486) (lf 1400971) (lf 1400971)) (node (lf 117111478853827) (lf 7305604289999667413014) (lf 117111478853827) (lf 117111478853827)) (lf 66527500738633) (lf 14362402902)) (node (node (lf 116558702747780) (lf 1026940568519524406) (lf 116558702747780) (lf 116558702747780)) (node (lf 14698537163) (lf 93469494558756) (lf 14698537163) (lf 14698537163)) (lf 7986667575) (lf 981902372551442443)) (node (node (lf 35736342732817) (lf 1026940569324912730) (lf 35736342732817) (lf 35736342732817)) (node (lf 6107619411) (lf 108864805060676) (lf 6107619411) (lf 6107619411)) (lf 3391789) (lf 119857237147676)) (node (node (lf 16040583343) (lf 7305658327697637818380) (lf 16040583343) (lf 16040583343)) (lf 123710025162911) (lf 3252619) (lf 11543167020)))) (node (node (node (node (lf 1597573) (lf 15435874358) (lf 1597573) (lf 1597573)) (node (lf 1396149973036613654) (lf 8191210129628363997196) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 1153045214564942032) (lf 3441023)) (node (node (lf 1187979) (lf 94565516623916) (lf 1187979) (lf 1187979)) (node (lf 1630279) (lf 130851950936086) (lf 1630279) (lf 1630279)) (lf 7315693645) (lf 94562295316491)) (node (node (lf 86871888846986) (lf 1008923970718318650) (lf 86871888846986) (lf 86871888846986)) (node (lf 114912724033677) (lf 127554489745446) (lf 114912724033677) (lf 114912724033677)) (lf 210014640652350) (lf 1008892084880637976)) (node (node (lf 125905692565637) (lf 91268592222216) (lf 125905692565637) (lf 125905692565637)) (lf 122060220711062) (lf 3522881) (lf 1026906483658768412))) (node (node (node (lf 11074183301) (lf 14362001472) (lf 11074183301) (lf 11074183301)) (node (lf 4362592315) (lf 5682272796012252938260) (lf 4362592315) (lf 4362592315)) (lf 127558718357668) (lf 94560952975371)) (node (node (lf 2214731789) (lf 8412724198492798189612) (lf 2214731789) (lf 2214731789)) (node (lf 8486466157489704943750) (lf 7453376403172240179226) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 62129856946281) (lf 4295442439)) (node (node (lf 86322065875085) (lf 119854284357696) (lf 86322065875085) (lf 86322065875085)) (node (lf 14027448523) (lf 114361021104176) (lf 14027448523) (lf 14027448523)) (lf 3178765) (lf 900814488306286616)) (node (node (lf 26941055082509) (lf 122054918258696) (lf 26941055082509) (lf 26941055082509)) (lf 6241869901) (lf 3490135) (lf 981870486714056732))) (node (node (node (lf 79174032212100) (lf 119860458373196) (lf 79174032212100) (lf 79174032212100)) (node (lf 1441187618913386528) (lf 6494019607249497178132) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 127558852591782) (lf 1138742)) (node (node (lf 14027071633) (lf 116553870213174) (lf 14027071633) (lf 14027071633)) (node (lf 128106595147913) (lf 7674701306558673305632) (lf 128106595147913) (lf 128106595147913)) (lf 991349) (lf 136348502523968)) (node (node (lf 10805829783) (lf 8412724216084984234060) (lf 10805829783) (lf 10805829783)) (node (lf 101553310987325458780586000) (lf 7674737351848366751806) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3490077) (lf 1008923970718318616)) (node (node (lf 3154468903) (lf 7674539165976971395084) (lf 3154468903) (lf 3154468903)) (lf 14832803997) (lf 3424615) (lf 8412670146501176623132))) (node (node (node (lf 80999653353768227677749252) (lf 126458467762266) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125908377182403) (lf 7305649325995941199894) (lf 125908377182403) (lf 125908377182403)) (lf 136904835915977) (lf 15033171975)) (node (node (lf 47830836387863) (lf 125351842578486) (lf 47830836387863) (lf 47830836387863)) (node (lf 44535388921925) (lf 8560081973902582349860) (lf 44535388921925) (lf 44535388921925)) (lf 206716307161204) (lf 1026938369496236043)) (node (node (lf 123705863954589) (lf 909809595953266710) (lf 123705863954589) (lf 123705863954589)) (node (lf 12544308434414017740820) (lf 122058944790596) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3359031) (lf 10469900316)) (node (node (lf 62126769446957) (lf 8781397853597086302220) (lf 62126769446957) (lf 62126769446957)) (lf 1008928926708973726) (lf 3449251) (lf 112161729380396)))) (node (node (node (node (lf 872488965) (lf 13422362682) (lf 872488965) (lf 872488965)) (node (lf 34638576050203) (lf 8191246158425383026700) (lf 34638576050203) (lf 34638576050203)) (lf 1153045214430625952) (lf 9059893259)) (node (node (lf 1695889) (lf 94565516656684) (lf 1695889) (lf 1695889)) (node (lf 56630687899719) (lf 7305631313796454940698) (lf 56630687899719) (lf 56630687899719)) (lf 1941709) (lf 1008900880973791243)) (node (node (lf 1286173) (lf 125351842578490) (lf 1286173) (lf 1286173)) (node (lf 8707854109071898132676) (lf 7453340383171314171946) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3187075) (lf 475160)) (node (node (lf 10847144907794593103878) (lf 12349145096) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12765570287955625000986) (lf 3490121) (lf 918820090991296540))) (node (node (node (lf 1105927) (lf 15435874368) (lf 1105927) (lf 1105927)) (node (lf 4228309039) (lf 6272586620770541846548) (lf 4228309039) (lf 4228309039)) (lf 61029942616135) (lf 9328607256)) (node (node (lf 5435957257) (lf 109955995090998) (lf 5435957257) (lf 5435957257)) (node (lf 40136939708425) (lf 111061009776666) (lf 40136939708425) (lf 40136939708425)) (lf 62129856716849) (lf 117653516009483)) (node (node (lf 720662262378037388) (lf 8043744296414825070664) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13893198023) (lf 936853188446388286) (lf 13893198023) (lf 13893198023)) (lf 3211535) (lf 4295442456)) (node (node (lf 90673421238059478307602444) (lf 7010429357724455305228) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 6510321693) (lf 3318163) (lf 85769423683612))) (node (node (node (lf 109960827576452) (lf 13691125836) (lf 109960827576452) (lf 109960827576452)) (node (lf 13624729795) (lf 107762072190996) (lf 13624729795) (lf 13624729795)) (lf 62129454243941) (lf 1105984)) (node (node (lf 5570224147) (lf 125351036977206) (lf 5570224147) (lf 5570224147)) (node (lf 8560226109437932765320) (lf 107762877497376) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8121147495) (lf 981896874993221643)) (node (node (lf 12819095707) (lf 1026932872743518284) (lf 12819095707) (lf 12819095707)) (node (lf 1008921229322191048) (lf 8781541996272953114686) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3195173) (lf 94568469331996)) (node (node (lf 11879702695) (lf 6272613637970259607564) (lf 11879702695) (lf 11879702695)) (lf 6510338135) (lf 3342703) (lf 8265123215508996046876))) (node (node (node (lf 95118293082253) (lf 126458870415456) (lf 95118293082253) (lf 95118293082253)) (node (lf 117111478853765) (lf 855785094336987158) (lf 117111478853765) (lf 117111478853765)) (lf 136355080093896) (lf 15436144742)) (node (node (lf 84023517438318590189256710) (lf 117653516058682) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 59928551661581) (lf 108862657576996) (lf 59928551661581) (lf 59928551661581)) (lf 17181909176) (lf 1008926169741606923)) (node (node (lf 123156108132508) (lf 855780694075883568) (lf 123156108132508) (lf 123156108132508)) (node (lf 14765695172) (lf 114362497499206) (lf 14765695172) (lf 14765695172)) (lf 3359035) (lf 7527046286976412385308)) (node (node (lf 97318457409680) (lf 8191120057635816423436) (lf 97318457409680) (lf 97318457409680)) (lf 1843297) (lf 3187075) (lf 123156845821996))))) (node (node (node (node (node (lf 286725) (lf 524342) (lf 286725) (lf 286725)) (node (lf 11879678096) (lf 8191147079233580695564) (lf 11879678096) (lf 11879678096)) (lf 1585320401323032608) (lf 3441021)) (node (node (lf 6346382602072256233604) (lf 15435956326) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 125908377182341) (lf 7674737329858134196246) (lf 125908377182341) (lf 125908377182341)) (lf 15973843114) (lf 1138800)) (node (node (lf 18143619768341) (lf 7516717114) (lf 18143619768341) (lf 18143619768341)) (node (lf 121510062301387) (lf 7305766428382346068006) (lf 121510062301387) (lf 121510062301387)) (lf 1711431637323710524) (lf 123152819290123)) (node (node (lf 2886000675) (lf 81372987424776) (lf 2886000675) (lf 2886000675)) (node (lf 1761367) (lf 127557308317776) (lf 1761367) (lf 1761367)) (lf 3522875) (lf 774704905331245084))) (node (node (node (lf 9463472261) (lf 15033172026) (lf 9463472261) (lf 9463472261)) (node (lf 4362575931) (lf 114358605185036) (lf 4362575931) (lf 4362575931)) (lf 107598678076773038304280612) (lf 136348502523915)) (node (node (lf 1433735) (lf 7822338316140471222316) (lf 1433735) (lf 1433735)) (node (lf 127008023060679) (lf 7305703371390492999706) (lf 127008023060679) (lf 127008023060679)) (lf 1957999) (lf 117656804573238)) (node (node (lf 18143888187405) (lf 954875276826345536) (lf 18143888187405) (lf 18143888187405)) (node (lf 5436465223) (lf 855785096081817648) (lf 5436465223) (lf 5436465223)) (lf 3514795) (lf 14362001432)) (node (node (lf 10994466657705893576714) (lf 107761266884616) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 122060556427418) (lf 3293521) (lf 1026906483658801180))) (node (node (node (lf 1122439) (lf 119860189937736) (lf 1122439) (lf 1122439)) (node (lf 12819218590) (lf 7010483405318030360596) (lf 12819218590) (lf 12819218590)) (lf 65427854647335) (lf 10470088732)) (node (node (lf 10805715085) (lf 123151745237046) (lf 10805715085) (lf 10805715085)) (node (lf 44535120437257) (lf 8781650062872800903194) (lf 44535120437257) (lf 44535120437257)) (lf 13577312605488510992432) (lf 117656804573248)) (node (node (lf 2214846487) (lf 8265096220299510841420) (lf 2214846487) (lf 2214846487)) (node (lf 16040845519) (lf 13960151120) (lf 16040845519) (lf 16040845519)) (lf 3195157) (lf 918844280247222296)) (node (node (lf 792728653582860428) (lf 7010438364923710062604) (lf 792728653582860428) (lf 792728653582860428)) (lf 14832853205) (lf 3514795) (lf 8043699236229295472668))) (node (node (node (lf 614411) (lf 119861129461846) (lf 614411) (lf 614411)) (node (lf 55531042054213) (lf 122055723565076) (lf 55531042054213) (lf 55531042054213)) (lf 66527500755017) (lf 13691314252)) (node (node (lf 10537312389) (lf 1026932871938015286) (lf 10537312389) (lf 10537312389)) (node (lf 120410282221763) (lf 130852622024736) (lf 120410282221763) (lf 120410282221763)) (lf 974903) (lf 963886874261880843)) (node (node (lf 35736342749213) (lf 8412724223781565628506) (lf 35736342749213) (lf 35736342749213)) (node (lf 1008921229187940496) (lf 130854635290686) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3260711) (lf 112160655638556)) (node (node (lf 16040452267) (lf 90169349013516) (lf 16040452267) (lf 16040452267)) (lf 6376054863) (lf 3482023) (lf 8486511165991677591580)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14630469686) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416491669) (lf 7453340366678639755276) (lf 12416491669) (lf 12416491669)) (lf 141302345490593) (lf 3359103)) (node (node (lf 7527046286980775231620) (lf 94562295398444) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8412670170696942895236) (lf 8560226081394077073430) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7584194661) (lf 94567060127788)) (node (node (lf 1269787) (lf 1026932871938015290) (lf 1269787) (lf 1269787)) (node (lf 112713566560397) (lf 108862791794726) (lf 112713566560397) (lf 112713566560397)) (lf 17181802716) (lf 774704900767711256)) (node (node (lf 1315106069256880132) (lf 87970057289736) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 14899929286) (lf 3440961) (lf 954848888547098652))) (node (node (node (lf 10000375941) (lf 13422362688) (lf 10000375941) (lf 10000375941)) (node (lf 4362575901) (lf 8560289126291302236172) (lf 4362575901) (lf 4362575901)) (lf 128108474179749) (lf 196619)) (node (node (lf 1695919) (lf 8043735273822407524396) (lf 1695919) (lf 1695919)) (node (lf 8486430125394151096454) (lf 7453340374375221149722) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040911055) (lf 9060614198)) (node (node (lf 85837127663781805736230924) (lf 1008926169741606976) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 6375989319) (lf 8560145030894435418160) (lf 6375989319) (lf 6375989319)) (lf 3211529) (lf 15435874328)) (node (node (lf 26941055131685) (lf 8560181037701221892104) (lf 26941055131685) (lf 26941055131685)) (lf 1810525) (lf 3490133) (lf 918820090991345692))) (node (node (node (lf 40133852209157) (lf 13422690376) (lf 40133852209157) (lf 40133852209157)) (node (lf 1441187619047702560) (lf 6272631656766815633428) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 128108608413863) (lf 11543863340)) (node (node (lf 11879456905) (lf 136347495383094) (lf 11879456905) (lf 11879456905)) (node (lf 128106595147973) (lf 855785095008075808) (lf 128106595147973) (lf 128106595147973)) (lf 974947) (lf 125351036977163)) (node (node (lf 6375596055) (lf 8412697194487219961932) (lf 6375596055) (lf 6375596055)) (node (lf 62127843418185) (lf 7674728344649111994430) (lf 62127843418185) (lf 62127843418185)) (lf 3277079) (lf 1026932871938015256)) (node (node (lf 1062946280693858444) (lf 7010456379322219577356) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 15101305037) (lf 3424613) (lf 918820093407363100))) (node (node (node (lf 1663115) (lf 136353804124246) (lf 1663115) (lf 1663115)) (node (lf 125907571876035) (lf 7305631311597431685142) (lf 125907571876035) (lf 125907571876035)) (lf 66528037642313) (lf 14630469639)) (node (node (lf 1237015) (lf 119854284357686) (lf 1237015) (lf 1237015)) (node (lf 14698504387) (lf 8560054952304818077732) (lf 14698504387) (lf 14698504387)) (lf 2039929) (lf 1008923973335646294)) (node (node (lf 53330676293661) (lf 1026943867859796064) (lf 53330676293661) (lf 53330676293661)) (node (lf 1744981) (lf 8560181070686570725444) (lf 1744981) (lf 1744981)) (lf 3457325) (lf 123155772080156)) (node (node (lf 8781505959783715651750) (lf 7453232280287582666764) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 122610245099727) (lf 3375481) (lf 11543199788)))) (node (node (node (node (lf 1597575) (lf 917558) (lf 1597575) (lf 1597575)) (node (lf 1396180759832092710) (lf 8560145011103226118156) (lf 1396180759832092710) (lf 1396180759832092710)) (lf 1013431976714698912) (lf 3473791)) (node (node (lf 1187975) (lf 94562295431212) (lf 1187975) (lf 1187975)) (node (lf 56629748359235) (lf 6125039693076896153626) (lf 56629748359235) (lf 56629748359235)) (lf 7315693613) (lf 918828887084204043)) (node (node (lf 981871590655615114) (lf 1008926169741606970) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 130306155323533) (lf 7010555475006696325162) (lf 130306155323533) (lf 130306155323533)) (lf 210014640521278) (lf 85769423388696)) (node (node (lf 15369281669) (lf 93467615510536) (lf 15369281669) (lf 15369281669)) (lf 122060220711062) (lf 3547567) (lf 1035913683047727132))) (node (node (node (lf 13221666949) (lf 14630469696) (lf 13221666949) (lf 13221666949)) (node (lf 35738356211743) (lf 82473304375316) (lf 35738356211743) (lf 35738356211743)) (lf 129757741613220) (lf 9060139032)) (node (node (lf 3288473613) (lf 1008900882047959084) (lf 3288473613) (lf 3288473613)) (node (lf 1646665) (lf 7674737332057157451802) (lf 1646665) (lf 1646665)) (lf 62129856946225) (lf 4295442443)) (node (node (lf 121506572230797) (lf 125351842578496) (lf 121506572230797) (lf 121506572230797)) (node (lf 14027448519) (lf 122057602613296) (lf 14027448519) (lf 14027448519)) (lf 3195149) (lf 3892756504)) (node (node (lf 90673421238059478307651620) (lf 127552476479496) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 6241869853) (lf 3359067) (lf 1008892084880932892))) (node (node (node (lf 900799099506311300) (lf 123158993305676) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4765294659) (lf 12349243412) (lf 4765294659) (lf 4765294659)) (lf 1071984270166769830) (lf 1105978)) (node (node (lf 14027202705) (lf 117653516058678) (lf 14027202705) (lf 14027202705)) (node (lf 128106595131529) (lf 104464342564896) (lf 128106595131529) (lf 128106595131529)) (lf 958565) (lf 918844280247222283)) (node (node (lf 12819112095) (lf 8486511192379956658252) (lf 12819112095) (lf 12819112095)) (node (lf 101553901283135817486237712) (lf 108864402407486) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3178785) (lf 1008926169741606936)) (node (node (lf 7449468967) (lf 84671790792716) (lf 7449468967) (lf 7449468967)) (lf 14832738461) (lf 3457383) (lf 954848890426392604))) (node (node (node (lf 81000833945388945089052676) (lf 14630649946) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 117111747322053) (lf 90170020102166) (lf 117111747322053) (lf 117111747322053)) (lf 136904835899593) (lf 15033491552)) (node (node (lf 47832447000599) (lf 109955995140154) (lf 47832447000599) (lf 47832447000599)) (node (lf 59928820162629) (lf 7305766427282834440228) (lf 59928820162629) (lf 59928820162629)) (lf 141303956185273) (lf 117656804786262)) (node (node (lf 123705863938193) (lf 909815093511405600) (lf 123705863938193) (lf 123705863938193)) (node (lf 102762974726246480931749908) (lf 127556503011396) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3408183) (lf 774704901707366428)) (node (node (lf 62126769446929) (lf 7010528436916257636364) (lf 62126769446929) (lf 62126769446929)) (lf 1008928926708908190) (lf 3473785) (lf 116559775957036)))) (node (node (node (node (lf 1409359877) (lf 13690830906) (lf 1409359877) (lf 1409359877)) (node (lf 1414164371881812010) (lf 8560181039900245147660) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 6913040483) (lf 9060220939)) (node (node (lf 1302667) (lf 918828887084367916) (lf 1302667) (lf 1302667)) (node (lf 98531217785703672605851654) (lf 87971265249306) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1941677) (lf 3892756491)) (node (node (lf 18143888236565) (lf 954873077803057216) (lf 18143888236565) (lf 18143888236565)) (node (lf 8707854109071898132620) (lf 8191210146121038413866) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3195139) (lf 524312)) (node (node (lf 11678310534) (lf 7231979435594699227144) (lf 11678310534) (lf 11678310534)) (lf 12765570287955624935450) (lf 3375437) (lf 954848888547131420))) (node (node (node (lf 73735) (lf 917568) (lf 73735) (lf 73735)) (node (lf 12819218590) (lf 7010456383720266088468) (lf 12819218590) (lf 12819218590)) (lf 61029942616103) (lf 4295163915)) (node (node (lf 3288604689) (lf 112155286782006) (lf 3288604689) (lf 3288604689)) (node (lf 57729796874311) (lf 114359544709146) (lf 57729796874311) (lf 57729796874311)) (lf 62129722695761) (lf 119852807700491)) (node (node (lf 990879889489084564) (lf 8265105225299742343240) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14966972619) (lf 12752191550) (lf 14966972619) (lf 14966972619)) (lf 3244303) (lf 123151745237016)) (node (node (lf 97318390292621) (lf 7305577262904345001996) (lf 97318390292621) (lf 97318390292621)) (lf 6241820749) (lf 3375457) (lf 7822320292945868685340))) (node (node (node (lf 1138699) (lf 119860995244116) (lf 1138699) (lf 1138699)) (node (lf 111063963566275) (lf 108861583835156) (lf 111063963566275) (lf 111063963566275)) (lf 66527500755045) (lf 524299)) (node (node (lf 1220629) (lf 7516717110) (lf 1220629) (lf 1220629)) (node (lf 1044945627757707400) (lf 108862389141536) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 8121147479) (lf 981896878281670732)) (node (node (lf 14966579355) (lf 981901274516242516) (lf 14966579355) (lf 14966579355)) (node (lf 8265082710607389065360) (lf 114361960628286) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3227941) (lf 10469425180)) (node (node (lf 12819243183) (lf 7010483400919983849484) (lf 12819243183) (lf 12819243183)) (lf 6510338127) (lf 3375473) (lf 8412697168098940895260))) (node (node (node (lf 95118293049477) (lf 15033303136) (lf 95118293049477) (lf 95118293049477)) (node (lf 125907571875973) (lf 12349259798) (lf 125907571875973) (lf 125907571875973)) (lf 136355080077512) (lf 15435874315)) (node (node (lf 84023517546408279781031942) (lf 119852807749690) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 100344827939109294114947084) (lf 114360215797796) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16712007864) (lf 1008926172627337306)) (node (node (lf 1008894837821505680) (lf 909831586185822270) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14765695124) (lf 8560226107782356140102) (lf 14765695124) (lf 14765695124)) (lf 3391803) (lf 7822194192156302082076)) (node (node (lf 11879694508) (lf 8560054939110678544396) (lf 11879694508) (lf 11879694508)) (lf 53332690051105) (lf 3219847) (lf 125355869110316))))) (node (node (node (node (node (lf 548869) (lf 13422362678) (lf 548869) (lf 548869)) (node (lf 1515685) (lf 8560081960708442816524) (lf 1515685) (lf 1515685)) (lf 123710025212113) (lf 3473789)) (node (node (lf 7526974222789667537028) (lf 136354877866086) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8412670172896167502018) (lf 108861718052886) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15839346858) (lf 16644104312)) (node (node (lf 13745439023113) (lf 136347495432250) (lf 13745439023113) (lf 13745439023113)) (node (lf 130306155323595) (lf 8560145025396877279270) (lf 130306155323595) (lf 130306155323595)) (lf 2105581) (lf 125351842578443)) (node (node (lf 1351717) (lf 8559955857719852957704) (lf 1351717) (lf 1351717)) (node (lf 52232641372183) (lf 130855843250256) (lf 52232641372183) (lf 52232641372183)) (lf 3350935) (lf 85765799723036))) (node (node (node (lf 10000343173) (lf 15301640250) (lf 10000343173) (lf 10000343173)) (node (lf 4094124077) (lf 8191291194421656813580) (lf 4094124077) (lf 4094124077)) (lf 107598678076771388835266596) (lf 85770966892568)) (node (node (lf 1695879) (lf 8043699245025388494892) (lf 1695879) (lf 1695879)) (node (lf 127008023044291) (lf 7674638252865355120666) (lf 127008023044291) (lf 127008023044291)) (lf 7584211047) (lf 119852807667723)) (node (node (lf 85835946946058649289785356) (lf 981896874993221696) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 6376005711) (lf 12349472816) (lf 6376005711) (lf 6376005711)) (lf 3547567) (lf 14630469656)) (node (node (lf 11745468587) (lf 8560172030501967134728) (lf 11745468587) (lf 11745468587)) (lf 999920078253801626) (lf 3375445) (lf 1035913683047759900))) (node (node (node (lf 1237127) (lf 123158724870216) (lf 1237127) (lf 1237127)) (node (lf 12819218590) (lf 7305631310497920057364) (lf 12819218590) (lf 12819218590)) (lf 108203214782563847118798918) (lf 10469212171)) (node (node (lf 11879456909) (lf 125351036928054) (lf 11879456909) (lf 11879456909)) (node (lf 57729259970569) (lf 8191120068630932701216) (lf 57729259970569) (lf 57729259970569)) (lf 13577312605488510795824) (lf 117653516058635)) (node (node (lf 6375612447) (lf 8412670172889455689804) (lf 6375612447) (lf 6375612447)) (node (lf 1712209) (lf 14899675230) (lf 1712209) (lf 1712209)) (lf 3162391) (lf 1008916274136809496)) (node (node (lf 1062946280693907620) (lf 82472767504396) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 14832853197) (lf 3539297) (lf 8265060165114212745244))) (node (node (node (lf 1155211) (lf 123159664394326) (lf 1155211) (lf 1155211)) (node (lf 55531042086981) (lf 127553281785876) (lf 55531042086981) (lf 55531042086981)) (lf 66528037642341) (lf 14228185172)) (node (node (lf 14295474325) (lf 112157702848566) (lf 14295474325) (lf 14295474325)) (node (lf 13758980291) (lf 7010528450110397169700) (lf 13758980291) (lf 13758980291)) (lf 7986798679) (lf 981901273039798283)) (node (node (lf 35736342732825) (lf 1008926170815397978) (lf 35736342732825) (lf 35736342732825)) (node (lf 5839167571) (lf 8781695118660283990078) (lf 5839167571) (lf 5839167571)) (lf 3309863) (lf 116558702215196)) (node (node (lf 12819226791) (lf 8560027917512914272268) (lf 12819226791) (lf 12819226791)) (lf 123710025195735) (lf 3539313) (lf 1008892085954936860)))) (node (node (node (node (lf 1106053) (lf 15033172022) (lf 1106053) (lf 1106053)) (node (lf 12349374612) (lf 7674701295563557027852) (lf 12349374612) (lf 12349374612)) (lf 123709890896033) (lf 3383707)) (node (node (lf 139275) (lf 981879282806997036) (lf 139275) (lf 139275)) (node (lf 8412670172895966150788) (lf 122055857782806) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7584194637) (lf 94561624227851)) (node (node (lf 50031738724379) (lf 981901273039798330) (lf 50031738724379) (lf 50031738724379)) (node (lf 121510062301381) (lf 114360350015526) (lf 121510062301381) (lf 121510062301381)) (lf 7449862207) (lf 85765799510040)) (node (node (lf 11611185285) (lf 8560009900915381501960) (lf 11611185285) (lf 11611185285)) (lf 14899929238) (lf 3473729) (lf 981870486713974812))) (node (node (node (lf 11074117765) (lf 13690830912) (lf 11074117765) (lf 11074117765)) (node (lf 4094009373) (lf 8781650055176219508748) (lf 4094009373) (lf 4094009373)) (lf 129757943210180) (lf 1138712)) (node (node (lf 7600842271574581133446) (lf 8412697176895033917484) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8486466154191170060422) (lf 7674701303260138422298) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040911023) (lf 7516635147)) (node (node (lf 88521223397525) (lf 1026940568519524416) (lf 88521223397525) (lf 88521223397525)) (node (lf 7449731143) (lf 107763951239216) (lf 7449731143) (lf 7449731143)) (lf 3227913) (lf 917528)) (node (node (lf 26941055131661) (lf 114358336749576) (lf 26941055131661) (lf 26941055131661)) (lf 6510321755) (lf 3539285) (lf 954848888547180572))) (node (node (node (lf 9739988966106397196292) (lf 136352864600136) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11806208975238779502624) (lf 6493992585651732906004) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 130857454854342) (lf 1105974)) (node (node (lf 14026940553) (lf 109955995140150) (lf 14026940553) (lf 14026940553)) (node (lf 128107132035271) (lf 12349341728) (lf 128107132035271) (lf 128107132035271)) (lf 811091) (lf 9060614208)) (node (node (lf 6375858207) (lf 8486484170782192386124) (lf 6375858207) (lf 6375858207)) (node (lf 62128917192781) (lf 107764890763326) (lf 62128917192781) (lf 62128917192781)) (lf 3293463) (lf 112157702848536)) (node (node (lf 3288719399) (lf 7305604284502109274124) (lf 3288719399) (lf 3288719399)) (lf 15101304989) (lf 3457381) (lf 8043735265026314502172))) (node (node (node (lf 1155085) (lf 123159932829786) (lf 1155085) (lf 1155085)) (node (lf 117111747289283) (lf 87970996813846) (lf 117111747289283) (lf 117111747289283)) (lf 136904835916005) (lf 14630469643)) (node (node (lf 30238247673875) (lf 1026943867054456886) (lf 30238247673875) (lf 30238247673875)) (node (lf 8043708269824413548682) (lf 7010555471708161441828) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1693419988264583272) (lf 1008923970718318603)) (node (node (lf 53330676293657) (lf 9127763976) (lf 53330676293657) (lf 53330676293657)) (node (lf 12544308438262509879364) (lf 114362363281476) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3506477) (lf 125354795368476)) (node (node (lf 1450033) (lf 8191102043237306908684) (lf 1450033) (lf 1450033)) (lf 122610245099679) (lf 3408249) (lf 11543248940)))) (node (node (node (node (lf 1597579) (lf 16643981366) (lf 1597579) (lf 1597579)) (node (lf 1396180759832092694) (lf 7453376395475658784780) (lf 1396180759832092694) (lf 1396180759832092694)) (lf 1153045214564941984) (lf 3506559)) (node (node (lf 1302673) (lf 981879282807029804) (lf 1302673) (lf 1302673)) (node (lf 47834058006599) (lf 6272613645666841002010) (lf 47834058006599) (lf 47834058006599)) (lf 7315497005) (lf 963864887317676076)) (node (node (lf 119857237680266) (lf 119854284357690) (lf 119857237680266) (lf 119857237680266)) (node (lf 121509793800333) (lf 96768432144426) (lf 121509793800333) (lf 121509793800333)) (lf 17249018081) (lf 11543085080)) (node (node (lf 125355869642884) (lf 96766150443016) (lf 125355869642884) (lf 125355869642884)) (lf 1794139) (lf 3162439) (lf 85769423601692))) (node (node (node (lf 13221798021) (lf 15033172032) (lf 13221798021) (lf 13221798021)) (node (lf 4362592311) (lf 8559964871516177481748) (lf 4362592311) (lf 4362592311)) (lf 1062977070777794724) (lf 9328574488)) (node (node (lf 2214731785) (lf 1026915280557473836) (lf 2214731785) (lf 2214731785)) (node (lf 44535120453701) (lf 108861986488346) (lf 44535120453701) (lf 44535120453701)) (lf 62129856913489) (lf 112155286781963)) (node (node (lf 88521223348365) (lf 8043735289215570313288) (lf 88521223348365) (lf 88521223348365)) (node (lf 14966989007) (lf 127555160834096) (lf 14966989007) (lf 14966989007)) (lf 3244301) (lf 4295409688)) (node (node (lf 90673421238059478307651596) (lf 130851011411976) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 6510321749) (lf 3391835) (lf 1026906483658850332))) (node (node (node (lf 109960357789828) (lf 125358016593996) (lf 109960357789828) (lf 109960357789828)) (node (lf 13356277955) (lf 7453340371076686266388) (lf 13356277955) (lf 13356277955)) (lf 130857387475110) (lf 475147)) (node (node (lf 1543675923) (lf 119852807749686) (lf 1543675923) (lf 1543675923)) (node (lf 128107132035209) (lf 8560145022098342395936) (lf 128107132035209) (lf 128107132035209)) (lf 958549) (lf 963882479503720524)) (node (node (lf 14966595743) (lf 1008918474234003532) (lf 14966595743) (lf 14966595743)) (node (lf 123709085556937) (lf 8191246185913173721150) (lf 123709085556937) (lf 123709085556937)) (lf 3211553) (lf 123152819290136)) (node (node (lf 7449600047) (lf 8191048000041778364428) (lf 7449600047) (lf 7449600047)) (lf 1826911) (lf 3285391) (lf 8043744272225569259548))) (node (node (node (lf 81000834017446539126980612) (lf 136354072559706) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 125907840344261) (lf 91269531746326) (lf 125907840344261) (lf 125907840344261)) (lf 136355080093924) (lf 15301927012)) (node (node (lf 47832447049751) (lf 112155286831162) (lf 47832447049751) (lf 47832447049751)) (node (lf 44535388872717) (lf 104464611000356) (lf 44535388872717) (lf 44535388872717)) (lf 17181909224) (lf 117655261069323)) (node (node (lf 88521290514576) (lf 10738376736) (lf 88521290514576) (lf 88521290514576)) (node (lf 12544308438262509764628) (lf 130855037943876) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3424567) (lf 774704902110019612)) (node (node (lf 11215908654132681342992) (lf 7305676342096147333132) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1008928926440472734) (lf 3506553) (lf 117659287601196)))) (node (node (node (node (lf 2483101701) (lf 14227767354) (lf 2483101701) (lf 2483101701)) (node (lf 1414164371881811994) (lf 8781541968785162420236) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 1876069) (lf 117656804573195)) (node (node (lf 1433739) (lf 7822320301741961707564) (lf 1433739) (lf 1433739)) (node (lf 113812943986883) (lf 7305658335394219212826) (lf 113812943986883) (lf 113812943986883)) (lf 15906676941) (lf 4295409675)) (node (node (lf 18143888236557) (lf 963880277192015936) (lf 18143888236557) (lf 18143888236557)) (node (lf 8707854107422429315212) (lf 107763548586026) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3318163) (lf 13422362648)) (node (node (lf 15436406918) (lf 104462731952136) (lf 15436406918) (lf 15436406918)) (lf 12765561280206010400794) (lf 3457357) (lf 963856087936090140))) (node (node (node (lf 188423) (lf 112163608428616) (lf 188423) (lf 188423)) (node (lf 1564846) (lf 7305604288900155785236) (lf 1564846) (lf 1564846)) (lf 57731273252903) (lf 117656804573208)) (node (node (lf 5436088337) (lf 116553870164022) (lf 5436088337) (lf 5436088337)) (node (lf 44535120453641) (lf 8191291202118238208026) (lf 44535120453641) (lf 44535120453641)) (lf 62129722695729) (lf 125351036928011)) (node (node (lf 990879889489084556) (lf 8265123239698251857992) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16040714443) (lf 1044939579503476798) (lf 16040714443) (lf 16040714443)) (lf 3260687) (lf 7516667928)) (node (node (lf 95119232770189) (lf 81373255860236) (lf 95119232770189) (lf 95119232770189)) (lf 6241820701) (lf 3408225) (lf 8043681221830785957916))) (node (node (node (lf 106507) (lf 123159530176596) (lf 106507) (lf 106507)) (node (lf 1613893) (lf 8560181044298291658772) (lf 1613893) (lf 1613893)) (lf 57731273498697) (lf 1138752)) (node (node (lf 46731190542357) (lf 136347495432246) (lf 46731190542357) (lf 46731190542357)) (node (lf 1044949476249747592) (lf 114359947362336) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 8121147447) (lf 1008918473160097803)) (node (node (lf 14966579351) (lf 8412697199984778100822) (lf 14966579351) (lf 14966579351)) (node (lf 941365585509941392) (lf 8560226103384309628990) (lf 941365585509941392) (lf 941365585509941392)) (lf 3162407) (lf 10469457948)) (node (node (lf 16040468655) (lf 7305631306099873546252) (lf 16040468655) (lf 16040468655)) (lf 6510338079) (lf 3408241) (lf 8486484144393913319452))) (node (node (node (lf 112710479093893) (lf 126459138850916) (lf 112710479093893) (lf 112710479093893)) (node (lf 125908377247941) (lf 104463671476246) (lf 125908377247941) (lf 125908377247941)) (lf 15906463915) (lf 917511)) (node (node (lf 10604437638) (lf 123151745286202) (lf 10604437638) (lf 10604437638)) (node (lf 100344827939107644646129676) (lf 122056797306916) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 893021) (lf 1026940568519524363)) (node (node (lf 123156108132496) (lf 13288513606) (lf 123156108132496) (lf 123156108132496)) (node (lf 14295793812) (lf 122059079008326) (lf 14295793812) (lf 14295793812)) (lf 3440955) (lf 8043555121041219354652)) (node (node (lf 97318457409680) (lf 8781415867995595816972) (lf 97318457409680) (lf 97318457409680)) (lf 53332689952801) (lf 3375485) (lf 126455380754476))))))
set_option maxRecDepth 524288 in
private def p18115 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17fa307c2570511155629c85548b4714e42d1460b8686182612b82ac8c0f00a45dd46038b261412300c48d0b2917f624d850c8bf7127c5d2442d885a0a322f9c0c9062602222f5c5050bcb164c126455d83d609120c4c55d0311176e0138bba8bb318142e184008a37017c28d404380822302003c043000d174e0a28c0a8a63051461741a5828a14c2028c1d3034900f601e8050809f00f4027442789aa109a0ccc041033101de02f8076853b010c14e419b8082066a07dc03f01f503e601f80f880eb017c03a437389ae0dca1bbc4d706ed0dd626b837486e3135c1b8436f89ae0dba0dac22b036910a626a842888471354211442589aa10922e6c5f30ba515de2f985768b8b17cc2e645958c0618022b5c6030ad5154630185508abb17ac2ae45398bf614e22c9c5950b2516162ca85848b8717142e145b98b8a16e22d6c5c50b5916862e285a08b3717142cd45538b8a154a2eac5e50ba9167e2f2859e8b9f17942e744d18c1e13422c3c5870bb516ee2dd85d8801b17f4006455b8bfa156a282c60b0a09181630485048c03180428245ff8bfe14122f4c6070a091476302850489a317a4268400d8a3a003260bc049182d2f5e0358bd6976f034c5db42ef80da0bba046c067011902260338088833b01240ce419f8092067a0d0c049034106a603581a8855b012c1564059808a0162043c067010d022e033808a8207011c0814101808e040202ac04500a904560348114822701a4089411780d2045a157c04b055d0ac602582b08557012c1554bbf84b62efa07fc04701fd30ee189835e98731464286456d8bca15b22b8c0b90ae130de023815301fd0ace02582b2986b0ea41fa4c33893a0722618c0d306bd30be06b810501f130b615283909857118c5e84053804a01140294c2980522ef228dc51b00ed309e3c382370f31016e015805a8bcf077c101435589760d522cbc5970a5514f62f385950b26094a048c0910a7a03ea604c6110a21002610880089793026c10145a38b460d52039c51b00e5150e2a180908a7314e404848c19806066a2b3c2331005153e11b88c08a63042405b81cf001300f429885bb0ace06640048005181114c601e85310a9e2f22612c0970152080a611c2390d69159600680910aca14725d9c0ad06c5146e28d80908a7714ec048435381220d4c5d985389843056c60fc1dd0485304e2698c12983b0894119824a983718442bec6030af92e5e0228027172d30662f8858c982f076c0ce44f189e214142f786030c01152e04b80a30a9513ce2698369076213ca60ac3650805304e26c84f0982318442dbc6030b6d2fee167835e8af72e8c2bd860f17f517c62f985f08a83150404845b38b66171430b45a98c0616a25f8c24b17e215ea607c4e307b61452606c45d17412e8e11c821e810b031404245638bd6158a306c5590a5f17ac2974571808215c2029c0c300a503f601f80910a7a03f22ccc60f0af5091e05582468ae3007402745358bfa14d20fcc57103f115a62af85148ac3134c5fb855f8a0a2e8c3064533972217220d2c0630082061460681a50ac217f42b4451f8082303228dc5390bf614ca003c55f0ace146c28f852b0b32001c0284c0d830a066a5e4c04f000603e22a5c02700a514fe29f80908a7b152c2f5853c8a7f14fc5e480f8800f001c14e408580ce04dc04245478bf6151a605c03f003e02dc084804f0bc702442f1852a8baf17ec2af45978bf6165a2b2c5fd0a7515562aa81708a9b15342eb8564981303e402785470bf614aa2abc5570a8b17f42a24c078a3e159a602c0c703fd300e2b380910a3e15020fbc1f70ae302442b885e38bf614e2042c02d0109015e02280568a47148c2f14c0189b2144c5c984ee972f032c029411980d20462120c4d9172d08fe12080a9047d2ffe13a857987a20dea293c5270af1149623984f689e70dc42d684f30a4a17da5fec3bb02d2100a5fdc58904992fe608781288a5317b4294860d17ef136428a45218be214842c6824a97eb170c2928bf38b2209325f8c5290b112fbe2c485290c1a2faa5f6c02f032d2fae272851497d30f4c5f3c0e706f92f962c485738c1e15ca5f1c5a90c0616fa5f0c4d309e52f7e07a82168b5717cc2d54bdd8b7217142c145b58c1e16d25edc5210aee085a2d8c60f0b612f6607a838897af078c0d44bd58a2e13da5e9c49b078e0ba418d4bd18a22130c306860f0bb9170620083658be217cc2e0435b86b6026c1b24bcf89ca08dc10a4bcd89ae0d9c1b74bb184b62ec25e5c9af057a26aa5e4c5d70a992f1e05080a700312f162468bc389aa10a45e0c5050b9a17cc3024bbf80960cec1554bbd81962eee022805283030f34190417b8302025c0bd4bb9894614325dbc40b066e0d8a5dac0d104052ece2fd85a2976301b419d82ee975f1044207850c975b1024203850c87e701b412c8bac87e30fcc05583f0975b0c0c19982ee9757141412586010c06162a5d4c19500312e9e2518ba587aa14325d1c60f0bfd2e8626984f1084a2e7e2f785cb8c06172a5cec5050ada17943034b9b89460f342864b9989a61364229845708b212945cbc4f1172b144c5c9c5ed1723183c3064b8f89a6137c2794905920a089411687a8920b1eec1148904971b12440f984c8971708c4112821c85970d2c16541b583e612440da44ef89a613ba165c29b0595) (ReplayFast.packedGroup 6 0x300c20d850d08562ed41458d17132e0bc418c84a30182073c4c1802103660a64079c63101e61a5a601c049008a264c0c1804713120294051840d1a0226344cb80bf0c3a09144cf461d839e051401d82110492066430e8c028a5314a46094d2b802a003c1bc8d29879a0a22693c0451335158e15a80a7012a0d7c6858d271a1d14de0e7818303660a6628d8077053214dc2b1819a9a4f126c5d64d1386220d7a67dc3b114d1327e00a800f051a127c1444a9b89de277e64f85ec9347012c0248b0c8c872dec1648b8089a3012c52e84d10cea150415f8a6514c2011c2058a351a2629222a0c045130914ee15a8cfa89a30fec68544458572268a220c3d1001e2e9407540ef886a11f206dc1cf007614ec2a08043001a301c222844101b6066426880ef0bda13bc32149cf808e2a2c0518095021205fc56f442d802a003c2164123939e2a6c09189de939f049408e89ce9a4b028c04a817e9a47042451a4a6d8096011c5368107148d348626c85109a3f0ba42414d1d87420fd268dc04513552a061e2850c807b16a42df800b876e100a002c00b000a00f22b2c2c5150103c61d7856881df03c407785649a3312842864d15809601144d982bf16fd342e6858d149a2f012c02383909a2b011c5478d0f014602540bf8ae11a2704243154d1198962cd2687c04513653436023804b072619aa685c0a70146012c023839107ed3426025804908a5341e11b8beb1a0b092c681c5930c3134060528095040533fe1e4850c99fb12840c8843499f7029c04a83628087073c0214007800e066a67ccbe5049933de1e9837a80ab009402a4cf5978e0ab2679c343055933c6055809b02fd0bbe12c82ee807f00fc0a6854099df02540498259006a006202ac0c300a9290e52184aa99db319460945ab8b561632675c5ef0b96108a674c02700ad328e0aa8ca298eb12341db846904ca31d2648c3b719210c7e174831e99cf16842e84c81886210bc01b8c8099cb069c24243018bd2167c1804ce3875e0f641cc4ce18946020c0e4427d84da09f400c4cdf846e32b266ec06d00d6121a2f0c5c50bc1336e1df80df193111c6238842e99b30d3426149c1879a270266bc357083533565c88512938301b40358c5300ce005c008849b1381334e06e837499a30ef4500431d87aa0c72667c06d00d6141c2434ccd89621222665c4a50a25317e2ca85ef18252f6e036806b18a5270618f831d06ae0a324dcc06700d612845ed421b937228f410d89c097bf019c03483d301ce0502577c3cb06f9290e2dd85409477134c11c82409383019c03489c11479280662f851c93c706c40d68a0093b7278c0d78aee937301ac51d89b9023e048c52149b99476019c03589b9023a276a54ac51d0be231a2534c36906e128ce0368069078a0ea24e4c4eb17bd27064e48211146629a409289c0947315dc07682169393019c0348a95147204944e44cc98bd2148c2614a978bd2173c2114a3b80ce01ac03489cb152e049451d4cc78392330e04f809304052f6e0c881ca948b157c28944c78bd2148c263468588ce1a1251ec06700d226ee4dd8a3c93bb137c66149bb9376291409189dc95332f6c3094a3d947a2a62662c48f0c09330e10b8be10a4e17e2660c3d9073532fe04e80fe98d731ac28e4c7f98fe0dba278c4d309e128f651e8125139926ee08e811f1375278609189e0997b07840d04421858e108442441db83b6068265dc031011132e6430885104c62102624c257189107ee06881fa996f0f1c1d2432b80ca0cac29c4cb589c2144a659c0d119630554057430b879a0c2c2864c9b891a326a5c4cb891626110c5c04caf88ce10a45cf84ee995b08ac12640b1808e02c25f3c3cf17cd32ae11581f3175532a62628ca78a4617d2652cc11073505f624d835e8163012c1c940758b86181200dc0b1003605f4205835d023601d2651c06b03c602ba644c49b0909024601f8090840b0cec64441fd840a02640fe4ca187aa020c0a14c9f9722144264ec79d045a23e264dc41d084932661b3837099230d9c6484c9787b6303c64ac4031927170c30b4c91981e0dc42d58612991f0f2c1bd4c8d84ea0e0a639c22518e5322e06483609913096c156429198fe0dda143c28700260a42643c5e90a461322642c0c90111320e018830d190309641444c7f8b5a181263ec5170a1931ee1ec83af080531e61e2837c98ef0ba462b4c758b52172c21184cf06dd31ce119822098e30f1c26c82e90746120c25283d70a2131be1eb83a498db0f1c17483a2873b0f641ce4c6b8b560dc2634c4d917c1319e0f1824285fb0d3c24782fc98cb30641264c638be22e3a0dbc1f3036d0e7e2dc839e98c3019402f834f05f9317e2f88be0844708e4111459780ce0314057429d8062021a0bec0d302f900f614e8597007931761e7814298b72cc415d8b2e87db0fb41d14c5989460c7a20cc4190a1210520a5c15901fd03e60a5821101f1315e1e183e7074531560a8812f0225314e24c848698a305540bf4c4f80ce0502626c3d30a19312e06a820298930b3415640c7818e080a623c40b02fd31160af80fe9887126c2434c4189362e9261fc0a902ed01d61788074987b2ebc1ae417d881605f2617c3d10a19302e1de85048c1b18340b842d585aa015a511c3d106f9285e50b843f144506260c485368387070c28648c18b32)) (q (ReplayFast.packedGroup 6 0x107c0c64091812209fc23c4091812a005400780870512046c08a407780960ad405380950122190c0798c3c803712a406e82b5009601dc3218a1901f2041c05c80a701460254025804900762c345bc81cf0ae214ac2968535003605f45bf40f9802a003c18183f318f20a2203bc4a901ae041c05c801d056a012c4d185710a5614b42a385350a8a156c0718afb1432060c00a800f00ee06cc178818b083e0a2a05bc625016d01de0258077009a06ac0d780f917ae2ba20bec14d0655038e216836d01c503e6025804714e62bd406b80f882f30c64001804f02f205f40ccc1070c5506160f9822b04a505f602580470aca2a120bcc2b5014e02540be82b5016d04e609c82c5058e2df209ccb6905922db2079c2b50096190c31284d081b702945da40b7814e02545d783628123190c18984d0809f000c18c804f01ba29b4315404f8096011c04880f3009e0514543404f80962dec18c8003021602dc00e80db009d04561b680e081b70fec06d40f38122000c051804b023604740798113156903ce001811b06320b1407980a3022503ce08e811b021602dc02580950092011c01d800f02462a7c5358ab1010e05141868ab31a0201941918aa50ae2073c2f1409181e60514023804b028e2a2418c80030216037415a853b175a101c08a80910286189a079c2b5014e02541b18319000604e42ac81790a5e012c0248b0d01e6042c06e82b5014e02542b8862706be029404a804b19420c4c0ff8c5a82f30c64001810b01ba317408a862682730fec18c8003021602dc0b88115800603cc092804b143103ce08e811b014603cc08a8095001e021c18a8309079a2eb41d140f380962ada06dc3ff1a1500360318185001902ee00a800f079634a2048c0a7012a0c541af4073857a1112027c60d009d01360d980768087129c2234009894e08dc65a400380060ad400a800f00120f341e783cb051203ac02640098012000c15a80a7012a0d741878043009b012c022898514ba0aec52d40438006142c15a8009014e02541ae85090881002600180f3009615040048043009a2dec56e83ff0ce90136004804307ae02c40238349057e187454540438146025409c81788013003c1e783cb01d5000e07983d70162012402380451a02002428f854100060c641968997135e26244c980c1039e0e1c30f820d007e264460381830332007e1088091133d000e28f80030096268c1eb804716f62cc454380bb064e073c0a6820d15f6007c0218d2515ba0ffc31085d28087028c04a804b007610540bb811b026e286402f81b300e5000e28f83d701620124023832d05320b0415f8b0f15162604599820d029a0e1c05c800315fa187c0268183139e010c209829509ea036a004cd0101e60ad40538095008e00ec34b86c50a76002415d82c10a72188c51a8a79150602e4312820d175e29d41af8a6f003e0bc418981470a6e271a311c0f30c62002229cc3d70162029c04a8049008e294453b8b0b16260e1c29c400980960124586804b008e2a1c680804b00122cc229cc35f0c461bd2004c6970a760ad40538095009600240848add02fa2eba004c1cf0d2e02e4079814d0012012c5aa8091814a028c1224003865a00ec0a683870c3e02e40e78539012214ac001804e8d8b012c07983d70162011c5a1861d14f91a5e079804b008a26ac02389890c630e1c1eb8d0c8c470d1c312820d0626073434b850d08b213d437c86c5171a329c60945418096150452e82bf14c118761c3866a8a3f012c6938b430a370afc5a2430b85320c2a268cb6b058e2e02204c2bb05822dd21a4c3d70162011c022898d135e26241ff83870dd90c660258d1a8617012c0228bcb13690a6615f82c1170903ce15a80a509a2342c14c834906160afc15d831901e610245da841a88130ad415f82bb06320d2405380a5012a188c1af43199a562dcc2038b6e81e70a6418584d11a160d2430e82c105760afc15a8049008e00ec00a800f170a2c3c5b78b4515162ccc286820d017210ac57e828b1a2e007c17884a3063228940d980f30a6d0c2e2688d0b05320d2420489a30096190c15a80a5008e00ec00a800f16862a1c5bd82c501762dac695820d08362bec00f850d08562ed41458d1716620bc418584a30632073c5bc8a190646146a0e9c1d30a3d189605380951a25102614c8d0b09a2102420383490c3b0ad430e4623977207fa30ec095014e17f41af45638d0207cc32d440980962dfa1a4c3490812012c6808b308813029415f85630812340459945639a222e0a1a4c2b5014e02540248047007602e41a482bf0576158c30e8b4716e62e0c547820d08220d7c57f8ae105e20c4c00f81450a6e28a230ec0a50146011c206840915be2a2c0d28211048a2d722b1cb1108122c3a1a4c04b1686268c1a4804b041a2bea1a4c4a90a2e012c1a486310306073c05c81a50c3a174c312862308da304c5c98bea8953012c0238a868693145c1a487090ac61b3c369846d09511c26025863196fe103456e4563814a028c0258249048a2d4c2048b5689531b3c3698c1309b212a44ef43498a2e012c1648d1506520d244bf840d0d9e1c2456e824904810a6668584d1009601142b182991355146e0d980f30a350a66693804b008a2f2c68782b5014a0124023803b002a003c4c48993135e26d415b8325134a34ac10689910306) (ReplayFast.packedGroup 6 0x23ea57ac3cf18f92ba60ab813c956f0f5462c4ab5823204ea0a6c14d10992ace1e483a28bcf12740c885e695630d342478c86954b123c27845e78396071c03d85e6953f134c6684015801e0054022804b051e0b62183c3070a192a761c88c4507192a6e04c809704890abe12b82ae88d711ac233884c951f0f845474a9581ea29f2547c36b17b12a2e1eb84169513340c2894a878a2e1492542c51719ad29de04d83f88abf08dc2af835c87170e2c221821294eb09bc1c045b389c603d414b83898b660e22539c3b710b929b601b819694d70b841cc4a658ad6162a530c3b707b21f046088bea8a43119c0f985208c0708ac3018cac8bbb33542ee4a5d846e092a528c4e306d60f846528514946b21541d9886e945301fc03a45c58b8a0a622e8c10d0279166e2cd85d0944b325428a47e38456180c66f47518b2a162c3f1453d87b20f6c3a844c98a7a13224edc1f3171a276c1254a198196050a222cc75088928061ea80e71919278e2d5837693c3026c1fb49df972a2f824edc5230b1d273e069817f01560d824e3c1f310610976150825c898f07cc11584c6936707cc41a49a384c215c24c9c1f3098926463fd81f3106d260e2ca8c0892ff0d1c1eb840092df07a40ce4945854a113a492c2a508a51f8e0f982528b8317045f047d1827a050406280888f830da466047b1986e0e3a384c4d314011bd60ec8c048de30ffc59946ed95aa2d741ff8b608dc701a4627455782fe04fa0b8c13d028203140bf40e181c2155c0b846d78a0e13da369c46f09f91b3e68285128d8b32a4609434388a611441a182aa8a3f127c28f46978a5a08dc68246758b2a162c1294129877604a2321c237181d18fe1d7876a8c6330545f0462784be0e02312c3c506f631e412c8623806a0a2a310c4d31529187e2a98bf28c3b2fbc126460d8c1a0ee41dd87c88c370f043b6460d92a60f043f145e5846e2eaa290c52109dd178e24a85948baf124c13385708ba7058c20c45a3883a136c606441587b610522b8c4d718fd109e152838c85ff0bfc6738426852b136c14a408d805e02320dccb9d0371159603886050b420bfa2adc55b0aca1f041dc87d08acb0eec1e089448ab70ef41db83bf0f8d156649283c10f5d15260b685ea8a8f08dc126454583de071a2a0c333082514fe5cf8c12852b1174277403d87b600f414a453b8bca1862212cbc1084914e612c80188a6f1374500453583c6056c121453182c60932297c16301ba3282296c4e5046e144a295c5ad0ba10e762308115073a184a28fc27708e113462538461180112a60698362888f107422d848d152d11162ef84c2822b1384253851081fb03f408a42db97760b6a220c0c10b4510b6054817e86cb0d946094415981e324c005441184ca2f32207c45708a211cc155440b86ae104a204c47308a1101e6328b8e87e70a0c0c98434873b17c4609435d894e32d200fc16d003d0d260ec8202825305b409441f9818207e2196ca4914c20ffc532432b893631c2006c45d0019010e2708042864b032c02c432393c6276a0bcc34702f102fe11480be809b00840264073858201ca18fc40909a10c661e3831e83bb0774659430f875e0e72185c48f18c102ce0ae80b286071274672429988b6326a14bc23717d50a561db8c988513145c27d425583c206a2120c3af07721b6a002c443000907fe1a281e5015d073e1a78400833712342114199893210c2003c0c9011500160028006831b327411282290f5d062e11282290f6105f61d883bf077a1f1200ec01d13c22a72079c46901e505e615f8138829b213c230884a81fb03f45e54125819a080a08ac9b501fb0a6432140f9909203ce236888281c7099c132883e81b7009c07540bf876a2fe205dc4d9153502de2248cf281670cf468e409189360b9c241404f80b2015c04d80130555006e2498422801b136c20e8ceb09dd000e0538095008e0ad400d800d01220afc5458363001a006c00182b5008e024415d8a83057e2a2c02789c701ba02cc53781250216317431340b3856a024402382bf15160aec5418625175d02460238045131101d61ea814280770f441c0402387620da41b7401f80ea1012006c00d0332000a00ec125023a2752006c01b016e003414b8d170c7d003605b8045000600744c680491326006c00f861b028a0114024899301ae0ad40528095007614c42a480910a7e02fc05980bd135e260c4cb804f134a0954011800d132a06f40ff4091809201144c981cf1a02265a00ec2b5008a006c00e89af056e269469280bb00060374048401d816e006c15a80a7012a00741b140b984a610142e18590803b011420580b1003a26ca05bc0450036000c06e80a3012a04144c680b7134a0adc4d7817f02ee1044207840b070602c44d983870dc6098413286d70bf61bc205bc045000604144c680a3012a05fc15a80bb008a000c06e8105131a02dc048c09106fa327a048c01b008a26bc192804b17960c2c4b780491326000c06b80910a1a340427a840d132e02c44d981cf018205341c386f50c3e1be425d80fd04220902048c003008a18ac03b8107133501de0238a7c809f029c04a8c3a803b0e1c31f401b809e012c06d8b31056a05e40278003063200740258015001e12a408380d7003601dc4d181cf0ae214ac29685d70a8a156c0718afb0306066c21c8091051a))) (q (q (ReplayFast.packedGroup 6 0x8943d049a3891e268a0d7c3bf035d1efe1df87be835f037c63541ad835e281c4f381ad13f932761ab81809937057408c4c9583d212124d5c2bf058a26aa567c4a306bd1786246845b083a130c2f0842294c7298c5674565845e125c2b241b9845e125c03883c10371323613a803a9917128421a4c7f894a2f5a5a3c49d09052c6623e845096272c4c1088a9093bb08e407a89dc95e7097c5a3436f86ce099c1de836e95db08ac2f1424385d2310a0f5c1eb196106c6121823704721cea0d7c1af163206c457941af836606bc5764c758a12050a638c4b1067e121a632c49b09050b5e1868cba819f0b5c06742d580560b5205bc257016d31861af83cd06c5317e24e81cc819f033c02c4a47844a291a5dec48108a1110625d84409663026404d84b0953f00ac5de45a58b4a16ec25540b7859a02da46dc07b02850afe46d89a5057e2dba46dc2b7057626ba463c8c711b608e448048c7846e08cc463488d9116223411c889491b3236411c88fe949f0f245984a3d87aa0c6a147c037051d1cde11683bb0171007e116801e8487090c39b48bb921e22ea4d3c233046e2312487c90f02de05a43b0490f906e059c3b648bb8e521c740b6870a913f08dc45d4887913e0efc3bc47bb857e0adc4d346fd85862dea370c0cd00b113e626e8a9e86e32f6c27c411f86d2037c1b8401d803a047a36ec27906f51a1634286e1075e1b72342c3b307721bf233cc5050b262b8227cc6790d0a13e2345c49d0a190c7e284831e8cbf06c40d78a4e8cb30f0c2864653893a3372324c49119550b06566810914f504e622c82c1027113e6345865909f2221c32486530cbe027c04e8231047a1eec487820d1479243e04e809302ed1eee04f809d047a197c329823101261eea443c6530cbe027c04e80930dc6083411e865904621eee10187bb0c991b8e033806902760274049817f079e1b8a27cc459199e13e2091c123110d007e1dd801e8f77019c0358ae68143028404f806d00d633323dcc7bb06ba1ee23cec90f076a0ec43ce490f8f420efc4874c5d87720f043d14a8984662a245704c5b845e0eec2ca4c59891a32ba189c3130539313e06881cc94ab137c52a4c3d88a2115c152847c987712742424545844a08c45c5824b0346151260ac231044a2eaa0f3c1e703393046115824a981b12840c8843087131284218414587a209fc1bd40e187b2348206bc36709c6303c1ed83888113035c0a280e0804b00940444c0995de0f2c01a837a97e308e410e4bd1893e10da197c45b094e13845e84005865e0012158c3350561291e5c5823117e12906131801a947f14b46818cde937b104c0698416910f221c4de411f937e290408f8a48910f291c08f8a3e91073024441888908b6221a604cc091102118443f4c0988ba119c4424a639336042453e40fb94f204244cb40d981b203ea52fca63057e297a450c491091a2282603c09701560d7a601c15f02012fe6031806113952fce24e8af497df145c20d4bd988de10c20f0c1e10339152e2a580fe8677032c0bf42b38676096c1594bd7893212122a0c507038d0fa61f4854107452f3606f83769797340c296442589aa13c426684248a8f08b42a34bc181ce31e25d6c4a708c228ea2eac5d50c292e7e17683a283ef053c11d81f685330d742998298972b08a42ca432789a608a41e08c5e83ef030419381f68a2300dc29c43098612322a25bc5bf0c22100425b85109533139454c8bea86ab03041aa464d80d6019c0e2864c95bb0f141d2444586a212342224a6f8096011c537838715b92e4e1dc8594971f0b8424141cf8772073a5b8c2bb16e12e0e5e0801a8c630edc318498f820e04144c742158462085255bc27916fd04a6116812888170f342054a8581062ada1f9c3cd150902d625183f2809b02d4026431989360c62185c3b906152c561e18b1496ff0f141bd45e389aa178a28ac401192614525bcc4d50b292dce1d9851c968f061c2144a5598ca13ba201c16d0776100a39aca551336041c53e455787b22faa18fc06900ce155a156c31f134a2d1c4da40c387220ab41c74089818602221f6c3c907d90dd61b48374848708cc39a416182c2090a1f6cab307520fb40ae80ae961f0a14587415598ce05540ad813e96db02642164b1782a2046258ac3e707492bc6139838095cf0c8c58a89f503662b9a2abc093013a155a29cc06d0a712bae57b8b2b036628424f2c9e5162e280c0d88af093cb27940d681b313f127964f281af15d5222e11b823311152da6119821e96af03440bf41df83b2077c2424b538056015a53bc037085d1bc63788aca931b08ac367498982b604624c2c9891492348c4c24989931a26240858a6e931b0414083898c8683025c53b42ad86820ab20d2cae3136a2cdc54881a516252cd62698c5e95c30894119824c84932b845b0824916692d1e15c89aa966304441d248df8ea62962466c8cd11bd22ee11988ba9623095c00c456795d2159c4024b0f84e600622f9c0310be5179e2f3848495d308dc11c881893bf000c33041e983d20682483c4d913bd05c6574817091bf241c11c88de961b08cc112851518360882203c231044a101a585c0e7041d2bfe1eb80ba95fb086410748f9832207322a7c2330a9d1d4e53f8107133d14f629e875507c21d4a469c8f90472234a466c2370466233257dc8fd07c2) (ReplayFast.packedGroup 6 0x50a04ac26f0af1021e00180e50031012e0688348808f0bcc1cc404589ca08e4512401589b20f04278400f84ca1074208852b033500161e2838080070054001800f0cf600142398660800b086400240159a1219ec007c2dd0cee003c0528439014e12c45c4845b0d01003e0fa868713be116416e80050cb6028c04a84f50c5619dc20e80150c96003c5d381770c8a0fcc0b38d0b07ae02c4537866a802b1a0424680a5012a080c315865b0096011c022822b0ac6084407d84c90b160d1c2e582d904be066a007c9df05ba001427a864f014a025410180050cb6028c007849d002a05dc3228087039a1954089823d041a08c44dd4015893a029c04a8bf306c2313400a42dd83ea000c16e866108ea1a1a16ec1f50d0e277c025804505ba09dc16f8095014e2f541b0429596ce2c2421f8b5a83eb000c330862b1a02136c32d868108c213bc2fc8593042207d4325819117ee09e413b86550cce1994112848f077a13c20fac1f50ced084632d8047008a07cc07d818483eb1a040018661052a17bc2e5841d08ba066c12f841f09da10e4025804508ee0b720f8c0830946073209bc237082901de249841d170501261d8839a800b001405280a3008e18d453e823d00910016023804514c60014023813700ee0e4437c4077800a04dc03b80f50d6104de0f881370146058c32d80a5048a07d407a87370d7107c609b84df0cb602544ef804b008a02c41eb8bf905be116427785ed17220a5a09bc0a3012a05dc0bf83cf03e2277c0258045026e02c45fc840d05b20b7c286842b0936005209bc0a3012a05dc108813701ba05fc0b181f113be196c5b886a50d462f841b385ef0bf216a42c98c9906e60ef412f86a1193a1a340c286ac8423011c022873483eb011c11b8a7a83e3028c04a8047008a07c40bb80e70e6907c6023804514c5012659e804904222c0a002c9df0c9e196c27e8473014a028c1228681014e12c404a8203056a08dc0258049008a2c945a08b3913322c040f881f500092e260258049171134761e584129a370ed45ca4307860e29fa5bec41d08b6108a223c4d5088d2dc626e84df0d4905e60bc89b116e22df268bc45312de113a4d6c483090e1eee0f281a882f305e43dd89ac885f127c13f842e99b311d413c84f70dfb14241bd40f9891e3362079c0f308d603e444040f3911203cc42742b985721bf25c0cb7517020adc5c249d180be01944e84d1583e61d6a689c3cb07050c1e5b0838716a90c1618283069a232d2c25d8b26993b128c64e4d0f846e08b42f54d0d88ea187a673c3c30a2e0f9c673838e8c37106c0ab8412862f3394659429d862e0a7214dc3b90c35048e14d8122999f333c3e683bb12ad07fe03581fe97a7025c055836292ff2f4c4bf8c6c88830ca4220465f8cbe26fa4fbc06300be27da1c8c04b072114ee29d835c9483125424987f288bf117c20e8a409a0b068c1104bdd97ba0c3a222c469088915ee118857a9a07077c625461f84ee2da205fc61f017d2c461198b1099e708cc6764ceb86a2007a673c41702a63352672c4af09052c460878b1099af2ec41c8461d846e1872613cc27046608e43c44cd5937a05dc20b4a8b82c62a2a2a4c3bb0a91334611885ea927f17fc2cc893e9217242c1dd879a999f0ee41e087e68bb3143c2ec4ccd84060712665c16d0a8d29c60b78ae09497292c4c78a7099832cec59284bb168132ee42b848d10b531be0b781670f451d361eb80ed153115363a6848d0e9d0fa61f383e907dd074e0868c6e81b3087c10e80d90a9a074a071c0e30751329611c8bea932712444c9411f8762047a2eac45b0ba9311e2318ca48f770af43dd432f891a0cba5fcc157188d0fa61e183e886ab0ca41aa4bed837e2fb253ac3d114e90c2619983088817145c20543a3878a0e8a016c13700592da624c842e951f017c5fc415982b20462189c0c9062514de26b853693b708ac4ed44c78922131a17fc49305fd26ae2718a8e927f08945b442fd87720bf23e0c3b10f8124ee49d83db127d0526019801881b3052406c430d80620964186828a857f0afc4d58b6a98330f2c5fec51708250d961b28bfc8e6f2b8460c8c688b3705b439b42cb8b360b2a657c231139132a61ed8a4e973b0f6c11c85688a2b0f6428a4a69894e32ba527c16d149d002e0b7800a8ba332a4277439b86d229a41cd80dd0ba106be26b81ae96f708bc248851c949f0a5c6818546935726ac5bd43ef937a0d7c20942c1858226621f6c3ed05d602bc0ddc3ef149d01c6117807107822e740dd493989aa135c49c4cb983222bf265ac49718b5175620e81150baa010a659c487090632c60f284b0995f177426145e1894e17823d8c7b1082d006e20e801a981f0df41bd80350516095c54e4bf7893210d2266c4cd19961212225c233181d07a622581e896232fdc3bbc6110afa087a3bacb110eee08943ba4b118456089c3cc429180962c4208bc4d70521038e089811702ba0e8a062c0c501c6215a61fc099187d038e65c80c504c22122062c0e31971022e062808a995b00cc0178140805b0314016808699570644653c50b161e10d246ac54f11a921fe43f845b08c6212243fc84b08d221fa652c45f1101327e24d8d1e850306a40f28090805300a402b401b84ce006a01dc281007531ae0b3824d0b260f042824a078782123c28e49e7845a)) (q (ReplayFast.packedGroup 6 0xcdc1af495d94de26d2084ca4b0216042451b460f81fa183c161442b85de32ca11ac42b04690d2e4ae834b06a2216a4aec87d069a215249ec37b0a1610d2436cbe9050d0b161ed8846858721b449e82c3058a26d249ec9af058e2e123abc3d307aa0a1a3a3c98f1315173e2e78730845f08bc59a41a596c62c4c0d247458e921d141a787468e9f246c3ac88f313ba258a28dc35b0a351d2e3a78757069a1d2a0f4c1e103d22f5a495c35b01f91d3e1a583510e9d146e5a1851b1335243663884849213026c65948ff8ec6037c420486d96ea2dbc16489a487f300d414642b187860fe2156cb75136a0ab416282b1170905e600980ea80e701cc0bc4817866e105a2f4cce90052083a2e7c81701ea21b2123c0ad048d0d8606983608ae333f40c886a3041d108e26b85e90b9e099421184cf0ae1229e1e58bd506f60b3454e47d592ba0ed43ea47db87720ecc1e087da914b1df41e088a48f5b1eb41e083b30efd1eb63bd83b5114d1e863d683c107661e823d6c909076a1e6a201c403124e0ed43d647a5921a0f043d247678ed60ec43b347af8f5e0ed449547c7876a0ecc3e3476d8eda0ed4437478f927a1e2c1d9878e8f0f1e1c47f4a3380d6019c6634685877e2ce2201c3c107661eca1c0c43504e20a0c00c423595e22c241c041d394661a12094c40303a604a207bc23501ee085a59cc3b10f652c5e1da893096170acc16c4447888e26e467e8af1161103be24f80ef17a11b761e586dc86ef0ef41bb4a6d962e29b253aca7516152cbe6508b2583e2012c16e4b1799ee2f7c139873a962311dc5a44a6d961629b467b4b0f953a0a8400c4787845a08943c349a193421f12584c2850031071e11281c6960713b42cb4add95ba33da580c48d16f92bce0698bf893a301844e8456587821592220c1d10881179e24e85e6888f26e4223473b87322252351c03501d5062e0c586a315e51c3e39d822d044a1c3a47fc8b904521e2239dc71104521cea3dac7b5045223fa579c18b11f52b765ef840c913b2b743d6822f11392b76115822d0ef52a5e54b88f704521eb254bc22d044a1e6a4f0c9e100312a46104896e95172dbc59784bb16ed29f611b8b3e84d709ac6474a7595e633da13dcbdf04f529be0838a9093c30a9c22b4627830e0834313842893bf0ed4278496f94ea00ee350803b003109ae13586a115dd24063b3822f0fe91ede3db87a5045a24023dbc22504521eda492c92512de25124e3c3cd093e14324d4c3b511d925664e387f4926f0dc422c8d17054600623eec7dd078224da47cc8f912b21d924d0c3af0f8d25661d9876a91f30f041da88528f9323e43e448e58ede0f0442b479391ca0f043c9494989ba137c47447c992920f043ea47358e6a06c459e4079831e01e40e646f98f921be23e9c23910451be637c87d292a320e422e883a8eeb1d7411787ea84f733dc13d877491c30a9454e4895810e083a2acc559077e0ef43d6429b853621541dd87648f930efc1de87c88f1b225447083c10f1922561df83bd0f15214642883bf112925363b883c110b11fa63f483c112b119961f38664928f128c617494192821f341d987e092830f041da895087d709cc350413987d61992039c13900e6268416189a8927b0f041da88e285170a2c49dc2a715391f763ee83b30f9124de1da894c91f30efc1de87cc91eb159c28948cf8786038a451cd17054e0062017c02f0066050a450c22b044a1fb2217c459085d214642883c10ecd22561de876484f309e43cf47bf894223e23dec45903311ec604c80ad06c1119623284ed02991196236846511091e7e22c8b688eef1a841c046ad997a32522aec55d076e0ee4428455d8d5a217a0adc15b0ab910de0148b53086d1dd613580188e6f124c5c946878eea1a1c114822f11291be61e089468d730f1407146b187620ef442946ad876e0ef442a46a5812e2782351c22d0f3d075e0eb81d116551a86074801887ef0fdc0ae83a88d1b1e7c1f087a08d0f08b43ba468189b20ebc1ec85c0851730241458c8e80e3125c03841af86ce06ba33dc22d162112f62478b72896f0edc1ed8c990b5212da05cc4bd097e02e233bcd111689022608280888cd708a411c8557021e1dda333c5eb151615a2332c3cb0f6119861e6841a8cb70bb4241465592760f641f0893c8c9f0e94325c14b071d18d604183d5027d087e11c8b910b322fac1eb8635043d03c61ec80f08c8b18742bd83d70c6b043456e462b8a322e92312c57d17e2158e0d1824285bf0b7c2b187bc8b2f14e411f80f308fa15e610c8b3e86e70dcc45089408ac70efc1da8936895b12b425780ae8a73227c467889f047223d2295ca7f133e042456a43498692120a0a9c4d5152d04060a981008a23026c05581768147028c0a044db990a106a0e3c23102de33e44e441498c4a0e8a063c1c7018e072a001c003029107fe00181fe87db000c1f64447800632aa215c003194d1056001851083d7000c0f54411800614e2206c003161d09f6001827c87e7000c65141dd800607721cdc0030b2d0e660018ba8815f000c0574019800600621c8c22d18d50dce24a848d11450d265df845685e7044c1d342df87621efa16ec4a30106072a108c16f0bd507d61128446833703241af40fb83be3012068c003173e0062058c1f30fe1029e0d18c7e814b2fd420240a3962e) (q (ReplayFast.packedGroup 6 0x24140b2416b92a208b43b8408d811a04843298493030e05ac1358b0304c614fc214416b8242124c0c38c130bde172c214826710a20634212408d824202340b58493030e136460985ef0b9610a412f8d13041a1a1c118416b892604840c38c130bde172c2148267120205aa118c23f0926109427783c10bde309c2e58a0905f210a2090c00d0242215c090800d0f1e14dc306874f04622524384478f801a04843db453782420034472800d024208c43a7878f09da1e8429b8b3506e203cc13588608f43134c2ca86110b162cd44748a5d0a5a12e44b147938112085a170c2e10346121a3a7c48f04620484006874e8df312945e542318f42048400686f90f7a183400681210f4a1e4c1188881175a1fa237cc00d02421be43dec00d02421edc31047a1801a1eb23c8c6190a591e3e006812110710e5e12f8c8e82d721440b541218242235409087610452206210fc3971761048610f81210a8b119c42d4121843e151440484df105e13bc2fc85930bde15f43b28b350a8e04845d1881c8a8b087c40484df105e13bc006848b115217e42c985ef0afa151440e421f8926087c233845d02c915860f08c3a82cb15840b2883c8ac30f043b94165902a1dcc341867f02c9087e0b5885107820ecc3ae876b09be1d7c10f84ee82d7124c59a416589a6343c11b8bab02ca05ac1bb856103a20cc4521477b8f2208a4462474b891a1d2a39fc95507761f2a39ec8a5077a0efc3bd473b87920e9239ac7db13410c5e24c83168b9f0ebc3e340bf845202fa2b8c225127d0e9e2718b9c801f11a400740d1874e034218bc0ad062d125e60985ed172217bc2698ccf166a1f9c24b8b950f2e09f43f04497922e0f6439f447b922a1f6446289ab0e790e9e034806d074d104640b841a8807256443143eb894a2e3a1bbc4d309b22912179c3510d0109f611c855683d303340e640ef85d2327c1e38cb3068a02ac179402b88061e3a006c02b09da00344dc8389191609f423d80ef03d22b743de8c130bde16a412f89b907d603740728291173222f41bb88be87d713b465c402b97ee13b40068afd13720fac2b8400d97ee003427682190e75005613b8bf6801b13b45ed800d17ee097c34381450f7a304c2f785ed0afa16a45c884d90ace23d42528c89193e068c0158bf1044200543ae402b903e008c4114015821e2032006c02b002a0032145c3d906c9003648584ff10a20a6c4728c8f04be00344a6823191c20a2a00ac19908b208fc10c8b3d0d0e223461388bd092e0052015c02b119a08fc08182190b9d00ae01589130d0e00ac26c8afd0d72242c11887dc8057040c11f821917ee1e8420886a300561cd2489c68711522144310490b8d0e22a431048f798ba242a326c2190c1f08fc2b38b3c85df02b417745cf8b9e29ea045c35b0c1d019e035837100ce022a1acc06b00ce024c04f8ccc835b0d64674408b835a1932003c08b000e106a2a4c72f069e1c82141c22d0a9103be28f828304e203ba473ccad0fa122ce3a5848f12a51dfe3bf8a348af708942bd47ad8f5a22cc440473f92321ea41b2873e91ab0894116875e9167123c65d47e7923208a43f347d9922608a43ec48ad892212343fe4571843215c203bc26700ed1f56249848d11cd1eb62498cba8f432f6c2068bf68c9f193c400849710b51dfe1d783b910a51d9e3b383b5077e21721accb9706b22eea327c491091e1fca31dc3c90c9d108e23484228c6f23dc3d645c581320d8a051c49b07aa292c4d6807f05d2028a28ec5c50a390a0e24f8019050610d2314c90d015a10aa10dc6370c52086c31d41018216041c56d8101150515360b3854c8e9725b424989568e8b1d2c3a243418efe0d044c588d488071e845c584028f3b197c526473b89322f6c39d825913591dfe1f780ab19a91a8604a86a08cb71214035865b00311ae635c86a08d0b1a1c342877f0f3a1f541df83b10fc11dfe3bf83bf076a22b218dcb0b0635226e4d487969133226424684951135158e2b18b8a91332264248891a803f0d3c00f47ad92da1244459423188061eb44a087a10f1e08c4290477f8efa0ec43bf4ad98926141246cc9a711b1297e0b780a4930f297c4c3479d892207cc2ca8c1d0f392b4e11285950a0a162c2c2854494df129464f45d7877a175a3c6c07d18bd080606a82008e8f1e342ac460b840a182c2414015802a22f2084c1090e8e261a47dc10b14b105e60bc83f891ef125424688b486b30d6420d48d58c3605dc20d420183be0802469ca6f169d234667281a9090d087e10f85ec917b22f411c823711ed22f645e823311a114f611f853c91570b245a647af84d2126c17383571479153e21e843b16090bde50a8b5f05ee2d42140c28111550af646a82390a9e23ea15ccb8105722dbc15e8b6a853f096c14f8cb28d0b1a143d748bf91a608cc11b88be88232fdc24c841113591d66246855e858f2d3c4cf82c716c515362a6848f09261d623c6c2370f19252e1dd894a927b0fac49e4a4b80320a04525453d836214f2537c99f05762d5229ec3f10a7a2d82534cac915b212ec56946b985da1ae2525c8ab003124360d4890c92b70bb446748b789c229a2455c2e7188522a64558491091e123445448ab915622dc24b895a9157124c24a88aa946f0b3c54e49b5912a266e0c78018931f0d6c062834b16dd0a9e1538d169317) (ReplayFast.packedGroup 6 0x1a8a177c207067a08640cc84f5081a1a8c11f82ef02f622ec56a8a49184e06c406f88be85df12644d6890d138e1964177433d840e2fda19dc23f11a6279444643298e2e1c744ed872e864f014c50c8058838f071c38f431d93b61cca18cc70d13b61c4217cc2f90e3d048e38f87250e5a048c38541c7908e201c416881b038e210a17cc71d0e4a1c6c393872f0e421c8c112836b05690b9e2848c750282054419d42e3867212c216ecc67183e0722165c7fd03e6220215cc72f0e2e07cc38e42b5877a268a14fc33d07e9016e04c80ad06c60ae402d80fc851b0a3463d429b82a22d5a146cbe319f50a2e12f8b6884fb0f6c137c40119260452135c4a7185509a626a873684c71cbc0c6871e84bb097442f83b110dd09761d78a72848713842718868847720c4132882c8463123424a8800839f1ca4392872d0e3e073c39041b3937e197c0d98a5283af129c4c141d385ce2a120e7c2630596117a0cbc5dd13250636246842282530f1c094418b894e33220b9c4e7094e05ca0bac533160105ce1ed8982829f1f6c0a7416b8e160ed4393414f8e6a173c4a5412186322fb4121411d893a194c2568348821f0a341fc8a2881df12b44a240e181c2001427680ef0ca6086408e87af136903be0028be909da08640fe80e1000a107c4e0811d056a0d5c077817302ea043c4418b10821f2d1459382f1087212b46328c89169619dc17183f303ae0ca42d2835481df038427682191382001420f80ef021d0476276841f08fa11ac5a4410f841e039452540ef87aa00bc0cb40e189360014276862a81770b9c00c40a18106126c1ea8b2505ba07c465081a71896080c18e8cef064102361e480d080770b9c134825c80570a8c14f402394de3002002c0050046119c2358815107a1dcc0158875105619ec335810f07ae21f42bd83570ba500ae233881503a620aa011c4ed000a126c60985ef0bda16dc5c8808d00461464050850d128e0eb4090802b046206343da814f045223f41b480e08057304c2f785b70b522cd4015848d023a21f2011c08d182617b45c880ef09da107c050816b0f0e008c11682250a5a0a5c34684a50ac230f2011c16b0f0e241428185010142023407784ed000a107c0118c010a52129461d81e1187a2bec0c5822907c21eca011c3fb0936337411c88fd0d661ad401188bf191e09bc01d4023982617bc2db85a905e2008c1b480bb094a143c5358c6482d7028460985ed172203bc00284ed083e05ac01588190a5a08dc14b8a55094a0f5c0b18c3b03c22c641ab841882d702840468c130bf2164c2f784ed047e03bc00282f1083e09ac0b58ced04963004294814703de129461d81e116320ad41ab821919822cec35586af088102860468c130bf2164c2f780050936337426a841f0d0e0a04050802b11322cd401d868481431a1c0468c130bde1364050826b02d6226c29087ea811b023400241218f0e0482077c4d909de17b45c8827d01de24140e7822d044a00243d341cf920a159c3dc835d0452240a077c27d000a03bc276823f083e11dc11d84d9000a159c0e78c01107a12342538b1709e109f600280ef09da08fc26c84ef0bde107c23b826b0af205ae3c38c27046605aa135c4d511ae237445c8789091a346a077c49b01dd02863ba80a08477086453e42318f0e08b411289e7046e155c3d1422f93e2110c50e421d96b2110c58341d38ac6327c2c284a50f21073e015879882d7232c461848d09b2277a0a7cc270f66155c3c440c194de14b205dcc130bea148c60080bb09861b1411d814f07c603041a940e181c20fac671411d89b2245c3d4891107b233ec3e0811d0c61048659a848d024105963b683bb0c7d0486476879711e20f641b287388143304c2f785e3166a1234449408d993e31b42528afe8057304c2f7857d14762fc425281a31911001620f808d0a8a028424e841f005604840c3808d09b222f460985ef0bda15f45c88005174213340d18a97043a23dc21240058a02107c09080a1030e0234015816b084a173c2ad81d309b2059424e8ccf1742316412f8005129608c20b5c41f0f59028620f808d0a8a107c046802b014105960908187166a168c39f40a18eca0a6c3f98a41045d0236249808d08ce117409084ed0142063c0b2816b126e03ca050c68702c9023601580a1039e09ac24e812109da061c24985a3182617bc2e5842904be098c5818519150205ec10c808d0e1e0c9c116827d051623f213ec23f0f6a23641128c6f159909ae24e84ed0242061c2498425075a30e20e7c02b0242061c249829b0d0e1092050c02b092604840c3855b084a136424984ef0bde172c21482670319023660985f70b8617b42d88b9109b2023432988e1000a125c0e787db01422a920e7c34f039e1a041ed87d681431dec3ec847b13ba1c4a046c0a1011a001635c8004811b1f943ca87df04fa1e9a015c08d0a8a0234090818704d6127426c8c13117a0e5c2f785ed0bf215f45c885930a6e0be45d084cd034600aa29bc08d091a1f543e689290a9a151a1cbc12104d6063c046849d117a3004252865a85f32a5c59a402384ca008a135c121030e22a4046889d084a136460985ef0b9609ac0c38397085109ae2ac873d0f921d1c2904231982617b45c884ed0f161f143cd823914762fac26684a507c2078461e87c2811b124c046846708ba))))) (q (q (q (ReplayFast.packedGroup 6 0x13540f9822b15da15a4643858b07fe093a01bc19916d200dc451410183c22f5a075c0f513922a642bb83d70b1a14c420b40e3879e315c1f383050825036e0c8800c81b30b2c41c40cd83260062064c82d149e1d8a027cb3d04322cf402980c90412058c027814b02750326487851709ee243c0b18517019e106c1e580c901b6013a064c163019e311420c40ad8a16072c0e681d90249013e53f810514b100c638c871d0e36033401881ef182e307437c8450806302b406480cd17aa1ca4395871d0e36089438c80310e4a0f6c225861d0c2222ec13481f10e4100c605680cd1a2e18bc2b3823f054a0a9c154871f0032032427b85070a12073403c837d00a600c4040804e819b02b4064872b09aa1c7438d82250e3213943178567087211cc003872f153a0e14246844d0892278406681ef01c60e3c1eb829715321844309857d0aee03645e740e38e3203b410b857518be1654018807d075a0e0c1aa40cd844a13946838c1d01970f5c2c68a39071d03262378388815b1c7438d87190c5e159c11f8717015a11bc21981fd0e5e345c148803103e60c8c52340ad8ace1c6c38b871d044a1c6439584d5092a02b439482830e160324239827b1a2e1c8c15283b7074e1c92064c4d50ace1c7424a82830e161c6c1128be90e460edc13140ad8e5613542b387170e3a2a1c28b8bd50e3e1164194872f069a192439083ad0bf9028e246851c813f05d408a409398a60c5c0d4405786ce0ad2025c1c311cd004e6788b31085a12c2008c18b0e5d003e0d381ca800f08640078007040e11bc0914007800e2fa4103800f0022345c00982570686012c155404f86be03145a888ab1339004e003800f0412016c08180111a2e086427b823f0a2e0a7416382c303620cd425489848023001c10c84f500221d5c2fe886c8023003c0088bbf0892004c0e38c65131d004e104800700b6040c007821909ea2bd400884490dc608fc0098ba70145004e1e78bbf093a12240d48099015a0aac1af801317de1f440b1810d009e1c6438e857b0e35013e2b388de80230824003810300b6004411f88d30362231c45f8265134a040452d404b815a0672003c207000d00e63fb883303e621aa00ec99516420aec58f4011847e14e446f871e800f082410c800f000e13dc284851702f6345c0818bbf009e2614071400784120864007846f000e05ec008805300b2015c5a98099012e026c066801306fe067462f8113081e06a4252801d13ca1de43be87850f0611143c04011800e05ec0818209047e26140d888bb15a9001e10c804b04122bbc081821909ea003c2378459000e11340f3819d013202a40568c3f022626140d88011079a0694330850d068e0c540494011850e027c1af82be800f08641048aef01d6040c27a800f08de116411f80c903fa0044065850b0936001c1a082870072256c00c40cb8a1a26b41a483cd177e120419f82870676066c15f40118d0e14e404f83cd00210326577810308de0694143809f0196301c24e8d0318be032408e40cb857e2efc22488cf0682142c1a4409f850e032a049c8df13760c6438a401186e624e400881fd01260d1c04f88ff14b1027e18e874881272fbc30d81630a2230fc1cd85eb15d6221a033c0ad179100463a08921124624743d5891f091a06ba007c00f00221b8c1068cc300ce05ac0074011801e027404f823d0206004402b819f012605dc084820d001e027c049820300ce05ae5ed847881d7024c04e8177013e08f4081801101d604264c2821a81fb05ac33340e381c614f2065c71f100e210c06280f51505012e02c80cf012e026c065841905622fba007c207001e012c08482af16a611e410c81a1067a082408180fd165e2f540e741e982860a6c0a040fd88f22d4c15782090eae03f20e7c34b06b626c45468987020e073c39540fd81fa13dc2f98517046a050a0d0c47904322f540e34109801e012c103810882f32d5c0548bb4821311e402d8109067a0ab2084c05b08f20a7202dcce900a60164193809701960f2455a400f840e012c1b1833d03d20abc5a984790432016c0bc81030342042400741a58a2e2e6a0d0cbd502f5003e39183550e4a1cb4395800f0e5d05e623c821917aa2a44495405b855e2d4c23c8219020605e41bc80fd06260d940d081a500b60d6c62583110399069628b868a83430abc23c8b5301fa05e41bc833d03fa0cdc02d8bd3034209140d2433783fa0abc23c8b5301fa0cf428b8c7d082e0c4419b835f033e2a6c0d2436582f614445d7831118610d8e3b1884d0e3e201c416884b045a059c11b853a86ab1c2c1df8722847708ec41c435389aa135c430433d988e21fc44241e98096082410381e885f30f342fe41e988f2086417c84f70206141c28b817b067a014c0f48058867b08fc14e898503620b1a17cc479043207f417c817b09ee141c0cf833d00b20264486433d820608fc23c829d034a2614623872c85f311e45ea429d847e14e45b18b4f15ee10844cf404b80960cf45a9821917d2082424c8af5053a064460680a109ea040c67f842b19e2261417c429d8096086419e829d05df081c0cc429d893213d42fd8cff0c5108d667884a882471b5c218404b867a0abc5a9821909320bbc0c8838909ea34641a9823502060a7462f81cb0096077c4c282030246025c089429d853a320c484435386f2) (ReplayFast.packedGroup 6 0x3d4025851f04ee03ac39640f598d217b45c882f306561c9a075cc690bee170c1ce83d912fe1c9a023c3b306d60f8419781150c22172c2db80471601032e1a281c2803720f400d88148193127c1c0400f893a003a052c22b014902fe27184b68163009c0d640a5892206da049c3b9198901de105893c809313ac07b401b8e5e006c05f88628037006c435807706ce16ca00dc0a502de21f40b38773079e058c11b84e50126145c00d841701620f5c43a82970c2216a42db80488127058c4448219047e013c4cc82c10216052c2798b1510e901de05f8863014a05bc43e81670ee60f3c11b886b01ea0f8443a81d300ee024a05fc0a502ce1dcc0b78be710f9029605f887d014a218c41580eb044a19141ec8874817f02fc1eb861d044a20aa05fc0bf01922f9c43140c9817e032443a80cb10d6135c1d8811f1112101c415411f879e08dc28b8bfd137a006c1c6833518fa122c5678603100102fe0648875046e1dcc2a3858b0b5202fc08f8862817f1dcc43a8aef01ba02fc41540eb949e2fa43b940c9819221ac065c82b15c22f94657407780ee0862064c0cb1629029611b84e509ae0db4341867f10fa05ac0b78a2507ae0f6443a80c901d61dcc06f8283045a151c5e680a50b16164417a85510b8604a442d40eb87920e94065c1231055032611b84e5144a0f7c1ee85a70b5e16a45c885930b7e14b41288cdf080a07440fc40b18a2e0f0c67380e307d101de41e8237070a0d9c07a85b301ae0f8443e88750786074c03b8885150e001c049c23f14f501de07a8367107a08dc27280770b4e2e442b985b1071614b203bc83d01ea08dc06b887d19b61dcc57a80770932220203bc36f0936216a00dc1cf1102135411b872f012621f45ea88a7150e1164431888500360a5c1eb840b10b61eb41c883bd00ee1dcc1158bf31001006e543888517aa116428b81cf110218442e5801b05f2216a049c72f046e024c5f58a4f0c2e1dcc2e18be90016218a049c72f110213541eb83d910ea0e3c0a583a5196e0f2442d87ad07221dca025c0c9012620b4096889f01d6083438f80290162145c1e785fd047e237c0a5804b028102c60648be90e3e02c4416889f1092213424680cb048903ae06480eb0e3e02c4416889f1092213424680cb06da06e4122c84702d605bc2f58225103506e61448092825b2134403882d01622124065848d048a1fc4138883f037212740964271848a1fc405080c8848b0324049880709ca20b444f80cb0cc608ac0f98649034207641d6884b094a06e441f8091191217f4632889503c213d45de41b981920ef4075cbe9108102c64168093109a201c138884b01d61fc4058813984560682075c0c901d6201c4268add108220b406580b5094220fc1de848f025b2b4c40d40eb83221fc404980c915ba03ac5ea816b109a20b4065889f0c9103ae04982711096201c0c887f1105a11640cb884c8197032426a84d710922b7442040c9900e20b43b180eb108e05b42728237025a210c06480cb0a8d04b63b180eb108e20b41628a4e81d71c7c0498517105a1d8c116812d10820f2c09c8843100e227c0754139825a21041e580930ec620b40b38517045a04e466a83d70c3a201a096c763105a059c0498517045a135c1df80df0372210c6738845100e151c687858b091615442d4850d025a0dd41e682fb107d06e63b1882d02ce336c2d7859315c2206a0c9c16d12ee007a0a6c37d0a1213da049c84f0126061c00685968127213c581884f029a20fc26980db09321fc40c984590f3e097c0dc8763109e036c24c814d17d2024a0c9c84f01b61fc426c882d036a21320a6c84f03261d8c13a814d182617d429185f10fe220b4269884d13262dec25283b5193e21120a6c2750fe2064c416884f09a6038444f88490f3e21340a6827f048a0b7c3244275909e036c2cb4193909e064c05a80e11091064e41687f10456213c269884d016209d424882351092212c0c9842f100e091442085e5076221120c9c82d0456064c40d4275883e165a0c9c82d182617e42c9819301623072138c46f04e21b5c5ec4271900e13941368191105a02c43f88237131909b623784a508a20674181826c8087107424684a70c22184c30a85cb0b9a148c5808043056e130a0cbc4e9094e065a136c46f17ae09542284197846e065a0dac4ef0bde17d42b58523014f06d40538992837306e4170856484c709b4238425d8e9622ca079c27f07a21dda01bc45906e2119401b80f2849f09d4647424585d2126c46840b1909a02c4416423d88de30320fbcb010b96177c2e48b91091a129c1ae85e1022a00240fb84c4812732040494235894e1184362422f845e28c210dc27d09fe09aa0e7c475039d06061ab818100a60c6a0f8ca770861008e119802283cf05ac2f241d9846e1b3a0e9c14b18060e920e7c2ef09f9071e38b871d0c921cba0e1c3f707e106ce19a8bfa815f0d14057419989aa12342ff418b89ca144c2528b4682d709740c5855d033229bc0b541a189d208dc25386ce833320941db881e8327304c67982330bde17e40b1857d0b2618d412581ef021a3414670418b90160edc4074177893a073403e808c82d7139428182390a26189430840b582d602d40bacbdb003105ae13881d2803f123c00f41258a12141c03d8c4f11b5048e086857a823b06cc3ce4109891a)) (q (ReplayFast.packedGroup 6 0x27bc51784431435009657a802509362bd4030806301ca00b408440e5823e2bd2016c3cf0a2e04c45f7841103350096072802d15ea017c031802501fa11fc4fc411f80ca017c08f847f1441047e02f806313f100960308063004a04c4084c10908fe2a8a012c3cf17de00945ea8a3702062614316410980c2019455d40e589362bd2016caf50936145c1e780e515ea00b4084812f082e03f41d08c9a805b00b426d410980c2017c03189cb08fe274207ec06500be288207bc68f09ca2c3207ac0a514ca0612079c67d00be018c07980f513d227ac240843b13e503ce33e80f300be018c4fe8481045d03d602f843d087e287c24089f681e7019402f8a1713d901465c58051042902ee1e48177005e023203fc3d5093628f4190807f017503c612b862280e701cc02540bb80da02ea057c157015d03ae04c8bb281c7014c30381cc8183089466840b189aa180204fc4751819024e1de8ab0808711a4021835c8117298c00140578a2e2bbc011c20909f5007e00384fa80230f2c0018023078200445f488f90eba339c3b481d3000e2a52008c01f19b22fa447c894d11ca2dfc12f801b0bc2004401bc34707ae3062011c01f0a06000c42c802317d223e2011c80917821d944178167046e14ec00d401f8a2e149427d8be9000e339c47c40118a2e0f2c04f832f0baa097c1a38293070602c416c40038e3a007c008871900ae00dc01187290116006c001872b01421c5c27282370211004602b80370036008c394808b00061cac2468011030e2de4308871d178a097c090872707b20a5c38c405780461ca400f816b075e015a01bc0230116006c00f80030e5611a40258037140205aa01bc01b00061cac22d872d0e3a11a402580230e52123400884d50b2a184447087250c861c62011c0930e46022c00d801f00061cac24d8af50e3a1cc4233803707621c9c011871a8127007c045862f01ce25ba045c01b0e3a1c8400f801100061cac26a808b0e520ee413485490126177c30885ad0182038c38b8a6d098e2e3439184a5094e11641b780310e5a251439240e38022000c39582690c22007c31789b50e320a5c11b818b07b20bb439340c180361c74001872b091a007c00884d50e32139414b82370bca145409483d703de1c9c10381768117006c38e87210182000c395848d003e004426a8bf30572022c2f287188117022c00f40c180061cac00d848d003e004426a873108ce304c2f785cb0b2a0eb41de872301ce29d43138afc81170ef41d9872300af2f043934031831a012a00fc03111761c7400d80030e56123400f83550e161354687871880631c74001872b0036123400f83550e46004401b873101162a1c02582650512015c26a86050b5a2f0c0a98187099e334c018408b803e0d5400d80030e56123400884d50e5a157c38c405788b22f5201bc0030e56123400884671669007e001872b000a1cc401b801f0e3a1c2c38c801b00061cac246801109aa08dc27284fb0a2e1ca41dd80f1033215a43938b9107ae03040a440378e32007c003871d0e160044001872b09aa006c246823709ca0a0c39483cb0a2e199407e401f803e00dc39887190036000c395848d0e3a1c2c00884d50eb2343c3968a87117500de00180050e55007e38583c117fe1c82001c00300231c74112871a800700dc001872500221cc426e801b09a62f842f8801f0e42123c25e872709f22adc391401f8006007c01b849f079a147c13b8180806f0044398801b009611b4001872509ba003406d81870e2e06d438e401180221c8400f851705f2007a008c01f0036145c001872500221c8c02b804b08ea13da008c01f0036123c17884e30a2e3364025834d002209ac396846f17a9004600f83cb07ae0f8468e83ef0e4e0ccc1d14003803e006c00886dd028a012c390834d091e000c3988bd508b211bc39681b1116d000e00f8c8f04e62bbc317800300190046391808b0e420ef400d80110e62135c06d80e30572012c01b8ab081c70044398800d0c5e0654587408b803e1c8c008808b09ae31dc39383b10b2a17bc634873081171cc400d849101e9004639184d7003e006c28b808b0022123c248872117361c5a045c01f0a2e1c8c1de835507621c8407187268023007c5ea846f0e5a073c025801b00220d1c1a68721079a2ff41eb84e103ad004600f8bd508de1cb422c8010803f006c075808b0e4a03cc08f80f70e5a02d438b81230e52007c39184d702d605cc115871c823f03cc0918729003e1c8c26b816b01d6152408f846f181a04a2079c7290e1603cc390871d02f6064a08fc7290a92007c045872502d609f439640f381161c9407580f70e5a03cc686804a81e703cc39440f78a3e001c369408b8e5203ac0e7804b06a2007c39184d702d603dc23784f70a0e07c421b871d023e1c2c0918129016a022a094c71d0e2e071c11585d9098d048e24784910e4202d438b411f86a2046c0b68ceb0b3605ec25f8ae281ef012c1a8872d04de0f5c1ec8727071e0e34102814b0755007e075872919b20514390835b0e8a006c4c08add0e16007c38e40f386a2138c1ed821a81d71cc463485ef01d61ca439884d301b62fa438587170c5e32d4390828101e503ae398872902d603ac390801b0a92123c26c86810c42170439383d707b61c9406d863b0d0d03d606d871681d71cc40b587290036) (q (ReplayFast.packedGroup 6 0x294357402780c2018c07b8690803b003c00e8063004e00b4015805f13f604c4563802f0d6a05bc31c402f80c600b4013802f047e1a7c11c8b1c805f003c016802b00be018c01389fb02622b1c01a8233005d00d634d869302de18ca016c00f00c2018c016869b0d261a44639857d0b1629c4319402d80be018c01688250d6a0f6435e86c1014a15bc2d0830b05d21ada016c00f003a00b41ec806100c6089c11085810b3e00bc36486d105d20c2c361402f80c2018c11382210b0215b402f80a5003500b60168237184500b634f82330d39009e015800f005e00b400e803508fe03ec09885350dda009c0d4809905ae01fc124807c806b003c240802f005a00ac29a805f142628bc5138027097607f4502402d805e11fc240802b06660c2402f8a2f0a6a284c0078255004e080450284b9145a017402f8409059e00b433e402f801e120412a802b005e00d4023800f003a04445e9808b0812129c33e405d8b8a06a2023c481008e327c08c40478f6206a201ac035005e003c01581fd0a6a017c0238a03142212ec013404780be143c5074035805e11fc007802b026604c4184801d01f600d40988adf0de212ec04580270222319c56a403588fe03ec1ff86f1065a00d40858053135d00d6319863d03e61902019c4a7003500be015802f0902017c515402f801e0074240813106122b941ff8b86805700ac240802b001e018402f847f005e275c562803506122afc07d8aa9097600ca017c02f00c2017c18489d4805f01840178abc806b003c00e402f801e007401780338e76022a017c3ff069e00cc01786c307b2327c36440338d2a327c1ec8698805f017c03180f4805701840318aa2803b018402f80630d96209434d8c730b0215b40528704801f007402f8065144201e4007801d006600ac547805f00c6056c4fa802f19c2309408c402f80c6017c5478159138627ec5d8804713ee0e1c017402b803a2a3c0158c21186500ae00e8079005500ce00784810066319c08c8079003a018402f89d7006a2762019c481003a017403983d5012200cc04381408067024400e805d02a201d400c8033014101ce03c800f003a2ec403d81591312011c0418073134e1b2a039c0730115020e02f8a13141627141c386ef07b21baa03dc079003a018402f89d713b2143c11f89cc80f3003c00e807902ba055c0af89d10c6a335c1f84079801e007414f811913a100d628789cc8057017c03189ff13f6143c4fa400f801e128c00e802b02220b74032805f05d2159c506402b8792017431a814113a22c94172802a804f01e4368400f97d20f2400e806100be018c0138035001e04fc4e58155139a01e408489d100c2017c1a782eb06c2274a03cc2330d8100d60b5806100c61b7c412885f0e0a123c1128c7309ae2302007c01d01fa02cc00740278da201f4365400f801e12741e4801d00ba2acc176802707da069c03d402795660bb41e4801d093a017400c802703d201e2013cab305da0174043400f801e1a9404d8099079212745f4801d00ba2acc176807b090200640468c550066009c01a80bb17ee035404182b303b60222046c2ed00ba00741e4849d00f6120404d80990d16236c09282e7139e0334147808305661ab4044c0f305b211e2041c19d081d01ee0e581c9005607a2017c6c704661aea007c49d02220f2400e805d02fe050c007802f0056034432d82ed0195003e24e81cd001e080a015c20d13690076041806100ca018c00e802b00e61b2c36f86fb104a123c1d98c730ae2160c265839e80e70184032805f00c601cc2ce80888057022c382401d803a00ac1e4808d00f61b4403080630d8231cc2c185c317d2038c1d2407b80f6020c030806300fa03940778aa1155e06fc0de81e302c205da077c05d00c2018c1a8834f0daa1adc63985850c32112c1ae86d90cfa06ec23980ee81cb020c072834f021308cc35b40e580c201940318ab9154207040de848119fe2a9c56184b9155613d4560408d86120ea203ec06100c61b0c35a830b0b3a1664111869e80570074365806100c6209463985850c321cec1eb8ca50d5100760848507003a00ac088807b00fa120c24381ff0119038e37483d700161902015c01d026204cc041811b00c2019402f806302b200ac039859d0116022617e86c30d6e022436d408b80c2019403186d10d821c04044cbdd18e501ce03080630b3201cc3648c730d7901ce2da806100ca0c3a015c08f0002018403286cb0dbe1c1437d8825091e0ecc2b884d712ea25cc0448970803b02cc03e808d00e600ac0df85e7026604d403d807d010602cc023824100c2007436686bf0dfe1bcc1198a50808f05645d88394803b2ec40df80b30612018c023867d082a007423982da808f061c1be84e10482018403180e5008e0f6c3618b0d0d6d011e032805f083a0bfc13386e90dca011c3734073805606fc2f380b300fa020c03086cb0dbe097438184d5011a1bec1d98571104900ae02e810900f601cc09083090a0e00ac1768259023204a40de80e305b101ce02e8109023e0c24098830d02460bb412d811902b204a4240808b00aa01ca045c44f09ea01540454129984a1502091c05d024301f400c411f80fa2fdc12c801880e711e4039401d80aa007432a8b22821304d4345402597e60092072c6c70de61aec36c86f70dca099c1de81f4805b) (ReplayFast.packedGroup 6 0x340028af5006a1294013802d090a068c5238896806b009c00287f90a5a184401f8aec804f006c013800d000a00ec1e78034807708dc01d804b0086010424681ab09ca011a01dc02700a2214c3388005014200ec4cd405180a2009c11b800510de21744328853026e14bc648405197d20012020c00517d20eb4013800d02d600d628b8bb910a5009e0028027077a2174178841f19ee09ec4364027804e2194249800d09aa00144118225074e2fcc43740278cda006c24982f1000a06ac2728be9006a010401380479046135411285950bfe15d42cc80508083006c22c845b08d221cc492804a80231ac4008885c807f2fa40b54015892a1234458400f88c6012a006c877101a137c41a801b007e134c06d800d005a1fe40c38237036a3044324846d001e162c2c7804b10ba15ac29180150d6100fe00d8871007e26cc43b846709b213bc2f785ed0afa2e442b98835101a00240288822807f21dc438846710ee21c426c848d0ba213bc25285f90b2600fc11a8041183a208a020c49d10ee03844988c3b090607845d88456807f20d4406887709b213bc2fc8593046e30443fc4037869a012a017c2650095007e26a8758801f11b413c804a800b00fc002807b0ed6007c01784d5150e003c40688350ff221bc11b8495050500be01788ea803f01ec007803f003e13dc22c8037003620d4406887300fa1fe201bc8af125e25ac4b4819711d5007e03d8517007e01044388165003d003e03d800500ca2a1c00784a3146600dc3f088ed1266259c6548a4f004a258201bc005001e00dc3508c8c806f00dc246807b00ca001454384d502d61dac02388351a1e2032032c07b006e003c020801f034a059201bc03f10e1003e01f800f10e100be21c802f125e32a4527895f004b0f5c213400f801e010447c801f89aa006c41a880d0eb221ca007c07b000a2a1c0a7885300f600145438041001e164c41a876b10de332c4064005800a21dc00f804b007e1dac438883510ba1d9c406800302ce099406f89e30a8d007e0128459003e00fc3b587f910e220d44068003092a13540b387e317aa0592012c01f007e01040fe8003005a01944bc876b0ff2006c43888350462203401281670992341c01b886e80cb007c01681fd00ca05ec3b58047159501961048aee805b00b443a401f803e13f4031c2090299007e338803f00c6141c28584a3181e007a031c03f00c6082c01f806306fa142410384fa80c7018c10780e9003202542f4820f00ae019437e84fa80cb012c078851a80c7001c27a8a9d128e2ec4104837f016e120a01fc03f03221284031844700ca03a40ba4063803600fc0c889b9019200fc03180710096020c043806f10b9021e247885281071164606406f89ae01042ca8611007e01ec11e806f129e238c004892680df135c1a6826101260c040f7806f0f7d01ee002887680e300140e7887680c705f44a183c10f9d00fe0028041005721dc00d880d106a00b40d084e503b209b44394005807e01ec020876b00361fe42488b35000a00ac041887100e2018a01fc087003605943b3824f007e2032043c8f9011201040028087166a21c43b5801b0056020c038408980f6193a043c063003501ee06d800510e101c606d87f9092200340c384d300e208d4429851f10e5018e26c804b08da00fc47588d7001a036c0c381b5111d00fe025846d09b200fc00680db030e20d40da87f88083279c41a403f800a20e401f8041003608dc25c8906808301041168a5d18c61632020c0050edd00fe0438237000a137c26984ef180214a42f785ed0bf217c42b98593007e1edc125403f8ede074419884a5046e08b42a38147017a00fc25584b5140e01ec42b8c9f10e100fe2c385bb00c600fc0208212810f08dc268801a810712e425f837680ff089433c404982ce336c2d58546800308dc2ba858b0c222f3c4e4804904960a5c29681d5017a0f94000407d88b6065a03dc3b50b2901e619c8c30802b005430f818708b2029a03ac30710d20a542a7821c80e70404228406584e610d2000c0010aa900fe000803e80c700042a14061879e104a02fc98500050176150838c808f011c0b481671259011e3a1816d0ea900d6429826710b900be4b48a8712c900b64d987f8804b12440b68c5b004900ae3e9880c804f00040fb40258b16061200ec4d71815000600080250bde0072012c65d00c2018c2be8c730cad00765f084d900031974000801d02ce18b200ec001045a018402f801d0256049c1da83bf01ba19bc63c8668803b154c2c886510a8e00060008646801f135456c40018d12009400e800f00ca017c031823f005a0004348869d046e2c6c50686c103e61bd45944001801e0074016823f00c2019402f806318e608cc2c08585155a2c6c506897d0ada1864099813114ae2b440008ca50056009a000c06100c631cc2c185b900ca0f5c00086a9061e2acc353400187ae01840318c730b0a160c2dc85810ada15fc2bb82330236019427280010d360c3c559869880030894047800100be018c052802f02d60ff41b68792805f141424a81a9062e1c1a016c06100ca1a4c35a86cb0d3e089c11c8ba30b0616142dc8619061e2fac36483d7156500760078061003a0f5c01686930d6a1a7c1138ba318363292016c01d07ae003c030805f00c6009c32b8c73161a1604272856d0057)))) (q (q (ReplayFast.packedGroup 6 0x130450a8b0715f20bdc0c1800a804730a411f802900a607bc013800d05a22bcc1c9830700ea00e400981c4803f30dc00d801d03e607bc006800112ba12e4260805f01a6007c01182370fd63034023401f86e2091c0f589b7020e007a011cc370ea6000200ec023001a058c00d8021047e159c1288b2d0b12164c5c8835d102620a42968225148e1294259801d0346322442c4027801a067a011c06302f1008601280010042303400d835310c200942468831101608dc11f881f00460304031816a8047042c027899e8043009420181fd117e08fc595401f94f212e4549400f81ae041464b400b804206240264001804a006c013823f0002018c0b5800f0112159c5b1804110f220e40058826801f006c0008063001e08fc2b38b62801f00940b5800f0ace20a441d887b0017089402d400180c600940008831106e08fc00d88050ace3244419808710722d8c22d802310750006005882511b2006c00f8025044a217c0b5880f0ce6219c0248c990b52000200fc025044a05ac4078065003e008c43d400b804a05ac00d816f0016021c0128031044a2b842c580b110c100c6012881e801705bc005803d0061002e0b7801b0076142414688e1000a0f5c00585bd0b8e2e442c98297022a2b844644031804a05ac11f801b057a135c0b78821044a01fc29d80b910d2003456b40278036018c013801114cd009e01280271062012c01881fd008a264406c845b017e02544708038808b20e40128831106e2cdc22d80bf107623844194027804a05ac025805909ae009c246804503e608ac33a85e500a101160258059004e123426b87eb046e0112013c4d701b21ff4012816b092208ac2f280270ce90166012816b0096217c0b780588063009402580630ace0d4c456816b011a011432488391032089c0184045804a05ac3f780450ff5012e012801b03fa021c11f806302d6159c02588a100c2016c3fd406183e625ec324404b804a05ac41888190fde089c248828b022d00163258004808b2284108402782de23ba009c06b001a2cc40f28cb1002602bc171851100e20182012c01100960df200bc2070c1d0046104860e801b00440368017002201b4192802500de01141438079013200440368325008a01bc1438025001a11340fe8bb51986019c0ee8026808b01140bd83cd093601ea022c60f002201dc620402581a600440368bb7004a06cc1c68006804b183c008806d004a0cd4254807705f10096008806d176e0e34008806d000d004601d807102f22db40bd8011033a114c021802512760a8c0034043831e1e32012c03b00e205ec18f80188023004401d807102f6039c01d80110a120df200ac17100090046008803b00e2010c0b58015100a13942b38163192e28940128832802b00ec021807102f60c7c022816b02c6005402cc7f5101601641a987e2802b00ec021807102f600445b681fb02d6058c450803b00e20c7c022807301060054454408389ae222c2f54015802a123405c80d9166d005644980150c3901ce26b809304a6162c2ca85e30922024400a88a8808b141c04182630731004601d807116da07ec047816b02c6217c26b809b013a0114008803b00e228fc3f184a500e618da008c8b500221a5c11b85e509662cb204ec22b0ff5026e01d8071106d0116478889109221d42021c03b00e2010c25480eb06720cd40ce8454808700ec19281fd00e2011402f801b00862642022c9971666011459b4099850e006c0628a8a80f301b42248079001902563ff883b012707cc00d409181b223cc6838934811f2a6c628408d9062202c40f89591829022e03b860e811308f43264087839e1932041cbd90c9901f657a864c80f731f4326407789ea1932038c5170c9901be237864c80db11cc326406988ea1932032c64d039e2f5443c406397aa193202fc23f00bd005e00b8007800e183a02fc56716b9016e0218a5e80b31fd424a886080af010c01b885480ab20ec14c8838805317a402a823f000e00a402d8ce900b20c9437080170132025c0898c5f0352015c4dd8ae70eb5015e0d888bf184e223406f811c80a305bc407404b8c9a142427b864d0a1213ec104837f07a60f2c00b837905aa05ec081805e807713dc3264023884e1d34616401587ae0f6400a40178c9a00ec54e801700460b3410484fc802f012c54e801704ae014430440178096005c1bd850908f213da025c03b0096008e1bd85090045012e01d8a9d055203a41bc829100d201b404e8cbf071e015c61a403b86fa05341bf8a230a1600ec54e80b7043e120a00bc04b002e05341bf8a9d18920a141398bc6802f012c66c80e9153a01dc00b8cf480a302ac07f80c280971b4c2378062808f204c00d845b1021003e007801a808b0b24025404386a2012a020c469009500161d28004807f0f24002403b878a001201ac4d5014500b60878286800308dc2c58001049900ae1ec8044804f12740d381df095e07b200acc6d000900464c888b4801b0afc16c804a8013013c56a4005906a0044438800d000a08f427687f9045600aa002c80d002a21cc00d8009094e18542918005005a04e43fc4005801a001405a8c0d013e214c22c80f9009500564388011901a00ec1158027005a00d400a800d09aa1794008877e8077009c3fc4035800a009c00a800d09aa126c57a802d006a08ac5f481e6806b) (ReplayFast.packedGroup 4 0x24ec295868b188a03fc00c8097015630946308c5f00be10640408056801300140c3800108f212840038bf70c162a72002c005047e002411b801715ed0026002801b0002022c22c800b0ec22ba411f8009001e01a4037883b116e17ec01b882e801f009402a800d00da001c11d893b005a2d3a005c02510620efc00184d709ca2ba440c823f045200242828569035e149c1eb8833042e03b41c74009891a124441c87ef03222bda002c025000a05ac00483bf077a1d74404849b00f90026012880a800b0094405801b000a135c40287eb0ace1922002c0250002022c00283ad10160ef45dc8808800b006c00080051022064411f856715ed00164028005044a200a002c0251016116401a8bc5102601b40174001800608fc01280090002008406f8761100a20642b384e5001604340a5806302d620dc0078a61106600fc53f8105144a0f5c002400b80122014000802100c6009406f876101ba05ac41b800b007e0052005c3d90056041454c40098ace000401080df0036002c004814b047e03b426b80dd003a04f41d683cf007e0f54324836915aa05bc41287fb10aa089460685d710f100763ae875f09ca085c2bb858d15c2018c48740098016000406e8985047e159c004800b8036009c00e81f3186e007c0298c29153e08fc2b3802300be)) (q (ReplayFast.packedGroup 3 0x1611f80090016000c002852a8017000401485db00da2cc2002c4a5000e07f4002818702c6004c0428ae70fde1fac3f684e51511002600381fd000600140c3801b000208fc2b388df00a600a4067804f05a601b402f800916ca159c11f8a9d04861eec57387ef15121fb2004c4bb1655001e001800101161a2c11f85670012001c008810311bd001e003800101161a2c00480030ace08fc00888de801300140c380530159001e0008567047e1274003806d000a061c1ac801b186e311407f805d015202ac61280c7196200640218a37083222ec5344007800a061c1ac800300360004045823f0052001c2b38009001a) (q (ReplayFast.packedGroup 1 0x34543b04005847e159c00180050022267c47d8ad4800b30dc000c5670006000411f8005001a01b4014852a800b001411f8b650066001c0fe80951655) (ReplayFast.packedGroup 0 0x6c001800703fa00040a5823f0ace0014029804f186e152c4dd813b1592))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18115 : (runProg 6 (evenMask 217) (s18115,get4 s18115 0) p18115).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6637 := (m.poolC false [34, 43] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h44 h63 h64 h76 h84 h89 h90 h94 h96 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u26 := (R u90 Z1288 90)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1270 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s18115 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1232 u96 96) u120 120),Z6983,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,(R (R Z2475 u44 44) u64 64),Z3874⟩,⟨⟨Z292,(R (R (R Z5180 u20 20) u84 84) u120 120),Z292,Z292⟩,⟨Z1756,Z7265,Z1756,Z1756⟩,(R u117 Z2761 117),(R (R (R Z4178 u20 20) u84 84) u120 120)⟩,⟨⟨(R (R Z541 u73 73) u76 76),(R (R Z5515 u93 93) u96 96),(R (R Z541 u73 73) u76 76),(R (R Z541 u73 73) u76 76)⟩,⟨Z1950,(R Z7588 u28 28),Z1950,Z1950⟩,(R u62 Z3192 62),(R Z4639 u120 120)⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z6673 u44 44) u108 108),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R (R Z2187 u105 105) u122 122),(R (R Z7828 u44 44) u108 108),(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,Z3594,Z4930⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5106 u20 20) u84 84) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1471 u61 61),(R (R Z7023 u44 44) u108 108),(R Z1471 u61 61),(R Z1471 u61 61)⟩,Z2576,Z3947⟩,⟨⟨(R u71 Z326 71),Z5252,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1793,Z7338,Z1793,Z1793⟩,(R u126 Z2816 126),(R Z4326 u91 91)⟩,⟨⟨Z656,(R Z5592 u96 96),Z656,Z656⟩,⟨Z1976,(R (R Z7669 u44 44) u108 108),Z1976,Z1976⟩,Z3333,(R (R (R Z4757 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z968 u84 84) u91 91),Z6856,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,Z2336,Z3677,(R Z4971 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5128 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R (R Z1602 u91 91) u93 93) u96 96) u127 127),(R (R Z7064 u44 44) u108 108),(R (R (R (R Z1602 u91 91) u93 93) u96 96) u127 127),(R (R (R (R Z1602 u91 91) u93 93) u96 96) u127 127)⟩,Z2629,(R (R Z4039 u76 76) u120 120)⟩,⟨⟨(R u7 Z344 7),(R (R Z5422 u91 91) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1828,Z7390,Z1828,Z1828⟩,Z2897,(R (R Z4411 u93 93) u120 120)⟩,⟨⟨(R Z703 u94 94),(R Z5695 u120 120),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u71 Z2021 71),(R Z7740 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3388,(R (R Z4826 u76 76) u96 96)⟩,⟨⟨Z1112,Z6901,Z1112,Z1112⟩,(R u62 Z2368 62),Z3760,Z5002⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5151 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1723,(R (R Z7163 u44 44) u108 108),Z1723,Z1723⟩,Z2671,(R (R Z4142 u20 20) u84 84)⟩,⟨⟨Z462,(R Z5454 u91 91),Z462,Z462⟩,⟨Z1871,(R (R Z7483 u44 44) u108 108),Z1871,Z1871⟩,(R u63 (R u57 Z3029 57) 63),Z4528⟩,⟨⟨(R u71 Z751 71),(R Z5793 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z2080 u120 120),(R (R Z7791 u44 44) u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3500,(R (R (R Z4908 u20 20) u84 84) u96 96)⟩,⟨⟨(R u71 Z1167 71),(R (R Z6942 u44 44) u108 108),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u63 Z2413 63),Z3828,(R Z5033 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5091 u20 20) u84 84) u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u90 (R u89 Z1317 89) 90),(R Z6992 u28 28),(R u90 (R u89 Z1317 89) 90),(R u90 (R u89 Z1317 89) 90)⟩,Z2488,Z3878⟩,⟨⟨Z296,(R (R (R Z5190 u20 20) u84 84) u120 120),Z296,Z296⟩,⟨Z1760,Z7275,Z1760,Z1760⟩,(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R Z4183 u20 20) u84 84)⟩,⟨⟨Z551,(R Z5534 u93 93),Z551,Z551⟩,⟨Z1954,Z7604,Z1954,Z1954⟩,(R u126 Z3202 126),(R Z4722 u120 120)⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z6760 u44 44) u108 108),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z2212 u44 44),(R (R Z7851 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3614,(R (R Z4953 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u62 Z1510 62),(R (R Z7031 u44 44) u108 108),(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2586,(R Z3976 u76 76)⟩,⟨⟨(R u71 Z330 71),Z5262,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1808,Z7350,Z1808,Z1808⟩,(R u63 Z2833 63),(R Z4343 u91 91)⟩,⟨⟨Z675,(R (R Z5605 u96 96) u120 120),Z675,Z675⟩,⟨(R u7 Z1987 7),Z7699,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3341,(R (R (R Z4761 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z1070 u81 81) u93 93),Z6864,(R (R Z1070 u81 81) u93 93),(R (R Z1070 u81 81) u93 93)⟩,(R (R Z2346 u105 105) u125 125),Z3708,(R (R Z4976 u93 93) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5132 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1614,(R (R Z7078 u44 44) u108 108),Z1614,Z1614⟩,Z2645,(R (R Z4052 u20 20) u84 84)⟩,⟨⟨(R u71 Z364 71),(R (R Z5426 u91 91) u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1837,Z7435,Z1837,Z1837⟩,(R Z2904 u64 64),(R Z4439 u96 96)⟩,⟨⟨(R u7 Z716 7),(R Z5714 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2036,(R (R (R Z7764 u28 28) u44 44) u108 108),Z2036,Z2036⟩,Z3424,(R (R Z4846 u76 76) u120 120)⟩,⟨⟨(R Z1126 u94 94),Z6919,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u126 Z2384 126),Z3775,Z5006⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5160 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1739,Z7173,Z1739,Z1739⟩,Z2678,(R (R Z4151 u20 20) u84 84)⟩,⟨⟨(R u90 Z486 90),(R Z5475 u91 91),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u117 Z1905 117),Z7505,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z3033 57),(R Z4579 u120 120)⟩,⟨⟨Z771,Z5823,Z771,Z771⟩,⟨(R u57 Z2089 57),Z7798,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3519,(R (R Z4912 u20 20) u84 84)⟩,⟨⟨(R u71 Z1174 71),Z6959,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2429,Z3833,Z5042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5096 u20 20) u84 84) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1358,(R (R Z7005 u44 44) u108 108),Z1358,Z1358⟩,Z2500,Z3882⟩,⟨⟨(R u7 Z317 7),(R Z5215 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1764,(R (R Z7288 u44 44) u108 108),Z1764,Z1764⟩,(R u62 Z2787 62),(R Z4199 u93 93)⟩,⟨⟨Z629,(R (R Z5548 u93 93) u120 120),Z629,Z629⟩,⟨Z1962,(R (R Z7627 u44 44) u108 108),Z1962,Z1962⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4738 u76 76) u96 96)⟩,⟨⟨(R u90 Z908 90),(R (R Z6802 u44 44) u108 108),(R u90 Z908 90),(R u90 Z908 90)⟩,(R (R (R Z2239 u105 105) u108 108) u123 123),Z3618,(R Z4959 u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5117 u20 20) u84 84) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1554,Z7036,Z1554,Z1554⟩,(R (R Z2608 u113 113) u122 122),(R Z3982 u76 76)⟩,⟨⟨(R u7 Z335 7),(R Z5289 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1816,Z7370,Z1816,Z1816⟩,(R (R Z2876 u120 120) u127 127),(R Z4362 u91 91)⟩,⟨⟨Z680,(R Z5627 u96 96),Z680,Z680⟩,⟨(R u7 Z1997 7),(R (R Z7714 u44 44) u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3357,(R (R (R Z4766 u20 20) u76 76) u84 84)⟩,⟨⟨Z1082,Z6876,Z1082,Z1082⟩,(R u62 Z2354 62),Z3716,(R Z4982 u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5138 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z7103 u44 44) u108 108),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R (R Z2661 u113 113) u123 123),(R (R (R Z4131 u20 20) u84 84) u91 91)⟩,⟨⟨(R u71 Z368 71),(R (R Z5432 u91 91) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1851,Z7455,Z1851,Z1851⟩,(R (R u57 (R Z2948 u25 25) 57) u61 61),(R (R Z4459 u96 96) u120 120)⟩,⟨⟨(R u71 Z733 71),(R Z5729 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z2047,Z7774,Z2047,Z2047⟩,Z3452,(R Z4868 u76 76)⟩,⟨⟨(R u7 Z1139 7),Z6926,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u126 Z2391 126),Z3782,Z5014⟩⟩,⟨⟨⟨Z267,(R (R Z5166 u20 20) u84 84),Z267,Z267⟩,⟨Z1744,Z7200,Z1744,Z1744⟩,Z2695,(R (R Z4160 u20 20) u84 84)⟩,⟨⟨Z499,(R (R Z5491 u91 91) u120 120),Z499,Z499⟩,⟨Z1924,(R (R Z7518 u44 44) u108 108),Z1924,Z1924⟩,(R (R Z3093 u28 28) u64 64),Z4598⟩,⟨⟨Z780,Z6145,Z780,Z780⟩,⟨(R Z2159 u44 44),Z7810,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3545,(R (R Z4916 u20 20) u84 84)⟩,⟨⟨Z1191,Z6969,Z1191,Z1191⟩,(R Z2448 u127 127),Z3860,(R (R Z5061 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R (R Z5102 u20 20) u84 84) u93 93) u96 96),(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),(R (R Z7018 u44 44) u108 108),(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96)⟩,(R Z2505 u108 108),Z3886⟩,⟨⟨(R u71 Z321 71),(R Z5229 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1771,Z7298,Z1771,Z1771⟩,(R u126 (R u117 Z2803 117) 126),Z4223⟩,⟨⟨(R (R Z651 u73 73) u93 93),(R (R Z5569 u93 93) u120 120),(R (R Z651 u73 73) u93 93),(R (R Z651 u73 73) u93 93)⟩,⟨Z1969,Z7641,Z1969,Z1969⟩,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R (R Z4753 u20 20) u76 76) u84 84) u91 91)⟩,⟨⟨(R Z938 u20 20),(R Z6839 u28 28),(R Z938 u20 20),(R Z938 u20 20)⟩,(R Z2316 u61 61),Z3649,(R (R Z4966 u93 93) u96 96)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5121 u20 20) u84 84) u96 96),Z87,Z87⟩,⟨(R u63 Z1566 63),Z7055,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2613,(R (R Z3995 u76 76) u93 93)⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5418 u91 91) u93 93) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1821,Z7383,Z1821,Z1821⟩,Z2885,(R Z4386 u93 93)⟩,⟨⟨Z691,Z5666,Z691,Z691⟩,⟨(R u71 Z2013 71),(R Z7734 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3382,(R (R (R Z4810 u76 76) u91 91) u120 120)⟩,⟨⟨Z1101,Z6889,Z1101,Z1101⟩,(R u62 Z2362 62),Z3739,(R Z4986 u96 96)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5143 u20 20) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u65 Z1692 65),(R (R Z7141 u44 44) u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2666,(R (R (R Z4136 u20 20) u84 84) u93 93)⟩,⟨⟨(R u1 Z398 1),(R (R Z5436 u91 91) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1866 u108 108),Z7460,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u63 (R u57 Z3019 57) 63),Z4519⟩,⟨⟨(R u71 Z742 71),Z5738,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z2074,Z7780,Z2074,Z2074⟩,Z3471,(R (R Z4891 u76 76) u120 120)⟩,⟨⟨(R u71 Z1158 71),Z6931,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u63 Z2404 63),Z3824,Z5022⟩⟩,⟨⟨⟨Z285,(R (R Z5172 u20 20) u84 84),Z285,Z285⟩,⟨Z1752,(R (R Z7244 u44 44) u108 108),Z1752,Z1752⟩,(R (R Z2715 u84 84) u120 120),(R (R Z4168 u20 20) u84 84)⟩,⟨⟨Z514,(R (R Z5511 u93 93) u96 96),Z514,Z514⟩,⟨Z1942,Z7537,Z1942,Z1942⟩,(R (R Z3119 u122 122) u123 123),Z4614⟩,⟨⟨(R Z806 u76 76),(R Z6493 u28 28),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z2180,(R (R Z7819 u44 44) u108 108),Z2180,Z2180⟩,Z3579,Z4925⟩,⟨⟨(R Z1205 u20 20),(R (R Z6978 u44 44) u108 108),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R Z2453 u127 127),Z3864,(R (R Z5065 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z5088 u20 20) u84 84) u91 91) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R Z6988 u44 44) u108 108),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,(R (R Z2477 u44 44) u64 64),Z3875⟩,⟨⟨Z293,(R (R Z5181 u20 20) u84 84),Z293,Z293⟩,⟨Z1757,(R (R Z7268 u44 44) u108 108),Z1757,Z1757⟩,(R (R u117 (R Z2766 u113 113) 117) u125 125),(R (R (R Z4179 u20 20) u84 84) u120 120)⟩,⟨⟨(R (R (R Z543 u73 73) u76 76) u91 91),(R (R Z5516 u93 93) u96 96),(R (R (R Z543 u73 73) u76 76) u91 91),(R (R (R Z543 u73 73) u76 76) u91 91)⟩,⟨Z1951,(R (R (R Z7593 u28 28) u44 44) u108 108),Z1951,Z1951⟩,(R u62 Z3193 62),Z4651⟩,⟨⟨(R u1 Z814 1),(R (R Z6727 u44 44) u108 108),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R Z7843 u44 44) u108 108),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,Z3595,Z4931⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1473 u25 25) u61 61),Z7025,(R (R Z1473 u25 25) u61 61),(R (R Z1473 u25 25) u61 61)⟩,Z2581,(R Z3963 u120 120)⟩,⟨⟨(R u71 Z327 71),(R Z5255 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1794,(R (R Z7339 u44 44) u108 108),Z1794,Z1794⟩,(R u126 Z2818 126),(R Z4330 u91 91)⟩,⟨⟨Z657,(R (R Z5595 u96 96) u120 120),Z657,Z657⟩,⟨(R u7 Z1981 7),(R (R Z7682 u44 44) u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3335,(R (R (R Z4758 u20 20) u76 76) u84 84)⟩,⟨⟨Z1023,Z6858,Z1023,Z1023⟩,(R (R Z2342 u105 105) u125 125),Z3689,(R Z4972 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5129 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),Z7070,(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,Z2632,(R Z4042 u76 76)⟩,⟨⟨(R u71 Z361 71),(R (R Z5423 u91 91) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1830,Z7391,Z1830,Z1830⟩,(R Z2899 u64 64),(R Z4427 u96 96)⟩,⟨⟨(R Z704 u94 94),Z5709,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u71 Z2022 71),(R (R (R Z7750 u28 28) u44 44) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3390,(R (R Z4830 u76 76) u96 96)⟩,⟨⟨Z1121,Z6905,Z1121,Z1121⟩,(R u126 Z2377 126),Z3762,Z5003⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5154 u20 20) u84 84) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1724,Z7165,Z1724,Z1724⟩,Z2672,(R (R Z4144 u20 20) u84 84)⟩,⟨⟨(R Z464 u26 26),(R Z5456 u91 91),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u117 Z1900 117),(R (R Z7484 u44 44) u108 108),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u63 (R u57 Z3030 57) 63),Z4554⟩,⟨⟨Z758,(R Z5804 u120 120),Z758,Z758⟩,⟨(R Z2081 u120 120),(R (R Z7792 u44 44) u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3501,(R (R Z4909 u20 20) u84 84)⟩,⟨⟨(R u71 Z1169 71),Z6950,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u63 Z2415 63),Z3829,Z5036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5092 u20 20) u84 84) u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u90 (R u89 Z1322 89) 90),Z7002,(R u90 (R u89 Z1322 89) 90),(R u90 (R u89 Z1322 89) 90)⟩,Z2489,Z3879⟩,⟨⟨Z297,(R (R Z5208 u91 91) u93 93),Z297,Z297⟩,⟨Z1761,(R (R Z7283 u44 44) u108 108),Z1761,Z1761⟩,Z2772,(R (R Z4184 u20 20) u84 84)⟩,⟨⟨Z557,(R Z5535 u93 93),Z557,Z557⟩,⟨Z1956,(R (R Z7608 u44 44) u108 108),Z1956,Z1956⟩,(R u126 Z3207 126),(R (R (R Z4733 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z887 u20 20),Z6762,(R Z887 u20 20),(R Z887 u20 20)⟩,(R Z2213 u44 44),Z3615,(R Z4955 u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z5112 u20 20) u84 84) u93 93) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u62 Z1515 62),(R (R Z7033 u44 44) u108 108),(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2598,(R (R (R Z3978 u20 20) u76 76) u84 84)⟩,⟨⟨(R u71 Z331 71),(R Z5265 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1813,(R Z7357 u28 28),Z1813,Z1813⟩,(R Z2848 u53 53),(R (R Z4357 u91 91) u120 120)⟩,⟨⟨Z676,(R Z5609 u96 96),Z676,Z676⟩,⟨(R u7 Z1992 7),(R (R Z7701 u44 44) u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3351,(R (R (R Z4762 u20 20) u76 76) u84 84)⟩,⟨⟨Z1076,(R (R Z6865 u44 44) u108 108),Z1076,Z1076⟩,(R (R Z2347 u105 105) u125 125),Z3710,(R Z4979 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5133 u20 20) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1628 u28 28) u64 64),Z7080,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,Z2646,(R (R Z4122 u20 20) u84 84)⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5428 u91 91) u93 93) u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1839 u44 44),(R (R Z7440 u44 44) u108 108),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u57 Z2936 57),(R Z4443 u96 96)⟩,⟨⟨(R u7 Z722 7),Z5725,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z2041,(R (R (R Z7765 u28 28) u44 44) u108 108),Z2041,Z2041⟩,Z3425,(R Z4852 u76 76)⟩,⟨⟨(R Z1127 u94 94),Z6920,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u126 Z2386 126),Z3776,Z5007⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5162 u20 20) u84 84) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1740,Z7181,Z1740,Z1740⟩,Z2680,(R (R Z4154 u20 20) u84 84)⟩,⟨⟨(R (R Z488 u73 73) u76 76),(R Z5482 u91 91),(R (R Z488 u73 73) u76 76),(R (R Z488 u73 73) u76 76)⟩,⟨(R u117 Z1911 117),(R (R Z7508 u44 44) u108 108),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z3034 57),Z4591⟩,⟨⟨Z772,(R Z5825 u120 120),Z772,Z772⟩,⟨(R u57 Z2095 57),(R (R Z7799 u44 44) u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3528,(R (R Z4913 u20 20) u84 84)⟩,⟨⟨(R u71 Z1175 71),Z6964,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2434,Z3854,(R (R (R Z5058 u20 20) u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1362 u25 25) u28 28),Z7006,(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,(R Z2501 u108 108),Z3883⟩,⟨⟨(R u71 Z318 71),(R (R Z5219 u91 91) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1765,(R (R Z7289 u44 44) u108 108),Z1765,Z1765⟩,(R u62 Z2789 62),(R Z4203 u96 96)⟩,⟨⟨(R (R Z646 u73 73) u93 93),(R Z5552 u93 93),(R (R Z646 u73 73) u93 93),(R (R Z646 u73 73) u93 93)⟩,⟨Z1963,(R (R Z7628 u44 44) u108 108),Z1963,Z1963⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4744 u76 76)⟩,⟨⟨Z909,(R (R Z6814 u44 44) u108 108),Z909,Z909⟩,(R (R Z2240 u108 108) u123 123),Z3619,(R Z4960 u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5118 u20 20) u84 84) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u63 Z1557 63),Z7037,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R (R Z2610 u113 113) u122 122),(R Z3983 u76 76)⟩,⟨⟨(R u7 Z336 7),Z5292,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1817,Z7377,Z1817,Z1817⟩,Z2879,(R (R Z4369 u93 93) u96 96)⟩,⟨⟨Z683,(R (R Z5629 u96 96) u120 120),Z683,Z683⟩,⟨(R u71 Z2007 71),(R (R Z7723 u44 44) u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3372,(R Z4772 u76 76)⟩,⟨⟨Z1088,(R (R Z6878 u44 44) u108 108),Z1088,Z1088⟩,(R u62 Z2356 62),Z3722,(R Z4983 u96 96)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5140 u20 20) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1632 u28 28) u64 64),Z7107,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R (R Z2663 u113 113) u123 123),(R (R (R Z4132 u20 20) u84 84) u91 91)⟩,⟨⟨(R u71 Z369 71),(R (R Z5433 u91 91) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1854,Z7456,Z1854,Z1854⟩,(R u62 (R u57 Z2966 57) 62),(R Z4462 u96 96)⟩,⟨⟨(R u71 Z736 71),Z5732,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z2052,Z7777,Z2052,Z2052⟩,Z3456,(R Z4869 u76 76)⟩,⟨⟨(R u7 Z1141 7),Z6927,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 Z2393 126),Z3787,Z5015⟩⟩,⟨⟨⟨Z268,(R (R Z5167 u20 20) u84 84),Z268,Z268⟩,⟨Z1746,Z7208,Z1746,Z1746⟩,Z2700,(R (R Z4161 u20 20) u84 84)⟩,⟨⟨Z500,(R (R Z5496 u91 91) u120 120),Z500,Z500⟩,⟨Z1925,Z7520,Z1925,Z1925⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),Z4599⟩,⟨⟨Z788,Z6209,Z788,Z788⟩,⟨(R Z2160 u44 44),(R (R Z7812 u44 44) u108 108),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3572,(R (R (R Z4918 u20 20) u84 84) u120 120)⟩,⟨⟨Z1197,Z6970,Z1197,Z1197⟩,(R Z2450 u127 127),Z3861,(R (R Z5062 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1461,Z7019,Z1461,Z1461⟩,(R Z2506 u108 108),(R Z3895 u76 76)⟩,⟨⟨(R u71 Z322 71),(R (R Z5232 u93 93) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1773,Z7300,Z1773,Z1773⟩,(R u126 (R u117 Z2806 117) 126),Z4227⟩,⟨⟨Z652,(R (R Z5574 u93 93) u120 120),Z652,Z652⟩,⟨Z1971,Z7654,Z1971,Z1971⟩,Z3318,(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93)⟩,⟨⟨(R Z940 u20 20),(R (R (R Z6844 u28 28) u44 44) u108 108),(R Z940 u20 20),(R Z940 u20 20)⟩,(R Z2318 u61 61),Z3658,(R Z4968 u93 93)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5122 u20 20) u84 84) u96 96),Z88,Z88⟩,⟨(R u63 Z1571 63),Z7056,(R u63 Z1571 63),(R u63 Z1571 63)⟩,Z2619,(R (R Z3996 u76 76) u93 93)⟩,⟨⟨(R u7 Z341 7),(R (R Z5419 u91 91) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1822,(R (R Z7384 u44 44) u108 108),Z1822,Z1822⟩,Z2888,(R Z4387 u93 93)⟩,⟨⟨(R Z699 u94 94),Z5672,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u71 Z2016 71),(R Z7736 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3384,(R (R (R Z4813 u76 76) u93 93) u96 96)⟩,⟨⟨Z1102,Z6892,Z1102,Z1102⟩,(R u62 Z2364 62),Z3756,(R (R Z4988 u96 96) u120 120)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z5145 u20 20) u84 84) u120 120),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u65 Z1698 65),(R (R Z7148 u44 44) u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2667,(R (R (R Z4138 u20 20) u84 84) u96 96)⟩,⟨⟨(R u1 Z402 1),(R (R Z5437 u91 91) u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1867,(R (R Z7464 u44 44) u108 108),Z1867,Z1867⟩,(R u57 Z3020 57),Z4523⟩,⟨⟨(R u71 Z745 71),(R Z5740 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z2077 u120 120),Z7781,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3489,(R (R Z4904 u20 20) u84 84)⟩,⟨⟨(R u71 Z1161 71),Z6934,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u63 Z2407 63),Z3825,Z5029⟩⟩,⟨⟨⟨Z287,(R (R Z5173 u20 20) u84 84),Z287,Z287⟩,⟨Z1753,(R Z7248 u28 28),Z1753,Z1753⟩,(R (R Z2717 u84 84) u120 120),(R (R Z4170 u20 20) u84 84)⟩,⟨⟨Z515,(R (R Z5512 u93 93) u96 96),Z515,Z515⟩,⟨Z1943,(R (R Z7548 u44 44) u108 108),Z1943,Z1943⟩,(R (R (R Z3120 u108 108) u122 122) u123 123),Z4623⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z6497,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R (R (R Z2183 u105 105) u108 108) u122 122),(R (R Z7823 u44 44) u108 108),(R (R (R Z2183 u105 105) u108 108) u122 122),(R (R (R Z2183 u105 105) u108 108) u122 122)⟩,Z3589,Z4926⟩,⟨⟨(R (R Z1229 u84 84) u96 96),Z6979,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,Z2454,Z3866,(R (R Z5066 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R Z5089 u20 20) u84 84) u91 91) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z6989,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,(R (R Z2480 u44 44) u64 64),Z3876⟩,⟨⟨Z294,(R (R (R Z5184 u20 20) u84 84) u120 120),Z294,Z294⟩,⟨Z1758,Z7273,Z1758,Z1758⟩,(R (R u117 (R Z2767 u113 113) 117) u125 125),(R (R (R Z4180 u20 20) u84 84) u120 120)⟩,⟨⟨Z547,(R (R (R Z5518 u93 93) u96 96) u120 120),Z547,Z547⟩,⟨Z1952,Z7598,Z1952,Z1952⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z4663 u120 120)⟩,⟨⟨(R u1 Z823 1),(R (R Z6744 u44 44) u108 108),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2189,(R (R Z7844 u44 44) u108 108),Z2189,Z2189⟩,Z3596,(R Z4934 u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u62 Z1504 62),(R (R Z7027 u44 44) u108 108),(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2582,Z3967⟩,⟨⟨(R u71 Z328 71),Z5258,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1799,Z7346,Z1799,Z1799⟩,Z2825,(R Z4334 u91 91)⟩,⟨⟨Z663,(R Z5598 u96 96),Z663,Z663⟩,⟨(R u7 Z1984 7),(R Z7688 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3337,(R (R (R Z4759 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z1046 u53 53),(R (R Z6859 u44 44) u108 108),(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R (R Z2344 u105 105) u125 125),Z3694,(R Z4973 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5130 u20 20) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),Z7073,(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,Z2633,(R (R Z4050 u20 20) u84 84)⟩,⟨⟨(R u71 Z362 71),(R (R Z5424 u91 91) u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1831,Z7396,Z1831,Z1831⟩,(R Z2900 u64 64),(R Z4434 u96 96)⟩,⟨⟨(R u7 Z710 7),Z5710,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u71 Z2023 71),(R (R (R Z7759 u28 28) u44 44) u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3413,(R Z4838 u76 76)⟩,⟨⟨(R Z1123 u94 94),Z6908,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u126 Z2380 126),Z3763,Z5004⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5157 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1726,(R (R Z7167 u44 44) u108 108),Z1726,Z1726⟩,Z2674,(R (R Z4146 u20 20) u84 84)⟩,⟨⟨(R u90 Z483 90),(R Z5458 u91 91),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1902,(R (R Z7485 u44 44) u108 108),Z1902,Z1902⟩,(R u63 (R u57 Z3031 57) 63),Z4555⟩,⟨⟨Z761,Z5817,Z761,Z761⟩,⟨(R Z2082 u120 120),(R (R Z7793 u44 44) u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3503,(R (R Z4910 u20 20) u84 84)⟩,⟨⟨(R u71 Z1171 71),(R (R Z6955 u44 44) u108 108),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u63 Z2418 63),Z3830,Z5037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5094 u20 20) u84 84) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z1328 90),Z7003,(R u90 Z1328 90),(R u90 Z1328 90)⟩,Z2490,Z3880⟩,⟨⟨Z298,(R (R Z5209 u91 91) u96 96),Z298,Z298⟩,⟨Z1762,Z7285,Z1762,Z1762⟩,(R u62 Z2783 62),(R Z4194 u91 91)⟩,⟨⟨Z599,(R Z5536 u93 93),Z599,Z599⟩,⟨Z1957,(R (R Z7614 u44 44) u108 108),Z1957,Z1957⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z4734 u76 76)⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z6789 u44 44) u108 108),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,(R (R (R Z2236 u105 105) u108 108) u123 123),Z3616,(R Z4956 u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5115 u20 20) u84 84) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u62 Z1516 62),Z7034,(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2602,(R (R (R Z3979 u20 20) u76 76) u84 84)⟩,⟨⟨(R u71 Z332 71),Z5269,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1814,Z7364,Z1814,Z1814⟩,(R u117 Z2863 117),(R (R Z4358 u91 91) u120 120)⟩,⟨⟨Z678,(R Z5625 u96 96),Z678,Z678⟩,⟨(R u7 Z1995 7),Z7703,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3352,(R (R (R Z4763 u20 20) u76 76) u84 84)⟩,⟨⟨Z1077,Z6867,Z1077,Z1077⟩,Z2348,Z3713,(R Z4980 u96 96)⟩⟩,⟨⟨⟨Z156,(R (R (R Z5135 u20 20) u84 84) u120 120),Z156,Z156⟩,⟨(R (R Z1629 u28 28) u64 64),Z7083,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,Z2649,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R u71 Z366 71),(R (R Z5429 u91 91) u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1847,(R Z7444 u28 28),Z1847,Z1847⟩,(R u57 Z2939 57),(R Z4447 u96 96)⟩,⟨⟨(R u7 Z723 7),Z5726,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2042,Z7771,Z2042,Z2042⟩,Z3427,(R Z4853 u76 76)⟩,⟨⟨(R Z1128 u94 94),Z6923,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u126 Z2388 126),Z3778,(R Z5009 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5163 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1741,Z7195,Z1741,Z1741⟩,Z2683,(R (R Z4157 u20 20) u84 84)⟩,⟨⟨Z493,(R (R Z5485 u91 91) u120 120),Z493,Z493⟩,⟨(R u117 Z1914 117),Z7510,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3071,Z4594⟩,⟨⟨Z774,(R Z5840 u120 120),Z774,Z774⟩,⟨Z2136,Z7801,Z2136,Z2136⟩,Z3531,(R (R Z4914 u20 20) u84 84)⟩,⟨⟨Z1177,Z6965,Z1177,Z1177⟩,Z2438,Z3858,(R (R (R Z5059 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z5099 u20 20) u84 84) u91 91) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1363 u25 25) u28 28),Z7007,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,(R Z2502 u108 108),Z3884⟩,⟨⟨(R u71 Z319 71),(R (R Z5222 u93 93) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1768,Z7294,Z1768,Z1768⟩,(R u62 Z2790 62),Z4211⟩,⟨⟨(R Z647 u73 73),(R Z5559 u93 93),(R Z647 u73 73),(R Z647 u73 73)⟩,⟨Z1966,Z7634,Z1966,Z1966⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z4748 u76 76) u120 120)⟩,⟨⟨(R u90 Z910 90),(R (R Z6825 u44 44) u108 108),(R u90 Z910 90),(R u90 Z910 90)⟩,(R (R Z2241 u105 105) u123 123),Z3620,(R Z4961 u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5119 u20 20) u84 84) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1559,(R (R Z7049 u44 44) u108 108),Z1559,Z1559⟩,(R (R Z2611 u113 113) u122 122),(R (R Z3990 u76 76) u91 91)⟩,⟨⟨(R u7 Z337 7),(R Z5295 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1818,Z7378,Z1818,Z1818⟩,Z2882,(R (R Z4371 u93 93) u96 96)⟩,⟨⟨Z687,(R (R Z5640 u96 96) u120 120),Z687,Z687⟩,⟨(R u71 Z2010 71),(R (R Z7727 u44 44) u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3373,(R (R (R Z4799 u76 76) u91 91) u93 93)⟩,⟨⟨Z1098,(R (R Z6879 u44 44) u108 108),Z1098,Z1098⟩,(R u62 Z2358 62),Z3733,(R Z4984 u96 96)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5141 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u1 Z1663 1),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2664 u123 123),(R (R (R Z4134 u20 20) u84 84) u93 93)⟩,⟨⟨(R u71 Z370 71),(R (R Z5434 u91 91) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1860,(R (R Z7457 u44 44) u108 108),Z1860,Z1860⟩,(R u62 (R u57 Z2970 57) 62),Z4471⟩,⟨⟨(R u71 Z739 71),Z5733,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z2053,(R (R Z7778 u44 44) u108 108),Z2053,Z2053⟩,Z3469,(R Z4876 u76 76)⟩,⟨⟨(R u7 Z1148 7),(R (R Z6928 u44 44) u108 108),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u126 Z2394 126),Z3789,(R Z5018 u120 120)⟩⟩,⟨⟨⟨Z269,(R (R (R Z5169 u20 20) u84 84) u120 120),Z269,Z269⟩,⟨Z1749,(R (R Z7211 u44 44) u108 108),Z1749,Z1749⟩,Z2706,(R (R Z4162 u20 20) u84 84)⟩,⟨⟨Z503,(R (R Z5509 u93 93) u96 96),Z503,Z503⟩,⟨Z1936,Z7532,Z1936,Z1936⟩,Z3115,(R Z4610 u120 120)⟩,⟨⟨Z799,Z6325,Z799,Z799⟩,⟨Z2161,(R (R Z7813 u44 44) u108 108),Z2161,Z2161⟩,Z3574,(R Z4923 u93 93)⟩,⟨⟨Z1202,Z6973,Z1202,Z1202⟩,(R Z2451 u127 127),Z3862,(R (R Z5063 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z5104 u20 20) u84 84) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1469 u25 25) u61 61),Z7020,(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,(R u57 Z2509 57),(R Z3923 u96 96)⟩,⟨⟨(R u71 Z324 71),(R Z5236 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1788,(R (R Z7303 u44 44) u108 108),Z1788,Z1788⟩,(R u126 (R u117 Z2807 117) 126),(R (R Z4315 u91 91) u93 93)⟩,⟨⟨Z653,(R Z5588 u96 96),Z653,Z653⟩,⟨Z1974,Z7657,Z1974,Z1974⟩,Z3319,(R (R (R (R Z4755 u20 20) u76 76) u84 84) u96 96)⟩,⟨⟨(R (R (R Z964 u81 81) u84 84) u91 91),Z6848,(R (R (R Z964 u81 81) u84 84) u91 91),(R (R (R Z964 u81 81) u84 84) u91 91)⟩,(R Z2319 u61 61),Z3671,(R Z4969 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R Z5124 u20 20) u84 84) u96 96) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1600 u91 91) u93 93) u96 96),Z7059,(R (R (R Z1600 u91 91) u93 93) u96 96),(R (R (R Z1600 u91 91) u93 93) u96 96)⟩,Z2620,(R (R Z3999 u76 76) u96 96)⟩,⟨⟨(R u7 Z342 7),(R (R Z5420 u91 91) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1824,(R (R Z7388 u44 44) u108 108),Z1824,Z1824⟩,Z2890,(R Z4391 u93 93)⟩,⟨⟨(R Z701 u94 94),Z5673,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u71 Z2018 71),(R (R (R Z7737 u28 28) u44 44) u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3385,(R (R Z4819 u76 76) u93 93)⟩,⟨⟨Z1105,Z6894,Z1105,Z1105⟩,(R u62 Z2365 62),Z3758,Z4992⟩⟩,⟨⟨⟨Z194,(R (R Z5149 u20 20) u84 84),Z194,Z194⟩,⟨(R (R Z1706 u105 105) u113 113),(R (R Z7154 u44 44) u108 108),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,Z2668,(R (R (R Z4139 u20 20) u84 84) u96 96)⟩,⟨⟨Z440,(R (R (R Z5440 u91 91) u96 96) u120 120),Z440,Z440⟩,⟨(R Z1868 u108 108),(R (R Z7470 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u57 Z3021 57),Z4524⟩,⟨⟨(R u71 Z746 71),(R Z5765 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2078,(R (R Z7787 u44 44) u108 108),Z2078,Z2078⟩,Z3491,(R (R (R Z4906 u20 20) u84 84) u91 91)⟩,⟨⟨(R u71 Z1163 71),Z6937,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u63 Z2409 63),Z3826,Z5030⟩⟩,⟨⟨⟨Z290,(R (R (R Z5175 u20 20) u84 84) u120 120),Z290,Z290⟩,⟨Z1754,(R (R (R Z7253 u28 28) u44 44) u108 108),Z1754,Z1754⟩,(R (R Z2718 u84 84) u120 120),(R (R Z4171 u20 20) u84 84)⟩,⟨⟨Z519,(R (R Z5513 u93 93) u96 96),Z519,Z519⟩,⟨Z1948,(R (R Z7557 u44 44) u108 108),Z1948,Z1948⟩,(R (R (R Z3121 u108 108) u122 122) u123 123),Z4624⟩,⟨⟨(R Z808 u96 96),Z6577,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R (R Z2185 u105 105) u108 108) u122 122),Z7825,(R (R (R Z2185 u105 105) u108 108) u122 122),(R (R (R Z2185 u105 105) u108 108) u122 122)⟩,Z3591,Z4927⟩,⟨⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z6980,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,Z2458,Z3868,(R (R Z5067 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5090 u20 20) u84 84) u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 (R u89 Z1316 89) 90),Z6990,(R u90 (R u89 Z1316 89) 90),(R u90 (R u89 Z1316 89) 90)⟩,Z2482,Z3877⟩,⟨⟨Z295,(R (R Z5185 u20 20) u84 84),Z295,Z295⟩,⟨Z1759,(R (R Z7274 u44 44) u108 108),Z1759,Z1759⟩,(R (R u117 (R Z2770 u113 113) 117) u125 125),(R (R Z4182 u20 20) u84 84)⟩,⟨⟨Z548,(R (R Z5519 u93 93) u96 96),Z548,Z548⟩,⟨Z1953,Z7603,Z1953,Z1953⟩,(R u126 Z3201 126),(R Z4683 u120 120)⟩,⟨⟨Z864,Z6746,Z864,Z864⟩,⟨Z2207,(R (R Z7845 u44 44) u108 108),Z2207,Z2207⟩,Z3613,(R (R Z4952 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u62 Z1509 62),Z7028,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2585,(R Z3974 u76 76)⟩,⟨⟨(R u71 Z329 71),Z5260,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1805,Z7348,Z1805,Z1805⟩,(R u63 Z2830 63),(R Z4339 u91 91)⟩,⟨⟨Z673,(R Z5600 u96 96),Z673,Z673⟩,⟨(R u7 Z1986 7),(R (R (R Z7693 u28 28) u44 44) u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3339,(R (R (R Z4760 u20 20) u76 76) u84 84)⟩,⟨⟨(R u117 Z1053 117),Z6861,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R Z2345 u125 125),Z3707,(R Z4974 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5131 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),Z7075,(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,Z2634,(R (R Z4051 u20 20) u84 84)⟩,⟨⟨(R u71 Z363 71),(R (R Z5425 u91 91) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1834,Z7431,Z1834,Z1834⟩,(R Z2902 u64 64),(R Z4435 u96 96)⟩,⟨⟨(R u7 Z714 7),Z5711,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z2030,(R (R (R Z7763 u28 28) u44 44) u108 108),Z2030,Z2030⟩,Z3422,(R Z4842 u76 76)⟩,⟨⟨(R Z1124 u94 94),(R (R Z6913 u44 44) u108 108),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u126 Z2382 126),Z3764,Z5005⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5158 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1729,(R (R Z7168 u44 44) u108 108),Z1729,Z1729⟩,Z2677,(R (R Z4150 u20 20) u84 84)⟩,⟨⟨(R u90 Z485 90),(R (R Z5461 u91 91) u120 120),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u117 Z1903 117),Z7503,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z3032 57),Z4559⟩,⟨⟨Z770,(R Z5820 u120 120),Z770,Z770⟩,⟨(R u57 Z2086 57),Z7796,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3505,(R (R Z4911 u20 20) u84 84)⟩,⟨⟨(R u71 Z1172 71),Z6957,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2428,Z3832,(R Z5039 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5095 u20 20) u84 84) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z7004,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,Z2495,Z3881⟩,⟨⟨(R u7 Z302 7),(R Z5214 u91 91),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1763,(R (R Z7287 u44 44) u108 108),Z1763,Z1763⟩,(R u62 Z2786 62),(R Z4195 u91 91)⟩,⟨⟨Z609,(R Z5543 u93 93),Z609,Z609⟩,⟨Z1961,(R (R Z7623 u44 44) u108 108),Z1961,Z1961⟩,(R u63 Z3231 63),(R (R Z4737 u76 76) u93 93)⟩,⟨⟨(R u90 Z907 90),Z6791,(R u90 Z907 90),(R u90 Z907 90)⟩,(R (R (R Z2238 u105 105) u108 108) u123 123),Z3617,(R Z4958 u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5116 u20 20) u84 84) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u62 Z1520 62),Z7035,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R (R Z2607 u113 113) u122 122),(R (R (R Z3980 u20 20) u76 76) u84 84)⟩,⟨⟨(R u71 Z333 71),Z5286,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1815,Z7365,Z1815,Z1815⟩,(R u117 Z2864 117),(R (R Z4359 u91 91) u120 120)⟩,⟨⟨Z679,(R Z5626 u96 96),Z679,Z679⟩,⟨(R u7 Z1996 7),(R (R Z7708 u44 44) u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3353,(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120)⟩,⟨⟨Z1079,(R (R Z6874 u44 44) u108 108),Z1079,Z1079⟩,(R u62 Z2351 62),Z3715,(R Z4981 u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5136 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1630 u64 64),Z7084,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R (R Z2660 u113 113) u123 123),(R (R (R Z4130 u20 20) u84 84) u91 91)⟩,⟨⟨(R u71 Z367 71),(R (R Z5431 u91 91) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1850,(R (R (R Z7449 u28 28) u44 44) u108 108),Z1850,Z1850⟩,(R u57 Z2945 57),(R (R Z4458 u96 96) u120 120)⟩,⟨⟨(R u7 Z725 7),Z5727,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z2044,(R (R Z7772 u44 44) u108 108),Z2044,Z2044⟩,Z3428,(R (R Z4856 u76 76) u120 120)⟩,⟨⟨(R u7 Z1135 7),Z6925,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u126 Z2390 126),Z3780,Z5013⟩⟩,⟨⟨⟨Z247,(R (R Z5165 u20 20) u84 84),Z247,Z247⟩,⟨Z1743,(R (R Z7198 u44 44) u108 108),Z1743,Z1743⟩,Z2694,(R (R Z4159 u20 20) u84 84)⟩,⟨⟨Z496,(R Z5488 u91 91),Z496,Z496⟩,⟨Z1919,Z7513,Z1919,Z1919⟩,(R (R Z3092 u44 44) u64 64),Z4595⟩,⟨⟨Z777,(R (R Z6013 u44 44) u108 108),Z777,Z777⟩,⟨(R Z2157 u44 44),(R (R Z7808 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3533,(R (R Z4915 u20 20) u84 84)⟩,⟨⟨Z1182,Z6968,Z1182,Z1182⟩,Z2440,Z3859,(R (R (R Z5060 u20 20) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1364 u25 25) u28 28),Z7016,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,(R Z2503 u108 108),Z3885⟩,⟨⟨(R u71 Z320 71),(R Z5227 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1770,Z7295,Z1770,Z1770⟩,(R u62 Z2792 62),Z4218⟩,⟨⟨(R (R Z650 u73 73) u93 93),(R (R Z5563 u93 93) u120 120),(R (R Z650 u73 73) u93 93),(R (R Z650 u73 73) u93 93)⟩,⟨Z1968,(R (R Z7639 u44 44) u108 108),Z1968,Z1968⟩,(R u126 Z3302 126),(R (R (R Z4751 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z913 u81 81) u84 84),(R (R Z6835 u44 44) u108 108),(R (R Z913 u81 81) u84 84),(R (R Z913 u81 81) u84 84)⟩,Z2295,Z3642,(R (R Z4963 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5120 u20 20) u84 84) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u63 Z1560 63),Z7051,(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R Z2612 u122 122),(R (R Z3992 u76 76) u91 91)⟩,⟨⟨(R u7 Z339 7),(R Z5300 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1819,(R (R Z7379 u44 44) u108 108),Z1819,Z1819⟩,Z2884,(R Z4379 u93 93)⟩,⟨⟨Z689,Z5664,Z689,Z689⟩,⟨(R u71 Z2012 71),(R (R Z7728 u44 44) u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3375,(R (R (R Z4800 u76 76) u91 91) u96 96)⟩,⟨⟨Z1100,(R (R Z6880 u44 44) u108 108),Z1100,Z1100⟩,(R u62 Z2360 62),Z3735,(R Z4985 u96 96)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5142 u20 20) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u65 Z1689 65),Z7139,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2665 u113 113) u123 123),(R (R (R Z4135 u20 20) u84 84) u93 93)⟩,⟨⟨(R u1 Z389 1),(R (R Z5435 u91 91) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1863,Z7459,Z1863,Z1863⟩,(R u62 (R u57 Z2971 57) 62),Z4518⟩,⟨⟨(R u71 Z740 71),(R Z5735 u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z2067,Z7779,Z2067,Z2067⟩,Z3470,(R (R Z4886 u76 76) u120 120)⟩,⟨⟨(R u7 Z1149 7),Z6929,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2401,Z3823,Z5021⟩⟩,⟨⟨⟨Z270,(R (R Z5170 u20 20) u84 84),Z270,Z270⟩,⟨Z1750,(R (R Z7223 u44 44) u108 108),Z1750,Z1750⟩,(R (R Z2714 u84 84) u120 120),(R (R Z4166 u20 20) u84 84)⟩,⟨⟨Z512,(R (R Z5510 u93 93) u96 96),Z512,Z512⟩,⟨Z1937,(R (R Z7535 u44 44) u108 108),Z1937,Z1937⟩,(R (R (R Z3118 u108 108) u122 122) u123 123),(R Z4611 u120 120)⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z6333 u44 44) u108 108),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R Z2162 u44 44),(R (R Z7814 u44 44) u108 108),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3575,(R Z4924 u96 96)⟩,⟨⟨(R Z1203 u20 20),Z6975,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R Z2452 u127 127),Z3863,(R (R Z5064 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1470 u25 25) u61 61),Z7021,(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,Z2560,Z3939⟩,⟨⟨(R u71 Z325 71),Z5248,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1792,Z7325,Z1792,Z1792⟩,(R u126 Z2815 126),(R (R Z4319 u91 91) u96 96)⟩,⟨⟨Z654,(R Z5589 u96 96),Z654,Z654⟩,⟨Z1975,(R (R Z7663 u44 44) u108 108),Z1975,Z1975⟩,Z3326,(R (R (R Z4756 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R (R Z967 u81 81) u84 84) u91 91),(R (R Z6852 u44 44) u108 108),(R (R (R Z967 u81 81) u84 84) u91 91),(R (R (R Z967 u81 81) u84 84) u91 91)⟩,(R Z2320 u61 61),Z3675,(R Z4970 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5127 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R (R Z1601 u91 91) u93 93) u96 96) u127 127),Z7061,(R (R (R (R Z1601 u91 91) u93 93) u96 96) u127 127),(R (R (R (R Z1601 u91 91) u93 93) u96 96) u127 127)⟩,Z2623,(R Z4014 u76 76)⟩,⟨⟨(R u7 Z343 7),(R (R Z5421 u91 91) u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1825,Z7389,Z1825,Z1825⟩,Z2891,(R Z4399 u93 93)⟩,⟨⟨(R Z702 u94 94),Z5680,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u71 Z2019 71),(R Z7739 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3386,(R (R (R Z4823 u76 76) u93 93) u120 120)⟩,⟨⟨Z1108,(R (R Z6897 u44 44) u108 108),Z1108,Z1108⟩,(R u62 Z2367 62),Z3759,Z4994⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5150 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1712,Z7156,Z1712,Z1712⟩,Z2669,(R (R (R Z4140 u20 20) u84 84) u96 96)⟩,⟨⟨Z453,(R (R Z5441 u91 91) u96 96),Z453,Z453⟩,⟨(R Z1869 u108 108),(R (R Z7479 u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u57 Z3022 57),Z4527⟩,⟨⟨(R u71 Z749 71),Z5790,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z2079 u120 120),Z7789,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3498,(R (R (R Z4907 u20 20) u84 84) u93 93)⟩,⟨⟨(R u71 Z1165 71),Z6939,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u63 Z2411 63),Z3827,Z5031⟩⟩,⟨⟨⟨Z291,(R (R Z5178 u20 20) u84 84),Z291,Z291⟩,⟨Z1755,(R (R Z7261 u44 44) u108 108),Z1755,Z1755⟩,(R u117 Z2755 117),(R (R (R Z4177 u20 20) u84 84) u120 120)⟩,⟨⟨(R (R (R Z540 u73 73) u76 76) u91 91),(R (R Z5514 u93 93) u96 96),(R (R (R Z540 u73 73) u76 76) u91 91),(R (R (R Z540 u73 73) u76 76) u91 91)⟩,⟨Z1949,(R (R Z7561 u44 44) u108 108),Z1949,Z1949⟩,(R u62 Z3191 62),Z4627⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R Z6637 u44 44) u108 108),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R (R (R Z2186 u105 105) u108 108) u122 122),(R (R Z7827 u44 44) u108 108),(R (R (R Z2186 u105 105) u108 108) u122 122),(R (R (R Z2186 u105 105) u108 108) u122 122)⟩,Z3593,Z4929⟩,⟨⟨(R (R Z1231 u84 84) u120 120),Z6981,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2463,Z3873,(R (R Z5068 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18115 ok18115)
