import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s42642 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918820090991050759) (lf 7969759133148945661972) (lf 90117)) (node (lf 128104984289447) (lf 7896017206044386557996) (lf 128104984289447) (lf 128104984289447)) (node (lf 121509793849485) (lf 9150449853951027707962) (lf 121509793849485) (lf 121509793849485)) (node (lf 16108085478) (lf 1130525561388253192) (lf 16108085478) (lf 16108085478))) (node (node (lf 139271) (lf 6862999529118679597084) (lf 7969786164642314584102) (lf 139271)) (node (lf 91882494582086001678942224) (lf 963864884297777196) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106488855) (lf 8855401031261475225664) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130743) (lf 1130531059885998102) (lf 16712130743) (lf 16712130743))) (node (node (lf 729097) (lf 9150548916650155622428) (lf 729097) (lf 729097)) (node (lf 991273) (lf 123157382692916) (lf 991273) (lf 991273)) (node (lf 1843297) (lf 136355548954736) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 1130514568956166192) (lf 3391773) (lf 3391773))) (node (node (lf 11208532131) (lf 8633913988392851816488) (lf 11208532131) (lf 11208532131)) (node (lf 6644392003) (lf 864791190724673590) (lf 6644392003) (lf 6644392003)) (node (lf 57731273498665) (lf 8855491115348650704982) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440987) (lf 7305658325498614562824) (lf 3440987) (lf 3440987)))) (node (node (node (lf 106663500726404) (lf 1008905279020367883) (lf 7969714098252183502870) (lf 106663500726404)) (node (lf 90068884478223274941366282) (lf 819749696892747820) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 963872580879171642) (lf 5302214727) (lf 5302214727)) (node (lf 132507057856689) (lf 1103486371706159116) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1204243) (lf 7527091322972686172188) (lf 8560262124484747264048) (lf 1204243)) (node (lf 3959873587) (lf 1080958476085919788) (lf 3959873587) (lf 3959873587)) (node (lf 9076770979996205891734) (lf 8634112159970596012096) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 958525) (lf 1130494776672829472) (lf 958525) (lf 958525))) (node (node (lf 15944730714125) (lf 9150620974244193681436) (lf 15944730714125) (lf 15944730714125)) (node (lf 1126004372998013082) (lf 8265096207105371308084) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1013431976714698912) (lf 8855473095452583051340) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3522861) (lf 1130517868967493702) (lf 3522861) (lf 3522861))) (node (node (lf 99517413499043) (lf 117659019165736) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747289283) (lf 918834385582129206) (lf 117111747289283) (lf 117111747289283)) (node (lf 136355080093864) (lf 1117021358502264922) (lf 136355080093864) (lf 136355080093864)) (node (lf 3424615) (lf 7969876220142187741192) (lf 3424615) (lf 3424615)))) (node (node (node (lf 11074183301) (lf 128649974726667) (lf 8191264178321450680342) (lf 11074183301)) (node (lf 24741897609229) (lf 7896071249239915102252) (lf 24741897609229) (lf 24741897609229)) (node (lf 16107839692) (lf 112163071557696) (lf 16107839692) (lf 16107839692)) (node (lf 13651122103079349665842) (lf 1130491477332590612) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 117110136283283) (lf 9150422815860589019164) (lf 8781650085962545086532) (lf 117110136283283)) (node (lf 1499191) (lf 819754094939258932) (lf 1499191) (lf 1499191)) (node (lf 136904298930391) (lf 14227816532) (lf 136904298930391) (lf 136904298930391)) (node (lf 3187075) (lf 1130500274499485732) (lf 3187075) (lf 3187075))) (node (node (lf 990879889489084556) (lf 8633850937998068514856) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4228341815) (lf 1053941275965472820) (lf 4228341815) (lf 4228341815)) (node (lf 13134604255219359170596) (lf 1117009263874228308) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3309887) (lf 1130534363252768862) (lf 3309887) (lf 3309887))) (node (node (lf 100616656707747) (lf 954855486690852904) (lf 100616656707747) (lf 100616656707747)) (node (lf 14362927298) (lf 8855401025763917086774) (lf 14362927298) (lf 14362927298)) (node (lf 131407411962027) (lf 1117024657037197412) (lf 131407411962027) (lf 131407411962027)) (node (lf 3506545) (lf 5903651734897633214476) (lf 3506545) (lf 3506545)))) (node (node (node (lf 352267) (lf 8855193845887406506012) (lf 8191246169420499304480) (lf 352267)) (node (lf 3288719403) (lf 131952938975276) (lf 3288719403) (lf 3288719403)) (node (lf 12544308436063486623812) (lf 8633995066380284166208) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 958517) (lf 1130525562193559572) (lf 958517) (lf 958517))) (node (node (lf 14429905047) (lf 10469802012) (lf 14429905047) (lf 14429905047)) (node (lf 8120623157) (lf 9150422829054728552500) (lf 8120623157) (lf 8120623157)) (node (lf 15101305045) (lf 15435874394) (lf 15101305045) (lf 15101305045)) (node (lf 3244301) (lf 1130525563401519142) (lf 3244301) (lf 3244301))) (node (node (lf 6509830173) (lf 9150395800859894513704) (lf 6509830173) (lf 6509830173)) (node (lf 4362575921) (lf 9150639001836842729524) (lf 4362575921) (lf 4362575921)) (node (lf 135805324288167) (lf 117654455795798) (lf 135805324288167) (lf 135805324288167)) (node (lf 3490125) (lf 7010438362724686807048) (lf 3490125) (lf 3490125))) (node (node (lf 2751782921) (lf 1008898682219397160) (lf 2751782921) (lf 2751782921)) (node (lf 13691871426) (lf 8634112154473037873206) (lf 13691871426) (lf 13691871426)) (node (lf 62129856929895) (lf 1103463281693196296) (lf 62129856929895) (lf 62129856929895)) (node (lf 3416479) (lf 6125039689778361270292) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286727) (lf 774711497837576199) (lf 7969930269934786052116) (lf 286727)) (node (lf 128104447385737) (lf 8486313016404165951532) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306155323533) (lf 12482986042) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856913457) (lf 1103463281961631756) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 647215) (lf 7822230220953321111580) (lf 8191246172719034187814) (lf 647215)) (node (lf 132503030833321) (lf 8855401020266358947884) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311441748167) (lf 1053947873035239488) (lf 119311441748167) (lf 119311441748167)) (node (lf 1117028512710705334) (lf 1130494776270176282) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 50031738724379) (lf 1053928081825939484) (lf 50031738724379) (lf 50031738724379)) (node (lf 33539064422427) (lf 131953475846196) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332287299617) (lf 963882476483821644) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326241) (lf 1130534360165761072) (lf 3326241) (lf 3326241))) (node (node (lf 15235080355) (lf 7527136365566029725736) (lf 15235080355) (lf 15235080355)) (node (lf 15235326147) (lf 9150449851752004452406) (lf 15235326147) (lf 15235326147)) (node (lf 66528037642341) (lf 1035951066443415642) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375457) (lf 8560036922513145774088) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630585349) (lf 12214255627) (lf 8191093041535610290198) (lf 4630585349)) (node (lf 129205167038635) (lf 7084387488397454164012) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449731143) (lf 1053944574500356154) (lf 7449731143) (lf 7449731143)) (node (lf 1085498367919587504) (lf 1130512367516958732) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3422773267) (lf 8633895967397272535068) (lf 7969885257028256448574) (lf 3422773267)) (node (lf 3557187621) (lf 9150620983040286703660) (lf 3557187621) (lf 3557187621)) (node (lf 53332287348821) (lf 9150639008433912496192) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007261) (lf 1130511269347491872) (lf 2007261) (lf 2007261))) (node (node (lf 10478020867438799962132) (lf 6641602578033813061672) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4094124077) (lf 8855392017465150701620) (lf 4094124077) (lf 4094124077)) (node (lf 6913040483) (lf 9150666036628746534988) (lf 6913040483) (lf 6913040483)) (node (lf 3309873) (lf 1130517869235929162) (lf 3309873) (lf 3309873))) (node (node (lf 99517413499013) (lf 126455112319016) (lf 99517413499013) (lf 99517413499013)) (node (lf 112163408068740) (lf 8633995060882726027318) (lf 112163408068740) (lf 112163408068740)) (node (lf 61030076801099) (lf 1080987063388242016) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391851) (lf 8560199052099731406856) (lf 3391851) (lf 3391851)))) (node (node (node (lf 188423) (lf 6346436651858344083484) (lf 8781650060673777647638) (lf 188423)) (node (lf 11068316684945203691532) (lf 8486367059599694495788) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 6107603027) (lf 123158187999296) (lf 6107603027) (lf 6107603027)) (node (lf 2007251) (lf 1130496974890811412) (lf 2007251) (lf 2007251))) (node (node (lf 117110136283269) (lf 864776896402423836) (lf 8191327257303536304202) (lf 117110136283269)) (node (lf 34638307581975) (lf 9150404814656219037748) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454570708) (lf 128657088397396) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3252619) (lf 1130514568150859812) (lf 3252619) (lf 3252619))) (node (node (lf 1319063) (lf 6862999535715749363752) (lf 1319063) (lf 1319063)) (node (lf 106115691405495) (lf 8486511179185817124916) (lf 106115691405495) (lf 106115691405495)) (node (lf 61029942616135) (lf 8855446078252865290324) (lf 61029942616135) (lf 61029942616135)) (node (lf 3547567) (lf 7453115184498247565320) (lf 3547567) (lf 3547567))) (node (node (lf 126455112851618) (lf 963862685274521640) (lf 126455112851618) (lf 126455112851618)) (node (lf 126458200121538) (lf 1035927976699183158) (lf 126458200121538) (lf 126458200121538)) (node (lf 9224444023324234498218) (lf 137997837049864) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3506547) (lf 7674539165976971395084) (lf 3506547) (lf 3506547)))) (node (node (node (lf 80999653353768227677749252) (lf 7084324429206577840156) (lf 8191327234213792120864) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 8265060173910305767468) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530389) (lf 954868680159297600) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023543) (lf 1130491477466808342) (lf 2023543) (lf 2023543))) (node (node (lf 188437) (lf 136349911810076) (lf 188437) (lf 188437)) (node (lf 450601) (lf 7896071253637961613364) (lf 450601) (lf 450601)) (node (lf 14832803997) (lf 15033204832) (lf 14832803997) (lf 14832803997)) (node (lf 3211535) (lf 855777395541000234) (lf 3211535) (lf 3211535))) (node (node (lf 10625756967207516209168) (lf 7527091329569755938856) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 106115691323553) (lf 7527109351664846848054) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805726941351) (lf 1117010363385856086) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342673) (lf 8191029983444245594120) (lf 3342673) (lf 3342673))) (node (node (lf 57727649128485) (lf 1053934678895788072) (lf 57727649128485) (lf 57727649128485)) (node (lf 1679437) (lf 9150639002936354357302) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 1130491476527284232) (lf 7584211047) (lf 7584211047)) (node (lf 3539325) (lf 7305631310497920057364) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 548899) (lf 11543085063) (lf 8560262109091584475156) (lf 548899)) (node (lf 1044928033423917192) (lf 6863008545114027376684) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707800064226900869260) (lf 136351925076026) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657386792661942320) (lf 1130488178260787212) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 3288473613) (lf 810733701544968220) (lf 8560226090190170095654) (lf 3288473613)) (node (lf 131953275011240) (lf 1053936877918961708) (lf 131953275011240) (lf 131953275011240)) (node (lf 122610110881943) (lf 8486511185782886891584) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905775456473) (lf 1130511268944838682) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10404369013426299748362) (lf 8486511165991677591580) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 32439015923739) (lf 8265060178308352278580) (lf 32439015923739) (lf 32439015923739)) (node (lf 1585320401054597152) (lf 8855401037858544992332) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3309863) (lf 1130517868430622782) (lf 3309863) (lf 3309863))) (node (node (lf 55528894275619) (lf 8265006128515753967656) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161633475) (lf 12214550582) (lf 14161633475) (lf 14161633475)) (node (lf 13282196226605860044840) (lf 126450683117658) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3514795) (lf 8560081958509419560968) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 105559156588551) (lf 8781442895090918227990) (lf 4630814725)) (node (lf 128655344107691) (lf 837764094731173932) (lf 128655344107691) (lf 128655344107691)) (node (lf 62128917192781) (lf 1053944574500438074) (lf 62128917192781) (lf 62128917192781)) (node (lf 974965) (lf 1130525561656688652) (lf 974965) (lf 974965))) (node (node (lf 14161191059) (lf 7527109337371195686940) (lf 8191327250706466537534) (lf 14161191059)) (node (lf 4094074901) (lf 6863008549512073887796) (lf 4094074901) (lf 4094074901)) (node (lf 6510288983) (lf 13690945612) (lf 6510288983) (lf 6510288983)) (node (lf 7986864191) (lf 1130517866417356832) (lf 7986864191) (lf 7986864191))) (node (node (lf 88521223397525) (lf 94569274638376) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362575901) (lf 963869283015376948) (lf 4362575901) (lf 4362575901)) (node (lf 15504007363) (lf 8486466160781729382484) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 1130534361910591562) (lf 3473717) (lf 3473717))) (node (node (lf 810742502000967812) (lf 7896125290236420390952) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1630279) (lf 954863183272247350) (lf 1630279) (lf 1630279)) (node (lf 1630363545429098538) (lf 8855491120846208843872) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3539307) (lf 8781650052977196253192) (lf 3539307) (lf 3539307)))) (node (node (node (lf 9740061023700435124228) (lf 7084306414808068325404) (lf 8191120068630932701216) (lf 9740061023700435124228)) (node (lf 95119232770189) (lf 112161729380396) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 131954281152576) (lf 14295916739) (lf 14295916739)) (node (lf 2056419) (lf 1103489670777962516) (lf 2056419) (lf 2056419))) (node (node (lf 954862087049461892) (lf 8633941003393546321948) (lf 8781650096957661364312) (lf 954862087049461892)) (node (lf 104465886920854) (lf 7822257255745224917044) (lf 104465886920854) (lf 104465886920854)) (node (lf 52232909905995) (lf 123159664394326) (lf 52232909905995) (lf 52232909905995)) (node (lf 3416479) (lf 1130534359360454692) (lf 3416479) (lf 3416479))) (node (node (lf 1564827) (lf 7822230227550390878248) (lf 1564827) (lf 1564827)) (node (lf 105565935583414) (lf 1035926877187637300) (lf 105565935583414) (lf 105565935583414)) (node (lf 108203214782563847118798918) (lf 1117009263874310228) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211591) (lf 5903624711100845686792) (lf 3211591) (lf 3211591))) (node (node (lf 1384489) (lf 8634040089182418419752) (lf 1384489) (lf 1384489)) (node (lf 58829979623499) (lf 1008906378800791606) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177963) (lf 137999447662624) (lf 16175177963) (lf 16175177963)) (node (lf 3424633) (lf 8560027917512914272268) (lf 3424633) (lf 3424633)))) (node (node (node (lf 112710479093893) (lf 774704903854850076) (lf 8560036937906308562980) (lf 112710479093893)) (node (lf 7449468967) (lf 7896161321232462676012) (lf 7449468967) (lf 7449468967)) (node (lf 121510330671253) (lf 8634031095177303195712) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147447) (lf 1130500273559961622) (lf 8121147447) (lf 8121147447))) (node (node (lf 188425) (lf 954848888949997596) (lf 188425) (lf 188425)) (node (lf 532533) (lf 8486367063997741006900) (lf 532533) (lf 532533)) (node (lf 53332690034775) (lf 15704342628) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326223) (lf 1130514568553513002) (lf 3326223) (lf 3326223))) (node (node (lf 123708011454621) (lf 819747497869492264) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115624206496) (lf 8855274924974350483510) (lf 106115624206496) (lf 106115624206496)) (node (lf 9076870068535266394278) (lf 8855446079352376918102) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473749) (lf 7010483398720960593928) (lf 3473749) (lf 3473749))) (node (node (lf 3288670217) (lf 9150638995239772962856) (lf 3288670217) (lf 3288670217)) (node (lf 44535388872717) (lf 7822284280641524072506) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076833871) (lf 1130500272620437512) (lf 61030076833871) (lf 61030076833871)) (node (lf 3441023) (lf 8560009907512451268628) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1597573) (lf 12080021515) (lf 6272613643467817746454) (lf 1597573)) (node (lf 58827026571307) (lf 7822239236948668891180) (lf 58827026571307) (lf 58827026571307)) (node (lf 5436465227) (lf 7896161328929044070458) (lf 5436465227) (lf 5436465227)) (node (lf 132507192074449) (lf 1130493675819008012) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5435957257) (lf 9150395794262824747036) (lf 8781695105466144456742) (lf 5435957257)) (node (lf 3691421747) (lf 8634085127377715462188) (lf 3691421747) (lf 3691421747)) (node (lf 118211661586583) (lf 1035933474257403968) (lf 118211661586583) (lf 118211661586583)) (node (lf 1121531563521933528) (lf 1130525562596212762) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1286173) (lf 1053928081826021404) (lf 1286173) (lf 1286173)) (node (lf 11584825526706189451290) (lf 8855355988668131672116) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123709890961569) (lf 8634085144969901506636) (lf 123709890961569) (lf 123709890961569)) (node (lf 3309867) (lf 1130534361105285182) (lf 3309867) (lf 3309867))) (node (node (lf 55528894341157) (lf 8855301938875533361192) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042021443) (lf 128655075131446) (lf 55531042021443) (lf 55531042021443)) (node (lf 136905372803241) (lf 1053968763756265562) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457381) (lf 8560145008904202862600) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221568645) (lf 1116998268757737479) (lf 7453367393773962166294) (lf 13221568645)) (node (lf 26941055131685) (lf 9150422824656682041388) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396716473473078771728) (lf 9150620990736868098106) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 974899) (lf 1103464382010146836) (lf 974899) (lf 974899))) (node (node (lf 5704687637) (lf 8264979100320919928860) (lf 7969930296323065118788) (lf 5704687637)) (node (lf 16376045732) (lf 7822239241346715402292) (lf 16376045732) (lf 16376045732)) (node (lf 8120901717) (lf 128656551526476) (lf 8120901717) (lf 8120901717)) (node (lf 210014640652350) (lf 1130531060557086752) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 88521223348365) (lf 774711500924616744) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564735) (lf 9150548929844295155764) (lf 1564735) (lf 1564735)) (node (lf 1053968771877191842) (lf 1008922871206723668) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3440955) (lf 1103503968992739416) (lf 3440955) (lf 3440955))) (node (node (lf 88858040197222780681601030) (lf 9150503887250951602216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027736550504384708614) (lf 963870381855916086) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131407546245291) (lf 1080990361923141732) (lf 131407546245291) (lf 131407546245291)) (node (lf 3408241) (lf 7231799293808627335180) (lf 3408241) (lf 3408241)))) (node (node (node (lf 11275411588) (lf 756690505345335324) (lf 7674728328156437577760) (lf 11275411588)) (node (lf 1062946280693907620) (lf 123156845821996) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 963886882651390098) (lf 918839883140268096) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2007157) (lf 1130514567077117972) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 116558702215196) (lf 5838921751) (lf 5838921751)) (node (lf 1107989974220062870) (lf 837768493448773684) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1558297154224275482) (lf 131955757547606) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178761) (lf 1130511269750145062) (lf 3178761) (lf 3178761))) (node (node (lf 1827007) (lf 810740298614734888) (lf 1827007) (lf 1827007)) (node (lf 35738356260897) (lf 8634112153373526245428) (lf 35738356260897) (lf 35738356260897)) (node (lf 128108608643239) (lf 8855491114249139077204) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342663) (lf 7969660047360073564168) (lf 3342663) (lf 3342663))) (node (node (lf 57727112241189) (lf 92365688356904) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291179273090748661770) (lf 1035927976699265078) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177901) (lf 138001460928574) (lf 16175177901) (lf 16175177901)) (node (lf 3187075) (lf 8781505939988143390732) (lf 3187075) (lf 3187075)))) (node (node (node (lf 112161729912964) (lf 8633850931400998748188) (lf 8191264186018032074788) (lf 112161729912964)) (node (lf 62125695672361) (lf 8486457131592242069548) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002017000365523092) (lf 8265105220901695832128) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986798679) (lf 1130514567211335702) (lf 7986798679) (lf 7986798679))) (node (node (lf 172041) (lf 8634031075386093895708) (lf 172041) (lf 172041)) (node (lf 991285) (lf 112162266251316) (lf 991285) (lf 991285)) (node (lf 6376087639) (lf 131956831289446) (lf 6376087639) (lf 6376087639)) (node (lf 3162395) (lf 1071950177655177258) (lf 3162395) (lf 3162395))) (node (node (lf 2885984291) (lf 102265856147496) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 7822284278442500816950) (lf 5033730115) (lf 5033730115)) (node (lf 9076870067985174806694) (lf 1080981565830103126) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424599) (lf 8781370829800298774536) (lf 3424599) (lf 3424599))) (node (node (lf 97318121824421) (lf 7084360466799689891884) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912724082885) (lf 864793389747929146) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192090855) (lf 1130514566271811592) (lf 132507192090855) (lf 132507192090855)) (node (lf 774704900767711239) (lf 7305649324896429572116) (lf 774704900767711239) (lf 774704900767711239)))))) (node (node (node (node (node (lf 155653) (lf 918820090991050763) (lf 7969786154746709934100) (lf 155653)) (node (lf 128104447402121) (lf 810742496966901804) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306155323589) (lf 112162668904506) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040935654) (lf 1103509461182251016) (lf 16040935654) (lf 16040935654))) (node (node (lf 385041) (lf 7084360458003596869660) (lf 8560081975002093977638) (lf 385041)) (node (lf 91882494649641645491191824) (lf 8265105209906579554348) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232641372183) (lf 9150548936441364922432) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781975) (lf 1130534358420930582) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 1008892084881145884) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 12080414772) (lf 1531963) (lf 1531963)) (node (lf 53332690018385) (lf 954875277229064268) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440925) (lf 1130517867491098672) (lf 3440925) (lf 3440925))) (node (node (lf 11476967587) (lf 8855274917277769089064) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 8486367065097252634678) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642343) (lf 9150639020528540401750) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473755) (lf 7453232278088559411208) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1089541) (lf 1053941275965161483) (lf 8191075027137100775446) (lf 1089541)) (node (lf 90068884532267570048622602) (lf 8633895976193365557292) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989323) (lf 9150548933142830039098) (lf 6375989323) (lf 6375989323)) (node (lf 132507057660081) (lf 1130507969470382092) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1543675923) (lf 819740900128636956) (lf 8781695110963702595632) (lf 1543675923)) (node (lf 92484965266054652776169490) (lf 1116987273641754668) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9076798002144061472918) (lf 8855473088855513284672) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 25502318652) (lf 1130496975696117792) (lf 25502318652) (lf 25502318652))) (node (node (lf 33537051025429) (lf 8855491083462813499420) (lf 33537051025429) (lf 33537051025429)) (node (lf 137451504222362) (lf 954862083760619572) (lf 137451504222362) (lf 137451504222362)) (node (lf 1013431976446263456) (lf 9150621000632472748108) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3178801) (lf 1130525565549002822) (lf 3178801) (lf 3178801))) (node (node (lf 99517413531813) (lf 11275026472) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747289221) (lf 8265060179407863906358) (lf 117111747289221) (lf 117111747289221)) (node (lf 1117024664621465768) (lf 1117024657037197402) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3457383) (lf 8191246156226359771144) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221666949) (lf 136347495645191) (lf 8191327228716233981974) (lf 13221666949)) (node (lf 33538393350181) (lf 864785692495446060) (lf 33538393350181) (lf 33538393350181)) (node (lf 16107962577) (lf 116561118134336) (lf 16107962577) (lf 16107962577)) (node (lf 2023669) (lf 1103472078591655956) (lf 2023669) (lf 2023669))) (node (node (lf 99516339626117) (lf 105563585773596) (lf 8781695121958818873412) (lf 99516339626117)) (node (lf 4228309031) (lf 8486322028001467220020) (lf 4228309031) (lf 4228309031)) (node (lf 136904298930389) (lf 123159530176596) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195139) (lf 1130507971080994852) (lf 3195139) (lf 3195139))) (node (node (lf 990878240020267148) (lf 8855211866882985787432) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228341807) (lf 1080962874132348980) (lf 4228341807) (lf 4228341807)) (node (lf 13134604253569890156580) (lf 1008922871475208276) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3350935) (lf 1071984262515638376) (lf 3350935) (lf 3350935))) (node (node (lf 127005875314855) (lf 8634031081983163662376) (lf 127005875314855) (lf 127005875314855)) (node (lf 15436669122) (lf 9150548930943806783542) (lf 15436669122) (lf 15436669122)) (node (lf 131407411765419) (lf 9150639029324633423974) (lf 131407411765419) (lf 131407411765419)) (node (lf 3359091) (lf 6272586616372495335436) (lf 3359091) (lf 3359091)))) (node (node (node (lf 614411) (lf 9150341751067296202780) (lf 8560181050895361425440) (lf 614411)) (node (lf 3288719399) (lf 136350985551916) (lf 3288719399) (lf 3288719399)) (node (lf 12544308436063486623764) (lf 8855355995265201438784) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2040053) (lf 1103509461987557396) (lf 2040053) (lf 2040053))) (node (node (lf 117659959222418) (lf 126454307012636) (lf 117659959222418) (lf 117659959222418)) (node (lf 4362526761) (lf 105565196386356) (lf 4362526761) (lf 4362526761)) (node (lf 15101305037) (lf 15704342618) (lf 15101305037) (lf 15101305037)) (node (lf 3293453) (lf 1130531060959739942) (lf 3293453) (lf 3293453))) (node (node (lf 53330676293661) (lf 6863008542915004121128) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362575905) (lf 9150666023434607001652) (lf 4362575905) (lf 4362575905)) (node (lf 128108608413863) (lf 1035945568885227606) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178833) (lf 7305586267904576503816) (lf 3178833) (lf 3178833))) (node (node (lf 7046766631) (lf 8634085125178692206632) (lf 7046766631) (lf 7046766631)) (node (lf 15705145547) (lf 8855473083357955145782) (lf 15705145547) (lf 15705145547)) (node (lf 7584211051) (lf 1130484879457419272) (lf 7584211051) (lf 7584211051)) (node (lf 3441021) (lf 6493974571253223391252) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 548875) (lf 774711497837576203) (lf 8191291198819703324692) (lf 548875)) (node (lf 128104984289417) (lf 8633886968994110799916) (lf 128104984289417) (lf 128104984289417)) (node (lf 130305886822541) (lf 12483067962) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856716849) (lf 1130484879725854732) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9961593105863934033926) (lf 7896017197248293535772) (lf 8191264187117543702566) (lf 9961593105863934033926)) (node (lf 132504104607917) (lf 9150548925446248644652) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311441748119) (lf 1080969471202115648) (lf 119311441748119) (lf 119311441748119)) (node (lf 2039929) (lf 1130496975293464602) (lf 2039929) (lf 2039929))) (node (node (lf 10404224881745549475850) (lf 1080949679992815644) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 34638576115755) (lf 136351522422836) (lf 34638576115755) (lf 34638576115755)) (node (lf 1585320401457315920) (lf 8265105227498765598796) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162407) (lf 1130511271360757822) (lf 3162407) (lf 3162407))) (node (node (lf 15235113123) (lf 7822284270745919422504) (lf 15235113123) (lf 15235113123)) (node (lf 13624729795) (lf 112162400469046) (lf 13624729795) (lf 13624729795)) (node (lf 62129454227497) (lf 1053965465221333082) (lf 62129454227497) (lf 62129454227497)) (node (lf 3408225) (lf 8781397851398063046664) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483134469) (lf 864793387331960843) (lf 8191102048734865047574) (lf 2483134469)) (node (lf 129205167022243) (lf 102266124582956) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449862223) (lf 1116994970223067194) (lf 7449862223) (lf 7449862223)) (node (lf 1085498367919390896) (lf 1130514566540247052) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5570256915) (lf 8855256896282189807644) (lf 8781541996272953114686) (lf 5570256915)) (node (lf 3557187605) (lf 8855491092258906521644) (lf 3557187605) (lf 3557187605)) (node (lf 66526426882133) (lf 9150666030031676768320) (lf 66526426882133) (lf 66526426882133)) (node (lf 1941725) (lf 1130512368859136032) (lf 1941725) (lf 1941725))) (node (node (lf 10478020867438799962124) (lf 6715389554328785485864) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4094124061) (lf 9150539922645040398388) (lf 4094124061) (lf 4094124061)) (node (lf 7181475939) (lf 963886874530332756) (lf 7181475939) (lf 7181475939)) (node (lf 3309875) (lf 999910175803162698) (lf 3309875) (lf 3309875))) (node (node (lf 810742502202319010) (lf 128654135607336) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 116561454579844) (lf 9150503894947532996662) (lf 116561454579844) (lf 116561454579844)) (node (lf 61030076604459) (lf 1117015860944076896) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441003) (lf 8191327221019652587528) (lf 3441003) (lf 3441003)))) (node (node (node (lf 319495) (lf 6641584557038233780252) (lf 8781695096670051434518) (lf 319495)) (node (lf 11068316686594672459788) (lf 8633941012189639344172) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 6107619411) (lf 12885721152) (lf 6107619411) (lf 6107619411)) (node (lf 2056439) (lf 1130500273425743892) (lf 2056439) (lf 2056439))) (node (node (lf 810733704834072708) (lf 8265006121918684200988) (lf 8191327260602071187536) (lf 810733704834072708)) (node (lf 105015642742935) (lf 7084387492795500675124) (lf 105015642742935) (lf 105015642742935)) (node (lf 136354006221012) (lf 131955623329876) (lf 136354006221012) (lf 136354006221012)) (node (lf 3293443) (lf 1130517866685792292) (lf 3293443) (lf 3293443))) (node (node (lf 1564833) (lf 7084360464600666636328) (lf 1564833) (lf 1564833)) (node (lf 12953575611) (lf 8634085131775761973300) (lf 12953575611) (lf 12953575611)) (node (lf 61029942616103) (lf 9150593983432754987092) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178821) (lf 7674476113383164837896) (lf 3178821) (lf 3178821))) (node (node (lf 1035927981128999074) (lf 8265105207707556298792) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1663051) (lf 1053942375477100598) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 137998105485324) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3252619) (lf 8191048000041778364428) (lf 3252619) (lf 3252619)))) (node (node (node (lf 81000833945388945089052676) (lf 94568469331996) (lf 8560262115688654241824) (lf 81000833945388945089052676)) (node (lf 4228243499) (lf 918828888695078956) (lf 4228243499) (lf 4228243499)) (node (lf 117112149942421) (lf 8265096213702441074752) (lf 117112149942421) (lf 117112149942421)) (node (lf 991351) (lf 1130493676490096662) (lf 991351) (lf 991351))) (node (node (lf 2214780937) (lf 918820092602056732) (lf 2214780937) (lf 2214780937)) (node (lf 8120623145) (lf 864790090541957172) (lf 8120623145) (lf 8120623145)) (node (lf 14832738461) (lf 128657893703776) (lf 14832738461) (lf 14832738461)) (node (lf 3244303) (lf 1130507971483648042) (lf 3244303) (lf 3244303))) (node (node (lf 12953329821) (lf 7822239234749645635624) (lf 12953329821) (lf 12953329821)) (node (lf 106115624206496) (lf 837769592289312822) (lf 106115624206496) (lf 106115624206496)) (node (lf 131407143297191) (lf 1008923970986836054) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375445) (lf 8559964864919107715080) (lf 3375445) (lf 3375445))) (node (node (lf 2751766537) (lf 1116985074618499112) (lf 2751766537) (lf 2751766537)) (node (lf 44535388921925) (lf 9150666024534118629430) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211023) (lf 1130493675550572552) (lf 7584211023) (lf 7584211023)) (node (lf 3359103) (lf 7674566191972782178324) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543085067) (lf 8781650059574266019860) (lf 77978150488493595035746308)) (node (lf 1044931881915957384) (lf 7084369473998944649260) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8707854109071898132620) (lf 918836584605384762) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657386792259289136) (lf 720652914045222924) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 5435957261) (lf 8486313007608072929308) (lf 8191327237512327004198) (lf 5435957261)) (node (lf 131954281685164) (lf 1080958476085837868) (lf 131954281685164) (lf 131954281685164)) (node (lf 135804250415303) (lf 8634085138372831739968) (lf 135804250415303) (lf 135804250415303)) (node (lf 1121531563521933528) (lf 1130512368456482842) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12550643867) (lf 8634085118581622439964) (lf 12550643867) (lf 12550643867)) (node (lf 11584834534455804051498) (lf 918833286741590068) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 123710025179345) (lf 1008918473160212556) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162411) (lf 1130522266477199422) (lf 3162411) (lf 3162411))) (node (node (lf 29140078370853) (lf 864783494143279144) (lf 29140078370853) (lf 29140078370853)) (node (lf 15235375299) (lf 123157516910646) (lf 15235375299) (lf 15235375299)) (node (lf 136905372803303) (lf 128649974808666) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375461) (lf 8781442887394336833544) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9463472261) (lf 105559156588555) (lf 7969849206241004863510) (lf 9463472261)) (node (lf 1053944578930204834) (lf 8264979109117012951084) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 62128917192721) (lf 1116994970223149114) (lf 62128917192721) (lf 62128917192721)) (node (lf 958547) (lf 1103509461450686476) (lf 958547) (lf 958547))) (node (node (lf 1220629) (lf 7822257242551085383708) (lf 8781623061066245931070) (lf 1220629)) (node (lf 3557072917) (lf 7084369478396991160372) (lf 3557072917) (lf 3557072917)) (node (lf 8120901719) (lf 123158993305676) (lf 8120901719) (lf 8120901719)) (node (lf 7986733119) (lf 1103500666699710496) (lf 7986733119) (lf 7986733119))) (node (node (lf 88521223397517) (lf 7527046293573482151976) (lf 88521223397517) (lf 88521223397517)) (node (lf 4094074925) (lf 8486466143189543338036) (lf 4094074925) (lf 4094074925)) (node (lf 15504007331) (lf 8634040113371674230868) (lf 15504007331) (lf 15504007331)) (node (lf 3522869) (lf 1130525566220091472) (lf 3522869) (lf 3522869))) (node (node (lf 810742502202318980) (lf 918826689000734760) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 56630687883331) (lf 8634031089679745056822) (lf 56630687883331) (lf 56630687883331)) (node (lf 1630363545428901930) (lf 9150639026026098540640) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3211631) (lf 8781695088973470040072) (lf 3211631) (lf 3211631)))) (node (node (node (lf 11275411588) (lf 92369446043676) (lf 8560081971703559094304) (lf 11275411588)) (node (lf 97318390243469) (lf 116559775957036) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 136352327729216) (lf 14295916691) (lf 14295916691)) (node (lf 2056403) (lf 1130511268542185492) (lf 2056403) (lf 2056403))) (node (node (lf 7822230220957683957892) (lf 8855301932278463594524) (lf 8781695132953935151192) (lf 7822230220957683957892)) (node (lf 135252682399910) (lf 7896044232040197341236) (lf 135252682399910) (lf 135252682399910)) (node (lf 52232909840411) (lf 14362116182) (lf 52232909840411) (lf 52232909840411)) (node (lf 3482023) (lf 1130496976098770982) (lf 3482023) (lf 3482023))) (node (node (lf 1826971) (lf 7896017203845363302440) (lf 1826971) (lf 1826971)) (node (lf 1581121) (lf 1053941275965554740) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118798886) (lf 8634112170965712289876) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227975) (lf 7305577260705321746440) (lf 3227975) (lf 3227975))) (node (node (lf 26940786663461) (lf 8855401018067335692328) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829979639883) (lf 8634085132875273601078) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726093) (lf 137999716098084) (lf 15906726093) (lf 15906726093)) (node (lf 3449251) (lf 8191102043237306908684) (lf 3449251) (lf 3449251)))) (node (node (node (lf 112711552966797) (lf 8264916049926136627228) (lf 8560054952304818077732) (lf 112711552966797)) (node (lf 7449600047) (lf 954857685043019820) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834406084) (lf 8855392024062220468288) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 974951) (lf 1130507970141470742) (lf 974951) (lf 974951))) (node (node (lf 729111) (lf 8265096193911231774748) (lf 729111) (lf 729111)) (node (lf 8120705077) (lf 8633941016587685855284) (lf 8120705077) (lf 8120705077)) (node (lf 6510338139) (lf 16107044964) (lf 6510338139) (lf 6510338139)) (node (lf 3227927) (lf 1130517867088445482) (lf 3227927) (lf 3227927))) (node (node (lf 123158188531868) (lf 8633895973994342301736) (lf 123158188531868) (lf 123158188531868)) (node (lf 12953452704) (lf 9150422830154240180278) (lf 12953452704) (lf 12953452704)) (node (lf 8781695141208057757862) (lf 9150593984532266614870) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490133) (lf 7969714090555602108424) (lf 3490133) (lf 3490133))) (node (node (lf 7046832169) (lf 9150666016837537234984) (lf 7046832169) (lf 7046832169)) (node (lf 1495239061920104460) (lf 7896071256936496496698) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7449960527) (lf 1130507969201946632) (lf 7449960527) (lf 7449960527)) (node (lf 3473791) (lf 8781370836397368541204) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1335443) (lf 918833285130780679) (lf 7010483406417541988374) (lf 1335443)) (node (lf 58827831877675) (lf 7896026213243641315372) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465223) (lf 954865382295502906) (lf 5436465223) (lf 5436465223)) (node (lf 132507192074417) (lf 1130494775330652172) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3288604689) (lf 6863008536317934354460) (lf 8560081977201117233194) (lf 3288604689)) (node (lf 3959857203) (lf 8855446056262632734764) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571270) (lf 1053947873035321408) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905574121688) (lf 1130531060154433562) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 18143888236565) (lf 1080949679992897564) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911211163) (lf 9150503893848021368884) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709622460577) (lf 9150593979034708475980) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375405) (lf 1130525565414785092) (lf 3375405) (lf 3375405))) (node (node (lf 55528894275589) (lf 9150449844055423057960) (lf 55528894275589) (lf 55528894275589)) (node (lf 55531042086981) (lf 131953610063926) (lf 55531042086981) (lf 55531042086981)) (node (lf 136355549880550) (lf 1080990361923141722) (lf 136355549880550) (lf 136355549880550)) (node (lf 3506533) (lf 8781505937789120135176) (lf 3506533) (lf 3506533)))) (node (node (node (lf 10000375941) (lf 1116998268757737483) (lf 7674728322658879438870) (lf 10000375941)) (node (lf 33538393350187) (lf 105564659515436) (lf 33538393350187) (lf 33538393350187)) (node (lf 132506252353741) (lf 8855491099955487916090) (lf 132506252353741) (lf 132506252353741)) (node (lf 811091) (lf 1130485979774369812) (lf 811091) (lf 811091))) (node (node (lf 46732801187861) (lf 8486340029205837201436) (lf 8191291225207982391364) (lf 46732801187861)) (node (lf 16376045716) (lf 7896026217641687826484) (lf 16376045716) (lf 16376045716)) (node (lf 8120967257) (lf 131955086458956) (lf 8120967257) (lf 8120967257)) (node (lf 210014640521278) (lf 1130534359092019232) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 121506840682645) (lf 8264916056523206393896) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738356244535) (lf 1008905279020679220) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731139264581) (lf 116554944168020) (lf 57731139264581) (lf 57731139264581)) (node (lf 3506491) (lf 1130531064315183192) (lf 3506491) (lf 3506491))) (node (node (lf 88859811084653856798556166) (lf 7896161319033439420456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736550504854511622) (lf 8265105215404137693238) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 130307900334283) (lf 1117019159478976612) (lf 130307900334283) (lf 130307900334283)) (node (lf 3441009) (lf 7453160222693544607756) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1376393) (lf 8264898035527627112476) (lf 7969876233336327274528) (lf 1376393)) (node (lf 1062946280693907596) (lf 11543543852) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1744981) (lf 8265060184905422045248) (lf 1744981) (lf 1744981)) (node (lf 991349) (lf 1103500665894404116) (lf 991349) (lf 991349))) (node (node (lf 10256777044238822162438) (lf 117658213859356) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362526773) (lf 8486340042399976734772) (lf 4362526773) (lf 4362526773)) (node (lf 1558297154224209946) (lf 136353804124246) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227913) (lf 1130512369261789222) (lf 3227913) (lf 3227913))) (node (node (lf 999903581619568790) (lf 8486313014205142695976) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 4362592305) (lf 8855473082258443518004) (lf 4362592305) (lf 4362592305)) (node (lf 135805726957799) (lf 9150639019429028773972) (lf 135805726957799) (lf 135805726957799)) (node (lf 3195211) (lf 8191020976244990836744) (lf 3195211) (lf 3195211))) (node (node (lf 3288670247) (lf 1053934678895706152) (lf 3288670247) (lf 3288670247)) (node (lf 99740291233317385855918090) (lf 1053942375477182518) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906480301) (lf 138003608412254) (lf 15906480301) (lf 15906480301)) (node (lf 3219847) (lf 8781695091172493295628) (lf 3219847) (lf 3219847)))) (node (node (node (lf 112161730035853) (lf 8855211860285916020764) (lf 8781650068370359042084) (lf 112161730035853)) (node (lf 62126769446957) (lf 8634031084182186917932) (lf 62126769446957) (lf 62126769446957)) (node (lf 9003002018649834291348) (lf 963875880085143616) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986667575) (lf 1103496267982045206) (lf 7986667575) (lf 7986667575))) (node (node (lf 729109) (lf 8855392004271011168284) (lf 729109) (lf 729109)) (node (lf 532521) (lf 116560312827956) (lf 532521) (lf 532521)) (node (lf 6376087631) (lf 136354877866086) (lf 6376087631) (lf 6376087631)) (node (lf 3195163) (lf 1130534359763107882) (lf 3195163) (lf 3195163))) (node (node (lf 2886000675) (lf 7822257249148155150376) (lf 2886000675) (lf 2886000675)) (node (lf 5570601027) (lf 7896071254737473241142) (lf 5570601027) (lf 5570601027)) (node (lf 1908841) (lf 1117010363385938006) (lf 1908841) (lf 1908841)) (node (lf 3490135) (lf 8191093033839028895752) (lf 3490135) (lf 3490135))) (node (node (lf 92919941079177) (lf 98967589650476) (lf 92919941079177) (lf 92919941079177)) (node (lf 121510062301387) (lf 8486367067296275890234) (lf 121510062301387) (lf 121510062301387)) (node (lf 131957436268774) (lf 1103496267042521096) (lf 131957436268774) (lf 131957436268774)) (node (lf 774704900767711243) (lf 7674584206371291693076) (lf 774704900767711243) (lf 774704900767711243)))))) (node (node (node (node (node (lf 286725) (lf 1053928081825431559) (lf 8781442893991406600212) (lf 286725)) (node (lf 97318121808009) (lf 8264952087519248678956) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912724033677) (lf 116560715481146) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974385) (lf 1130531058946473992) (lf 1974385) (lf 1974385))) (node (node (lf 647185) (lf 98966515908636) (lf 8191210143922015158310) (lf 647185)) (node (lf 91882494649641645491159056) (lf 8486466138791496826924) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 103367511432038939215151126) (lf 1008911876090445888) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 1130491477735243802) (lf 16577781943) (lf 16577781943))) (node (node (lf 32437539397651) (lf 85768618590236) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638710399019) (lf 126455917625396) (lf 34638710399019) (lf 34638710399019)) (node (lf 53332690018337) (lf 954875277900152908) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490077) (lf 1130525564072607792) (lf 3490077) (lf 3490077))) (node (node (lf 15235063971) (lf 9150422822457658785832) (lf 15235063971) (lf 15235063971)) (node (lf 13624713411) (lf 8633941017687197483062) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243881) (lf 9150666042126304673878) (lf 62129454243881) (lf 62129454243881)) (node (lf 3490139) (lf 7969741112153366380552) (lf 3490139) (lf 3490139)))) (node (node (node (lf 872488965) (lf 864791188308672523) (lf 8560009908611962896406) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 8855256905078282829868) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 1008908577555562554) (lf 7449731147) (lf 7449731147)) (node (lf 132506789224625) (lf 1103489670241091596) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1812111379) (lf 819740900799725596) (lf 7969876249829001691198) (lf 1812111379)) (node (lf 1482805) (lf 8634112148975479734316) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 9150620994035402981440) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056429) (lf 1130500274231050272) (lf 2056429) (lf 2056429))) (node (node (lf 18143888187405) (lf 9150638988642703196188) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362575931) (lf 8486457135990288580660) (lf 4362575931) (lf 4362575931)) (node (lf 1013430876934635680) (lf 8855491109851092566092) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3211569) (lf 1130531063107223622) (lf 3211569) (lf 3211569))) (node (node (lf 95119098552453) (lf 123156577386536) (lf 95119098552453) (lf 95119098552453)) (node (lf 116561924366530) (lf 918834386253217846) (lf 116561924366530) (lf 116561924366530)) (node (lf 136355549880488) (lf 1035951066443448416) (lf 136355549880488) (lf 136355549880488)) (node (lf 3228009) (lf 8781541966586139164680) (lf 3228009) (lf 3228009)))) (node (node (node (lf 13221798021) (lf 1053965465221333003) (lf 8560262110191096102934) (lf 13221798021)) (node (lf 26941055082509) (lf 8265006130714777223212) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 117660629778496) (lf 1728595) (lf 1728595)) (node (lf 2056437) (lf 1130493676355878932) (lf 2056437) (lf 2056437))) (node (node (lf 117108525670533) (lf 7822284264148849655836) (lf 8191327255104513048646) (lf 117108525670533)) (node (lf 4228309015) (lf 8633895980591412068404) (lf 4228309015) (lf 4228309015)) (node (lf 1117015867454570708) (lf 14227898452) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3219847) (lf 1130511269615927332) (lf 3219847) (lf 3219847))) (node (node (lf 990879889489035404) (lf 9150359772062875484200) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4228309039) (lf 1116991671688183860) (lf 4228309039) (lf 4228309039)) (node (lf 13134604255219358924836) (lf 8486511196778003169364) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3408193) (lf 1130534363923857512) (lf 3408193) (lf 3408193))) (node (node (lf 127005875298467) (lf 8855392010868080934952) (lf 127005875298467) (lf 127005875298467)) (node (lf 126458200121538) (lf 1008906378532306998) (lf 126458200121538) (lf 126458200121538)) (node (lf 129207851638955) (lf 9150666050922397696102) (lf 129207851638955) (lf 129207851638955)) (node (lf 3391859) (lf 6493947545257412608012) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1155085) (lf 6641602571436743295004) (lf 8560199065293870940192) (lf 1155085)) (node (lf 4228259887) (lf 7822338316140471222316) (lf 4228259887) (lf 4228259887)) (node (lf 12544308434414017740820) (lf 9150503900445091135552) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007253) (lf 1130534358286712852) (lf 2007253) (lf 2007253))) (node (node (lf 2214780949) (lf 128653330300956) (lf 2214780949) (lf 2214780949)) (node (lf 532535) (lf 7527136372163099492404) (lf 532535) (lf 532535)) (node (lf 15101304989) (lf 16107044954) (lf 15101304989) (lf 15101304989)) (node (lf 3326221) (lf 1130534359494672422) (lf 3326221) (lf 3326221))) (node (node (lf 6509830161) (lf 7084369471799921393704) (lf 6509830161) (lf 6509830161)) (node (lf 4362477601) (lf 7084387493895012302902) (lf 4362477601) (lf 4362477601)) (node (lf 127008828350631) (lf 1053959967663145046) (lf 127008828350631) (lf 127008828350631)) (node (lf 3211601) (lf 7453160220494521352200) (lf 3211601) (lf 3211601))) (node (node (lf 57727112241161) (lf 8855446054063609479208) (lf 57727112241161) (lf 57727112241161)) (node (lf 128656552321218) (lf 9150620988537844842550) (lf 128656552321218) (lf 128656552321218)) (node (lf 62129856929871) (lf 1130485978969063432) (lf 62129856929871) (lf 62129856929871)) (node (lf 3473789) (lf 7010483405318030360596) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 286739) (lf 837764092583575559) (lf 8781587009179482718228) (lf 286739)) (node (lf 792726454291169416) (lf 8855247897879028072492) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8707854109071898132676) (lf 128655343566906) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657386792662138960) (lf 1130485979237498892) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1140957193) (lf 810733700873879580) (lf 8560199068592405823526) (lf 1140957193)) (node (lf 132504104607913) (lf 1008900880974168108) (lf 132504104607913) (lf 132504104607913)) (node (lf 122610110881991) (lf 1116998268757950528) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121032793) (lf 1130500273828397082) (lf 8121032793) (lf 8121032793))) (node (node (lf 10404368996933625331722) (lf 1116978477548650524) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 34638576115739) (lf 7822338320538517733428) (lf 34638576115739) (lf 34638576115739)) (node (lf 1585320401457315872) (lf 963882477154910284) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211559) (lf 1130512370872401982) (lf 3211559) (lf 3211559))) (node (node (lf 1017906985415508131) (lf 7896071247040891846696) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 14161600707) (lf 116560447045686) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738601) (lf 1080987063388209242) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440993) (lf 8560054936911655288840) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630618117) (lf 1008908577555300359) (lf 8781397859094644441110) (lf 4630618117)) (node (lf 102266125508770) (lf 7527109346167288709164) (lf 102266125508770) (lf 102266125508770)) (node (lf 1712209) (lf 8634085135074296856634) (lf 1712209) (lf 1712209)) (node (lf 1085498367650955440) (lf 1130517865075179532) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10134659219) (lf 7084387479601361141788) (lf 7969930293024530235454) (lf 10134659219)) (node (lf 33538661834789) (lf 9150638997438796218412) (lf 33538661834789) (lf 33538661834789)) (node (lf 5973401685) (lf 116561923440716) (lf 5973401685) (lf 5973401685)) (node (lf 137455329968348) (lf 1130514567882424352) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 10478020865789331144716) (lf 6862963506918730334248) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575925) (lf 963869282344288308) (lf 4362575925) (lf 4362575925)) (node (lf 7181492323) (lf 8265105231896812109908) (lf 7181492323) (lf 7181492323)) (node (lf 3391797) (lf 1130525565817438282) (lf 3391797) (lf 3391797))) (node (node (lf 774711505958748292) (lf 131952670539816) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 954875284410613892) (lf 954863182601158710) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 58830516477995) (lf 8855473106447699329120) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457387) (lf 8560262102494514708488) (lf 3457387) (lf 3457387)))) (node (node (node (lf 581639) (lf 6715371533333206204444) (lf 8191120065332397817882) (lf 581639)) (node (lf 97318390292645) (lf 8855301941074556616748) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839151123) (lf 126456722931776) (lf 5839151123) (lf 5839151123)) (node (lf 2023651) (lf 1103486372243030036) (lf 2023651) (lf 2023651))) (node (node (lf 954848892909928580) (lf 864776897073512476) (lf 8781695128555888640080) (lf 954848892909928580)) (node (lf 135802505322663) (lf 102266661453876) (lf 135802505322663) (lf 135802505322663)) (node (lf 136354476007638) (lf 136353669906516) (lf 136354476007638) (lf 136354476007638)) (node (lf 3318163) (lf 1130525563267301412) (lf 3318163) (lf 3318163))) (node (node (lf 1826977) (lf 98967321215016) (lf 1826977) (lf 1826977)) (node (lf 12953575607) (lf 8855446060660679245876) (lf 12953575607) (lf 12953575607)) (node (lf 57731273252903) (lf 1053958868151599188) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227973) (lf 5534689829625983565832) (lf 3227973) (lf 3227973))) (node (node (lf 126456052383911) (lf 963862685945610280) (lf 126456052383911) (lf 126456052383911)) (node (lf 50033081294923) (lf 1080963973643976758) (lf 50033081294923) (lf 50033081294923)) (node (lf 9224435015574619766954) (lf 137998776573974) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3375481) (lf 8559982881516640485388) (lf 3375481) (lf 3375481)))) (node (node (node (lf 81000834017446539126980612) (lf 7527046286976412385308) (lf 8781650066171335786528) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 8633995055385167888428) (lf 7449468971) (lf 7449468971)) (node (lf 121510599237781) (lf 954868680830386240) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121147495) (lf 1130494776001740822) (lf 8121147495) (lf 8121147495))) (node (node (lf 270359) (lf 8633995046589074866204) (lf 270359) (lf 270359)) (node (lf 991287) (lf 8265006135112823734324) (lf 991287) (lf 991287)) (node (lf 1008927826794610844) (lf 136354475212896) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3260687) (lf 1130511270018580522) (lf 3260687) (lf 3260687))) (node (node (lf 15100813469) (lf 819747497198403624) (lf 15100813469) (lf 15100813469)) (node (lf 12953567408) (lf 8486340043499488362550) (lf 12953567408) (lf 12953567408)) (node (lf 135805189808295) (lf 8486511197877514797142) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391829) (lf 8781325793804024987656) (lf 3391829) (lf 3391829))) (node (node (lf 7046766629) (lf 9150620980841263448104) (lf 7046766629) (lf 7046766629)) (node (lf 44535388921869) (lf 105565599039546) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584210991) (lf 1130494775062216712) (lf 7584210991) (lf 7584210991)) (node (lf 3383707) (lf 7969714097152671875092) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 837768490630152199) (lf 8781343815899115896854) (lf 1204357)) (node (lf 1044931881915941000) (lf 100067101294636) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8707854107422429315212) (lf 8486421110491804434490) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192107241) (lf 1130491476795719692) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2214731785) (lf 8633886960198017777692) (lf 8560262118987189125158) (lf 2214731785)) (node (lf 131954281685160) (lf 1116987273641672748) (lf 131954281685160) (lf 131954281685160)) (node (lf 119311441649815) (lf 8855446067257749012544) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905708437736) (lf 1130514567479771162) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 102814874558611) (lf 8855446047466539712540) (lf 102814874558611) (lf 102814874558611)) (node (lf 11584834534455804051482) (lf 8486421107193269551156) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123710025179297) (lf 1080976068271882316) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195179) (lf 1130525565012131902) (lf 3195179) (lf 3195179))) (node (node (lf 55528357437477) (lf 8486367057400671240232) (lf 55528357437477) (lf 55528357437477)) (node (lf 8338874188302428700867) (lf 12214632502) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132506789404841) (lf 131948912345178) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391845) (lf 7969849198544423469064) (lf 3391845) (lf 3391845)))) (node (node (node (lf 10000343173) (lf 1053947873035026439) (lf 8191210135125922136086) (lf 10000343173)) (node (lf 128655344099490) (lf 837764095402262572) (lf 128655344099490) (lf 128655344099490)) (node (lf 12396644407632502292496) (lf 8634112156672061128762) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974947) (lf 1103512759985618956) (lf 974947) (lf 974947))) (node (node (lf 3557007381) (lf 7896044218846057807900) (lf 8781650082664010203198) (lf 3557007381)) (node (lf 33538661720085) (lf 100067638165556) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769429) (lf 13691027532) (lf 66526963769429) (lf 66526963769429)) (node (lf 7449862207) (lf 1103503965234642976) (lf 7449862207) (lf 7449862207))) (node (node (lf 86322065875085) (lf 7822194198753371848744) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094074909) (lf 8634040095779488186420) (lf 4094074909) (lf 4094074909)) (node (lf 15772442819) (lf 8855401042256591503444) (lf 15772442819) (lf 15772442819)) (node (lf 3359035) (lf 1130531063778312272) (lf 3359035) (lf 3359035))) (node (node (lf 1368103) (lf 8265060171711282511912) (lf 1368103) (lf 1368103)) (node (lf 12027664488512300269574) (lf 8855392018564662329398) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1630361895557480490) (lf 9150666047623862812768) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3285391) (lf 5682263784414951669772) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122436) (lf 7527028272577902870556) (lf 8191210140623480274976) (lf 1122436)) (node (lf 130304007577765) (lf 117659287601196) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134467) (lf 7822338327135587500096) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 1103490770289606676) (lf 1859795) (lf 1859795))) (node (node (lf 954862087519248516) (lf 9150449837458353291292) (lf 8781695136252470034526) (lf 954862087519248516)) (node (lf 135252682399894) (lf 837768492777685044) (lf 135252682399894) (lf 135252682399894)) (node (lf 50033349713947) (lf 126458199326806) (lf 50033349713947) (lf 50033349713947)) (node (lf 3514795) (lf 1130500274633703462) (lf 3514795) (lf 3514795))) (node (node (lf 1564823) (lf 810740297943646248) (lf 1564823) (lf 1564823)) (node (lf 4362592317) (lf 1080962874132430900) (lf 4362592317) (lf 4362592317)) (node (lf 131407277777123) (lf 8855473099850629562452) (lf 131407277777123) (lf 131407277777123)) (node (lf 3260743) (lf 7453151213295266594824) (lf 3260743) (lf 3260743))) (node (node (lf 2751782949) (lf 9150548923247225389096) (lf 2751782949) (lf 2751782949)) (node (lf 58829979607107) (lf 8855446061760190873654) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906726061) (lf 138000118751274) (lf 15906726061) (lf 15906726061)) (node (lf 3473785) (lf 8560054939110678544396) (lf 3473785) (lf 3473785)))) (node (node (node (lf 94568470126724) (lf 774704904525938716) (lf 8560081973902582349860) (lf 94568470126724)) (node (lf 1450033) (lf 8265096202707324796972) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406036) (lf 9150539929242110165056) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 974935) (lf 1130511268676403222) (lf 974935) (lf 974935))) (node (node (lf 2214764553) (lf 954848889621086236) (lf 2214764553) (lf 2214764553)) (node (lf 434217) (lf 8855301945472603127860) (lf 434217) (lf 434217)) (node (lf 6510338135) (lf 16643981412) (lf 6510338135) (lf 6510338135)) (node (lf 3277079) (lf 1130525563669954602) (lf 3277079) (lf 3277079))) (node (node (lf 1335331) (lf 9150404808059149271080) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 105565330604086) (lf 1597507) (lf 1597507)) (node (lf 9076843046387410583718) (lf 1035945568885309526) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359063) (lf 8191075019440519381000) (lf 3359063) (lf 3359063))) (node (node (lf 57727649128457) (lf 6715425585324827770924) (lf 57727649128457) (lf 57727649128457)) (node (lf 1495237412451287052) (lf 864793389076840506) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7449960495) (lf 1130511267736879112) (lf 7449960495) (lf 7449960495)) (node (lf 3506559) (lf 6493992585651732906004) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1597587) (lf 918833285130780683) (lf 7305631311597431685142) (lf 1597587)) (node (lf 58827831894059) (lf 819749696221659180) (lf 58827831894059) (lf 58827831894059)) (node (lf 6376005711) (lf 8486457139288823463994) (lf 6376005711) (lf 6376005711)) (node (lf 132507191877809) (lf 1130496974353940492) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5436088337) (lf 7084369465202851627036) (lf 8781505956480817807402) (lf 5436088337)) (node (lf 3557187619) (lf 9150593961442522431532) (lf 3557187619) (lf 3557187619)) (node (lf 8191327264458147414166) (lf 1080969471202197568) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056427) (lf 1130534358689366042) (lf 2056427) (lf 2056427))) (node (node (lf 18143888236557) (lf 1116978477548732444) (lf 18143888236557) (lf 18143888236557)) (node (lf 137451705688234) (lf 7896161325630509187124) (lf 137451705688234) (lf 137451705688234)) (node (lf 1013431976714764496) (lf 1117004865827799116) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3391789) (lf 1130534361507938372) (lf 3391789) (lf 3391789))) (node (node (lf 95119098552483) (lf 112161460944936) (lf 95119098552483) (lf 95119098552483)) (node (lf 55531042021381) (lf 136351656640566) (lf 55531042021381) (lf 55531042021381)) (node (lf 1117024664621465768) (lf 1117019159478976602) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3539301) (lf 7453367386077380771848) (lf 3539301) (lf 3539301)))) (node (node (node (lf 11074117765) (lf 1053958868151468043) (lf 8781532967083465801750) (lf 11074117765)) (node (lf 26941055131661) (lf 7527136367765052981292) (lf 26941055131661) (lf 26941055131661)) (node (lf 131956429430988) (lf 9150639005135377612858) (lf 131956429430988) (lf 131956429430988)) (node (lf 811059) (lf 1130488178797658132) (lf 811059) (lf 811059))) (node (node (lf 99516339626131) (lf 8633913981795782049820) (lf 8191327254005001420868) (lf 99516339626131)) (node (lf 134152566636692) (lf 819754094268170292) (lf 134152566636692) (lf 134152566636692)) (node (lf 123709622509781) (lf 136353133035596) (lf 123709622509781) (lf 123709622509781)) (node (lf 210014103650366) (lf 1130494776941264932) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 121506840682637) (lf 774711501595705384) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362592315) (lf 98962758123572) (lf 4362592315) (lf 4362592315)) (node (lf 57731139018789) (lf 1053958868151517268) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244351) (lf 1130531064717836382) (lf 3244351) (lf 3244351))) (node (node (lf 88859811120685952419553286) (lf 954855486019764264) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217821735768159698950) (lf 963870382527004726) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307900334251) (lf 1080992560946430052) (lf 130307900334251) (lf 130307900334251)) (node (lf 3457393) (lf 7674521151578461880332) (lf 3457393) (lf 3457393)))) (node (node (node (lf 106507) (lf 756690506016423964) (lf 8191237162221244547104) (lf 106507)) (node (lf 1062944631225090188) (lf 126455380754476) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 46734814781461) (lf 918839883811356736) (lf 46734814781461) (lf 46734814781461)) (node (lf 958565) (lf 1130522263658627092) (lf 958565) (lf 958565))) (node (node (lf 12282159251) (lf 10469720092) (lf 12282159251) (lf 12282159251)) (node (lf 3691421737) (lf 8633913994989921583156) (lf 3691421737) (lf 3691421737)) (node (lf 1558295504352788506) (lf 15033172058) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178765) (lf 1130514568285077542) (lf 3178765) (lf 3178765))) (node (node (lf 1318945) (lf 8633886966795087544360) (lf 1318945) (lf 1318945)) (node (lf 4362592289) (lf 9150620987438333214772) (lf 4362592289) (lf 4362592289)) (node (lf 131407277777095) (lf 9150666041026793046100) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391821) (lf 5903633718300100444168) (lf 3391821) (lf 3391821))) (node (node (lf 26940786663433) (lf 1080956277062582312) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233317385788735498) (lf 1080963973644058678) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080994218401956012) (lf 1103458883646619656) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3375485) (lf 5903633724897170210836) (lf 3375485) (lf 3375485)))) (node (node (node (lf 918828892453707908) (lf 9150359765465805717532) (lf 8191120071929467584550) (lf 918828892453707908)) (node (lf 62126769446953) (lf 8855392013067104190508) (lf 62126769446953) (lf 62126769446953)) (node (lf 1761367) (lf 8486466149786613104704) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 1130517865746268182) (lf 16712130791) (lf 16712130791))) (node (node (lf 270345) (lf 9150539909450900865052) (lf 270345) (lf 270345)) (node (lf 8120705065) (lf 117659824472116) (lf 8120705065) (lf 8120705065)) (node (lf 15101321431) (lf 131957099724906) (lf 15101321431) (lf 15101321431)) (node (lf 3293467) (lf 1130507971886301232) (lf 3293467) (lf 3293467))) (node (node (lf 3422904355) (lf 7896044225443127574568) (lf 3422904355) (lf 3422904355)) (node (lf 5033746499) (lf 864791190053584950) (lf 5033746499) (lf 5033746499)) (node (lf 62129454243941) (lf 8634112172065223917654) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359067) (lf 6272640657369000624136) (lf 3359067) (lf 3359067))) (node (node (lf 128104447402149) (lf 7527082324569524437036) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724082829) (lf 8633941019886220738618) (lf 114912724082829) (lf 114912724082829)) (node (lf 131957436268774) (lf 1130517864806744072) (lf 131957436268774) (lf 131957436268774)) (node (lf 810733698323546119) (lf 8191093040436098662420) (lf 810733698323546119) (lf 810733698323546119)))))) (node (node (node (node (node (lf 548869) (lf 1053928081825431563) (lf 7969876226739257507860) (lf 548869)) (node (lf 128104984289445) (lf 810742497637990444) (lf 128104984289445) (lf 128104984289445)) (node (lf 121510062301325) (lf 117660227125306) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856913489) (lf 1130534357481406472) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 647179) (lf 7527082315773431414812) (lf 8191237165519779430438) (lf 647179)) (node (lf 106114751766697) (lf 8634040091381441675308) (lf 106114751766697) (lf 106114751766697)) (node (lf 122610110882003) (lf 105559827890240) (lf 122610110882003) (lf 122610110882003)) (node (lf 16577650871) (lf 1130493676758532122) (lf 16577650871) (lf 16577650871))) (node (node (lf 50029725442067) (lf 1035913683048022044) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638710399003) (lf 128654940913716) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332689952801) (lf 9150539935839179931724) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522845) (lf 1130531061630828592) (lf 3522845) (lf 3522845))) (node (node (lf 11476983971) (lf 105564391079976) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 8855301946572114755638) (lf 14161584323) (lf 14161584323)) (node (lf 66527500754985) (lf 123152013983834) (lf 66527500754985) (lf 66527500754985)) (node (lf 3318163) (lf 8191102041038283653128) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 12214255623) (lf 8781370837496880168982) (lf 2483101701)) (node (lf 102815948431523) (lf 9150404810258172526636) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989319) (lf 1035930175722438714) (lf 6375989319) (lf 6375989319)) (node (lf 1085498367919587536) (lf 1130511268005314572) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1812127763) (lf 8486322014807327686684) (lf 8781532989073698357310) (lf 1812127763)) (node (lf 4094074931) (lf 8855473077860397006892) (lf 4094074931) (lf 4094074931)) (node (lf 1777753) (lf 8855491103254022799424) (lf 1777753) (lf 1777753)) (node (lf 2056413) (lf 1130507970812559392) (lf 2056413) (lf 2056413))) (node (node (lf 33537319477269) (lf 9150666010240467468316) (lf 33537319477269) (lf 33537319477269)) (node (lf 4094124085) (lf 8634031088580233429044) (lf 4094124085) (lf 4094124085)) (node (lf 1859683) (lf 9150639015030982262860) (lf 1859683) (lf 1859683)) (node (lf 3244337) (lf 1130534361642156102) (lf 3244337) (lf 3244337))) (node (node (lf 99517145063557) (lf 11275108392) (lf 99517145063557) (lf 99517145063557)) (node (lf 954875284410613892) (lf 8486421108292781178934) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1925227) (lf 1053965465221365856) (lf 1925227) (lf 1925227)) (node (lf 3359083) (lf 7674755336560062316552) (lf 3359083) (lf 3359083)))) (node (node (node (lf 73735) (lf 1117021358502264843) (lf 8781623039076013375510) (lf 73735)) (node (lf 11068316686594672508964) (lf 864785693166534700) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 5839167571) (lf 12885639232) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 1103473178103300116) (lf 2007267) (lf 2007267))) (node (node (lf 117110136348821) (lf 7896071240443822080028) (lf 8781695123058330501190) (lf 117110136348821)) (node (lf 3691307031) (lf 8855256909476329340980) (lf 3691307031) (lf 3691307031)) (node (lf 123159866687700) (lf 126458065109076) (lf 123159866687700) (lf 123159866687700)) (node (lf 3227907) (lf 1130512369127571492) (lf 3227907) (lf 3227907))) (node (node (lf 1319067) (lf 6715425583125804515368) (lf 1319067) (lf 1319067)) (node (lf 11732417495893935570990) (lf 1008905279289163828) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1892455) (lf 8634085149367948017748) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 7231754255613330292744) (lf 3522881) (lf 3522881))) (node (node (lf 100066833784994) (lf 9150539916047970631720) (lf 100066833784994) (lf 100066833784994)) (node (lf 15436792007) (lf 100062269751350) (lf 15436792007) (lf 15436792007)) (node (lf 9224444023324234498250) (lf 9150666053121420951658) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3424627) (lf 7231817308207136849932) (lf 3424627) (lf 3424627)))) (node (node (node (lf 42334217805837) (lf 6862963500321660567580) (lf 8191291205416773091360) (lf 42334217805837)) (node (lf 7449485359) (lf 7896125292435443646508) (lf 7449485359) (lf 7449485359)) (node (lf 12544308436063486509076) (lf 7896161332227578953792) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2007221) (lf 1130488178931875862) (lf 2007221) (lf 2007221))) (node (node (lf 1543675913) (lf 131951865233436) (lf 1543675913) (lf 1543675913)) (node (lf 8120705079) (lf 7822284277342989189172) (lf 8120705079) (lf 8120705079)) (node (lf 14832804045) (lf 16643981402) (lf 14832804045) (lf 14832804045)) (node (lf 3162383) (lf 1130500274902138922) (lf 3162383) (lf 3162383))) (node (node (lf 6510092321) (lf 100066832859176) (lf 6510092321) (lf 6510092321)) (node (lf 11806208975238779502624) (lf 102266795671606) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 135805726941383) (lf 1080981565830021206) (lf 135805726941383) (lf 135805726941383)) (node (lf 3244369) (lf 7969669054559328321544) (lf 3244369) (lf 3244369))) (node (node (lf 3288670245) (lf 9150593959243499175976) (lf 3288670245) (lf 3288670245)) (node (lf 15705137346) (lf 8855491097756464660534) (lf 15705137346) (lf 15705137346)) (node (lf 62129856929839) (lf 1130488177992351752) (lf 62129856929839) (lf 62129856929839)) (node (lf 3506557) (lf 7231844334202947633172) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548883) (lf 864785690750451719) (lf 8191327227616722354196) (lf 548883)) (node (lf 1044931881915957412) (lf 9150395803058917769260) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8117504253868195217548) (lf 131953878499386) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657386792662138928) (lf 1103466580496564236) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 2214731789) (lf 8264952078723155656732) (lf 8191291208715307974694) (lf 2214731789)) (node (lf 105564995944616) (lf 94564711612460) (lf 105564995944616) (lf 105564995944616)) (node (lf 135804653084887) (lf 1008911876358930496) (lf 135804653084887) (lf 135804653084887)) (node (lf 13872496543863466164312) (lf 1130507970409906202) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10404369013426366930954) (lf 1008892085149630492) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 34638576050203) (lf 7896125296833490157620) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401457250336) (lf 8634040108973627719756) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227943) (lf 1130514569895690302) (lf 3227943) (lf 3227943))) (node (node (lf 1351717) (lf 864783493472190504) (lf 1351717) (lf 1351717)) (node (lf 15235342531) (lf 117659958689846) (lf 15235342531) (lf 15235342531)) (node (lf 66528037642281) (lf 1117015860944044122) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490145) (lf 7969786148149640167432) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483200005) (lf 1053944574500093959) (lf 8781415873493153955862) (lf 2483200005)) (node (lf 128654404575394) (lf 7822257251347178405932) (lf 128654404575394) (lf 128654404575394)) (node (lf 62128917192783) (lf 9150593969139103825978) (lf 62128917192783) (lf 62128917192783)) (node (lf 1085497268139327664) (lf 1103503963892465676) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10403094675) (lf 102265050841116) (lf 8781587032269226901566) (lf 10403094675)) (node (lf 4094074917) (lf 9150666019036560490540) (lf 4094074917) (lf 4094074917)) (node (lf 66526963769431) (lf 117661435084876) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986864223) (lf 1103496268653133856) (lf 7986864223) (lf 7986864223))) (node (node (lf 10478020867438799912972) (lf 7084324435803647606824) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4362575917) (lf 8265105214304626065460) (lf 4362575917) (lf 4362575917)) (node (lf 15772475619) (lf 963886875201421396) (lf 15772475619) (lf 15772475619)) (node (lf 3424565) (lf 1130531063375659082) (lf 3424565) (lf 3424565))) (node (node (lf 810740302977712260) (lf 136350717116456) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 116561924366468) (lf 8265096208204882935862) (lf 116561924366468) (lf 116561924366468)) (node (lf 1630363545429098570) (lf 9150621011627589025888) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3506539) (lf 8781623031379431981064) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1122313) (lf 6862945485923151052828) (lf 8191093047033168429088) (lf 1122313)) (node (lf 97318390292621) (lf 9150449846254446313516) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430150867) (lf 128655746220096) (lf 14430150867) (lf 14430150867)) (node (lf 2023635) (lf 1130507970007253012) (lf 2023635) (lf 2023635))) (node (node (lf 954862087519248530) (lf 8486367050803601473564) (lf 8560289168072744091736) (lf 954862087519248530)) (node (lf 135801968320663) (lf 7527109350565335220276) (lf 135801968320663) (lf 135801968320663)) (node (lf 136354476007636) (lf 14362034262) (lf 136354476007636) (lf 136354476007636)) (node (lf 3350935) (lf 1130531060825522212) (lf 3350935) (lf 3350935))) (node (node (lf 1269911) (lf 7527082322370501181480) (lf 1269911) (lf 1269911)) (node (lf 12819325111) (lf 9150593965840568942644) (lf 12819325111) (lf 12819325111)) (node (lf 61029808136231) (lf 1080980466318475348) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162439) (lf 5682263782215928414216) (lf 3162439) (lf 3162439))) (node (node (lf 126456052375714) (lf 8486466136592473571368) (lf 126456052375714) (lf 126456052375714)) (node (lf 50032947060803) (lf 1116992771199811638) (lf 50032947060803) (lf 50032947060803)) (node (lf 9224444022773874507946) (lf 137999045009434) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3408249) (lf 8781343810401557757964) (lf 3408249) (lf 3408249)))) (node (node (node (lf 95118293049477) (lf 7822194192156302082076) (lf 6494001601647080685604) (lf 95118293049477)) (node (lf 4228243495) (lf 9150503889449974857772) (lf 4228243495) (lf 4228243495)) (node (lf 119311307415701) (lf 8486457142587358347328) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147479) (lf 1130496975025029142) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972959255) (lf 8855355975473992138780) (lf 5972959255) (lf 5972959255)) (node (lf 4362510377) (lf 864790091213045812) (lf 4362510377) (lf 4362510377)) (node (lf 1826911) (lf 15435874404) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 1130512369530224682) (lf 3293455) (lf 3293455))) (node (node (lf 15101075617) (lf 8264961092519480180776) (lf 15101075617) (lf 15101075617)) (node (lf 12953567392) (lf 8633913996089433210934) (lf 12953567392) (lf 12953567392)) (node (lf 9076870068535266394310) (lf 8634085150467459645526) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424597) (lf 6125039683181291503624) (lf 3424597) (lf 3424597))) (node (node (lf 57727112224777) (lf 8855491090059883266088) (lf 57727112224777) (lf 57727112224777)) (node (lf 42336231399437) (lf 7527136375461634375738) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960551) (lf 1130496974085505032) (lf 7449960551) (lf 7449960551)) (node (lf 3408255) (lf 8191075026037589147668) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335429) (lf 837768490630152203) (lf 6125039690877872898070) (lf 1335429)) (node (lf 1400875) (lf 7527091331768779194412) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898083468) (lf 8633995063081749282874) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192107185) (lf 1103472078054785036) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3288473609) (lf 8855247889082935050268) (lf 8781650069469870669862) (lf 3288473609)) (node (lf 1080969475564863656) (lf 1008900881242652716) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 135804250415255) (lf 9150593972437638709312) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905708437720) (lf 1130517866014703642) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 102265051635858) (lf 9150593952646429409308) (lf 102265051635858) (lf 102265051635858)) (node (lf 11584834534455803985946) (lf 8633995059783214399540) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 123709890961617) (lf 1117004865827717196) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244331) (lf 1130531062570352702) (lf 3244331) (lf 3244331))) (node (node (lf 55528894308389) (lf 8633941009990616088616) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 126456051843126) (lf 1613893) (lf 1613893)) (node (lf 136904835915945) (lf 136347495727194) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424613) (lf 8191210127429340741640) (lf 3424613) (lf 3424613)))) (node (node (node (lf 11074084997) (lf 1080969471201902599) (lf 8781505945485701529622) (lf 11074084997)) (node (lf 1417261) (lf 8633913990591875072044) (lf 1417261) (lf 1417261)) (node (lf 12396716465226540220432) (lf 8855473085556978401338) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 974931) (lf 1130534357749841932) (lf 974931) (lf 974931))) (node (node (lf 5704491029) (lf 837755298638151708) (lf 8781695118660283990078) (lf 5704491029)) (node (lf 93091568025196665124454420) (lf 7527091336166825705524) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510288981) (lf 126457528238156) (lf 6510288981) (lf 6510288981)) (node (lf 210014640652382) (lf 1130525562998865952) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 121506572230805) (lf 7895981175048344272936) (lf 121506572230805) (lf 121506572230805)) (node (lf 4094009373) (lf 8855401024664405458996) (lf 4094009373) (lf 4094009373)) (node (lf 15772442787) (lf 9150548947436481200212) (lf 15772442787) (lf 15772442787)) (node (lf 3391803) (lf 1130534362313244752) (lf 3391803) (lf 3391803))) (node (node (lf 56628540153895) (lf 8633995053186144632872) (lf 56628540153895) (lf 56628540153895)) (node (lf 12027736546106338197510) (lf 9150539923744552026166) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13355938164155175485482) (lf 1053968763756265572) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3375473) (lf 5903624713299868942348) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11275411588) (lf 7822176177757792567324) (lf 8560145022098342395936) (lf 11275411588)) (node (lf 792728653582860428) (lf 11543461932) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134419) (lf 7896125303430559924288) (lf 14430134419) (lf 14430134419)) (node (lf 1126035163149254866) (lf 1130512368053829652) (lf 1126035163149254866) (lf 1126035163149254866))) (node (node (lf 1237015) (lf 112160655638556) (lf 1237015) (lf 1237015)) (node (lf 135252212498582) (lf 8264979113515059462196) (lf 135252212498582) (lf 135252212498582)) (node (lf 1558297154224275530) (lf 128657222615126) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3383707) (lf 1130507971215212582) (lf 3383707) (lf 3383707))) (node (node (lf 1826967) (lf 8264952085320225423400) (lf 1826967) (lf 1826967)) (node (lf 35738356260913) (lf 1116991671688265780) (lf 35738356260913) (lf 35738356260913)) (node (lf 128108608643271) (lf 9150621005030519259220) (lf 128108608643271) (lf 128108608643271)) (node (lf 3293511) (lf 7674512142180183867400) (lf 3293511) (lf 3293511))) (node (node (lf 22542605918217) (lf 1008898681950912552) (lf 22542605918217) (lf 22542605918217)) (node (lf 99739700883462732043010058) (lf 9150593966940080570422) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177933) (lf 138000521404464) (lf 16175177933) (lf 16175177933)) (node (lf 3506553) (lf 8560081960708442816524) (lf 3506553) (lf 3506553)))) (node (node (node (lf 112160656171140) (lf 8486276978811053899804) (lf 8781505953182282924068) (lf 112160656171140)) (node (lf 35737416605737) (lf 954857685714108460) (lf 35737416605737) (lf 35737416605737)) (node (lf 9002984002601856041108) (lf 963875879414054976) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974903) (lf 1130512368188047382) (lf 974903) (lf 974903))) (node (node (lf 270357) (lf 8486457122796149047324) (lf 270357) (lf 270357)) (node (lf 8120606761) (lf 9150449850652492824628) (lf 8120606761) (lf 8120606761)) (node (lf 6510338127) (lf 128658296356966) (lf 6510338127) (lf 6510338127)) (node (lf 3293463) (lf 1130531061228175402) (lf 3293463) (lf 3293463))) (node (node (lf 2617548835) (lf 7084387486198430908456) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 7527136373262611120182) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266164902) (lf 1053959967663226966) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408215) (lf 8560009900915381501960) (lf 3408215) (lf 3408215))) (node (node (lf 7046766601) (lf 6862999537914772619308) (lf 7046766601) (lf 7046766601)) (node (lf 1495239061920055308) (lf 8265006138411358617658) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 110620845065368920025317422) (lf 1130512367248523272) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3539327) (lf 7231862348601457147924) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1597603) (lf 954862082686615559) (lf 7453205264187376533526) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 8264961094718503436332) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 9150539925943575281722) (lf 7449747535) (lf 7449747535)) (node (lf 132507057856721) (lf 1130500272888872972) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5436219409) (lf 100066027552796) (lf 8781695107665167712298) (lf 5436219409)) (node (lf 3557187603) (lf 1053936877919043628) (lf 3557187603) (lf 3557187603)) (node (lf 9076798002144061571222) (lf 1116998268758032448) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056379) (lf 1130493677161185312) (lf 2056379) (lf 2056379))) (node (node (lf 33537319477275) (lf 8634112140179386712092) (lf 33537319477275) (lf 33537319477275)) (node (lf 137451705688218) (lf 954862083089530932) (lf 137451705688218) (lf 137451705688218)) (node (lf 1013431976714764448) (lf 8634112166567665778764) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3457325) (lf 1130514570432561222) (lf 3457325) (lf 3457325))) (node (node (lf 99517145063587) (lf 116559507521576) (lf 99517145063587) (lf 99517145063587)) (node (lf 11953868503918561476612) (lf 7896125297933001785398) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 131957033582760) (lf 1080992560946430042) (lf 131957033582760) (lf 131957033582760)) (node (lf 3359079) (lf 7674728314962298044424) (lf 3359079) (lf 3359079)))) (node (node (node (lf 13221601413) (lf 128649974726663) (lf 7674755344256643710998) (lf 13221601413)) (node (lf 33538124898341) (lf 7822284272944942678060) (lf 33538124898341) (lf 33538124898341)) (node (lf 15034097868) (lf 9150666026733141884986) (lf 15034097868) (lf 15034097868)) (node (lf 679987) (lf 1103469879568367636) (lf 679987) (lf 679987))) (node (node (lf 117108525670547) (lf 8855274910680699322396) (lf 8560262135479863541828) (lf 117108525670547)) (node (lf 134152566636692) (lf 8264961099116549947444) (lf 134152566636692) (lf 134152566636692)) (node (lf 136903762043093) (lf 117661971955796) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162371) (lf 1130496975964553252) (lf 3162371) (lf 3162371))) (node (node (lf 990879889489084564) (lf 8486276985408123666472) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4362592311) (lf 1035926877187555380) (lf 4362592311) (lf 4362592311)) (node (lf 13134604255219359170628) (lf 1080980466318393428) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3277119) (lf 1103512765488545886) (lf 3277119) (lf 3277119))) (node (node (lf 88859811120685952352403462) (lf 8265096200508301541416) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023044291) (lf 8634040096878999814198) (lf 127008023044291) (lf 127008023044291)) (node (lf 130307900137643) (lf 1117021358502264932) (lf 130307900137643) (lf 130307900137643)) (node (lf 3482023) (lf 8191029985643268849676) (lf 3482023) (lf 3482023)))) (node (node (node (lf 221195) (lf 8633832917002489233436) (lf 8560172043696106668064) (lf 221195)) (node (lf 1062946280693858444) (lf 128654404042796) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48933972254741) (lf 8486421113790339317824) (lf 48933972254741) (lf 48933972254741)) (node (lf 958549) (lf 1103503964429336596) (lf 958549) (lf 958549))) (node (node (lf 118209782145171) (lf 123155772080156) (lf 118209782145171) (lf 118209782145171)) (node (lf 450613) (lf 8855274923874838855732) (lf 450613) (lf 450613)) (node (lf 12765570287405265141786) (lf 819290) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195149) (lf 1130517866820010022) (lf 3195149) (lf 3195149))) (node (node (lf 4362346525) (lf 8855247895680004816936) (lf 4362346525) (lf 4362346525)) (node (lf 35738356162593) (lf 8855491096656953032756) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407277777063) (lf 1008923970718351446) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457357) (lf 6272568599774962565128) (lf 3457357) (lf 3457357))) (node (node (lf 57727649128487) (lf 1116985074618417192) (lf 57727649128487) (lf 57727649128487)) (node (lf 129206375243971) (lf 1116992771199893558) (lf 129206375243971) (lf 129206375243971)) (node (lf 1957999) (lf 1130480481410842632) (lf 1957999) (lf 1957999)) (node (lf 3391869) (lf 6051252713483388846100) (lf 3391869) (lf 3391869)))) (node (node (node (lf 139275) (lf 6715425576528734748700) (lf 8560054953404329705510) (lf 139275)) (node (lf 91880723694654925561987088) (lf 9150539918246993887276) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232775721031) (lf 8634040102376557953088) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130775) (lf 1130525562327777302) (lf 16712130775) (lf 16712130775))) (node (node (lf 729121) (lf 8634040082585348653084) (lf 729121) (lf 729121)) (node (lf 991297) (lf 12080332852) (lf 991297) (lf 991297)) (node (lf 15034212566) (lf 136355146301546) (lf 15034212566) (lf 15034212566)) (node (lf 3375389) (lf 1130512369932877872) (lf 3375389) (lf 3375389))) (node (node (lf 6644129827) (lf 837761895707918376) (lf 6644129827) (lf 6644129827)) (node (lf 5570650179) (lf 8265006136212335362102) (lf 5570650179) (lf 5570650179)) (node (lf 66527500755045) (lf 9150621006130030886998) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391835) (lf 6494001586253917896712) (lf 3391835) (lf 3391835))) (node (node (lf 97318121824393) (lf 7822230229749414133804) (lf 97318121824393) (lf 97318121824393)) (node (lf 121509793849541) (lf 8855301948771138011194) (lf 121509793849541) (lf 121509793849541)) (node (lf 16108085482) (lf 1130522262853320712) (lf 16108085482) (lf 16108085482)) (node (lf 837755296490422279) (lf 7969741118750436147220) (lf 837755296490422279) (lf 837755296490422279)))))))
set_option maxRecDepth 524288 in
private def p42642 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b643a98007800e01428ffc08b076e1bac8fec7cb0ea547ee38887870ead47e6025804d1db547de0ba8234a3e705ec0dd51ef89a6338a8d5c69d235547ae34f864b05ae0dcc1a851e386fa120c1de51df8a9e0eda8ebc69d084a10a478091311dfd02062d5837d09a60f72004d1b523e647ac040814b00111b1601a8054801346fc8d8869f06e60d44165815902a21b14353814104da01840e891ef047a02448fb91e308560124004808b0dce1b0439182810c120d948ef820323ad0026030823d012200228fad1311e4547ce04091bf236247ca8f5c081237e46c48f591f382961a7c1b98ea306a20b2c0768e6ea3d702048df86a70d3e47ac0a5837306a20b2c0a8814123de08f48f98e691cce0d948fa51f79d6e3a648f091f5823a21a28f9c0e901da39048f491d6a3e33a4c8988e94a3df38540768e0ca21b00dc88642838506022a8f6c03700ad47ae0a586c4a3d300d402946c58d3e0dcc752835105961b12389c69f0d3a2dc4512821b17cd020604091b50d4a1a7c0ac815502a2052c1b983510e2607ec0fe81c30c52479c7348e711d020d9430489eea3cf03b48ebc0f11bd127be34e8ca70bde328a389c713239a476c0c0803d0ca6192c0e491d704ce27bc2b184a5035a08dc8f1804923ce3adc791842923c9479e215804904ce476c8f28eab090626828f2c09b06ca468a8f1ce691cfe026c1b2842b001147861b28eb693df0dcc352869d0ca2192c314856f226247841b28ea31d723ab430485ab13dd478634e89970bc626628efce8101da3ae2379c6f30e531f2c3754713807a07448eb80570e2607c40768de885071bbc14186cd0e511c4e0f88de4800f001c1db400984ce1a7413f91a30e460024024804d0d8239bc73b8713226208848eec5ab1cf1476e02f80611d15475609c919a810305540a591db010207448db91d4a3b739ac0768e9ea3b3046408d807500763912040c14b02aa02048ebcea50d8b03b47384081a36a47348eb8179029605440aa81590d4a096411c80810d3e0dcc1a882c123b1020634e80810136027c3628eb123563ab28ecc26d00c21a748ec8e851cd23adc053804908561b140458ead0dd644c43648eab0de6120c06d51d984da01848ec87230d821b9c389822106ca203c2f9808aa3b309b48e051d78296055473780ed1d451b1613680610d3a10942d58a9104421c5436286e90116026c74284d31d6d47560f381eb1be1474e34e89410bde24fa8e8c351239f052c1b951cd8d3e1a740c38234a39705e4030840507fa3c74798803106f2004a8e4c5470779471e895827ea38b0a1c02b51c383f6015a8e0c36504fd46fe352869f0d3a096c8dec25f2377060c11a51b5829646d28dcc7d90e9d46d675d8155236946de0198056a36b03b474151b38136468a8d8c69f0d3a08c28d7c09d1e6d46b60198054a3570ff41f151a98d9a1c428d3c7ef0f531f843d441b38e22022c36686ee835706ac00b81b2a34b05ec0dc51a384fe4686045919f8e461f64373519d8232046c08e8e651c6e466e01d8074a3331a742138423232f3c9c8988f30a32b06040e351938c96191434a5191830207228c7c7f30f7b183c369c6d30f79463601c8056a31719ac35c90e9a1d21a3a8c4c4f30a15461e34e86028d2f199425f86968313062432b46d58daa1f5a8c2c6650d59457e146915ea30705842865181821204a28bfc66b0d7545f6347865b0da21f3a396c7e10e5945ee33382baa2bf05741b946d78dae1f7e3ee86a28a1f1a8c287915f0fbd45e6340915ca2ef0c948bac16722e714348b8c78b0da31b443ef86a2a2df458428646938cc61a4a8b6d125004145ae0b384b10a1945a6286865f088e1e343b78462a2cb198c22784bf22c9459e33b86baa2cb031c23a51638a1645863b6915f8fc21e2a8aec6630d2d1f1e3e386408e071c0c3b7c7d30edd1df63be87ed0dfd456e33185930cfa1a528acc76b22af1fb43be51558efa1fb43e646938b261a4a8a9c1710a49454632087810fa61f1a8a7c76b0eeb1fb43ba431f8d3e0c7a397c7d30e5d453600d801d0a71452e0c5822ea29319ec258914781b212128a2c6510c8e440a8a1c6b70c1a1fac3f687b6a2831f443e9878c874f005400e83a6a27f060c191513d864644ee0c1822ea26f138489b513989c644de0b9913582960db2899c38b07c144c61c583e6a25f199c15c4d219a4215f42c48d229a4334a42bf8d20a25b032c00d81aea2571c2c3ec872286471a7c19151298cba1514893c6a30f2e1f4c3f15125830a195a891c69d07cd448633f84fea23f138c209511d8cfa1a6288dc4f30a1d44660a6910aa22f02b4066511589c6105a889c5db0d591a6e331869aa22316942cf867d0d2d443e1028056a21b082402b44a38fb21d8a24ec4a30c9e1272885cdf909a63802884c49f093a1a0c8835105870a4412883c383078544161fc83e0a20713ac356510187a243fe26b90fd8d461df487dc7ed0fb943e60c3822ca1ef1f3c3cac7e10f2943d612390f38d461c7c3df87e48c93194c32485db21e3138c35650ef8c9e053c876c15105a943ae1e884dca1d31f34873c7ed0fd54396639832f14f9438e198833714994386469832f10f5179e2288453004117962f285e70115437e13d8612a1bb061c0e750db89e2112c26b50d9971e12bc5c950d784f6091a347c65b0d1d) (q (ReplayFast.packedGroup 6 0x28dc19e8a4a8fbb4744389813324d21f7474452699d1e1a7434f91cd24d2070c9358a37067a0db4525526b9d1a3a3c322864b0d4a1a7412c81fd06da1a5474d835b193649ac65052699d1a3a3c34e869f06da0d6c932d26117f91f7638991d1036a0db43898e8d23a23a3c34e869f0fba4744747864b05a64982927c04b0d3a1a7c8d281b923ee3a2a8e8c71302a24744746471382661c4c0a881330e26052c742815501da399a389c713249e3a3c19e8713249e3a3c932828724c20a24325926903860b4a934c69d0bfa27bc74e5265a49e3a3c389864b0d3a0cf41a08a4b14460a3455582d30402070c74d8aa50afa2a7a930c3410d3a0cf45c2524f829e497432582d50e261a7493082891446292c19e924f1ce5498632582d50e26191434e9261170a329c1a08e73058e3b5c10086951e2e32a42c48c9aa4c31c4c19e864b05aa191434e8e73249e498410386951e2e2f6c5f4858917cd498634e864505720bc4562524f8c8a192c34e82c705b60b9c76b81f904020ae493047138c8a192c34e869f146e0a241438bfd0e26493c0a782d516de0cfc73982c705b63b5c56e81f9057149662ff8570a49f496474747138d3e1a7461d835102a205542ff91b524ca17a40e18c348267493c0a8924f0e2604cc934815524c949a6322869d0d3e07e474382b924da2b72932ce670c961a7434f8e8905ae0b1c5b7524f8e2604cc9279264a4cf0cfc5b752659d1e1a7434f82370c8a49645fe82311d16499c9328e870572090456e92691c21499e34e82370d3e3a3c92c82311d16192c5b7926703f20b4a92cc6450c961a7434f833f16de0b4c0fc820105721a5456e82f31879493e322864b0d3a1a7c0a782d516de49745fe833f1ce60b6c17382c715ba30f476b82b903fa1a52389c1330e264964927526d833230c292cc14f0c961a7434f836d05aa2ff45b7833f1dfa0d9492c524f82661c4c34e869f1d1e3a341b687dd86b62ff239ac6a5087618aa389c237236205447458e8d047208f47438e11007a489c325869f0e260d44925924e8e271cd41b941338e2605440994735a3aa38f407c80551bcd04ce09987350fda1f74194926ca4e319d427a86baa4db373c35147138e263a3c0a7926d1ce549be78784251e3149b60a380ed1d4d498634a8b608e2708dc34e869f0e264984931869d046e1a7c0a78231058a39ba930c71306724982099c32902660ce438983190542498693082370d3a1a7c931c2311d151c4e19c926306820cf493382370c8a192c34e871306da2e141698c9b038607f465086951d3649ae2bf8ca88e271914325869d03f2081c16986951d362e145f4828d0e2616245ed5267846e1914325869d1d0e08e41208e8d1c220ae493382d30386080434a8e9b24d22d4c5ac857f16c149a611b869d03320acc64d8e3d23aa0dba933c69d170a2b141b782b323aa38f2932c33906da07e41618e88a4c70d0419c9261867a497e0a7864b0d3a0b545c2925d828e0dba099c32902660c5a92bc14f05a947868ea83728267478409981511bce46b47088241047a3a1c1028e8ca41708e47434133846e3a3c6f9814f1ce6495c711920b243604cc72780e51d4d495e120823d1d86081477e51e1a3c23a3c92b9259828e3a9a92bc14f247b03ac739521b8d3e02bc09a8116a3c305448e9c1550296399c0758e84927b0a841a0831490170c5436bc6d70e691fae3f687eb22fd20268d882750ca2192c34e91d123c246d4004826724ae24e44a0880b1012474c91e85e30be615c42bc89452262196c335893d0a56496490d815124b5486e8d080970136486a92dce8b0b563a5292cc9390d3e24b435386450ca6443402b82b9006a00e44948479064e0a6c49a844921f5495e13a91e1001247440ed81e703e23af48f68deca4ab076c76e525383b63a22885d10b1bcd47ae54a84f9151547868e882750c961a74329815502b2052c301837323d615ac2af84a524a6478492a893909f224da92ac1f306ca3ae2929c92f1486290427c924d83e63cf28e8c2750d3e474492692518c96493e0aa82d6a49b09d491391cf24971a7c1a881c3230d49260758deea46f109c21192369c1749249258e0b02363842925c125023a38f2924ce411d0a048470a52478136385291cce4501ca39aa915d23924563872922c0eb1ced490e34e8ef122623bba920c69d07c648bc1f4802500d548fe3e5870ea47b1a74328864b23a625042b885930bc6250a91dc1d303ba37aa91cc245047a3afa36dc7cb0db548de76e91311db51bce024808b0de6036a91ac7ed0e6948ce2a5854f1e4948c61638be0a45f1a7489883e31c520ff4790522d8136025c6f449ef8d3a32842f489eea45708e470c522782aa0024913522985be288a913c14b23d5489676e854f1e3d1b7e3ed86dea343468414052238d3a3a2474a854f22623a4a87dc6410d4643ec3e152218d76487e35190fb0fd548768738792a43744646f45219a24e15023f1c7e30d45485e01e8074a42b0184025817b23e6088438687db0e291ca6394870ea42705c41b95211823a483e045806b241b1b9c3ec86dca41700cc03a52098d3e1a742f18c34a40f0154902c6a7006600d40a14aa78bc62a9a901c42508523c7a367c7590d9b022c36786f08d831c2c38886c10d9a1b643ab8006a4031bac04546c981161b9c37586c10d92) (ReplayFast.packedGroup 6 0x3b1c1ba92d389060ed28e4c69d1e1e44c41f38f0d003e0dd424191c9039d38f61628f1895bb03ac75d40f58a8e0eda003c14f02a639fc95c81511ce603d473691cd1cde09ac0a38e69012a011c030808b0dd61f2c3a986e70fb21b6471e800715b94af62a381c8800f011c34e86030ad6151c0038e769c7b053c0a98e7f02a239cc07a8e6d257a39c40fa8e3ca57b053c0a98e7f2572054473980f51cda4734737826b028e39a404a804700c2022c37387d90ec61a7435a8e830bfe181430e8e7d256b141c21c51f786a60a5271ece8115ba20ae34e855f0c0503d60a3815302a2053c023869d01ea20ac7348e731cfe025413792b91c7a4af404586eb0f961c3c8e981d71cd64a5c737817b037e151c3018adca3a71a7434f91a5037247dc7374e3d829e05444158e7304de051c734809501ea192c0da82d9008e0dc473881dd06be209492f482b828e013c4158e3d012a48b47524e3d9056051c71e81dd01d63a9271ec0f5028e054c0a780470d3e4ad41378e3d01d6390475b921b015e385408b805d02324b44388878723a54b4634e869f234a06e48fb8ea29057051c0a9882b259f03ac75b52cda3ee3bd2073c0e71c814b2e215919890574ad441580eb25951ca639481bca59703d40a781510c9606d416c814702a61a9c34e86b509e63aec2ff861d0a422e4a415c82b256a03d40a781510c9606d416c81470d3a25b496386b516fa03ac14685ff1d754b2675c861b1d754b1e34f833d16d54b1675691311d5520ae0f2882b25694ade35a8efa9057051c0a9869d01d63adc75c86b525423aea07ad2b7028e05440a780470d3e39a4739809504de03d41b892b103ba0d7c92f83411055497e0a781471cd20544739835f02a639fc95c808b0dce1f6439182850c0a497a07ac14f02a639fc95c81511ce609bc0a38e69012a040c87680470d3a1a7c95e808b0dce1f6436e80f51c1a009471e8e3b015e045c08c806b00d20fa411b83e3236239e473783ed0b564b0e73e92811d054b061a992bf846e0a3a07ac14f028e39a490d80f51c754af6030805d1cde4aee9518e0ca5731a7421184271cf244c473b52b7828e054416492b2a56b05440a392b381d63a9a958cefd059239c2957d26117f91c66377821f0f0e1c62956c61b0bf94aae34e869f1d8246ec77352a9a5523a7294bc183252d4aa61878efaa54f0f9c780529f80be4a7a3a6c7cb0e994a9637883bb0eb31d0c3ac52a38d3a1a7c1278230a543186c2ff529f868e042c3a087870df94836906808aa53b1f6c94dc6e90115128e045843909461b9a94ccee7061e3bf294bc69d0d3e09341194e3d81ce38f292cc6510c961a7492c5295861e042a949c30f043d4a3622584f109b14a0e0a38144a3a71bbc371808b083a108c21392411d591cde3f08736a1db1f740a782bd0c9643b271ec0f51cd11f769418e3d0fba07448f48de723a64a32948c753076d4a3615e864b05aa4a340a4836ea51f192c169528d8fba1a74945c2fb189d1b963b487430dc94a26129828ea42f094c90b46cd8d9a1da2943d285164e02dc44a5285816a02e447c52838fba074407c805b1bcd49fe0ae836ea4f31c6400987870d95497e0a7869d02a617fc616ce7f15bb1ad474142bd857a2b741a0925e857b0af461692791c7a053c0788e3aa4f303e415ec2bd185a379c6f1814f01d2379215ecc2d0fba074435386450d3a194c029803700720af423c8bdb158a2ecc0cb80b91c8949de00a8033028a045a616d25f0d3e30b4057811702624984932833906dd30b63ee81d1185a399c0789276985b2b7492f926124ca0ce434e814902ae0dc47428e99185a1ad474e85ff0c3a3a5c283834117a530b674c925f24c2499419c927f0d6a3a7256ed25f24c2499419c869d0d3e30a493c8add1cce05240ab8e990d6a13cc74e8c2d24ff1a9c34e927f06e14a0630e85fe95bb49e434e869f24be49849328339029e2b7445e811702a6051c00a80af1cfe0dc47348e3b0d6a04947418e0d0bfe0a2c03a4add829e49e434e869f1852497c930926506721a9c56e813106e2054c73f86b509e63a0c616927f8bfe18742904add8d3e1a74322927f05762b7293fc69d0d3e2dbc16e87dca4f31a7434f8b6f058a497a36ac6d50ee5497e92f869d24fe1f740e8864524f22b1415c82bb008205448ca92531d123a340f0910f1bcd49e617a87dca4bf49fc93c925f1d1d49fe17487dca4f71fbc3bfc7e10efd49e617d87dd8fba49ec09980f101d249e23eec1470fb91f463e987d0a4f71f7434e869f02662604325927b23a20d044b9927d82920b5293dc14b0fb949ce377808aa3a33a3c0a78e728fbb1a7434f813313021f7419c833d23a11f763ee927302a23a12939c0ed0fba04cc07b80fd24e6053c93cce3d24ef47a46f3527382a2399a933c77b0f221fd23b6c7e10ed91f763ee8ea6a3a30dbc4cb47dd9d1e053c0768e7282671a7434f81330e2647443ee814f24ce3bf47398049028e3a9c0a98f1524e63bac11a91cd003e3b5c1f382631e1e018c21191e4a4e7026c34e806104c249cc78c85ff0c0618142a391a1242a109c76b856b1e1949ce2159272a4eb0f9c787527384c201848f2526d828e0dc2935c2351dd5499e0a7926724d6192c16a52678c960b54930c3530d3a1a7c9309266a4d70db4932c69d0d3e4992934c69d0d3e))) (q (ReplayFast.packedGroup 6 0x8c48e992a3252e18741448ee30282386c75e85211dbe07bc76cc11d0a0e216a140c6e302aa0a044f7c9ef04e209cc76b49ef9dca09bc78c42818dc6052414080fd1d750a0695c86e302aa1794003869d05023b8478a8e9913de3bd41878ed9084a10a48efd1f51e593b664f78ef502f6001c74c805f008e1a7404586e90dd61f6c3e587150ea608942d58f2d22620f9c791837523bd27be0038e9900be011c34e869f046a007c0ba818307ce3b3479681d7084a06cc2a3854f07863c8a140d2b90dc6055491189ef1db24904976828103ba075c95552ed82aa1ad493542818856011c02f808b0dce1f64391815503661ad434e869f1dd63bf411882370bd20a02948c4d31e013b663718155000e1ad474749ef8dc605540a4922306e210ac00380611db23a247478e851d1a05ec0ee835f13dd488e21592b9000e011c34e92ed21da3a2498991db1d16496c04585ab22620f9c375922325223a4a989c007008e1a7434f823525464a5c00f81751c223a1c02e81d70366151c2a783c31d254bb6371814902aa4bb435a8ea6a5db10ac95c804700be022c76c86e70fb21b7437181550d6a017c34e869f1dd608c4951823725da388a920c6b51dad3b6621592b9008e017c04586eb0f961d4c37487db0eb61b9c3ec86dd0dc605240aa869d262644c41f183e707d20dd498a8385085a46ac98b8ed9263238a408e92409db3017c76c8e1b005204740355319808e477a98bc047262d4c5634e86e302aa0524215804700be022c37487db0eb64c4c1f3837522621bac3e58753262a4c5e75091df1d554c56371869d02aa10ac023805f01161ba43ed875b26260f8c1f486e70fb21d8c35a8f110a0e10d2989c05f08561a7434f86b51bb23c3c26985ab18524c3e1ee830906224b0e35792c2a5431a7434f92a11d4d4aee2d58c28a5731b8c0a481550bca001c34e869f012a025c04680991d0a3a9c75b8ebb1d4a385475892a323563a8c950cead061e16ac2698c288dc717940788007008e1a7434f8e671cda39fc02f86e325724a847378235003e060c73581d7261e3a0c13893130366025c04692bb1ce14c4e2a3854f078639da987c0f1000e399c2f28e7f0d3a1a7c9508e6f046a007c1f38e7909a639b40c18e6b03ae08c495c86e300be011c35386030bfe151c98881b304de098c7398e71029618741448e691cfa148428389d6836706cc0dd52a181e2179473f92b91cda1b8c0038e6700be011c34e826925423a0c30185ff0a8e4c3c0dd87110f0e1bbc0459311812e0264738861d1cf94c3e0ee81e51ce2474c74052a181e239b413485e51cfe4ae40038e6700be3734023869d0d3e4a8473c84d30b5630a435786b506120c44739814b1cd2025404586e90fb61d6c1ee92c386fe0e0487d52a18dc6011c34e913107ce39dc1ba854f076e1d5c3c3871103c206ea2f2c0f1000e192c34e869f02b2055c16c8e731cce39b42f281dd03ae07947388e6b1d024a5c737830f23a63a0c95081b70bde2dba950c0f102ae39b42f281dd1ce2079474091d3000e399c0ac8e7303ae39ac94b8e6f061e1b8c02f826f029a39a404a804725423a0c328864b0d3a1a7c1128c350e2a15e43ed91310dd239e4212808aa543055c0788e6d0bca077473881e51d02474c74180071cce056473981d71cd64a5c737805f04de05347348095008e1a742d585f31cf2022c89883e70dd639dc948c3750f964a428e9c69d25411796078815702b239cc0a68e6906ba17922f8c4190115179607881571cda1b8c0038e6700be0564739826f029a39a404a864b05b2011c34e85e50376151c2f886031ce23a0c2a78e77226239e4212808b0dce1ba43ec87db0dba1c549618e6f061e16ac11245f18dc6001c733805f1cd20254739804704ea0dc493293071d0617c44f746e38d3a1a7c0ba817b046a39ba2f2c04701e2055c0ac8e73000e399c736814d1cd202548e9805f04de192c16c869d0e221c2c3c387d90dde1c8c37192b106e20a1493286050bca17fc74146e382ae03c40a68e69012a001c733805f1cda0564739826f008e1c443c386ef01161c3c3e587170dc61944325869d258639bc0bd830f044a17cc74186030bfe186c30e85751cfa44c420c8e78a587001c0ab8e6700be053473480950d3a1a7c11892a3046e4bb470651d380be09bc34e869f23a61c44385870f0f0e1f643e586ef0e461cf40458347061e39bc11a8231003e08dc1f3827f1cf239c4212841925854c3638887870dee036c27a84f925f205bc5e2530b8d3a109421492c4a61308dc118512b8d3a180c2ff85470c0a44ac0de49ef84e2011c04b808b0dce1bac3ec87cb0e461c3c14281bb0c0a17842a389eea60f098c34e86030bfe151c30281bb225744ac1425305846a3a8a981c14d02b23a9a3e2c7e10f8a1902980cf1502963ada97fc69f067a258a97ec237043d4bee74c814d1d094b1e19f92c6a5f31a7c5be834117e94bde1878346a5eb1a7430185930bfd49ae34e869f02ea05ec93552f3880a01da978c47d0a0213fa976c02525d94bbe2a38602a5db047403452eb9df64a5c76852e98c063c22003c0f1000d4b9e13582611df94b9670a921b1c814b8e34e8421084a3c8c7a092e18ad6180a96fcf4125bb16ac79652378d3a48da96dc2731df54b661af8284a5af0b1478752d5808e1a74764913107ce) (q (ReplayFast.packedGroup 6 0x47340fa8ee7000e3a3435386a50d3a1a7c187837f23ae3c242ff882b1c7a18bc77f842708423c14780814d23563a940a08e1f023a22ba1bfc1d7239a07d4773826b000e3a341878dd723b6011c34e869f01161ba43ed86fb0e2a0dfc77f91311e0238f478485ab1852089411186b109aa00340bf817d02160cdc87d4e3d8d3a4b82367c26b061e003c008811107aa08921bfc00703ae47348ed81f51dce09ac023808b0dd61f2c3a9869d06fe3c1c36783b706ea0df495346cf8d3a151c2a492e886ff07d40eb882b1e120dfc75286b51e0a055c2b5c0eb1ce10dfe0a686b51e0907d600381d7239a476c02386a50d3a03f41bf86030bfe20ac2a3856b0c0a18bc21686cf04ca46640a4814d1c7a022c37587cb0ea63c940fa8f3d1d02478c2418f2f077a0dd41f341f583ea1b22792c00703ae47348ed8265008e022c37487db0df63a4c7918eef1cee3c9418780a703ea04448d084d3047a48bc78f4e3d8d4a18bc21681d7239a001c34f92491d263c8c7778423061e3c7c91791ab1c794926352862f03ae4734003869f084e108497d8ef51e5a0c3c8d58e311c7b096c71e51998d9e099434e837f0bfe1a940eb882b0c5e180c2b5854701fa001c8e691db0d3e3a147518eb91d560c3c0fa86c908423ab48d5825b1c2a38f611e8a2a8d93011c36446cf86fe075c34e86030ad6151c07e8007239a476c02393030d9e3a8c7538eab1d6e09840aa84271cd2022c24192a48d9f03f4981837f03ae1a74301856b0a8e001c8e691db008e05240a58e7305023c3478a8483084e1b3c1dd437f81fa001c0eb91cd23b6011c004828106fe4c0c7538e8f1bb23c647758f15029247d4739808b014e1ba48e487db0b56134c37d875b261e04421bfc37f03ae4734004828101fa001c8ed80470d3a1a7c71e91f5011646643758e851d460dc43e5830f17fa1d4c2d59248a3eb10948fa5199829a052407e81d700124734140837f1c7a001c8ed804701161bb43da873f0d6a4bec77a8e7f061e0b141a34e3d800e075c8e691db008e3aec9548149029a3a0c7a0919901161bb43da873f1c7a0d1a1bfc047000e075c07e8009239a0a041ad837ea49347d4023869d0d6a17bc920814d1d5a44c41f392371d554906023869d1e5a44c41f38f23246f0dd41db51f58d3a4c2c2158429029a477a1c0d1311e590dfe8e691db26063a9c7478dd91e323bac78a814923ea39cc04580a70dd21f6c37d875b239216ac26983dd06fe0434088838106621abc18890faa39347d404586eb0f961d4c34e8f0f239244c41608f0d09061bca110c1d7239a3bac00391db008e1a740138179002608841ba85ab24e9488e0ab920381d639ba8f8d2031e4e10847984ed99e2a055c73946e3a3563c3a027c04f1dea055c9248e6e8d9b3c540ab923c8bcb0d7c1878a2885034b9c1328eea83bb022c8d086e70fb21c8c96c8eeb04723b0a0ebc007008e1a9c34e869f0bca1b8c0aa8149050217fc3028ed903ae3a247508ed71dc248dc02f809501161b9c3ec872303ba0dc476a835f25b20a0c0fa82371dc608c430c8ed30a423b7c187850717ed0776371814903ae3a8404a80071d12017c76c80470bca3b8491b808b0dce1f643b1869d050217fc302861d256a3b7a0ebced90d3a0a0430185470dc605242f28007008e1a7c91181d71d323adc02f809503ba47c40f28f0506be4c1c0ba817b0d99079634e85ff0c06194432591d30c3a15d4799913108323cb20eec1d7050217940ee81e51e0a474c79e51f181161bac3e5870f0d3a1a7c0d991f325991b3611a8ef483af3b6434e82810c06151c3718149000e011c34f81d70d9a3a1404a8f03233e08d400f817507ce06cc0318e94a33f476c745817b03653c0e34e8423084e47c2366c1d71db21a7414086030a8e17fc3718149008e017c366870b1d9e06cc211842725893b3e04b80991d4a1874758470b8d3a1a7c0ba817b26091b3602f81d724463b6434e82810c06151c2ff80470ca2192c34f80950d9a15ec2ba83b122621c2c0ba800d02f608d4921842309a6022c37486eb0fb61f2c37d870f02220d040de470b8c0a06cc0dd841d08461c2c79487d90c3a1c8c96c8f008d9b025402f81d724463b6434e82810c06151c2ff80470d9a05dc0d9841d1e06474c30e8f348d9b025402f81d724463b6434e82810bfe181437181490bca011c7678f030d9a022c1af919f05093c0e34e86030d3e108c2138f0306be4c1c0ba817b046a490a781cf070aba3bfa0ebd2230d3a0a042ff85df0dc605242f2800703ba075c0f292b925923b3c78380950c321b3420e8f028d9b001c14092c900be1b8c0a485df0d3a17fc95c8ed9008e1b3492052c99d1a474c74d52b9a5923a92920c69d050217fc30286e3029217947678f070c324ad47814ecf8d3a17fc30186a70ca2192c34f91d30c3a15d476785211e6a44c494b85071e5e3bdc269830f1849488e76c869d0502180c2a386e3029205542f280f1008e4744753926b1e2a017c04a91f5036607740f28efd23a63c5a8fac69d0846109c78791311e193b6634e82810bfe1b8c0a481550bca03c400386a70d3e47d4137826304d247447538f151dd63bf411891d3254618741448f170282388c2908f1103ca3b628fac69d050217fc371814902aa179400386a70d3e3a247508ed71dc209ac1328ed31daa) (ReplayFast.packedGroup 6 0x1bac3e5875301ba475c08c8e5902ae47dc91b80e71cd148de08d80eb1c7547de00381d7239a476c91180eb1c2a3a8c8fb8e9ea44739bc7068e6b23ef466c8ecc17925f9475e08e8ea31d3e05e4120821e9cb307d41a286f5000e075c8e691db008e20ac04586eb0f961d4c08480dd02320ce40ad8e59023604748eb8e650d6a39828ebc645015a3c6c15c80ca9e3b1a741f180771c56134c7184f1b83ae47341a2882b0dea07d400391db008600ec70e80a11c4d39660eb91cd068a20ac19c86f503ea001c8ed869d1d763a8c75b80a125423aa43aac38507cd037608c81d70672001c023864b030207e490b81c9038e382c2a3804105aa037491b80208047075c8e6834523ae0d143aa925b000e075c8e691db0dea011c415808b0dd21f6c38a86fb061e008c78e821f046e3c6c007837d02163ab408c811b023a39648cd8e2a9e3b0d143aa925b061e001c0eb91cd23b61bd4023882b01161bb43da873f0dce1f6436c83b103ea05d40028f1d03a2014278ed1cd1056194432581c9038e15bc160862523ee0d1a78dc023068a1d5492d830f0007001c0eb91cd23b61bd402383451056022c37687b50e7e1bac3e587530dd21f6c37d86e70fb21b640fa83b70a8e37340e881f900a2000c012802702163a7c8ec8e189b9b073414782c106a60d1a050c04701161bb43da873f0dd61f2c3a986e90fb61c5437387d90db200a41bb83b700a2151c0e881c9039a05d4160821f25820d1a011c3450eaa496c187800703ae47348ed86f5008e20ac04586eb0f961d4c37487db0eb61c5437d8149029a008c0508f1b1cfe3d047968379014e16ac085822307b2046411b83e900ce01ec71840a1808e1ad478e8f311d060de49694023829a05241a2875524b60c3c00381d7239a476c37a80471056022c37487db0df61b0c05080230086011401f86c90d6a3cc47418ed106fa029c0bc80128d9339fc7308e31014e048408540a1829a0d143aa925b061e001c0eb91cd23b61bd4023882b01161ba43ed875b0e2a1bec0508175044a4b7c952837d248102860a683450eaa496c1878dcd000e075c8e691db0dea011c415808b0dd21f6c37d80210142044493a83450eaa496c187800703ae47348ed86f5008e20ac04586e90fb61bec6e680210142042c08c92f30eb61c543648f2d1c620df495c4dcd868a1d5492d800703ae47348ed86f5008e20ac04586e90fb61d6c38a86fb07621944329801906ea0e54911830f254a1b246e68149029a39fc6ed8f2d014e16ac0858111044a088c19b84d50d624af60bf817d21f53736187800703ae47348ed804701161ba43ed87150df61a7434f8dcd02ae376c79692c51d6d3736187800703ae47348ed804701161ba43ed87150df61a7434f92bd1cf239a46e692c58b5630a411286b109aa00340bf817d0216047c87d52bd861e001c0eb91cd23b6011c04586e90fb61d6c38a86fb014e042c08c92f301d6385475692b98b56088c03383d8a54b0c3c1d8864b0d3e194c27792a50292129435a8e831e62120c2698c20a4b7075c8e6800721db43b492d8e9ca54b0ce4952811925e64ae408e92a11d754ae67158e3709a64a9e2d583dca54b0c3c087927589a6490635a8f30a447075c8e6834523af3bec792804ea3330c3418390fa9e6b075c8e69222809f3a8c35a804e9e4b0534783c6b51de920ae13592da8eab1bd41a2800703ae47348ed80470d3a0f2c1f183e707f246ac1f487551df63bb4139875901151d561ba8019003a007c37a8345000e075c8e691db008e09ac04587550eb21ad478e47598dd61f2c3a986e70fb21b641ba801f008e00a402883b703a24af23aac00703ae47348ed86f5008e09ac04586eb0f961d4c37387d90db21d540a68f1b248200a42a3805103a207223aac00703ae47348ed86f5008e09ac04586e70fb21d2c36e86a702821d547548e1500520e7c035845b019a382a3aac26b0dea001c0eb91cd23b6011c3ac81571d323c6c3aa8e308eb309ac37a800703ae47348ed804701d639d47068e670eab00a490846f5868a10a421386c99e8205340ab8ebb01d63a0a1a2c1f50d3a17fc30e8345084e106c799814d02ae4664758434583ea1a742ff861d0c0a180c2a381d71056001c8e691db008e3c1c1a28ef71e6a09ac0458f250dd610dc3e583e90ea60f8c1db837d1e5d0d16783869d0c06151c00381d7239a011c3648759068a0eec1db848306ea0df41f38e7902923ab21a2d1db0ea61d543e587b50dd61bd4045826b1d463a2c0a48e6f014e120c1a280da8eb3011c0eb91cd000e476c34e86030a8e3c1c79281f50bfe187430291d7029a3bd43ac8f32a3af1b2402381d7239a001c8ed869d0c06151c7838f2503ea17fc30e86051d463ac43acc26b0872022c28086f10eb24922364c04703ae473400391db0d3a180c2a38f071e4a17fc30286c923ae10e428092490ea61f2c375808b04d6013a924c04707760edc23e837d09fe49028ebc6c903ea1a742ff861d1e66055c8ccc0eb1cf91b2602381d7239a001c8ed869d0c06151c7838f2503ea17fc30e8605256a3bcc13581f70d913c9634e87670ed21f2c3a187530de20edc045837506fa09ac1f38ef08947141c2514f0781fa3c1c753814901e239ca783c14b02aa15ae0788e6886ff4c0c98041f583ea0dfc77e814b02aa15ac752437f83ae)))) (q (q (ReplayFast.packedGroup 6 0x11c0fa814d0702022c37387d90ec61a742ff8e3d0c0a18747918f2109a610dc0738f1e8113000c0eb869d068a05640ab826d01120f348988e3d0d9a03ac08346cd9d06109473c43cd82ae1bd2136c3cd04d609b47868e3d1e310f368e68eeb1dde38f4415408981120d140ab81590006001c0eb91cd23b6011c34e808b0dd21f6c37d8715079a44c471e856b0d9a042c00680a7044a477474146cd868a15ac0ac84ef061e1b34753456b83ae473479a8ea2879b39dc7778f0d014e4a52044c34502ae15ac7138089020f47d475d408983ae47340018e3b03ea001c8ed8047023a022420f8425245e394a044c11d0112041c084869d0d3e04148ce8e3708320f4c1e6823704a63cdc60b82231da2472c38b86c78f961b1a71dd243084a3bea2b5c34502ae05640eb91cd1c4e15ac616c82b185915ae1a281571c4e042408c800303ea001c0eb91cd23b6011c34e808b0dd21f6c37d87150eb615ac72b91311c763aec9818ead0d9e16ac1ec822307d2019c11b807b1c2938ee084811902ae07d400381d7239a476c08d811d01d638ec70692172445395e08c8eab0236047472b8e29242e466c8ec8ec68ad7075c8e6856a868b0d1473092cf1cfd39861a2869d09a61bd48988ead1ca703ac73c46f580061bd2713c1d7000638f437ad2451d550d160eb81f500060e048e6804f000e476c023869d02aa0204187826b01161bd437386e90fb21f6c3b186fb0e2a0294085800d044a0d147918f4122624b721a2c00306890e0634e875925963c8c97183808eb31a742ff8e3d0c3a3c8c20e8f208deb04640eb91cd0006013c0aa808104d60c3c00391db008e1a7404586e70dd21f643ed87630e2a029437a8f231e823adc898811b023a3cb47308e310b56466c11b82228deb02041a2c4d30d6a041634e9196814b000c0fa81d70d3a17fc71e86050c3a3c8c75592b51e41020634e8f0d1e2a44c42698f0e809f490c2698ef48007001c0eb91cd23b6011c1a286f500063a74745804f04da022a011c5ab1e1d000e05280230d3e30240408003020a056491e9302820b029404086f5068a001c0eb91cd23b6011c0828759011508860538e6e820b0884052c08100060d141d881d7239a192c34e865302ba052c0a6837f1dd63c640828e73094a120c78785ab09a63592011c0230102000c37a8345000e075c8e691db008e394c732808b1c4e0ec4325869d0ca612940ad80a523693996040800703ae47348ed86e90fb61bec08680a701fa39a2729c08100061bd41a2800703ae47348ed80470442022c3ac8e2782b230b6775826d1e311d660eb91cd000e056c364d1b504da15ae9018ea28443000c11084ef02b21b349814221810215ac07580810dea075c34e8e7f09a639e41f38759070a39d2040c0030dea0d1400381d7239a476c02380d702aa3b647758f1904da022c37487db0eb604140408f0e820b001c0eb91cd23b61bd40238003068a3c64775826d01161a741f38759070a3c2a011c003068a0ec400381d7239a476c023864b0d3a194c0848105004605740a4814b029a0dfc73984a51dd63c64241826d1aca16ac8e440a584da39bc77a84830bea3592011c0230143055407e856a8047046400186f5068a07d400381d7239a476c0238eeb1e323a9c136811b023a022c7278e230dd2485c8cd87db1d8608dc36187150441000e37a834503ea001c0eb91cd23b6011c19c882b01161ba43ed86fb0e2a013c0018149029a028401186c90216396400680a5014e087c71d82371ca6475473582411c191b260eb91cd000e4aa41878f248143476c0508111014e30b2050d2a9061e3c1a011c119000e075c8e691db0dea011c1a2882b0116013c001814d0292008c37587cb0ea61ba43ed87150df607d40848e590142389c73286c91d2208dc10f91f702f239aa748c6a70d4a1a7403a807b003200fc1f3840c9ccb485c364c6c90d6a38da713c06502421b2435a8e648143075c00391cd23b607d437a83451056011c045804f000605240a68e590142008c37587cb0ea61ba43ed871506721a9c352869d1ca63a4478d92231e3a47dc11b919b1c4e1d5420951f7800e075c8e691db043e088c0bc8ed11d9a16ac96a4e9183ae07d41a28339000e47348ed86f5008e20ac045804f0006052472980230d4a019412e8e9102de0a3c14982010c4d3a460eb81f5068a0ce400391cd23b61bd4023882b0116013c00181491ca61a94032825d004a001c0eb91cd23b61bd402383451056022c37687b50e7e1bac3e587530dce1f6436c81f500a207446e68547077613e49244e599e0e3bea729c64b01bb07e416a9194809f1bd41a281d7000e1a7492d83e70eb20e14748400383ae47341a28003009e3bea001c0dd000e075c8e691db0dea011c1a2882b01161ba43ed87150df60c3c001810a81cf0fa41f140dd800e075c8e691db0dea011c1a2882b01161ba43ed87150df607d408c80dd01ce382c72c830f0142044400680a5043e394c11b91d7807e01d272ccea302363922073c0dd000e075c8e691db0dea011c1a2882b01161ba43ed87150df6039c18781110007003c006821f046e000a073c1190046001c0eb91cd23b61bd402383451056022c37387d90ec63bcc751811d1c3a00ec03b83e902c210d206ec1d7239a001c8ed834510561bd4023808b0dd21f6c38a810903ea) (q (ReplayFast.packedGroup 6 0x3bfe26890fa85034b9c1408ee69d9f16ac7374ec79df6153c7694ea98c960b540e74e7f84de3b4a73ad1b90db1399677892971d91398676b80a50ca2192c34e85791e1a153c6cc4e5786be2fd2729d28f06da38ee96392f89c570d7c97c4e27861e0b245b542218d4a1a741104dd98d3a367c2f78d9a9ba71a7434f8f231dea3d04898830f25763cb26e5c37d254d087621686a702ba141c290821c86873a9c1358ea2843b1a7434f8c251b1608741a18eea8e531ca40454c378d3a4a0261ac28b0461305e3a88c158fb61d6a56ec69d083a10648ef491f9da64a8c70d46f59c464a8c77546f39e22144c78946e38c0a17a437146f18dc617a461d46e38d3e482461b46cd8d4e1a9403283ed08261a7434f8c170bde3052364c2c90bcb16ac5b7456b829a3a92202cefb254638da1e6c6510c961a741e643cf8b5630320bec6fb0e2a1d6c0be4221879e17fa0bfc05f044105f6187826b00be135436785ab07b2089411183e9001a05e40bf817d046e1ac40858119066e019c87d8dcb1ba60f6e01e807c879f180c2af862e879b17fc301861b0ae90e0621c92f107690c461888f1f1dde10640078f2086230ec4210841b1de2003c794426d84ca09bc76a4221814e0b2437941f58a9230d20ebcee11e821944325869d0d3e3c8c2bc811b8a9e30d2087c5a921f5037634e85e30bd24824084891e814b46d478c4007800e022a04bc08b0dce1f643b18436812b38ac12d8083847a1792011c235003e0f9a007c6510c961a748e685ff0c0618642ba40078dd61b6c02840038d3a001c0018097011a02640078e8d1c223a5c8d5928124b5003e00780830d3e3022007c00f0296075c00180970132008c04a80a5061e3c64046922f1e1e16ac041869d19c502960eb8003012e02640118095239a3bec007814b1e4a3baa04ac69d0bfe38f477f861d1e41020e011800f029a075c0018097011a0264041810502960204917882b0046003c0a681d70006025c0468099010604148e6804f0296020418785ab0d3a1a7c60640838d3a17fc71e80a51e41008e007814d029605240018099011a075c8e6864b0d3a1a7c32983b1094a025404180e700460c3c6148c21020e16ac06e8088820f3d042418e828047194c32583b1094a1a7478a8e731e323c4471184832356008c6b24083812a003c0a6814b000602640468097020e037404484d301063c1206ec0dd0d6a38c48d58f3281bb38dc8d58f36811320ac798408383ae4734001808d0132003c0a680a10296041c187814901ba029c04a8083000e476c1be84d31e8238c42d580891d9a07e490b816b2511041e78a8f111c46134c37140dd868a38348d58e7c81433bd470e8ef309a646ac77840958ca6003c0a6864b02920ec4252814b0006026404b81d7239a1a7434f85ff2622025405081070c3a4a6406e8f04820f1a7c7888f33061e03762418c208143075c8e68003012e026434e85ff012a003c0a6814b011a0294788830f0141029630e8e1f1e0a46ac94840a1801e0524001869d0bfe4c44329814d0c960ec425280990d3e3ccc2418c06812b3b9c30e8ef2801f000c04c808d012a075c8e6869d1d46385475891ab1d5a003c75d85ab01420ce48f7837e8143000c04a808d1c2a026475891ab1d5a075c8e68ea3001e3aec2d5869d0d3e3a9c050830f06f230a475483cf080a305a050c003012a023470a80991d6246ac75681d7239a3a8c0078ebb0b56025c7528083000e476c3258ea725420c3c75b81571cd2029c04480dd1d3d0226023802702f249e4112400f8006025434e8ecf0bfd000e0eb80070d3a000c0078e93226238f492d400f800607d400381d7239a476c0238089001e05240a5814d04da0e0404586e90fb61bec38a875b014a38f4050810d020e0882050c69d014a44c407380a107b6029c088832b061e0c446ec8f151e1e4b0c95340a19d06028478c40a59cee3bbc78680a1814e0c3c088400f8112000c00381d7239a476c023869d0d3e003c0ac815704da028405283cd226215ac08386fb0fb61ba4364808a820f043408780a7061e39ca052c0a1001e055c0ac808900061a7434f80a5020e046c89886c98d9a49bc1878c290be62b7208dcf271d5647c420f811d245d041e05280a103ae000c007815904da055c04481f5000e47348ed80470d3a022c37487db0df61c543ad8107023644c41ed80a702220c3c95943db9ce639e436792a682373c341878e56814b15ac00740a183ae003c71e83cc801f000c0eb91cd014a003c13681550d91003e05281d703ea000c1c08089000e47348ed80470116028437487db0eb61c5437d91db0d3a046c087810d001e039c1878f0d1e3244c49538f0e82371a7408c80e7020e1bc47868ea72262046c08e8f0f1c9e388c2d5803b07b60fa403b46f18d3a1a7c1878e57185244c435a92dc820f3aec78c919d061e08dc088800d043d039e72c8eea814b075c0fa80030702001c8e691db008e0294713876902aa1d0c13686f10115022600181f5000e075c8e691db008e1a74044814902960534040826d009e0e04187808b0dd21f6c37d871501ce041c8988105068a1bd4053810a8deb1bd4415c6b51e591bd618785ab09a6135411182251bb61ac419b92bc868b39fc2698e78820b3d042698104820f3c9c35a8f2281cf001c0eb91cd23b6000c044814b04da) (ReplayFast.packedGroup 6 0x3a047068e6b079a04740ec833b10a1079671d811b021248ba027c4d30d3a180c2a391d3186e017c76692031c62477c0f28ee11e663cf40ec804904de024c394403f8c960c3416c869d0c06151c2ff8c3700be000c73f804f029a056c0fa830f007e39b46f68edf1d42012405380330832027404586e90fb61bec08581191d220a2402b403f829a0b0c0bd804b0d3a180c2a38c370d4e1a9434f811b16de2dac0df840d07a61c4401f87870dde022c02a8f1883eb053402f80031bde3bcc7518ed31cde00cc20c809d00960b2437b872882b71a9c352869f082605040ad830f02360f341648edf1d4207d470d43cd8d3e39a473e81f51c19056e7798ea31da6387473783ed023a0b24450404f8c960c3416c8c3701ce0ec4001815b009e0dfc71d91ad22150dfe34e85ff186e05ac1458e90809f1a9c35292030826013c18782c50235013e7798ed31c3a013c1f682c917410c3634e85ff186e1a7c0a48157061a4a5c9518231046a0a2400b805700be000c6f68ddf1c0237f46f48f191bd6012c137842307da48f2186c157186e052407383b100be39fc947830d079a3b840bd837e879b0524269836f1c750dfe025815702921a74301854723a630dc0f28eb71e663c9479e430d8d4e148434f8ef31d46013c77a8507178a0d0461241f5823a0fb445841d78d4e1484001869f221638046fe8de90a0e309208dc69d0d3e2dbc5b583d116d1039e02f91f9079a47c44f780e71e1e3b5c0528f0d24d60df42a7811b1ce6029c0eb85ab1dd61bd494b8ec30056004c36187db0dd21d4404591e3011e0dfa0ebc11b1ce6192c16c8ed7079a0294786854f0ca215e434e923082373b5c1e680a51e1a153c32586510af21a9c06b81491db23a9c2698e610b563bac37a92a3023a050448340e78c960f3432885790d3a1a7c07386b0820f101479840e783ae0f344f7864b0ca215e48f891f900be1a9c34e869f061a0b64073814d020e046c10b9297254608c411a8141046e05d40fa86cd1db639b4750891f1d7a0df4053811d0056023c00986c700d11b3600182c91bca39dc7348e6b1c1a465c2a7808f1d0207640d941f580061b340fa8edb1bda15248cb8ee283eb1b340fa919724651b3634f8b6d1792042445341f5800637dc6ef8de90a9e0474453411b8c9619442bc869d0d3e1b245d3919702363b6c7698ee3061e16ac0fa41078c9619442bc80030d4e1a7c7038ee51d063c9c8cb82c91e8a15345b68bc9255204249518141114d039e325830d05b2075c1e686510af21a7434f8c212446039c8cb8231020e08d2186c1d70c960f3432885790292055c911919705a60dbc71d84d31dc20b0c18641d78c960f3432885790d3a1a7c0eb86b19dba3cc4912840505b239e41648b6d17c20c3c19e85e31de22e0c61a8be2880b055c41541d7879a27bc32586510af247c48fc805f0d3a1a7c0eb82d90d620534202806525461b345d3811b123e3b7c750830f0b5602748e58c2882370b2408d830f1cdd2e9e34e869f1d8e179618785e48d93000c6f7830f0d911b3634f8ee51d064aa41648b66880b192c328857923e247e435386a5082605042028ba71dbe386c75083ed0d9a04741a088a0974f1a943538413241238a45d344058d3e3b947418f371c6e101416483ed061e2da2358c64b03ae0b641e686510af247e435386a50d3a1a7c61080e7254608c411a8413240608dc0ba86b1058a47120ebc3cd13de47c48fc805f0c9605240ab922303ae039c94b82d306de38ec2698ecd1e663adc95192431c61101602f8f37080a4bac75d924387da024c91ec02b242148de00b919ca393194432591c8a4130b2473e8e0d06821b328e2d2a3042e1a745d38e29123e471476f4ba78d3a2e9c5e44e298d3a153c7908e29238b0fb42f78ba8974f2f841e88ba68d63017c7418f37080a4bac79380a72411041e00b810723be4712083c64b0ca215e40838ee51db63b8477184d30a922f22083c6530c9612941868bc9177248cc0838f26861b1a7434f84d309aa3d046ed923317c22db42d48307861a0c1c35890faa45f1a7c44d833d1139488e0018e07241b1ad470051c5a38a38ea904c37d00560fb4049806d00261b1e36386e0a4071a9435384130d3e0d1473e8e0d07da304c1a08ba0a3ef483403651f5800637cc1d8869d0102015c01a8033240a382c48446f783a2015a06dc7870dee036a8f7c2c323b947668ef8dd30d6a47628efc4d3068a0b2477051dd858a39b208dc69d0d3e0b2473b8e831d9e046a8cec20b00ad1b26001869d0d3e37b46f286c91c0d3086187864b05b2194c2528c2109a646747a051c980ae082c2b84ec79df63754328864b0d3a1a7c77785791d8e2db45e48be1021f0c3418384d50d62043a77fc6b3060a0c2c77f4c218d3e2dac61080d9058639b2713c64b05b2000c34f8ded1bca37cc8858e26984f047471b41d7861e309c2d586b503ad309e32586510af21a9c7938f4109a6309c8cb852123923cda8ecc2c31dc9472e94e817ca3931a7c18786b5184a141c75d519d8b56075a613c69f061e1ad46138ee50a9a3d128cbc20b0c4a167a79ad1ad1c453c960f1809d03653c76794809d1d593c6e788809d1d4d3c660018de9013a37f273fce7f04d609a476b4e7f9cfe3baa2fed2590bf93c262108e3d1e193b3e7678e829e0f3c0477385ab1e11))) (q (ReplayFast.packedGroup 6 0xec4736804906750ec6932804b0677178c141430d9dca3b4402581d3234507d671d84d50d3e07d4932417f8c960b641b8826d0d3a1a7c183817f1d423a8c75d8e69059217920bfce3b09aa017c34f835f013649941e98ecf0092022c37687b50e7e0c342d585a91baa3b4c164817f16ca19d48cc430d9dca3bec16492f6860f1a7434f8f0725324aba082c03f020a1ac2112c69d0d3e2fd45fe84d3043f16ac7a04095812a00cc36441f58b520c1c5b24105807e020c08291ad2445056e0408f40820b0dc43538141020a020475b41058d3a1a7c1af81050102376c718810f823a2324456810f11a104167a08e3709a6047446440db8d4a1a7434f91bd0461020e01f869d01061a7c11a818301b605d400b826d0c96052430182d90a8e028402a814d0292000c6f6910b1c0248ec6f2804b258e06ec05382c92619036e01f869d01061a7c11a818302ea005c30185ff0142036c38c80e7841e015a06dc0031bda37a4916923b00960d7c98340a1802e000c02a8df0810700fc325869d0c06151c0418edd1de202840a4814d05b239e406d8f2c81433bc40bd804b1e02000c6fc869d0bfe180c1b88ead06be026c04a930703ca077c79740838d3a17fc301803f0c96020c0a4814d05b2028407391ad1c4d039e0a681490a8e09b40018def1dce3b4c77a8e6f03ca012c26980a705923bdc963930d03be06f2050c03f020a039c36340838d3a17fc301803f0c960dc4050815705b2020c0ad830f235a000c34f8ded1be237a46f2835f05922d920f2c0330e31056e0ab869d0c06151c2ff826d03ea18640f24083807e0dc4325869d0c0617fc050815705b238ec2a3826d00be1a9c352869f04b605040ad861903ca0c3c186821f1d42020c70d421f809605ec10f91f3037e077c1648e80843f05ec02587110e1e1e1c3e586ef0e2e089410f83d3047a491c045430d8c960b6434f8ed51d4a4ac419d8e1e83cb09b47738ed31d4639bc77b804b06be026c16481df2255028601f83710d4a0c341d880330e3218bc05081e48e33165402b46f786b62d92366c09f083a022a364c00300aa37e204acef11e021a9434f809481cf0c3c01f826d00be1a9434e869f04b6039c11e80911462203451b84d307a63b84045817b0e311b1e0a686b083b30d7c5f640a1809600fc1b8826d00be1a7434f83b101420c3c3588e5309a63adc1af809b17fa0f4c04586ed0f6a1cfc0ec46b181023c12050c065085a028472943b18d4e1a9434f825b02820ec418786b10d8e134c75b80831c611b1e34f8bf514620d7c11e8e148d631a7c7528e1f1e0a047426988b687633b9c70e8ea31dea04741af84d311910c36001869f1bde37c46f4910b061e395a0f2c0811dc1076616192f6820b020477a40e79c6202062698e52807f000c34e869f007e3a3c6f3808121da08d400b805481033a24137804b1d2a018c13a869d0d3e30dc30192c91d2e151c20c8081252e4a8c11a8e871c2205d40ec830c81033a5461b8e9708321a74301854704ea4b2474480031bce020404991ad1c210206137804b03c6467a01fc0030ca2192c34e869f01ce00fc6f9810501020794775430d812606ca040c03f020a029476b8f0f000637cc07383b10ca2192c34e85ab061a0b647398081029a4c0c3588033233a15c478b854b24611ac6353869d1c46050408e84a3858e22a2202cf111e1e1a9c352869d1c46104c0a083ed023a23b2040ce730d3a02041638bca861b029476b80031be60ec4328864b0d3a05240ab808123ea082c2b88f170a963662082c03f000637cc34e869f0bfe041411882350512041e00b8056820b39fc01f869d0c06151c8e98f17186e3c4476b8f0f000637cc79a841924d6012c02f809303c606ca027d18d1e1500fe07380030ca2192c34e869f007e27bc0278df91dba041416c8e790592041c77881e5846a007c0f241079dba012c798805f0ca2192c34e869f061e05ec5b786b50be6178c2f78f2d16e22db40df814d0ae21c4431287871e3a49ca082c03f020e013e01f89ef01ce1a9c328864b0d3a1a7c08282d9009e05341869297254608d40a0801f03ca017c001869d1bda37947038de91bd6377c02582c9084a00ac08e808f115248441e888a2861b013c0a6864b020a0b6401f86c9235a0c321e6c5ab255d0c3632582d90d4e1a7434f8141061a0c3c1e685ab24c20dbc5fe43cd8d3e3b9475d8e371d060b2419dc11d11350c3634e869f1df637547698e1d1cde3a8c164811d1146226c08788a8809f192c08282d9007e039c1d886510d3a1a7c0278235003e488c0f2d2370ae20f0a027ce59061e47640274105807e039c1d8869d0d3e05240ab9223240e015400b8033046a1a7c72c830f020a374c35a88b7184e3aea082c69d0d3e134c0828eb71c6216ac08e88bc809f1a7434f8b6f16d616ac082403f81ce017c325869d186e474c30185ff0a8e181401f8edd1e5e012c137804f05b239e405382c903ca0c3c0bd80db037e3cb4388870f029a1e1c3e58ead0dfa1cf4085815f25ed079634e869f1de2399411881d905160a2497f896481b70b24053826f00961a7c187817b16d606fc27c80db0e21013e79483b10292055c7568f1d1e5a2b74251403f8d3a17fc8e98c370d4e192c352869f061a0b6401f9297254608c4209828b051238ec027814d028207948ee82c91cd2) (q (ReplayFast.packedGroup 6 0x7fc0fa86250209087635386a500ae006401980390782105427e843e83eb194432581df8ade075e08381c88223003c8e691db007e00340278c2d0d4a044418781050c4e075c0ef919d0ac6079600c83c283bf1a7434f91f10116013441785ab1e4d075e18781ff0dd21bb43ed87b50e2a1cfc0bf828f046e088c949817502f2072438c80370b563b420bfc30f03fe0d4c14592f71b9a0b0438c8017038d04460ff91cd185a1a9477d8ef3084a044477781050c4e48dc08dc56303910446026837d01161b9c37587d90f961d8c3a981050c0a0e02082c1ff06de0a52027d1cd185a000c34e869f1c0e37bc21285ab061e30a4417817d0fb61ba43a887b301163c640ab8de5009e37dc08286050c4a17dc70285471d52441c0c08df51bd614f46184105800647346f7830f0b561a7434f8c3b0dc6158c702810503860dbc04141058d3e1a7461d89810b1630c2027c42500060df402786050c4a17dc2a48e04809f1a7c34e882f000630ec2f483bd0902110c2898dfe801b003c001869d186e38f42ff86030c0a151c0068df31e1e3c247888f1b1e1a07fc026837d076e1d3c3ec8763009e10da006c00f0d3a00fc30185470bfe181471e8c37239a476c0068ef11e523c7478f826b009a106c04586e70dd61f643e587630ea610e497883ba801b003c34e803f0c06151c2ff86051c7a30dc8e691db010207fc050836f051e08dc08d826b02fe00340828eb11d56024c1be8e15076e4a243a88e9f0fb605e438a9292820b30dc0ff91b702090036187826b046e0284302808b0dce1ba43ec87db0ec61bec38a822325260034002817902220f448fb84371d96094c716417f9c7a012402681571ced046e05091cd1d463bcc777809d009a0df41db874f0fb21d8c21b83eb231a3bb2082c09d011e38b2050c42108323c82040c0031bde3c646fe8df704d61064026837d23fd00fe00791cd23b6000c34e803f1be63c3c7758ea71e2a07fc21184d30102029461685ab107e47d47868dcb0eb61f6c374808b011e46dc71140819e2a108c0018df303fe3a9c8e68c371c7a3c4478d8f0d043a01341be808b0dd21f6c3ad83d7009f0fac027403f801e473401f8f2d1de20c3c92080031bf207fc7968ead0d4e1a7c61b85211e52141c02980350066481470588b8807f003c8e6803f06de020475b8ef5061e0d741124081a56e0c3c35a822506ba3aea01fc00f239a476c322864b0d3e30dc01f8e3d0102028408281ff06de0a3c14a82370c0a186c34a817f023602747518eb7061e134c6158bf505fa25fa0bfc69f1d623ccc77984d3061e0d745fa411b81161bac3e587530dd21f6c38a86fb0dce1f643b186450c961a5434f811b1d6e3bd479e8f23061e1b3c1ae8c01076e161c4bb411b89a6046c95a8ea282370c3c949800d0221041613583431dea3bcc269821c814310843ac40818d4e148434f804d1dde3c8c7908eab061e141c416403f800637bc18781d6801f02040a68081001e3a54031803f1d323a347448e8f0c96194c050836d05a6394c1ad82c309f213cc5bd8b7f0a36052424f40a19d323a3c744804b04da3a3474b86cd0dd61f2c3878e89020a3a3a040c00f1d12012c74a8063007e3a3c1368e8d0fba1a7434f83711d0a0d7c04d80a121da3a74212808b0dce1f64391808123464b6411b85e1046605d40d940a181363a3c1af8e8900961f7405083d31c560204160912a8143018c050809b0096022c37687b50e7e1b9c3ec872306be1a7434f92d9050608dc93181df1d36000c6f387dd0d3e086c11e834717fe38440db81e517f5041692982c3249d039e2a3919e8103000c6f381d303be3a1c8868e9a801f00fc0408f0f020a053400780031be619143258f1509a605fc169836d221a1b1476182b91c9e0acc55e82e515d5003e0a680031be63bf476b869d0d3e3c541b681f502363bac00782350c06157400b818301cd046e2118ed7000637cc02f817b061a0a140bd81db09a6108c131804b00be1914325869d0116046c0d991a10dd6151c11b823d0f9617ec711870f0c3247548d2869505760b6c1738b44861b3b5c0ed82630096000c6f9869d0c0a17ec2a381b3050b024479a41f583b63c54131804b00be3c4436686eb0f961c3c0a48e73058e49ac0dc415b80720152082c0811dae00fc77e82630096017c753809b02b60294937808b0dce1f64391810506ca076c14286050c163c4422180ff0de50416753805f1dfa026c76b804b04c649bc04586e70fb21c8c05283711e1e000c6f9869d1e2a134c0bf910d020a3b0c0bb836503660a142f08c8882ff029477e86510c961a9431485711e2e18246ec415b9dfa3a9c76b836503b649ac04d804b260d046e02f869d0d3e108c26991a317ea322411b821b04623baa082c0031be607440e98057006e3b0a050c69d0c0a17fa040c0a1029a0202044c33d0235020e34e869f061e0f32040c08301120414041803f0c96056c35880811dc2376c169835b058607d2082c03f06d90286041803f04da017c325869d0d3e0dc40508edd1e023cc4756804b06be026c9208f2d02ae0b6473c926505922d9418785f30bc63bc49848282814300fc1b880830c961a7434f810502ae0b640bf8231046a036c12880a11d4237447528ebb1cd20b241ad81f4814308dc32582d91c7609b402f80a106be026c93283d3061a) (ReplayFast.packedGroup 6 0x37bc6f88dc90d4a1a7c90d8ddf04b608f49348a4302a628a42d68eff1c0100fe0068103000600fc050871303fe37cc0a38080814300340a3800d0006028401f800d029e040c32582d5057a071c0838081807e47340018df91bde02042d58e0682f3087c77a402f805e004a040c063239a1a7471e8c3725de020201fc00d028e00fa082c69d0d3e08d201fc00d029e013c081864b05b20af4001803f23a237cc7878ed71d4e018c08281d1040a082c7618f17058e05dc0bc821723621bd4144808f011227bc052926f0a9606ca0bcc0631dae39fc77591a50b561c440528787186e1bbc7888f1b0be1041600180a181ea37ca041c0831c7500fe006803f0142015207ac053014300d4353869f24ed02761ae8b650436284a044c69d0bf9020e1e88083058a02245bb4085806e443a041ce6d1cd20d741618b76809f01240258e6c807f053c0018ded1bf2379413782c9001e381c0a9920c801f018c02580030d3a1a7c61b8dfd1e32106404586eb0f961c3c00781bf02ea05ec11a8dee801f1a74977400d8006191432586a50d3e003c8e6800d0fba373c7478e951bce3a2c87685ad1c7a3a4c210803f1d1a013c041820303f6053434a836d1d0e096415c8e9906b608e404a89f90d661344514829b064e43ea041ce8d1d1e192c1b6814906b6399c16a82c5038e25940c081e71d0d013e7468e3d1d26013474791cd1d1609ac0018de723b63a1404d835f009e07440fd920b2345013e7478e851d1a0d7c1b880031bce47b474691cd1d161a947438259047224bc8c381e90abe3a6a01fc00d1d2a003c8e690ed1c7a3a4c1be84211d1e3a2c13580031bce476c61b8e97007e0414742403f809a1a7404e8084801b003c8e680030c8a192c352800d007e37cc7878eeb009e3bf4041820303f61a541b68ec304b20ae411c809509a6053478a409594062a541798a42810700fc007800d0c96052416a80031be6041c0e3404f800602846f9403f801a057400791cd0c8a192c352803f009e0c3c0418095040607ec34a836d04b20ae40bc80f50ad6191432586950d3e0d6c60082f9159505e634f8f0102fa3b2207ac64505720c3c0bc80f50d3e3b340bec35b047228a20bccf0501eb134c0bc4083809e0c3c01f800d001e4734325869f01ea052416a817d060e075c041817f1cf1075e34f8e8306b60b145b2417d8c961a7c16a8e3b039a157c0a6834502fa3c040bfd2d70ded05f634f84d302fa3c14926896281eb00fc1b64095809e0c3c01f800d00061a7c6f8836d012a0d6c5fa409580064462027c00f239a00fc14091db00061a946f78ee71de2013c0e881fb06da09641ad91ad1c3a48ac04892691486203c1e991a2809f003c006864b01ea000c8e680571bdd00fe007804f007e0254050c1ff00b5025618780031bf2000c34e869f079e381a01fc00f239a000c6f781ff236e003c8e68e1d000637bc77886a70c8a1a940508ebf057200fc01a920500723924776841502420acc1f78886809f00340078003009e04146fc404f801e003404a8105009d05f61628344820b07fc325803f01eb005c93e81c6814307fc8f6404f861e38f461b80a102fa000c322864b1bee04141be804f03f21a5415c837f01ea05e634f8bf518560bcc56a404f9c7a000c6fb804d04d647348ed869d06fe0a3c94482371bd605e4949804f0e2d05f634e855f255904160018c371bfa1a9c352869f1bbe104c1f68c1301eb05348854095986e003c8e680030d4e1a946f78ef303fe025400b8035006e00cc90280390392392475f84131c3a3bb42af83ed02423bdc29e88ea812b000c8e68def007f07fc02b400d801e47348ed80030d4a1a74006803f1be63c3c77e8eeb012a02942d580f500ae00d401b8033240a09649158e0b10f103d605291cd1dd63bf40018df30d4a1a7410181fb0c523c5c76182590c1208e455540959dfa3a9c04d91cd05021a7471e8f091e1a01341be808581161bac027c7cb0ea603d4301403f801a0dc400791cd000600fc6fc80951d5900fe007800d06e200fc02781050109043e0c081ac810b0dc48e6828123b61a947738efb1d46109404d835f010a00cc02b81d1040607ec3148ef70c1220dc0ee40859d463754353869d0d3e05040878e1c809f003c0068371007e473414091db0d3a38f402785ff0c0a18640428105861e041402a41118136023c70f41058d4e1a9434e869f006a00cc90280391c16105445b88bd07a222c2042cee71d460c447778ef70136013404586e70fb21c8c96c81d103d247b475f404f801e0034110403fa39a000c34f8def1be237a418781d8801b003c00186510c9600fc006804f1be607fc0be804f1e1e003c8e68eeb001a02942d580031be607fc75391b70809013e006803f001e000c328864b009e37e40ff817d007e013c0bf80031bf2003c0ff800d1e6247347788c2d23b61a940828f291e3a189c20f808b010a04420bfc04902ae39e2088c1ff0dd21bb43ed87b50e2a1cfc949817f257d02168e68ef1000637e40ba817903923b2401b8718809f003401f800f239a476c328864b009e07fc08881f5010a05f610e81050c4a077a042c30f010a07fc8e68c2d0d3a1a7c0828605044616ac614817d0fb61ecc2fb854703ad088e8d78eba83eb07fc8e68ea3011e46dc70e4111801e47348ed803f001a013c0ff8111043a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d2439043b18e921c1a1c0c7910f1d0dfe3c8878486e31e443bd435f8f221dca1a2c7910ec10d0e3c8870486771efc3d643218f7e1e8a18ec7bf0ebd0c463df8798857b1fb415e430f8fda1e9a186c7ed0f3d0c2e3a1876885471e1c15142bb8fb60aea183c7e90d450c163f386a285931f9435142bf8f92190215ec7c30c810a8e39582a280271b2c00942bb8d86004a15cc6bf00250a162749164850719fc34b42818cc64472136c69d0b910896332847484471a742e642218cca11ea10fc66508ed087633284728407199423c41ff8d3a172a0fac69d0b9d07a634e85c683bf199c15f41dd8cc61a520ecc6630d31075e34f832083671a7c18e400f8796003a0bfc67d0d2505f61c583c08007000c703417980063802099c0031bfd04460018dfc821b000c6fc4107800637da07ac0031be9039e0018df081bb000c6f740db800637b2052c0031bd502860018de8813b000c6f2408b8006378a044c0031bbd020e0018de68103000c70240698a6a008202bc5d30d59013e3df871e80570b0c015403f806e0152017c7870e8100ae137804b25ee469438787cb0e79003e0068151001a052c03186a70d3a1a7c04e835102aa05640079297254646c40828141046e0a2c00b85ff236a00ac8e4802f01121f72017c00d013a1a7c34e8351001e46c414585ff020a005c031814b02aa056494b92a3046e00ac8e491b5005e01a2015c00300563792017c00d0d3e02741a8800f2362041400b828702b2000c02b910a801f003434f809d02aa0d44328864b0d3a003c017803f1796013c040828d041617fc6cf8571011646d2040c00d02aa1a745e591b7009f000c6f282c71bd900fe00787dd001a05540ac8339068a134c0769300805f003c3ee800d0d3e02740ac835102961a9c34e8141005e020c01f80db121100fe006815902aa0ce434e834509a63b8405284a2805f000c885802e801f003434f809d02b205541a8814b06721a74007803f0066020402790ed0bfe0a3402b4081801a052c04e869f02aa003c1a886510c961a74040800d0296055400791b7007d013e02780630d3a0f4c26993011dc23bd40bc826902f630dc8e986031e663cf42a38f24807f00340aa804f02b2052c13a869d007e3a247428e991d1643b470882691e064b24301808f03c6039a01fc6a7001a052c0a0809d0d3e055400783510ca2192c34e80a1007e0206146820b0bfe020201fc09d0d4e00340a5814101421a7c0aa800f06a21a7401f85ab236a17fc14580db116e086c43840dba3d2382a01fc03f1d450296980811d1c61028e27a8a80814300340ac815506721a9c35283d1068a134c9808ee102f238c41638c37023a104c450400f800637946f682c7001d0276928800c81131a7404e80890d3a042406e892281131a7434f86f081071944325869d03a20a34102820b011215c48da808309a602766ec808b8bd23662041cee11dea38c47668f3d04d209042a59214810315c48da80698bc6376201fced31c3a047442c81e303aa3bdc8868ebe805f000c6f487dd0d4e1a740a08ddf023a2422015c0031bce37a48858deb1bbe029c015811d011e01a408686dd0fb21be2007c0031bda37bc13485ab001e381a006c0030c961a9434f800d0206053c01f836d05aa0af40178df91e1e3c0473c92d706b62d9404191cd1de2086c040825b04b200cc8e14083801a00bc04181471d59020e017803f1e02495476e836d0c9600340a782d51cf24b5c787835b0d3e2d94412804904ca38ec08182bd0136020c77891b1046e479427d81531e59020e8d2821b238d00be0068147005d020634f8a13067a2842017c063001a040c325814f05aa0af401f836d0102022c0e8802f23a23a9c77e804901063b5c8e681fb05023bac76185ab0472029478491e481070d9408191d10092018c15e869f058e098c5be8b6507a6479411b821b23623baa017c08b03a2003401f808100c6040c325814f05aa0af41b686a51c760f4c1e8802f239a07ec1408259010602740508e9f1d460d6c16282391425028602482810206192c0a782d5057a0db406d921b0141027634f8ea51dce0b1404e40a180920b14088408380c6053c7348e7102fa0d7c050402f801a040c325814f05aa0af401f836d1c760f4c04581d10102018c34e869f009e47bc1368083005e063c0a980a301ea041c09991bb022104ce0748e4082231a7c04d835f23462d9410d80e51c91041e00686a70d4a486c0ad841481eb38ec34f8dd71d4a4aac782835d0b5a13445b2830506161acc87d40a3829e39a4738809b24bd022e006803f010203d400640818c96053c16a836d000637cc6f88de5020e0d6c162808112ca47340ed8dec805f0dc40a7804f0c960b6403181d1020604cc1368e3b07a60f541e8817d02223a947508e9f05921c2c96887110f0e1bbc365808b01224b94051802e822309b40a7804f01b6486c0bf40db8222036c0d9835f2456468a0d9ce1f1d823b9c120802b23ed05fe0bf809b06be468c11b91b101ca48e411c8e4882ff0394725417d829e39a47388e6b01360d7c8d18237047246c4737410780c607440818133029e000c3258df31be237940a3826500920dc49168de901020d7c8d891cd046e0b648d183d31c5502868e6869d009a20d473b8e3d1d9d02060a780031be237946f4835f010203946f140818006) (q (ReplayFast.packedGroup 6 0x3a47a84e5781fa03e40788fdc9ca711b43564e4f8fba1e22725c68103b939262238e49229e4522724c0b90f91082e105805a8a87061c5b88289045d06ee2a181ba9c830c7c11a4e3d81a2032c274821c8abb10d42ae87669c770e141f04e3788aa09a61c98656837f09a40df496185f60bc44b04e318cce444a716c16d1c2138ae164833b0b5d38a619d87829c4f389c05a80b911e9389e44880b71645388e34f86ac9c3f19b43474e1d889e386e34386569c2b14ac23b4e1189ca1482406c4f3101a18ec31b85af234e1ada406c4f3101a37fa706c66b0d1d382e31d845d0945381e3558e05828204fc01d8078863b0b2418e83f69c031a1c24d4dff89e6135a6fec36d1bf309d43074df78b3e07726fac4230f7537ce89387ca9be31dac3ba84849bdf40dc161902c9bdb02dc6184deb8cbe0a841a086929bd302cc2314de79bce3ef41f58fb89bcf0fb41f7903a9bcb19f40ee4de3a06a0b1c8424ddf81b2408c07e8f689bb73efc1638fd29bb31e1461b4dd789821dea6eac39b08ed374e1af84609ba30d7c15f4dcf8eea45226e6c4eb0825372e2ef86b88e630c443984dc98166050a6ccc4e1097a1d2261dc52b08e930de25b8c358892118a618c447095a118a616c4ef09b115562aa865698530b24369860c8f7b1ef41644c2785920c4423b4c25832a1f2a610c33b0b61304e90f86b88d270ca43494bff85921b4c308480b8212202a5f1c4f309b11b5636a846297c311cc3f84bc988922e9e39087e296f71e142304b71830e07220f7c1ef0a7a269a5b7c1f9021d2db62f786d10fde2842349c21b0d252dae0c5865696d3195c0c5832296cb436c25784f105731dfc3c5850c8097012c0bb82b895bb2b74281850920b92b7685e850720b528c61278078942319cc35c49ef849a060c1164977803a20b42f380cc92c7258c7c881e12105258e0f981db03e23e2248fc58919f1241e2c1857f19e51fae3f587cc91d714ac25148b78c1e22ce36987d491471dbc3d548a1a4f6136241fc1f50ba60f82085c04101a1029e053810a906f174c13648359eda16ac7b2482f808a0082416c53110571a1432b48258b62203e19c8217036520361bf87f50f060cec2f185af0fdb18d435b47e986de04ec35647e7869206ca27dc4fb0be61ada3f2c4eb00e605123f0c7e10fca25842c58b568fcb163c2c489588fc32d8c4af858d16a91f7687386b68a47147c29184e308811f6e19c927e8fb322cc1988bf08fa712a48b446f18f6612a427a87c906721db437847cb8a5211d23e4c4470952118a3e3c5290bd211d42a987c3861a1e4a3d9c4470f651efe22384a909ea45bc23147b58a1a0e043fa47b3895249c4231876f0fe11ec62c6868e8f5b138435640d589c20872067c0d5002a033a3d3c5e30d711e9619c927087a70f4c3c547a386761cf218bc325062d1e862e886ac8f3f0e2c1e14799843a1e5e327915c8f23108c3d543af831e44ba1d2c3a500320eba3c7c2c90da6184a3c3c7b1077611ea3c2c35f06091dee33f915c8ef313cc2864773831e077a3b4c76d0f2a11dc31d846089bf13e426f4317867a0c5a3b1c69d0d591d862ef86b68b671f7c18785b28ebf1a1c252475d8d0e0b523adc28d0c51087e227821e8eb343cc124475385921d3e19d85b48e93113c1124747861e1c6a3a1c6670d591d0611483228e7f129c28e473d8bc616ca399c17106dd136e27984da8e571bb4394c4490e471e04390c76f08c51c7e14683728e3b0ec41834717834644ba38ac5bf0d591c4e1cb84768e230c3c3ef470f896a118c23080b3072e051420b815d085a1442385c0bb02591c1e259868e8e0b0a2c1b94701845209b237dc22903651be6031805d07e51bde06381de8deb1f443d546f3850e0db21f9c43107e504ae0b1812a8de31e2c93f850c8ddf14ac2da46ed88921372375c3e307ce0e1488a46df8dbe1d421dbc3b71cea01421a3c52f03d100be939802f068d1ba627281448dcf00cc03b46e38bb610521d6c045035a06ac00f80c707591b768bd81aa8db7024c01683f100d917c602185f080d314dc03446cf89ce4612366c4e90d590e361c7838d0cad1b2e17f8c4e8d93138c20646c7889e0872361c78109ad1b0623886ac827b04f435646bf8ba6088a359c61b05211ac631186ac8d47139c3564699a25e035234bc37707691a561c483aa8d271b5c18946458ba2088a320c29b0625187e30f86ac891b0e0c24683c08c33007c1d44609a24a06b22fec6630d5917de05e819f004117c623783aa8bcb006c0d845cfa24a06c22e6c01b22f606c22e5d15709ad17261c183aa8b8f175412d438987120e1c32b45ada43e1ada2b5c1bd23f60eda2aec6db00a1151602e91f68a870134360454189d644e229fc4e9226d1356020912c80a3011c02844a38cba150a085c05f021506e602581b880db017403643b9809a0ee21dbc04d076d0f6603183d8876b01341da41bf809606fa0ddc04b037506f602581bc87af018c1eb406b80ba01aa15bc661056d119e32f846688cb197c23244638cbe118a1eec06307b9118632f84608903438c870447b865e435a23cc65d0a8911de32e853e88eb19742a044738fa61f1a21cc7d30f4110963e9877888471f4c3cb44058fc21d721eac7e10e390f4e3f08700879f1f2c3d242b98fb20ae21e6c7490e8d0ef63a487328777) (ReplayFast.packedGroup 6 0x453c1fd85fd23033f4c6a1916f0cae22141988b651e021a1c59e8b47158213cc0b1833f20a945be7e98643094a22145b2c3311e022cf45a38b5716ca2cc28a7c69f2297105c354914a96cb058c5b24f199e363c626a1d16915cd1c663be83e7070a0e4c1c883cb164e2d0444a8af316961bb43bf878b0e311df621d86ea8e33058c8a78417085a446a075c3e7028e053c00c8391226e1a7c89883cb07fa10048b2852101d645ba281c503066a0cb446588c9119a1c2e3a784da8a07198478085030e16350c47a877d1a751c2e37f870b1df51bfe37f91570dda0bcc6cb4503991e23346369181190d03ae29082170c5618bc35686030cc6190c38c84a501d6131428188caa2df00648b7477d82561df426d518189b645c63be870aa2df18ac31786ad0c06198c3218719094a03ac262850319d545a65758aef0dda1d3e295874f0f05459610b862b0c5e148435686590cc6190c2528603098a1c640758503111e2d2c5768fa79f4e2d1a89bc28b226e44e28a7c6a907f6452e315862f0cae156c301513986960c7a89bc31b24d944b617789e89dff2bcc77f8b609f233e446a845b78a5a17bc2db512b8bc61624755511d89ea143288cc33d1865416678090590b65443e1af87d71c1944362c78cfca2170f042bc4e09894e457247fc8ff1ade3c94704510796be2d4c36885891e3943b62f1918aa1d3198479182f321c73c043888dc0a1c316247a050d79e021c446a750bb9e021c446bc50858952335a82ec8d505c222727c8c2f318d93b2e05d8ba69bf70bcc6fd48a59f223b2c82e88cd05ce229282ec0bb0f660bcc63d4ecb923a3b2c6bd48a985ce22a282dc89706622bd282cc5e316a940ee9388b34a0170cec3f986b89fbb3d2c6384fd38cb6197c5954f898bd228423d1cf0105921e8c6d448cb9f120cd419688ca9f7f0bcc6d54fbd9b660bcc6494fb9968e223c5a58aed0cba3e9e29583310ea53e267c48f919b560bcc6474f898cc23c0245cc327066a22e25e8c2e117a13d9625381d89ebb0bcc6a84f4b85e6356a7a0c6d10f9e383279ec89706562b7a79bcf0113820bdc6a84f358f2211d2799c52b0b6a1eac211847511d216244734f31896a33d2797c8d505ee2142796c3d31df53ca632f84b519ea314c793c32d1e013c9625a8cfe9e473c043888c9c9e430cb44614f1f866a0cb44684f1d8f9e1a3a78dcf1b066a0cb44624f1b91120cc45734f1996462c9c78bc65d1e013c5619a8f009e230cc44424f0f912a0cc45794f0d81763c2c38184669e17058c0944ed799923c046624ed39da63b5a1e9c0bb07a53c2664f8f0785c22e02782c4a918893ad644c82e710fd3ace145836c87a7058c28883d3025138fe05d81631c7d38e605d81631fc60d6c7f24e098176058c7f645099c1238e402485089cbf0b845d94e55896a12a466d4e4d95ea2b1c1738b629c8f09bc2a245099cbe39347288e471caa3784016826f084e02342a245039d66140c2848eb49e073fb48048507201d3c0629587529df70bcc48e4eaf85e6249273dcca91bf70b845c240eb9cf63abc0758dfa95bb1cf444b4505894e1414281850915ba117c7f745059df642ec28290589d673acc2838f389dff0bf44ae46f595ee1bd42c6894a9dfb2d844ae82eb15891c46388873c8deb2bdc5798aef1c1a14ac37a85b49df7117c80585051fd5157604c855c8bef069c2fb45cd815a17323e3c57d0f8d3a063398e809def026c8e04ef58656460274fc5d51d3d20362f1880c92c30bfc4b04e1d8cca387248fc57f123d137e22584de87af10641eb4e7189d639c2779c57d0f953bc619f9166822f1a7c08b801d1ddf1a741f3815100193a762ac8e9c8b8317048a54eed870a080a002c54f00093bae218850a9dcf06641244ee582e23842771c0b918611e6635587989dc30abc23a4edf8cea1ada76ec5971bc930962bd81dc907f160461241cb8302072a0dfc83f04d906ee0fc9194800b00140dd417b82f606fa3ecc7d9064a0cac46248c7864a0cac4634edb873623aa76cc335066e283a76bce571ece03a47ac4ed589c20892769ce5701e603ec7a64ed18f020dfc21187f508ea18d435d458f8bd2178c67b45858b0a160c2c789a88b0b26bc2c28cfa9d9f0c8c126913c9d9b0bfc17c8ae29d9702ec3d94ec799ea163c4d34ec387362672760cd570736348a75ec57d0b1233ea483ccf5120e33ba0dccdf50c1d05de0bb826f03713aee54b839b14e93ade0c181ac9d63195c1c48ead8a660082755c66b21d21ada754c38307813a9e25a917c87af0de41f583d6830f061c1174ea58ba614d41ef81e89d473a8c7528865032e21d2752c193032a2242751c84910ba06644254e7f89ca39fa750c181039d3a7e11482589d3b193432386510caa08040c4c18903913a6e25684b11d3312cc6a54e97853243ea74ac4eb02893a4e27382029d2311242304e8fa2e21442746c5170d593a2e27487489d13133c2668e8589ce113c1014e8382ee06e2740c5e90aa139fe2ec86ac9cfb003c0864e799f4e0fbc7a54e778caa193425045778cce440a2b9c5770c9a15ca73ac4e70e9139ce33586b69ce3176c0398416876f0df41eb4011833211e2002c011000a0eda737c52908ed39b60ae91729cd719d491046d98db246e41da4e698cfe0772733c44708c139960798f5c9cc303b47a64e599eba))) (q (ReplayFast.packedGroup 6 0x43f437f4e5181d623ca721ce290dfd38fe3dc860c96cb19cc2f486b691e71a7c33186ad09c6085c1e588f316c935b6594880d164123ce71f866111e219846b6866111e62034388833511b923ce4548cf291e3435c19a88f111e522a6330852b1e0216d419a87af1152242a71fcb011612203457f4b6587961a7c33186ad09c62c1c6758cc90cc2239419a830506fe25c637f8ce28e57129c8bc436586ca37822a2c67d0add0d961f3801d0032034c1c28393072217fc89882170796165c4b88b07189e0d9412682010e5633ac66488e50176058c2a28b6522c239422a2c2370cfe3bec25281550a890d961e582170bfe0f9c00e801901a6165c1b2897192e219847218e3f0f45390e19a8f209c7f198478090d70e2236546dc891b09e617bc05d901292e33ee478c865f15c638fc198905886cb0f9c00e801901a62c1c78f8ceb07ce0e14627839307220f2c395866107ce0e442ff9131042e0f2c67e83651dae335c84284f511ca198478643658cc219fc77d849b094e4a144b88e4306ca182c747472b8cc61a7c10b81470cae1a443954eaf866a0cb44694923924602ec6ac4e7b95c60cfc55a4e51a10a447466b4e439c863fca723c5e30bde33e2721d0130a0e403271fc88d101a225a71cc6611c4e0ad47804de183ba1a6c33f84c69adb1e8c19a88de91e323c440688fa9a5713cc27a8d2a9a87178c2f78b5a96cb1f2466b4971a21a401247fc68f08923cba454c37f0dff11246ff46a9889237fc25a91551c1915a6010845788ae195a2b0c4490dda4564230454389f235b2284c0ad05ad131622b80df0ebd03ae89b8217079603ac284824f05121df426286a907f623fc2a186610ac20d3c37f856911511bd637a8db28dff1bfc73d454387ce007400c80d3070a085c1e58efb0a8523fe1f383930512007400c80d307221a7c2b0814b02aa3b4c32b472b9e3e4a147928f0319d515a61968f0105b60bbc4b845458176058c7f28fdf1fce3edc7f78feb1fd23f840188093083a013472344c587ce0e141c9824d049e1df4144801d0032034c1c891370d3e44c410b83cb082e17f435886250cb2190c029831f069e052c0aa8545098a23fc1968f011c4e390c7288de103de398a262c4c51fb91516571916f1df9142607591370a8a09443be817304a21df41f38019044e1a7c284801d01a644dc1e585690e5623fc1e582170cc20cb478082f319e923fe10b8561069e3c2482e472b989e3ef418f834f0e560b6c5d9472b9d5e058c05d82f31fde1bd62798da08ad30f9c34f82270032142458383cb042e44dc7e983e70efa007400c80d31a861bd47e983e707260e4434f9131042e0f2c2b0834f02aa45bc5b286568ac3089c720454581d63bec1e59131226e0f9c1c88393070a007400c80d301d61a7c113850904be0ff42008eff042e0fa418f8339069e055428286610a8a22a41968f011f7e3d74302872b1c7e43742b485610c5922a633088ff05322e0478a889c8a8b39ec7de8f4b0c0a0fa42628545115224922a2c0bb02c638e43d98fef21ba13cc3418d648a0b085c7e985051a86151432b86f51fa62d965b28eb49e5f45546ff4b65842e0cc45b281631e021a0c59e860316a213cc2f7906c8a0b2c9c5a088951e1e2bcc5a5850509e63c360b1917291ff19844658f0d1e3623fa786c6611e12232446a88cd089219ac29591511bfd3c2633083351e023c226a1caeb11062bbc5768d4309e63c0408f81231fdd3bfe2908efb82960c7a71fcefb1c7302ec0b18fef1fd23f8c7f08feb083a013413188a5813e025a395c4a511491bfe17782f313e11bd67d3888e8a8b085c8b745439fa63bfc78c85430a8a3c045ab82fd12b11516198889905fa212a2a1caef15da141437a45098bfa38e42008427835e097a075c3e7003a0064069838507260e4489b869f2262085c1e583e9046e040c18d814f028e03ac127824d05121df47948f2d0cc20f4c1fd86250c3a1ac402986430ade150c28492851c4e3c04465832d1c7e3c6a1e9c661042e0fa420b86a90cae109c1e98f1b1e6d0f4e21386690cc2007400c80d3042e15141968f0107a6278417b8daa87a70cb41e986ff1df50f4e282832d0af6186c1e98905123a1bb48aa868e8a8b232c282872b1e5d109e00e801901a63f7478f8ff1084e3abc37f8fbc884f3c7c30d8eaf1f7a0f4e05d850502c60f4c7868fb71fd23fbc7f98fe51fbe024c018804d084e09cc2a24ff191a2324c64d8c89132e13cc05d81971ff91bfe28280bb02c63c347858fdf1fe214f437f4f2d87260e4489883cb23022c1a794c3e7003a006406983930722198c2fe865707f63b4e33e86030c4e1a440298ed29e4b198476b48ff98e23c0463640eb820644dc113869f01d61c6612f871911fe19843be83e700320e141c98391042e0f2c0d78e391e4a0cb4780914b085a3d74674832d1e623cb2781c5051e053c9671c86610efa085c1e588cb1c7e31b478d8f009c7f3ca4461872b8cc20cd405d8f010e56321a71cc5990bfa0fec31748ff8e32097c0a3831b020644dc113869f0efa0f9c00e801901a606bc71c842d07f617f46648c4f1f7a3c7c79283d31d5d13166278657094a131447f8ceb095238fc79c84f3121138e63178599189e33247578e3919d51c663be83e7028e053c18d8103070a0e4c1c891370d3e44c410b83cb0e32) (q (ReplayFast.packedGroup 6 0x17c02e800107f60ff40058e0f0d59002e00083fb06360f9c00c83fd07f60fe434f80eb00ba44dc38c824d05121ac431280531c4a385c71981ef1bb9000600583d30bfe198c11388f301d6017c02e8e23080200047e48fcf0c0e182c7e68fc5052a165c2c7400b844e23cc0758605049e000603f800b0002021c02f805d07d210041ff8fc91f963f1c21b87670e9a0e7c06781731f6a3f0428380b91041093e11388f322621a7c075805f00ba085c1e585fd07ce007400c839107260e14069831f029605541a785050a0637ec423422791e6089c1f48e41049e0f4c18d840106ca109a1e9d131042e0f2c394431ba262085c1e58e230cc61ca2127c24f003a0f9a127c24f080223cc0a38e410636089c34f80eb00be08dc010814f0e3209341448f2907260e441ff84012262085c1e583d31e591c66113869f01d6017c38c424f9c8223cc0a391310d3e03ac02f805d042e0f2c2fe83e707220e140a78417049e459428188451082201c41e884701761c8a479c3cb042e44dc89888f30e513d760a4849c987b30f449281091b413d2e33e85789e7f1a0c2bc4f3786562212799c10911c13cbe3c88ef29e4f359c5e684f51bbd3c8e17082f712e53c8627c84d69e3f16245844f1b8cea13e49104f198b2e07625f3c2ed17cd3bb601080cb1dd93c3e1788c9e9e0f12ec6744efb897633aa770c50d22821a3a76bcf1f1e1d394627a8d609c8300641f34e398b1233fa6dccdb9159a0c945714db9865a0c9c5f640eb81d6008a6b6cf251b652b7600c81ae92470bcc783491b85c22df248cc6ef05e6321a48ac2df179d242e143825e92070bc4654490188aa0082230c46708c20acc70540eb919203aa47fc1030dd923e61738af091eb0c3c3db48f18cee0cfc35c474f96ae1d3c5a748d3838615ca464c07309d6044c77d81408e1f112427586ff0f021dfc3b7878b0e1d22a617f8af2903f138c2fe40eb81d6008a3fec67f09351ebe1708bca8f4707542a9472186be1e6a388c449096a1bfc79087808cb3224c1988af08c8f160c70f45b78caa193424d44fb8bd2160c8c543578c7e118a091d0db22b21f22075ce5101d644c41e585ff02450a9e27d83570cc216dc76b86610c8e1c4419688c9054e2332323c661066a0bcc79145b78cc2438c19a832d11a90d5e7e98f1920b21cf42f1833b0f521fcc3dc85b70cd61ae419c864706620d5c44886498b12183a323cf0922d116de44c833115ed13ee27d88d3066a43a227dcfd31e35048e10b872909c6089c34f86490d5a19643218647024613ec2db872121ae0cd447e88f50e7a14ac2c487ab08463b82390c6430cb21e8c39087110f5e24642248f4b0e791ebe25384ab0936236a390c33501761ff43a987210fc51e8e321865921c60cd4486891d08921cf42f187ab1e7e1dbc27c89010936129c2318e391e6516de10b87a30b6e435c19a88fa8b6f085c2db88d31236242c335852b089216d43d587af08e60dfc14c86ed1156040c1a48e408b6f0cd405d8f010ffa365422484630ee20d7c19d87d70b6e38346dc857b0add1ff625384ab093642ea3d1c927066a438a27dc4fb05f2356a27dc64909f61e8c472864909c60cd405d87fd08921f8c3ef876f22ae118c37684a702063bec28f47fd9e4e129c255849b1ac91e8e6d0892508920cd405d87e30fbe1dbc8ab846309ae129c27c849b1b0513ee6cf89231b8e112427d84630ed6455c376810305e60b8418f8ca706922f9a27dc4a70956126c6c041238e52192411b87a320b2048c58f8889103e2ca45958b2306621cf42f1866b0a5616243d5833b0f52108c3f987b908ea13ec35c860d1152183a091c649046e23c4091888d0ffa22644488add0a5616242f1866b0f560cec3d484230fe61ee423a84fb0d72183430783551153027c0f382652345048e324812311521cf42f1866b0f5e0cec1bf87f30dda3c5435c48a9967a3cdc25384ab09362cb2091cb4508921cf43d587af0ede0dfc37684d7024613e423188a9167123c65a1889716aa112429585b50f561ebc3b7837f0dda135c09184f908c62cdc454c4a709351e8e5b08b5316be2d0444a8b270cd6162422487a3220e1a3c3e7876d0efe3cba3d1c4a70956126c59a47299ada198447c88f10cc21ca43d18335122e243c48a8903054f1cf4335852b08921eac15384728e531ca445488ff096a203448c4f4b8f563c863b782b108c5246679b890491ff203448648a98cc20cd405d90e30ea61f8c25a87218c761c82394c7291152246a394c661066a02ec8718f01096a1ca46ca48f98cc223fc6ac8d471ab634f447c8d4d066a16243ef8f4122ae129c2578dff1a660b842228e01176523fe33088ff1b66369c4898db10b120cd425c8f4091ff3c847a58909124a23fc48c4f4b8cc20cd405d8f25096a2f24793d0e11b253c9675a8da09e43367c4918dc70e471bfc22484b50e4535b67908f251ada2c7a792cf25168e2d3c5a684b91e6d3c967928f27096a3cdc4068b3c9e6f14ac2c485b50f561f447064f2f8dda048c2314f27901a2d12792cb4316aa1d3e3a786fe9e432d845a98b5f16822d2c59388ff8cd612d42c488fe91a7198448d8f2711a5228e45184629e37416c7808b549e2b0ce4784c103063d3c0e38e812e9dfb14a42be8c26884f0a5421347298e521bfa76bcf1b21ad3b4e3c284649d6b) (ReplayFast.packedGroup 6 0x1d8632f876108fe2a5c19987df22ae1bb4081884717a11d8632f8a8f06661f7c18782e105ee383c5e389d91b221d3e1a481c310810ff61e583fd168a2d3c3a786ff09e6085c1bf87e70fea2b248b3833903650ff61e583e307fa2bfc580870f8dfe13cc3c1837f06761fd4377880f22fd0ff633583cb11222cf45a386ff09e61aa4387837f0af60ff43fa87610c4d1c4619988ca884f403432f91310796109c38888211046293c64b88ff86663ad2411c4490cbe19ac411852b08fe29141998919055643ea23fc65f08fd208e32f847f191d208632f832d05e638844118f168e23197c3888a43191a321c19981990cd614ac48c87e308460aac391ce0b21f51c4689883cb065a197c1798a951c42066400580230e22177c2f7857b1b3a0b6c2b981c3179d109e410842715ee2bb437f84f3096a1c8c3bf878b0ea703dc28644278cbe109c5078b4f065e3ad2213c65f084e2d1c502852b065e1d4c411c7df042e455c47f48218cbe2cf459d8b4515d6280c25a832f1e82002c2bd857f0b1a0b9c2ef8b3f12aa234c55e477d86660d1239fc32f0609109e32f86ff09e60dfc3fa842706091c4664682ef13bd11fe3888eb4884f0d548bf407fa01a109c03f81190cbe0f2c23f80bb066a1cfc7f283e30efa33c452f81990fc61f7c3979157056e0a645e986ff17951cfe23f8335017604641e5873f0efa0f8a39fc65f0e7e35b43a8c65f20b206643f1872f08461dbc15b863d0c7e385c23a473f9b4e36fa23fc1190cbe0f2c5a08a0b10460cdc3be87df16960a768ab86fe81a710ec1f1407f8232109c76b83cb00fe403432f8b070e7e0f9c1f1801f003a00640d880d3053a10ec3ef915712e233aa14ec3e7070a0dd434580bb2262208452f865f03321f8c7fd8ff91fee3ff4397876f083a01341ce82b70c7e0a7c14e8463057611fc3a886969043208464d481f903e0f8a410cfc11e511cfe05d865f079641745568dbf1b42208422487e31e4a349c3b78db308c6138c39f505d85e6313a82cca910e462a62806c00107c5369e6c987231b4d04be033812e884f0f8c0008bc9084d40161a581b29fd7040c0eb4bc987ce0d2c00f822f036516ce1708a14884f16cc1f180011fd60cd405d865f0d3e0f2c21384e308761474253881f17921f8c2118fdf14c52f2632f8bc91b2d109e19a80bb0cbe0f2c213800b0fc61f7c2ef85ef0e5e1dbc8ab90050332008c15b857b0c7e118c253869b19da1bfc6735005a262298c1f383930a062972213c65f22620f2c71083e707261f8c3ef876f061e383c80285df0b5e18ec23184a70ef605fc21350058a0633ba7f9ca950dfe2a72710c65f1b563ad46cb48cb8332008a2d9c3e300023fac19a80bb0796246446585df066a197c4918ff30b65232e7f580bb066a0f8c00088cb1233197c71048cb8796246421d892311963fce10b80ea92330cd432f86270af62464271851d094e3d0248cc65f1e8212d467448cb8cbe0cd43ef830f0d1602ec08c88cb0e4624627f7c67f0cad1df61f3801900ea1df27f5c3cb07c600047f58fef1fe30cdc4fd4fef8cbe3c043ef821722ae2bfc47fc8ff06453fae1f180011fd60cdc5034feb87c6197c1e587e30fbe1dbc8ab8119167a112437f8b4709c610ec28e84a71c4e118a7f4c2f314253f9e10b86ee90430cd44104807900e1e6a7f2c7e706921a047d34fe389ea1ada7f0c68105a5284e1708a129fbf06643a34fdd9bca180a7e9c4bb1a8d3f3e1a48fcd851a0db27e5c68505ad3f2670785af1126177c2c9862696f7197c5bd4fbf8cbe3efc18249118a5615ec2c9847512221e4c1878e0e9f8f0ce49104fc58fce0d247d347478a5623ac23a83970af6105c313862f00ca177c13a85af0e8e092a7e0cdbf1f7244b21abc357056d3efe1af8ee29f7b10ec290473f88761cfa710c7e30e5e1dbc71082f314753ee63408e2e9f6f17bc5ae4fb58876189a6eec6851bb93e9e0c382d29043019c4104f2d85b62ea2794c2db17b53bfe21685df0c4d399e4fa82e713f139062118c2508e90fd6253817e868b0e6c32f83050fc63c041a2842307ea090476d48218cbe0e6c4104269872209a271ac2c90676383a719c1dd0b2633ba717c59903b938ae61280229c4b12ac25a8d6a9c43197c0cc8023056e18fc70bc68d08c5383e29685ef0b5d37762c981dc9aeb15ec58acdcb0c4d257619b833113f123ce253869a9193108c76d484786920c7a422c34910831a14169483d83323b6a411ca0b066e208a3acc0670eb1208e32f8a0b16a62c5c1cd806710430c141a283f4876300f403b412b87620f340b18331064606cc081833902560d9c032827504b5201e1af84668f0b1a14267849a8ecf17bc005474d872614e2394c2db17551c661708b768c0f2b941738ab68a0f456c58a450586720db2281c5930a89109e6d284a91ae91006144862e87ff12ac66b43f98f0a119a1e9c447174d0d961cd8e6686371a7c41642a796a616344ae424f89ea45ca113c2db179d07be2ef800a81d70d3c0d940018002021e19181510365008e2959218801714ac71540018046232401180eb042e0f2c34f800109c617f400583fd087617fc04382a700fd021e34f805d21e20d2c7178e210d6a38d203fc05f00ba21044118807107a3b5c8b886ec8017002c00084e31dfd002e00084e3028e1482000c69f01d6)))) (q (q (ReplayFast.packedGroup 6 0x12dc57d4e9b897612dc6664e999d9a2c2c1788c529a7f34fc9468d349cab3a6472a84bb1d3634da74cce9923ca33b274cce991a5947962558cd0a3c7110c20b51df8226211a8eec43115f1476e2798b40a38f2cd456291c723b3112c8a451d393fa0cbc5724ae994020cbc57451d18a5a17842d851cd8ce219bc55d51cb95920b9457b51c993f60cbc57151c7968213c459a51c5818e45ea8e1c4f509e62cb28ddca0b065e2bca5afcb1916862d7c8dd91c187a2075a8dec4bb09662cba8ddca0d065e2bd28d7c31f029604fa8d2c11517a146862598cd0a33f2a549468a8aa33b0b7c17a8964a31b0bc48c6519981b2465e1e89040a31b0be416f8b8889bb1f7c8ab928d09ba315c1e88c7ea30b0f9c20a4ed7865a3b5a8c0cbc5174645c63ef915721d545be16f8bd6a2d3178c739516587a220328acc43119c945562188cfca2a314b42f788251421453e31b83390b6213647f5c2171fd5452e1e88a50a28717a48a1514589ea31da8a0c2db178944de1a482d29dbf13e476f512d888a087288ec44f097e08722c1c5e90b061832883c159063d438e19c900c83af1f7c8ab82c9067613cc26d8dff020618ec31b85b52442085c0eb473d8206137226fc73d21c6085c19c8feb09bd3c862258f20a1d3178c33a86b889bf0cfc5e284df1775438e2f185af0c6a1ae27d3c3490fce1a1c7d34f658af63d92842c57b2109372633087e305921cbc02782b7049201946e450e18b2e0a0286bc67f217715ec0ec5085894e0a0282cc199066644a2806c6811b213ac634f8eb09ffb05841274fc58d0a3f127fdc4f523053fe61a4836e9fef0b7c5e54ff38f0210948a447dd8fbe19cc2f484f50fb91ff622787fc9fbf10943c04fdd99fa16246784fc98206211a7e0c26723453e46196833314953ca687387a49e4b0b7c5e94f178bae17f277fc5d91c453bb634f8e1c9daf0ccc5224e5189e6394249dc199032e24ea3fec4bf0ff9246648c83e29d6b0bc46464e4389d2388a710c72f1c2f18f415b4dd3866621f26d3cbcf067e32326c8cfa7036535b61968333149d35ae34285330cad349e27c84f31ae5089e1138c8c92bb1954327895c80e3139c0384ceb8cb62cf45038aef168e2b04279866b065e0cfc9104af195e20cbc5044c8f940a0cbc576407180e20e8c20b4bd1845e0c8a5e4c2e715692af619a833310e92ace87b868e93b3066449c49718c7e24224aec1c50af1075e19c81d692330004488c6650bae139c711490f89f235aa486c7e312131cbc21182b703de128a482c39711d5234e34186568ecf0bb4559450380323bb20f7c3970166080a069c4f30f021fc426d807f9e2a45fa000c07f199200040f780d300fe456c48241ef91a60f8a000c07f07c6175c06986630ec2222400089ff066e2c8c32e913107960f9c1c9876703de140a3b3c07f01a60f8c2eb86630ec2222400089ff066e2c8c592865d07961d9a482c3cb198e1984707833b05920ccc52949038bde383c8d38a1091ff198c34f86810cad034e06988a91791232e1179004915344dc0434785833229fa069c07f1152034c17c8c7481a7232c3c280d311520cb447f83e309c6175c330807f07960b2446983111fbe29fa47fc2f31151234e2eb80008f0b01fc45483cb119614ac3c28c6918ea31ac279889518de23fc2ef88d291ff16bc8d38e7291a701fc89882e105ee2de44c5859511a51e16330913107960cb41798d411a9613cc44a83050fbe355c1bf90e721b637fc7788d37088a1e145db48cb80fe3e44454c07f15f5225670791a7084d21ce70a88419ba61e6a40fc4490ea3111c6b4470f8332065c49746a992ba2194197888288ff0cb419a833310d10aae17c8dbe80ff01fc2eb83e2853b43ec14c8ba280ff01fc155869f103d01fe14e82ab0cc601fc1e5900d08fe1d841f1447f8cbe244c484889511fe21e21fdc39b19710aae03f829d0556034c1fd8b61124a3b9448143fb81a60be444a8ee511510aae14e900d07960aac583847f07f636ca23fcceb0cd61bfc27984b50d520dfc3bf857b0fea1e2c35b8eff0a150aae32f8a911682364c6d08d8b0666066433584b50ea20c14164847f06be0c4415584611c1614ee29d90fa88ff2a445a08da11b160ccc3358ea687f7197c23f8aad06663c9215fc39b16f50a7615f807f0d3e403440f86630d3e0f8c3b0829d07f617f214ec3cb108214ac439829d1fba189a14ec52b0cbe15ec2cc8ea3122211d43c9829d0e1d21ce447888d1c863f22420c65f1122243c48288ff10e91d8634f91028e1f21c43888904857f403415f83e309c610ec29083e70dd600640b680748ddf1fd421346af860a43ec1af82ab08c5109e2f786730d6d0ff62248b7a857f01fc32f91310796403421383fd0e1e1d84295884108920afc37f84d70dda3fcc0818333108e002c3ef8bd70d5e0a6415e42bf8a561e0c1bf833b060a1bbc19982170fce289c14c8677057d210632f8a95121a0ccc0cc83450016008c68b85df0bde15ec8a284eb1b3a388c321856e8ec32a8c1998e208e1f197c1e5866b0ec214ac42084490e1e0f8c43983330e22002c78b90fb0af616342ef821705321d6c3f3896e90e721cc2758e230c863f141708a1e9083197c1e583e310820ccc388800b0af616342ef875b1345210643884eb1c46190c7e2882385c22872410c39b0ed1) (q (ReplayFast.packedGroup 6 0x1d141dd90fc8817102c081869f09d63c5c4188e51258632746ca8d790cea4a341bf87f51de21aec8718bdca58720c420581031ca24b3496892c3233a18c431984d906fe1fd477886b70d76178c969c339201a2f6a968ce51151e364c6b0832f02ce178c33a86b70fde1fdc1ea83cd21fa4b3e1788b3ca59b394463d842f190d4b2e1cb84a2a5934b246b28bb90bc6403419c86bca59319d493886b70672178c8068bcaa58f01941cb83cb2569290619990c09063102c081869f09d63c5c41880a314824b0c5448a93251a059c25882b8a587028c5488a551c9f19d4946837f0fea3bc493886b70672178c8068a229523028c5408a9102ce12c433a85e31acf393c2864a4181462904526842f148520c632e840b02061a7c2758f171ace20c295dcf292019359e19786d10fbe1fbc8ab919d25363bc46b3928d09b22f0431b8fc72019359e6b392ad82ce12c48b9529b89e613d46b3519d865e1f7c8ab86d10fde1d14164804f10663bc4633928d09b218dc91086b70672178c8068bbe98cf0cbc36887450592013c0b3917321fa12c49444833865e059c87e82f1238520c634f84eb1e2e20cc22c865d10621b443ef87ef22ae320421784d918fe18dc6334c8198ee322433a8c678bc61ada418c69f09d63c5c419845906660864418842f15d120ce22c8c811916112c946878106fe10943fa914924e2438c5c3483188b2086421792ad22f6031c633442f8cea112c946878106fe10943fa92710d6e0ce42f183d7a01a45245c2421988b220c463b8c89106619d4258852b0bc61adc3f787f50f2a1ea41c092af0b5e1434285823f0432059421788eb253630541eb514582ce43f613d8367101e0ebc23d50c1a1fa4a32805c6750cee2ef2735c65d258138f62f192ae814713cc0514dc98cea19dc55d446b8332372222cc4f32289102e205831f067244f42358681225e1162235c40b09d646bc18f83390cc62dac063834f08b34aec33092c51ca239aa205c4eb063e2f4434f8f1708b2052c0a08663003646bc00b913d08d644bc71e840b0ec11e6680592ae88d713ac18f8bd10646062c34f8f1708b223fc0a581410cc62da433e82930672061c89e84ff0d221ab4897820f081611ac178919c88d717ec32e91c32586350c860445989d646bc5e8801f00361164234846b17a2007c275844307ce1e6420652af8a5616c2735ce6b255d4b161968333148d4aee95d8aeea58740ec8dd921e954f17bc55350c1a18241ec29e90d4a57f066412492bf18752da634f8b6917a14b068938e14a57f0eec3ce52bd85be2e5295dc2e515814ae64a692b785d22ad295ac42d081d06de0db909098430b242958c20a5034a046345181a3022f42959cfdf09094ac6643832f151d4abe63d82e5177938a63768e290b5d4ab622492aca47b48f426c52ad89b249869308780a55711943908e1494cb1974532833303324aa672087e2a2eb129c8ba5299897e05fa439c44710e51df694c8ae30efa3102953cc4b05e22c0a952c2f116254a8e1788b40919323243f1529d85e22bfa94bd297253a0e6c95084b707f94a86196832f13f54a7632f91d3060a0d7c61b80b915f14a5e94b929995e612dc1fd8f9107f94a5e57192970efb0f443be8a3aa52f0b7c5bb52958cba26cc1cd8e1506220b241978a56a5270bec4d5528f832a48527f3d28f252215861e8839b1d2215843b8810306763f9c191529198960bec4d3528f98820bec4ce528985e22cb2942cc6d15ce28fc32e8710a3a70cb48e9528196f2319c7f9c44b1fe52dae34f8bd10646006c5b5527996ee315c7f9c4f11fe64a3293ac4490cbe1a7c05980bd08c649d40819278a4ff1a7c05e813724f32f441918b6b803e11645b552778cba008a90ac39b1d221c8423c4b8198f648545c052758ed60d7c8ab928d18ae1cfc53352738166129c2315041957e2cbc06c84f9208147de00b801b23ed49be09f814100760342936c4b1197d49ae2568cd0a4d3329c2188c60a4cb04d48bd526385da2ed28aad1550a1548f6924878081cb03942864c5986be48f25ffc27b065e2ffa4d9c9b305f631624eec9dd05f6322a930c76f24bf48b461b525b865e12dc8ba525985f6315292ac4550cad494e0818be2a4a33c545f1524f89e6112425a92490f021fc403f8be2a49b0ce418f52498ede48f2923c65f03ae0ff41e583970819034e3e880d2a48b040c91b52438cd60cbc8b9924186ba488291ed22d08c548ee67382ff188d45666588a57188e33948ac9233865e48ca91cc27b0f7948de89e912ea467178c13d8bfea463455c26c522f98ee0cbc540522d816645ea915cb0115fe489657d8b0715c627ec19783d10cbe075a8fbc0d123ed458e8b18e90a44713d45b24ba197420b744d9515587021f028a1ca1d05ba24e2552d15515222aac5118aa509e619dc8a1521b976634cc225921589e24522908c38d0ae9381e0a58e068ddf0dfc377520d84f6163c30751f184f6183a8c0c017003647c25d7cbaf230211245e248258f721edc3d490e70d6e1af431a8824a4170cbc57b48b38bc619dc35b46478b0622cc3235209a2ca474a903c0b9186d48165b685ef0a5a2092901c71f12d947fe6ad91c11a0d47e622484d8a3ef01e40a150eb889243aa5f1c44917c547d66b68af7065e283a8f9c4b719d944260a49108a3e303448d751ef9602) (ReplayFast.packedGroup 6 0xf441a243f58cba2774279816717ba0cbc15c8a8708961e9425891490a1a29cc51142b982ce13cc1e8889507ea3bc415c8a891436377454242b989620ae486d43f58fde1fd43bf838121b6143454483f515092f760b384f30da245cc3f784a709623bc48e09179177d2776279816713ba299c22587a5096245242868a1714e74aec3c449dd82ce0cbc17d86d122e61fbc2588ef11a2226c47dc8b9e93670a041728281043226cc6cf8bcb05f63ee44ed49b3817e197410c8bdd0cfe0a144d9828113ba0cbc1648cc106220ebc76d49dd97ba02fc32e821905020a144ee867f143a29cc7dc81dd0af64a52631c0b30ee526ce68a8e2f13652f7614082190cba2d645ad883315212e160fe81dc95232ee45488a1c96b70cfc33b8ef124421fd4917838122d52d6627a929b05f627247dc82e517712a4619792ac8503086405f8c4705020a146278a910816310a548c67f18c6315425b8e2f1fcd0a06623821909e60a046538c7f0cea112c25887a5229212145c280d70d023ee416b912f106345ec020810e8f4b19d4279877706e21dfc3fa928d1e2a1aea140cc47017e0864295828107a220c43d28b7510670d3c80647a589e6225416086770f4a13a406391af0206136c3c1837f06761fd42da880f0d7520c678285608f4b198c9408c6f020619f45b542818cc6315c63184b105022ddc3408fb922f62624063927524b10a0662b844b09e60b048a4927906e2040c3fa87a5063d086632e80bf043220c441984f315220a045368a0b08623e440b3850e850319741788280954313cc0d983230672040c910878f8c6e1362140c4f3065e1b443f78b650f1609ec58b84310a161e3c253857b05012a468a7832d24110a061408b589147343c5d490e324e120ce05f8ce30cba18148ac4831988e2a84627914f0666482210cc65d017e0864217828523022f74529883114da10c41cd8167096e228c88d4831a2962032217c0bf085e13cc4198a9114da2a1c21888311c9d2a4627985e3101a0f445338167096219d46b34833a48a4672217ca91065e319c36883070e8a0eec419421984320a142178c46954328f48b28a4a885f13cc3028c43085e3184934839b096e458a451d1611d2110be40683d11881102e25b85608433116410c840b0c0a31fc934842f106312c428581030f123ca418f440b901a0f4462b9245085d086622c865d1486320410c921e817f1a7c2758f170816228c05f8c9d1b2a2a84279832f10620bc45aa4831850a353c0b3865f1b3502fe41888a309d6102c5ad92cf017e2d4c33092c524a502fe27588a31062102c5ad8a5b09d64b3c2f184f30cfe198c1978a931ab2113c25f911d0e9202fc0628eb1104a42ec9064d5985e22c8a5adc67f0cc6326c6438aef09e6178c33092c50da22a4c3f78c6d16ca113c25f911d0e9202fc0628eb1193120c645184eb08160a14625883116b633126aac4f324b52d6e27992c2952713cc32f86d11fd61fbc3f64831951e34ec19781670cbe20c2451c4eb0d3e3c5c4518cfd09d61a7c78b840b11462a4c6aa8d5909e619745ad90d7141a059c25b832d22e5435e22d865d0e7e0dfc86b4b5b8d3e13ac78b8a6109e6197433f869f09d63c5c331832f0da20b243f78311084e4a8c22784bf223a1d2405f80c5072e23ac758819916b54a8e1788b289ab3197457a8ca7149a0ccc0cc82c90fc60c443b788eb072e44749038c729aab13ac34f8f170816228c54984f3050a355452692c314f9355634f84eb1e2e102c14288a3152613cc32e8d55194e496c6ac4d9b896e45ca6aac69f09d63c5c205828511462a4c279865d0cfe366c197873f0da20dfc3f784271aaa3c669228be29aab0cbc6aa816705f645cc4e284a71e31366e34f84eb1e2e228c6284a938cba322c6cf89dd05e22d0a4eecc8b15260cbc33f86630d3e27743ef830f225e45ec90285f71b360e3471b8455071214c41ca48a38cba13ac20592cd254613cc96888a314163e4436887df0fde455c5b292d521ae29ea451d2a3259a228c950914f8cba1b443ef87ef22ae0c3c8a752d1a5464b34451865d065e1b443ef87ef22ae0c3c8a7925389e613ac36887ef16ca1f8c3b787df22ae102c96a925325a14b5e0598c36a5ab19fc2758663089e12fc88e8749017e03147588cf6a5a30bc4593514f89e614ac2f186bd229e1ada951d2cd11464a8c1788a02a547228c96684eb25460cbc32e85e300162ffc0cc8afea59b228c275840b050a46042798bdd14a64b0e0b384b70a1a1e2c95ac76d0efe494e61b8be3247b02cc08191aea3032f7452b48a3914628ea86bd2532301228e451865d0816311c86b923d15e60ccc6ecc0b91bb148f620588a3188e435c32e852b0bc63fac8a2c33315c53fae27986d10fbe1fbc8ab830f0d7a2f8c2d883391fd5435e627865d0cfe13ac3318c43089e12fc88e8749017e03147588ae3189a15f438848a39476313c2058285188e13cc621865d0bc6228c36887df0fde455c92886bc9147311c27985e3104a228c86b8f358a56183c11d82431e6a4aba86bd0d70815228e2f184eb08160a1462384f31886112433f8663094e228c081923c914746bc1918b690166085c22288a3255d2ffe1e5827b065e197418383bb0496019423d82c9062223ac2d58397256a2ffa5eec65d065e1b44183874507764512418c6d1060e))) (q (q (ReplayFast.packedGroup 6 0x209429584f31fca29cc44a83330bca24644e88197055a285c50d89370cee2a1250bc4f30d4219d42258a850f8a24ac3bb914893a313cc4e88a6714360f4433b9079150a06aa4e8c4f30cea2a140d5902920f20f4406c8a168bcb3f9453986630bba390c2f248959fca29cc2798dc913a229ac48c8a85112a065450089fd233227d244ac94f112a465a4e8cfe51b9229cc27989d112322a140d5907915020f445874a858e3e0a342cc815d06da1a6c19c84a70f6b1ed435d4a81a05241e41e880d9156d29ce0a780e300362f420d8c2b90fda028c0d888259fca20941999228904b13cc59a91c706e2109425887f50f1a14343ed903a83630ae43f684ff01461a7c2758f171fca209453981b093d32f8445941b18d3e13ac78b85e509e63f944e8833313d23b742fd81b105be28920d8c4f309d6178c83d82b1202603140d8913f030606cc098813506720dcc13a863293d306ac4f490291512036451245e59fca1794539c2af14d729ac2f18d43141a065476e895e94d7372427986b70fde1fc43d48425255e08fc50091d913e917962798fe513a20ccc53585e313d23b742fd907b0562404c08580410bc927a60d589e9205129ae5448a251c9229f24f4c9e9126e286c50ec677120927a633a890501b224aa4e8c4f31fca37244e88edd0bf6350c82486b70fde1fd43ca8381187615ec34d84a701da14324e8cdc9035640a444a8905166e036456349058bc6162c35b88a3a43a30ea44ac94701b2254a412c0e30036232a3f6c0a31fca198c91b912f22f6040c0c78137018e04c409a8e2306de0dcc19c88250fda17743108de0904b13cc40687ef0fe21dfc21291f9243520369389167177d1fb634f8f1706e609d41b7833909e618cc3f687ef0efe47e469f47eda4e2459c5e0463389e620342f183cb0d7a209430887ef085a1e54482840e85730ae431947a585be28723bed27122ce2ee2378c4eb1e2d18ce57f833314ad141e45992c8857313fc0518fe50cc648dc897917b026a053c0c780b3026e031c0988e2306de0dcc19c8275010a0ae410c85dd0e3e18840ee866906b21aec3f787950a0e3b6c5d682e91379141e68486f11a050d6627a8bb905d2272210cc69f1e2e086479342b99aca1bc469e42198a56178c15c86bd104a1fbc30887950f5210b410c42b989ea333a10cc8eb0b5e0e5c1e5840e817f4abc8d386bc814702fc05182190572312c66f835909e64a942838b53153e198436887df0f161ee43f791571de22f6c55082170c6636f47dc89e9032609dc87a463388622d9428590df210a36da283c4f307a245948e088950cbe19845a88b2325322d52217c7ed0b610d6615c8c4b19be0a141ac8c6707af197c66243599a0a29cc27981670cbe45ca15ccc4b065e296a10cc0bf014613fc10c82b906b20f5c728842f0a0e19845a983d122ca3cac48c8b548a0f1b448e087ef1aee3bc49699270885f343458986750cc2488419c833f201a2e921ebc0bf0146086427f82b906b239441eb842f0cbe141c8e28d4c8a0f18cc331869f07a222546ff8f2b06fe0f941c883930fea195c47f8ef10cfa2f62217c0bf0146086427f82b906b239445ee83d79a1a059c25891730cbe471468243599ac2394433a8359167a19849108339067e40345e3435982ce12c48b9865f238a34ea15ccc9b18ba321c1e88e5123820f8c795421981464b1410c828195de0cbc503421981464ac435080bf04320a041978a6b05722a7a140cc9b18f6327462e83d11ca2112c3d2889517021a047194219814602fc2178c9b18ba459464340a3817e197410c828101460d641eb877d05920c4428391c111462c1c52f867f13a2332427484bf223a07641cb857b0021274694b8fb92525228e32e82f116bd141e32e87df22ae0c1c1dd88a31a4a2c5c5368f2d1f722a844db82170a0d228e45182f113f9228e32e84f30cfe2be4388857b22ea07623bed1d3065a0cbc5af91bb09e60f449128895097e05fc50443d7817e086414080a306b219741eb877d2382313a3becc6113661df462a43d7817e086414080a306b219741eb83f5866628ea1ebc3d709e62d7c57983d1244a225425f817f15e10f5e51e833315c90d6632e83d707ea13cc1ac91c10da20c1c3ef87ef0776455c77885b5166a2efc6c08aa11f72085c4e88a870a0f066428345b58cba13721acc4f3065a0cbc8dd8ae916be0f4444a90db14120dfc3bf817f0fea1e2c253927106b21432283c277048d0fd61eb865d23a61b443f784f31de213745cf8a670d0219748e986d10fde3bc4451842707ea309438844dd8fbe455c36887ef24e23c5494643f58a0e2d7a1ebc3f5147613cc32e84dd23821b4463f87770fde112c938833907ad137619991bb15d214ac1e890db0f060dfc19d87f50b6a203c93843f589e6197451e8c5715ca19d4225833324423c5426e40a394ae338c05f82810146311c1978cb107ea26ce33f865d09d212fc88e81d9072e26ca1fac65d065e0b241888cc11db6066491540a38502086432e8c4707ea028c5408a030cea0cb49108339067e403450e43f58cba0cbc1fa49b38af64b021fac6d10fde2d645ad8a91201a0ce493892888503086405f828113660fd414284f3150a1974633832f14be102c5294c6782ce13cc8e09173096e3322542c65d02ce29cc8b9832f14a129ce25b8cac93bb) (ReplayFast.packedGroup 6 0xc0c08c8353043314ac32e87df21ce08645dd8b2f1ae219dc14c85e3116643ec268800a84331f7c8ab90e70cea112c27c8f1b21f6086435b84d9053e0a642fa929e901b14ac59d8a8d1abe2f140cc86750ffb0a6432e87e321f616d4350c4471a7106c6295865d0f4a1a845028b2f169a1ff427c85e3047e06c410c46a186662a0c50f86a115351ff65978b4d1b9213e410c89050fde255c3ca8edd1de62d223d2cb3b06662a3226fc69f09d63c5c15f8fe5014648dc897917b0206063c05980c702620dbc19c84df0a0e2eec6b88d2d0cee178c22486b90fde1e543b68c3b08c615ec47945078cea112c27c88a10d75137e6af87a51a721fbc3b68c30857f028c15f882509be403419c865d19ba3c6c66844df8146197415f882509be14ac40687fd0a0e1f7c16d915717462eec1e88f208ffb2cec55f8b2f067e3c6a26fc0a3057e13ac26f900d06721ff2419c01b23491ff6275869f1e2e209432e87fd0fbe439c1788b2f21d22d32412ced7191d1ff66428c7915da19d427c8ed72441137e34f8f1709bd0f5629587ef0fe61e541ea87a90da623ac12585af258e1842350c675089613e449c44df8a56197440684df140a2a3454187fd143d137e32e832f0d421cfc3ef837f21ce0c3c26f85e317fe23c40cc8abe901b321463c8aed16fe1ff633a844b1dae3a5a3d2cd5f21d23632283d14116750afe32e80a30cc61ff441284e90a0e1e94197873f057e0dfc406868124fe45ea406c32f248a2032412d1c50ffa197405185070f4a0cbc4128681225e063c011857b11291e965468a690f4a29d2412c0a30ffa141c32e869f0e7e0cbc1bf85fd057e20340818e07063d20363ef90e7175e20348758ef109f2342a406c80d1a590afe6af8d391a26111c25682be8a0f141c63547fda38a1a7c2758f1701461ff44199237104a040c5468a75143e2a0c54d85e311e2112427c88a0912b131c0ec4825814613ac34f8f170ffa13ac197865d0e7e0b243ef837f0676439c412912f031e2ffc26f482597aa36346b8880d89f23bc23fecc8518f231ac64a84490cea13e42f186b70fde1db43bf8c31247a13623d2ca83095a1582283cc79095a141a350cbd505b62d32283cc850ac2316a15cc4e9018e46ba10ccabf11662d320d8d1a7255d028e0518fe50432179415c81b116a60b7c5ed41b18572028c10c85e503623f941418b030cc21f8c3b786d10fde1a7c3f684f32382481c5d88d05116613ac78b8d4e857308640d880a31fca0ae4283865d1fca1f8c3b78ff7240e0a0c16f8bb28a0f197433f869f13661f8c3b78507229e4704903852b14ca13ac78b82df1769141e28381990f49141e2958e408573197405182190bca06c47f282b91682476c562867724420ce42838283164d141e3ef91571e122f8a15cc65d014608642f281b11fca1a7c4d987df22ae2bfc279914f23820ae45f18103156a0d6636887ef249a459a15ccb290de22c3210cc1b101463f9434f82190572141c33086a11b260d646bb46a18d3e028c7f281b104320ae428386612016394435087ed85be2f1a350c69f0da247043f786b70bc6137468686f11af1141e7288825167908660d880a3043213fc28345b58532197415684451211141e7f285071fee16d416f8bbe8a0f19747f2869f0a0e453c8e084dd0d421bc416f8b9e8d430b7c5e045079fca141c16f8bb88a0f197416483110da21fbc3c582a51fca1a7c33a84f50a0e1a843788919150a2e840d5877d11d641e41f584b10a151df60cb89d88d430b7c5e643599fca1b443f784f3101a0ce43ef91571e124a32156c2990cf611ca10cc65d0362028c7f2869f0432470c15686f10da21ddc1ac865d0da21fbc350842722b62cfa350c65d2382137458742ad9fca372432e86d10eee1fbc35b82ad06b3471c5a042ad8cba178c5a184dd166d086632e81b101463f94331923714e644bc8bd81350262063c05980c7026e13fc1b9836f1c4609d404283390fda0ab410c85dd0e3e1b443f783590ef90ab66b287b31a7906c605181b10bca0ab4581833314b50ab605181b10cfe3f9444a89430d421ff4717833313a2297c1998a530a560ccc05c82ad186e1dc41888edb14a11a86199867f1fca198c2ee8e2309d224dc76e81dd0af6295c3508aa514d924de19989d109e624dc53d8a6d12822aac0cb858b096e48524e8c3332285250e44a8333014606c47f2869f09d63c5c1418a5714be1a8627983330d4214ac529844914c2285433b8939853227a249bc333126e14ac19982ad1272250c16e8a24927324c450e8a14855b02e419986a1032e0ab449c892b089230dc33b8dd0926f24d453e8a19032e287244ac0a30362179444a87fd160e24dc57d47fd8cfe13a422784bf223a089402183a907061ff40ab84a0926f2bfc2058af8912b028c0d885e5160e179434f84eb1e2e22547f28b0913f62ad433f85e311661fcc3698c251e6922562798afe8bcb19fc3319237225e45ec0ee8131026e0dcc71182070c420a420d8c0a303620ae472885e51fca1a7c412833305be2882412cb3116a62b0422591490eee0dc43bf87f51bfe22cc1e88b550de22c4a2f2cb3d06662a3a15cc0a31fca48dc539912f22f6040c063813109fe0dcc1b7808506720ae4728900b0d761fbc3bf91f9251a34ba15ccbc71ac239446ef41b1814613fc15c87ed0362)) (q (ReplayFast.packedGroup 6 0x1f8c3b7822716c2481c6d042278cba028c11f80970ea61f7c18791570da21fbc8a8872906b2089c68b8b1b1a462a4c5f18aa10e221a142ef8103030e15ec2b8818b17a10d66051823f012e1d4c32e87df22ae0d640818be319cd0d66051809706b11ca632e91c10d8606645a242278ea6089c4ee872918c90d6618f84eb069e0c8c10b831f0cba1d4c18383bb044e052c279814106b201947738ac88ea735b49054097812e028c67643ad8bae105a04bc0a3047e025c8ef83ad144e2a543c5876b24bd0eb611f80a3075a36845f484f3096e1e2c3b587890ea630da3c5c4f321ce455c9289166875b08fc1d6912f227a040c9308be2875b028c11f8bcf22f612dc897818f0cce1a7c05986a11a2e137c6d1878b075a35a43b584f5088e373a3c5c6670bc617d401189df0afa17dc6ce870b88aa14c446946a18736201c76d45f58bc6162c0114097847e028c3508097155a293c25b8167152a13cc205850d14de1e2c27592b4812f028c32e8097195235546d040978146197434f8097065e1cfc36887df06fe1fbc18791511e320cbc3338d9d096e059c17d917313be13d46b4912f22f617dc2f9c4551059025e051883b1072323427984b7081617cc18f81b30206085c5f187830efe0cec3c58097255d17ce0518c8d081612dc279883910760ce491b810317c60dfc3bf87f50f161af404bc50d0a16178c2fa85f302ca025a350c23f01461a8454a8a4f144e13cc19f8ef10c661fbc081876d227a4b5c0ef46a1814608fc333865d0d3e1a845c48be9179e0cbc39f852b13ba3fac8a7837f1756177c2f784dd17d62f8c27585d717ca2f0c0818683112a187c8f992468d4320f432e81190d420c7c0d98103042e19dc629832f067e1b4418382c91e02488489786330fde0eec188806309ee063c42188f10492091c4758edb0bea0244016920e8d430ce4897913d0206339c319c4f317c649ec8b3423f8cba028c6a58a7f128608fc59583330c662edc42386a11f4e34da319c3331ab6197433b8d4109e647fc8a787110da235742bd87ef0bae1adc2ef82dd0eb6271a11fc9430146352c6a0823f23be2eda11fc4f30cce356c2958a7f246e040c11f83390366085c3198d5d09be341c1e8870a8c67178c45984dba34e16c211fc1030cee13cc333865d22ce48843f7877f09b60f4468384eb09be35742f180bf047e08ec93286329287028c6a58a7f18ea0cbc32e8d4109e6059c74d91728fdb1fb459e49419f4e45ba49ccfe91ccd24de2c4802292370bcc5e4491992362baa484cd6d1bb123ce3908e908e531ca458d4227844e2d12464c5611479119e1cd86c318c6119a44ac66716d20c8c32a81870ae120361d785e48047197440686d10fbe008c3dc830f0c1e08e4957483d85ca32a2412ca1905c227fa406cf350f721e543d48c3b047e4aba1a2c2ed06891ff62c685e48e8f10341e587468f4b0b7c5e142ad8cba0ab42958aad14823682156c2ad0666467c3d28a26855b1f8c18282ad06fe4a345e747a5855a1e0238cc19906661c646fd86c38cba2322350c103218235022f2c68f21ee30ea2e5c5890d1e1f3c3ca876d1876318c23144df8bae1d82268c4250909086633d8218875b1f2461b8d68868b0bfc5bc421981b2086215cc39b19750a163908eda84334acc26c41b18b961e4a051c1b1014633a20d8c2851fca028c0d882191e4a2d2a14fc3391e350a1605181b104322d2c1788c92843306c405182190bca48dc6b7917b020604c46c5836f0672141a10cc1b101462a6432e8c93065e086468c8d8b0fbe455c14f8d47050a0ae46b78103089613e426c429f8cba0cbc3f1876f08920e6c1fe80fb08c908668e281b101461a7c2758f171b1636c454c8c93065e19746a384490da20b243f18745009e1dbc87e917b016603fc23141b18cba028c29581b1053e08641d68fe505060d145028a8d14d23aec53a8a1f089202e433b82991ba211921d6c219053e06c405188251366209433f865d075a2a345348ebb14ea0ff47b292c0875b197441282c90622330c1d689dd19650eb659d883d1a2508660d880a30bca296433f865d043244bc0c78e2a853f06c4051829f14b20d161a28b01033219fc295865d25510d161998b00857f19745ff800a853f06c405185e5053e2964142869f09d63c5c33f865d057e0d1464a8d4908921f7c3f1830f0ede48146d683ad05f627921d6c59722f649cc0ec434589d60ebc32e8c4917fe178c00542bf8d3e13ac78b8663190a363413d85e3057e44bc8bd818f053a0f544eb85f708aa0c6c6c48f2f22a10afe1728bc4853f086452c429d8b1609f40dc8c3a84330cbc62441b18a5619740518119057e3f9427f829f075a13440d8891904320a745418bbb165e342c0cc867705320f443f190fb068a111469684e912110a76295865d0cea112c27c9101053a2c4210cc21915060ccc59742199fca14ac32e84f904322c441e88a7320810866225833314d2287c1e882ad0d8506c67f28353060606c410c44d18a56197459d8a8d1abe2f143d281990cea0a643fe84e90d4243ea1d6c29f057e3f940518663246e29cc897917b0206031c09b81311c460dcc1b785dd0c420a3430b833922b61a6c1d684a709a2141c68585611a5913466af8bc51a2634e46c480d9073617bc81e429f81460afc7f284eb0d3e3c5c26f81b1101a) (ReplayFast.packedGroup 6 0x196c5238aef190e0ccc33584f303ae48823a9c92319d512be25a8cc488b301ac32d80010ece11643a984af16611d9e8e2806b00021ca432d83030ea6116696282f318f6321c22c863886070bfc18147538cb6281c5778b3109ea490a394ce25095e34ba217cbb1249e2f1a181cc6d249e321a035c00101462a8c1818b57066619840358d9709e6470436882c90fbe34743f7833b22ae24445508dc1042e178c217472385be2fa2388ce6d06dd141672f8b268263254438f8b2881a70bdc069400181460004098850505f236ca2dac4f90c711416282800101461c440988941026200040518a9d0666363c6b9844b0b6a2f5c33d87228b6b000405185b50e22363c6b9844b02622a7419981990cba1f9c4238187020645c489b8d271a361a144888daf1b6a15f43e5921d084d1c8e295865d1d2d1c4628281310002028c1788c968e171a0c32b86fd8a623ab2377c5e304f60f5435b463988960c1478d837f06723c2426c45b580d6141617c81318a0a000409885b488d735ac0104131a38a11ac00081310c72477c1768bd28c730004098846b05fe324a2dac46b05da477c55f4131826200045804131826211ac00088330d3e44bc0c78639060216d437e8c3b0f26439c18791510ddd1bf631c857f0ddf12e43338d450e16164231cd1e5198516d625c89be826311ac33580010a0a477c897917b031e44f42f281310b1a16242da871f05da2f522dac2ed12dd1416235800105fe3122278c4f900fd13761cb912c89b7316439f446b8002028c1818b4e884b01141d48359803e06b21a2d26709090c0e8e2806a855b18fc26c41198cba136a069ca250e3e24aa000c46b055a12ec00040a78bc624da000c119055a0d1400080a680ff1f3c3e6877f21ce01fc26c40a785da477c562400186060464156834500020bb47d389f480030c0c295811906b20ab41a2865d140213c433780012256283405389110f62034c4fe43038a5604641ac82ad068a197433584f322560a8c18180a681a70f4406940a7a3be13cc33582ed128e2b1c55d828d0a0a029a205c2170f524aba181cfa702e90a8e0ca87fc82eb0bb455a40018232477c1ac84ff055a13cc89583450146132453990431e72000455c8ac70816137c55b40019e7205d426f800121920f4406c8b0e82eb036459b4119855a12ec156834502320bfc4fc411986b20ab41a2865d09e6490c57140a985fe1d9a053c44b02320c0c283927102061fbc3f88bd10f8a10940ba80a9090a0a8c37e80a689b71a34388446b85f20ab2132c265013e468a1acc2ad068a0be457f42ad868a028c0358359055a199422784e90cba13cc585846b0206298c0cc83330fc60c141bf84db09b111ae32e831f06462da419c82170cd21a0c35d92210fde0ccc3d48aad155217bc95743cfa31a472a156c35900d613a405183450cba0f3c15687e7108e061c08191370c9e1a14279846b09ba0dfc8cf84d903320ccc31d863f121913763fa830506662ab42138aa888d713cc5b08b3916ba1bbc94642ad879e0d6405183452272040c23581030f4a112c156446b95923fcc59c43cf86b201ac27480a3068a19741e78d6d0fc61f7c8ab84f31542085c2358103233e13640cc844509b718ec4b8446b8cba1b443f7831f06723c6c35d8a8b0c7211aa1e7c65d141e2ce43a984dc86b3028c1a28359079e2d1416f8fa7179d0f3e1ac806b01460d1454a8da11ad214ac5a28199066613d41e78bcf0fce085c0c391370d0a36742f784db084d0f3e29584e90cba16d43f1435981460d1475a8b44868b028c8e2806b068a0d6492791df079e1b861768bca8c67320c1978a8a8b5332341978a948b23067c0d38020879f12d4927866b101a477c2c483cf225e44f48bd81310e3e0bb45e643cf8b1a0bb44b64359a49e48ea1a2c06b068a477c1ac839d85da2eca1acc34500d60d6425d866b10190d668ef85890b1a0d64897913d22f604c438f926286b30bb44b5434580d619ac32d83451a7a31c453d84f3065e48843ef8339067e455c18f8bb302064a3469986871b210d160358345097619ac406857f05fe31bc3428227869e36420ebc3391b2101ae051806b1aa2197c6df8aa31b56089c64f8d9708920d645ab83330fbe1f8c0eb8a9322ae16a45f182990206211c5ef4359a3be2f7c3c5876b186e02cc0ef913d020618cc19c823fa27606ca113cd510cbe2a8c197873f0da20dfc3f78d9709e62f8c778810317be025e1a7831e80d7028c6768097014608fc32e822700d6283c556852b01462ab454a844909e60d640818be30f021e0c1bf833b0fea454455482991f8a289a14cc2990cee11ca1acc847063e289c19c82990cee2f848b34091860e0ef405c82b680d7089c11f8097014619740358b611b420ccc27986d10fbe1fbc8ab8be30206211c18f8be90672459a035c0a30cba046429580910fce085c0c3835906661b443ef87290fde0c3c8a8806a86b3211c08187e7042e2d145f18783067616c44228fb6812314ac051865d02320d6419981990da20c1c3ef82c90e521fbc1de9157061e0c448a8806b042e2a845e782990cee1c8c15b406b8332197419982c9062223ac1ce87df061e0c1c1dd87110a5616c477382470bc6024403586e1079e07cc2c8435981462c2a113c23f012e028c32e8227141e242454a42278146197411f80970ea6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f3c3f78d750d1d172e20585cb0816000448c86ef0ac21c6430346ef8892139421d8ae306661bba205c2ff0cce137c34f8833101e102c62384490ac219ac151924913121eac3f89151225e317c3fe8590901f2324521440b8cce137c20582ed16f9203662182ff04751ff629886850386165490847ed8fda0b9c1798ac48f5f1ebc5a047ed9bf62bca394c8231405172e50989f8881715841768b76856b08ec2e582b508161ff419782f30cd63c7c8be440b8cba2bd4639840b194e293419984490cd614ac35742b58476172c15a87290fda162432e832f1e811e9640792ae8e531624876835b0e7d0ad62c4865d08161ca422487a50b12197405389f90cd63d0470685e5056a1b523fec2f314191fb61798a0a8f4b2bcc7c88f408e5331cc63885892509172e11d85cb0e511e1e2c8912e8817322464585e30b12462c70683390f9e102c0d945cb85fe199c34f85cb194e2934645866b08920a8c92489990f561fc48a88ca305da44bc8bd8b87031e17dc34281c30bca14c41c6857b0ae9172e62780a7148619ac22485ca8e531ca43b3c2ff18e11cfe2f188b71c191ca632e861114fa28fc2c48f4106aa43b2308c2ff014e31ca26dc44b228d0afe124814085330e6c65e424989ca1ab42048e10847709243c38cff053208ec1248787057e044c3b3448f8f063b9215fc2bf0ac232f2233c5dd0d590afe32e85a9152a345c3f186c30ede06642338b44853309243c38ccc847709243c38cff04760afc6668ce708920a62243caaf03322d8a14cc52b0cba298c58583330fc60a647d38b9c847733fc15f8ccd14c600048ef866709be339c22484e50d3e1d0c0b8865d090e10b42048e950166118c3b8835f06761b4c1828d010bc6184411d92ae890f1124000817109ca3b9429284ef090e123c5b4810309b20dfc3fa8d0111662e7222cc7951c7d0afe67f8a63199a0afc000843b0bae1a7c2bb8ce723ea139422486ef16150afe5318ccd08b247d400084e518a6339c2248d010bc60afa22cca630cba11642168c532466340222cc65d0e52314c22c844909b51166343866710660004272869f1b46178c22c89df22f644bc89e8591026a38dc1c4840e8e53197400084e518a61ca4224873f06be0dfc23180b303be063c89e81030dda2ffc6804729865e369c5e78da30cee1ca23c5c32f0cee0cfc39447879bae000222cc1950539092612484588ecf00040b884e517a20c8c0a0801714620dca22cc1130002139489e8bd1225e47da124c00109ca116412481710ece10ec29087838226441a3b3c249000205c427287671ab6360c6d084f923be08645f447678492339c051876719b51dde91887de8ecf13e433a800102e213948ef87770ece178c10c8bea8eef35745db85e301b21d1e33a83450d6d0866223867b01b2086424281030eee04fc319c76d1bd1092632e8249155a360c654832f0b6a3682124c0010c661bac34f85d70aee47d421d8249014613943a38b391a6e2a2c377c1990ddd1d1e8fa82490cba16d2124c0650b522a546b48b450cea044c0cc831f06460ce410b8249257e1c6c2bd90e716291bbe2eb865d16f60b241cb83110e8d18ce32e800109ca1bbc3a980a30c6632ac55787831b0918ce2f186330cea1d9a319ca8b190618cc15f47538002139464685a9152a35a46d1827b0cea178c3a98b4503320f5435c83390366085c3c392ae8ea735a433a8a950b52323400084e50e520ce4089831e8e53178c13d86b9075e0f5215fc2bf16f614f401146ef8002139469b8a7f18ea357433a832f1a8213e4377818f033244bc59546eb8bae10ec375911e895f19dc27c844b01b20d144594459906612bc3948fe50ea6040c22c878b0892335c3d28b988f1734cc3c58bb288b3000425784e50d3e3c5c22c4753800205c4272923724dd116622c86690cfa1d4c66c8e470ecd1e9627c82188f1713e422582188e5312bc3948a5f0cba313c3c18cd68e531a7c00084e51e2e12bc39487a50cd219f43c58a89154e1d9a3d2c69f0002139478b84af0e52198c5b581030f162a24526850706720cfc8068a248f1719746288cd90f070cbc2da47298e5219a433e87538bc61d9c52a806b19a91ca63a9852b0cc600042728b6b0206178c7148729188a29541978bff004614f41fe47538d3e00042728f170cba1d4c87285b51a691d4e3a986690cfa178c3b38a7100d634c23b3c4f90e521adc08187ef08160c8a3a9c66316d6040c2f18cbf0e5319d427c844b11421ada257c69f0002139478b84590cfa338c6728a5700d6338222cc66302262daa217c33f243e3e22181c39b19610aae1888ef2814711242258d3680d715f42f0802280030004674800100d60c0c5a980a305550c0e8e280a3000201ac6df8d4d085e0c0c5ed86871b26493c5a982f31b220d2464d4303814600040358dbf06063532217c0a3000201ac6df8d4d0cb62a7c6bb84f51b26493c2578b528607364c92782e116a501ae18191df085e01ac0008638885f471418184591f4e01ac000842f0c730bb417c8ac088b30c0c8ef800100d61ca42178e5109fe028c32d84c914e6410c3f6845905c228845de84af866618e222ccb3101b22b02217c00100d60bb4217430380d6000418184bb0f060be45774303a38a1164035800106061d4c3438767095e1e0e32d82f3140e2cf427992428ecf) (q (ReplayFast.packedGroup 6 0x251e17c830112a1250e2799166928309b487c85789273037c1e184a0926f05c438f492b82960032491c64d05a9102e335840a923705c437449198d0a15d2085c145028202bc08540d1808603423d2cd270f4a363a48ac021022a0c7a486c45507291d463439254873b0e744b087508d271a4c6c149098602240e176896491e31ec40a2431784360c5a123c21b048d232619289f6916f0f44481480981ce202404448b38d3e136a450c5f904d9115e3418456912b111c667484582a6441a2d9c5730b6605f2421c2ed16e920268d88809047a03720c1c183046520e60a08145107202bc0a88043001a20f61c2802090770ccc1938a328c830c9c3204839803e3bba419d123001920961c883e08f570b5c0aa82d2881719d4205475185f20c044a540a381461d446a047238e461eaa411c33d16cd203e18785b0901b12ec8d047fd98ea0cf460f47ed845a088a3d8c0bd0041125e24b848b0cad1ebe25c84bb19851eae600834117111e9627a8d688ebf34ac3af478ba3e63332098c11902611e0e34384568f0301cc6e64763988612d4624475f9a5a13e469c4753896e49b2395c4f509e627221cec39d12c20bd44cd47298e520b9417d89748e532e24174899a8e470cfc19e8b728e3303843af46ef991a13cc64b46e397ea13e45f946e192c607dc0f981e31efd184627285fc8b6b02c432b458589d61b8a2b0d0ef028114162c289ad19f2161c68044af8682378a1eac33d1f110a9e27e80e10949089e2ea876282630a9c63a41198972310a03fc07f0232000427284a70a09046603f84a700021394098822707aa04648e2905d160d046603f84a702320f548bc8cfe87ab089c1ea91c50ac228ec17989fa87ab01fc2538119044e184432e84af07aa45e42da46118cca18422b0c561014e0bcc58445618ac219ac571819918761e4c873830f18a2178c3d287a687ab089c332811907aa1846227868702262da21eac11907aa184468043d58dc20cbc25780010232139413d86110ea62c2c0cc85e319b60f5476f46e18232314c308c72b00fd12be8e2822780fe184425782268c2301fc113861109720bfc51f461189721842113c07f044e0462365d21d0d6d16d68fa87530b6a2a2a247c48f1991089e25391790d5e1a1c11346af999a12b466d467b9aba12b46c242a7895a320a08cc07f094e00042728119026310ec0b6852482330a9c08c91c5015104661538131127204c4153807f0fda029c08c8b088c0f12e4529413182620a9c03f84b9147e0b9450c413180020a9c03f84e5026212be25c8cc8826312e409843ff94a612ac52a43cf87fe3322153c4af079e198c15345b38d0615c2257c667054d123e2568cd68263310c665878b1719034e53f84ad151501fe00084e50d3e01fc33280d3091e05c435684af026217747fc82f9000205c433284e50d3e1b2c25e91cd06e60dbc38f86b106723b9427786bb0fe21f443d8894c8263000424781711ff2000403f848f0cca1abc25e84af01a60be426f800102e23c7c8e6868f0f9a439c3ba813106e60dbc13a83390e7e16cc8bf4131a39a2b143d78131166912be000848f02e23fe4247869f0002139403f86650d5a181c25785dd02e219ec000817109861c7c16f82f512e912be00081711ff2000435784c30e46130c25e866509be245466d8b9d095e3402303c07f091e034c30346cb800205c4272869f0cf71494358837289af19ec22583d109f204c47ef84d68c0f181c357c00109ca14160b885048c0f00042618b0a893712840ab849a8b97311406c8b748b672d0c27c8b368ac3162462840a985f202a2247c001091e05b400084e50a0b1e0c28f44db89ca1ab2153c113054d123e069800100fe130c74c440b8ce635fa1cec96115ed0afe554819916b90a9e00084e50d3e441c0b682be8547066458d423b8a5616ba0ebc213007e083a069d1c500fd02562c68589135901fe04a91df012a075c15180d3000205c411d866b0a0a1ebc1538ee509de01fa153c43b07f63a441af87d70f621c7c4d5407f8f5e112403f8e0d0e3e3c8c15342a3812a075c069800102e208ec33391df0e3e137c151839d05da288c5d489730b1a4a3a1cecbcb05d6276a151d1df000205c438f8bb305d6270a0ebc09523be034c11d81d704932e641708b0683af034c00080950476139434f86670e861774335839d0dc21124924878103ae02cc231835f0fae1a3c2c48be683af05c4272813f028a040c6168248826313e426d40d3800202540b8823b03ae102c30291df0262209439482a301a627d2151c2e105d6123a098c52b0cba000409885b3089219ac151848f06661aba247c561000205c4247871f129d123e000843b091d16ce0b8866b05460bb4901413182e219ac15181310e3e25aa098c60502e20b84098440b812a075c11d91df081616cc4fd440ba3be102c0538b9a88170b840538b08856b111c4e441d7a25e044c89e409584761b2c15a823b101a102c2e581d7012a158430382f313f9181e20584df0c860bcc173822713e90256345809483af08ec2e582b5101a102c32e832f0c0e158448d82f315f2000426f85d70876190c0eb46078b9608ec15a880d08160bcc57f41d78da2075c30345cb947608ec15a880d0b96102c62385610dde0be457246ef8002197426f85d70876190c6c883390c0e451436846078cd6) (ReplayFast.packedGroup 6 0x175c87847a18d3a1e825d9c5f913b90e8e1d18e928a17142c8974bb1a25e1d740d480df00412ebe29883bf0add2eb62ed825e96df44bc8bd836d05a601045b74bab803a006406548fb91f602dc05c889691f723ec05a8b28848b2abc54e843114dd08e61228fd71fa208e47ea4ba59ac613d46c44ba3a53636325d0cba1204603c47ba4ba181fa03b47b44b9f8c9e0b525becb7f0b363f342d04b7996fa27ec17882f905be0bd45bc8a3b14c628544988b898d02392c1698b8184020db25bed17b225e063c5be8339170228ec1a48a1505d20bb44988a631dba29747508a5b143229842cc828d0d8a084a5c0cb7d05ca0d3c50a4b7d863e2df451d82e505fe28545318b7f8d02495a5bed25d063d2de617882df14760d2450a4b779c263c0a5a5c16916950c6614d833503320c6410d8ee702420ada3acc3370eb113c622584f096e7177c41b4b6b850e0dca5b4c32915ad2d86197896e96bf1754114822296b706a43c0c0c903bd1c6e2ed87808bc31e9435b452d8bc214b438d47bd8bd21ef248fc03d00f2440c90b4245848a426c1209074848b091411e9072920f44c420748a5920e247c75e8d00905f0da4147456d8aca15b432b40078132001a305c60b1149156e1c4882e80a3026402845558ab615523c5c7af0f152d66897917b16a701040664acb96720ca41978aca8927446464f44898926122432b4b4b96963dcc0789020969704047324b4781c22d06343849e967b2cf443780b910c92cf605a80b713fd2ce61968333064e28a23b2c4eb081910de7608dba87b30fac21b85ab0eca30541ec443787d610da59acd7f0b1a273a593c385075510762fc841c858b0b146f14b1b91ee02e444948239046059c0b08850904726440af885a867f0cfc4114b1792961c3c4c94b1586620c944574b13865e0cc44354a6b9cae29ac72c4b0d889e234a57bc4310a2112ae22384ab08c52bce22480b708c52bc638e8ef4801719740054aeb8bb6440a407c33d18251c6e123821b101e1c6a574c1c304252b9634081d895933a343174ac58a9a3e9241ac8351ebd2b067be85ab1f152afe222863b25961c22559cab31c292aee897917b00822a02556cb711d3a09b2555c3370da108ee1e5823a954f0bb45cd4aa58386166a54bd0f71de503e607c805b1c0527862bc85a09277255c5a381951409064e49d8a9703262782550d1b7010a096a54fc1710a3d2a6e11487e6953346e43a54a93839e0832548c529184d2a3e6668b0b017623a2546cce91e623312544ccc50b12332a543cd5d0afa355a542c94d0176214a541c0b916b90c6614d821b0631228e45187a6950308a411581ac94fb139c513433b84ea0cea366c6650d99091e19482468c33005c30c4a7b807601f253ac783004101265248ca104362fea023c047009201347b14a738d560502538c4f31ce50d1633a83450d7529b64198385001906c6224852b073611dc1e881b094d3366427084bd0f1f010c10e45b18bc616c2354c52f0d511c2627482028d9310ec36444d38bf20d1a246cd7f095a355a241c64f05a5001621480048617086c60183d1181107b618581f303da078c837430b861607540f39082861741d40ed907082b713cc87391570f1e1ada077c5990d35023e0ad808f08de03bc0b4c0ed01fa03fc7b3411d8cca1eb2077c15d011e1384237852501de138423785250cca29a2077d10502aa0032047c0f709c2056c08e80ef02ba148429283530a0203f47ab848d1ea6106c04781690e120c2c21a83e907da38ec7aa40ef82b60474032891b01fa03bc6cc8f5b1d52236c7a984831e9a053c7a7910509a62372077c51302ae3d640778f4c89a7134c7aa4a6994d20dca041c117010529a6356840302490476534811d08061a94270815d0cca0dcc092c6b108810476270815b023a0574092846f0a3e19940a980830d5929a60ae84e10a4a11bc092c15b024a047407e8a69029e3d3a535c0f714d3057472b8e6094cf018402f8fc294cb17543084a5f91be13cc46e43c987160f22526c8310355142e020917a885710ac20f850a8bd746b410644f78bd613dc35b4a43815a038a15dc44d057510de20c84368aeb14c41df85749483111c255910f08c528c632e917d0c6a48621ffcbe10d75034e1ff80d2905b199c4164a278d3a174c2fe44598bc6116461d4a258bd21f2c50c879506721ee46fe4a2392ea1e9a510c2c3143115c60e182d0883b14bc2b84265883a09921b5c34d06d5287e19c81b505a5287619087f292eb0ce44ba4a1b850e3a7a50ccf89243a3bca4d9cedd1c964374107409f813e10748d1433b8a560c4419d89b308e9285e32e8c2094272f9465282db16b9001e023800682472e345c88b8f02462e4a1bec42106fa0ed2505c231045a062c0f449e98b8617fa351c5d70d452776297870093b30da410942c5858a0b0c81549d7831e3bca4e8c6d31bf11b5636a868e937f1e543d487cb13674abc0c7821704b125de2ec828b0c5125d613a836c8e03175438048a186623c2a3e3c6730f8d1aa62e888a08b0b01cc2c2447f88fe1aa24b8c01f12ed104632e9172881f1044355840e82ef0b0c0bb496f8cba1b424b6c0b7174d0e9e02183a7019925ae0af87028e0f19bc3834965821213624b1c32f04f60d9a4b0c32b0da11c0e22480b708c61c0c77a495189723f4a3f5c7eb1c19))) (q (ReplayFast.packedGroup 6 0x210e684884318a5342617f82e5173925664f582f912b12f565ea8f46944b15f45124d079ed603f48124d0585f22c1a138c0f101da3dda002c27100090e7e1bb839e9a07174c271874299f30e5c8944ceb95561f3a3bbc32b0eed33863d0800099ab175c3a14ccf8cea228a65fc3691695329e09d87048443031c1104bad80e62eb229dc53b16f50f4e32f83d299471f042cf4c9d8bb21d0a64dc4e10a3932662668b4a992b14a42be8476957b227c170888491232af45038337112121ee43d83351419323e300826c991726bc67d858119e9322638890b6990f41fc0f08f8c990b0ca4195886a990325e41758b66844313a411045af8b5e1832597c01d127745ec2fb912e8327064c49d46e59fba36fc71c8dc6886b470c5978b3a83f70d341b7409583f602547638cf283f73404763858b135d01860fd91ec80bf018402f904c84fb1a1c2508e770ca629d213bc27704fa2aba1f6c65d0cbe3542036c41907da10d4372806c98f31384110431d87360c7253ac75114e920b61c8882c98e71aac2904bd39bce2f4c7dd83f1207d31ae4f9894504f6266a633c525029a1472631cb4f053630ba630c32b064e22625aacb5505e2327236fc2290b8d1b6e0d181de811b1a5c36f86da800b02340024b2f89f22cba2d7c3eb0b5d219e193886698bf0b2c0e7460b95462abc50c8aa8883f107c3054c1782aa05241b7828e914311f440684b119d90ede1db8c1706f91c7638e88a098bb114422985910ded201e1cd88071ba9316e4068cda98b3007489144138826475c206423b8f5208ea62ac67309e61aea616c161096e1c0a612c3c309492f9e5f387ce984310c43094bffa24a06ba5a3c4fd168d2fee2c68c4a97eb0f0c73b4beb81fe2bc20d2c19d034a00825f4c44f01a92f9e3b68c3497cb3c7c5854bafa1ce284257acdb5096e35724c9cbaf132526665f2899905ea2bd25f2c2fb05e2257a5f1cc6f0bde31c25f0c43b0c5d2dfe17f8c9892272dfc649815f12252f16461816711bd2ebe17d82f112b1264e57782f5132522fe79e8327066a22fa56bc58918160cac47048b99172223c45c832b15ad1a8e33286a28ec32f7c3b046418afa1902456c59911592c3633a8fe28843199458643b788420eda321c4e30c852b2e34e8bc48d2f106c34b4a678d062eba532c237159520268df88088d93175c36445758d3a29920eac6830ae905de0ea817689a71744269405d80ba299a534c44f14d108662568218974f0cbc87e47ed8ba21fb22e6c67d2215005600a85cc8d5f199c70d42a78d0e0a9a219c4330d5d2e1e66784f519b92e06020916c923f094c48f456b84e215aa5bfc16102ce23425bec6d317712a7e2ec86cc8ec300042ed876094b3197c5d34a5582b21cca3bbc1090eed2876272915292db197c4b649d789ca2a7a4b2c5db1c45202e150880a815702ac06a4813874a401a408c65b1e811f0633e915c8f7b0cdc3f1479d89c63ef23a9c4b322f91cde220851c8e6311d4398829a85b7393416d8b8705e62faa16dc2db05c232aa388c7111b8a17bc6e347118bc617a46e1456b8852153c2b5424b866e019c879824a837309e40dc43d78cba0f5a35ecfcd02961c7a320c52916ca287474044c18c0207a2219c4b3097232fa1bdc75324d6330a18ac4e7043902ae884851e8027004c50a912f05be27ea009d12f13f602cc0558e4b0af60c5451d801314c23ee42c9893114b629740cb87cb0f3a0ef414d8a2b06922df4423429b85360c9c15b4013a2f2129c4fd8013097e130c2348a5911fe28ac1938a5509ea19d42198fc708661c42009c9fb0166004c1938a2b04df0d245bf88468027294c8bc801309823efc52a401394a645e4253857b086629642638ba7088a18ec47f82f5145624c476e826f14ba09d4009836c862b44bc17889fa81571af489789fb01560bc451d40ab94c2149c725857b16f20bd45158931179229740098b811fc1004e193829b14b60b04219881110260ce433985e91f1228643f787f10fe6066c0c887950e6e1f1421c86d308ee190418a837b0aa6183c13080ab002646a474146bd9f7224c489782f513f506260c482d68a23130c34d44338cba296a1dac5e90d790e6627c8964824f049c286426f88fa15ec2cb88131022297452d87bd147614a433985e90c1e1ee43dd87b70f821da421c90e707020e6474085531f1213dc1da826f067247f41b7920102ba10cc28847bd94b6165c52e865f0af617a43de860f25421ee4897879513ad2f7e2e9876097bb0a843e2472d83321e543968e1708e92f6e29386351b9609b2048c661096e02e45ed866101212f6e31f8ba697b30cf493848c580d2191215cc2b919951af68c786bc8c2f185c35640b5816a02e44624bd7975614e48a68017019522b61448628855b1fbc39b877f055a0c52434c8ad10d20c9443348ad865e0ca445643f98cbe0fe25eacf9f07da3e725e9cde720712f4617d82e916e9006e00b801b01992f2e5e589a6979f030c05e86fc979b010c34a4bcb9d86267a5e4c5971c952c6e58d80b7016a2c9236cc3e7081d0146028841b0db12f1e1cd92aa920302c44804bc58baa17f2235c82d08d52bc61958af0978700ec03b4bc189e6359a321c6430c96444a5dfc01f04592ef600d8015035906e62c585e9037220fa5ddc5d5045209725dcc4310c192ede2738f16976b) (q (ReplayFast.packedGroup 6 0x23a46668ce706560a8432e86770212112449e87390e7611cc1bf85290a5628ac37643ff814e235c5ce8c110d7233b467a8ce119ce1dfc66684e91b1e33fc29580c7054219741a08677128613cc3f783ff0f2a2afc0c786f68eff0a841a08ce70cba19dc4a184f308921fbc1ff877f0a5214ac37f8a2b99f635b467f46b990861ae405348d79086235c05349d78bf21d6a46bc6bd1bf9202e6fe877382de1c7a3b4c5d717c102ae22784e101551cf625e8be8815712f4055412d8252023c09646b989ca05c4399870502b205443ce8e048ce30ca44b74633970e13cc27c8cd08627175c2bb40a7862633d45ce8c110cba029c474832b0d72339a29dc21b0f31029e1898b9d19c24714053431382ea0bb4319853b0626196c0538b951a5a227c40884a71c0612ec2278b931daa02cc5f58b908c670bb405383131a4634b440880c709d218ca29dc2ed16cd0c4e17680a716ce0c4c194832709d2285455a80c70a7618ce25387491c0514ee27480c71b220e5c5ca8d2d1c1a1f3c3ca877308f1029e053853b1a7e2c2a29dc0a70ce2029c31c8d3d0c6614ec36bc4b9102119c66958b8c8c670b845f2453b814e36e45bb853b1ac60c9c57d8b03156a2f941a086710c662bfa338c4a7060647ba319c4490cd636243f586d515f213cc059807312362c0229dc0a71a150cee1768e28863b178c19d40a7814e0c745ce8c1111d20d04195880a863b029c1eb831d0c6629cc7148a890cd60a8436b858919ca112425c853a8c670c7405383d7102218cc33884b91982236435cc1090d711b5e71586b98dae24f2338c31d1c66204218ec0a7063a29cc56b832b11cd0c76053831d0c660cac25c88d88c6712e4602431d814e0c4c338831d06823214195918b0fd6236447388e10bc6297c6c488e511ae1a746e8431d814e0c4c338868f0f9e1db43e883d7180a22bc60487bd186a28ac05986db19010c4e5b3832b113d029e42180a7012a29cc714834113ae0bb46668d0119ce3894224832914c61da436d86330fdd029e42183d7014e1cf46668cf5173a3044673867705420d0422487df24420af4873923509e6149c29586b9062633b467f85df042e05c413685d306391cf6053884313ae2042053c84313ae029c6808b9d1822339c1a0832914c61da439e87ee93af129c3c5830394aa275a053ce1b0ce21a3c3e787cd21ce296c0538dfd181a0c0a70dcb951c1a386c3e747698cee1e9c4a18cff1c5a33b239ecccd089233d43b6877f0ed230d41cb829901661cf2719c4b91719303670d8341014f1dfc3b68c05181e30243b48821089230d41cb8c03016613ac39e8a2b014e303434e85d30e851cf6275873c86070ca47198cc114ae1da414381a3175a0c0a719ce3314a6250c1439213198538ce3b6922d1869386e3bf876d171a2d9c5c88e1b0ed20ca42248c3509d60e5c50a80b30e79296e6798c0b172a337c33583410652250c3d38a5b19d233c4716c5d509ca1a743a14e2b9e66337a405c3d7173a3044673880b11d138a66968b949c4b0f5c6668cf5173a339c1508677089214ea70dcb8d173618dc5c54dd189c638c219fc33f16ea0cfc1a08bec9acb11b48bd4b779ba2359456642d983660c7c5b8814f05b1019e0338b76984f19746134e139c262b8c17a89869c2f0bc44a64e1385e20bec4a64d0d9aee34345ba4ce185be2c2a54fca9f19c1381e02285e699c319942748ce08b0f161c6774c078966301a701cb9d09662e3a6fec2ed0602259a6fdc9af05d22e726fcc2ed113d37a6227870a9bcf3c1c67a4d918406077c2298451035206840104b15962a36445f64de38abe1eaa6efc2df12cd2f4e5e980f117ab2f5473c83eb07e23d226eec2f5256d050e94181429b9337244a64dd99f5a03c48224dd1864e0ccc5154dcf961612cc57e4dcd99ea372e2598cd29aef0bc46bb4dc9833224c26a3cb7505c22b8a68ac05504212a9668a8bed065e28aa539cd47182121065528214881305440a588411c5a10245394dbd8606337a6dbc58d0afe26a2579c3351fe11ba657f8af3110918ae103862a863b32f414c84e507ae36dc5bd80b3094e1ba42928065085a0c726dbc3d705323b4a6d8c2df16e936b617289669b4f0cb47884d9f8f16133c21e83a51b17340465e82991b1633b2589cb1311860cdc51d4d9b92ca2f7c03f43f5865a0fd26c9c4c722f13646192832b1185363e33387a08e6306643984d8d85e22bea420c4411c5918de2c4839b1b1218d431b884108ed362e21890b89b13208478e4d8196060bd44d34d79988e2bfc17789a29aef0b9455a4d75833202426b7c33708923b2a0bac2f902e9342e6858b669adb0f2c269473d80e616140a183cb0e7935a63338bb4928314bc4a04d6789d6289a6b2c329064e27ea6b1c3271e6d358694e8c469abf31441788b089aab45e4939917a9a93108c31d84749a8f302c2c48c0e9a7f0b7c5ce4d3d85f22ad269dc5db00e6097219dc6d30676183a69cc3af24ed34d66258d3385fe33d2696cb9b0b122e72695c2e115f5349e25c868e9a4b068c14381df0d8a0852691c2ed1729346617c8b029a2f04ec1b94d1586520c9451d4d1385da2e322dcc5b90d590a66666829919e9344603486569a1f313c1788b069a1b0b7c5714c5b8736310a450c8a118b5342e1708acc9a13175c88a4c5387420c523d8c0c30f61) (ReplayFast.packedGroup 6 0xc94197892c8e3739c441e871a8e1f1c3c58b819513f109962f1873f21da45a4132860c97df32040664a2d864a0cbc5164a3d947a0ca45f74c8b816e02e44424c0d8cce136a5f9c18f0bd7096412f90dd0bd52a7e34f8a9e97e313ac6cd45878b0e322a396c3330e592ab61458aac93c70ca44f148ad8d3a340a41cc43b1a1110662ec88ac87db1a9c41c425d8cb60fb2082c6a5020a097208bc11700671a9c019803502850f6620c83d88ad31a7c2b4446b8cce11aa20fc267083d2ab61038a4c94270804556448d981a1232179c2f3142528de521917a918f1a140e188bd869a0b4a43cc879066e0ca445e4879946e0cac43c48b5918e22d45f94a3f818e3a2a303c607065e0462517ca2f147e0ca45f84a2f865e0c945174c7f94ee0cbc6364bf3918e2fca5fecc9318e21f2463f4a4b9c56292c1948bfc9c570cbc1928a36983312e42598c1891a338ac5fe832b11a138ae1988325117934ee11a8d3a9c4b1c5c7124e29a35a097a712ca2b1c49114e22984510b22077a712c23f11ad14ce2998d0a9c371a140e182d70cce037c2f9859086771a2c19d412d818e04b2511c5e30f721fbc511860e9b0f114c6b4c4510f0d260e4af8327130534b6194833315bd2fe66b4884f066e24b25d2c28704292e0e197813085034b141404a498272095a523c151028128d601e8a0984a601e24fbc0e31486114c76a488193ee2194194888093eb224c19b8a08919f34b44fa46598cb20cd419688ce93b728d45fc4543974a13cc2a148f98bde276a466c4b918dd21d643a8a47119921266c38851065e2122179c2f305c223e2179cb8305e62b0a43bca4910ee0cbc4674a4986620cdc5244e059c0a0cd419988489c0b212c19b89289c070a346fcc2151d42084a6f9c15906dd2fde1948bf69a4f305c1b78b3982b2129256cc15902aa1272532c62d037615ca503cd2715b20ca450348c99672299446489f8847f44bc11f8151227908fe11f912e9bd344bc5a9d17b177a2d4a4fbc337065627da696c333066e21fa46bc68b11ad05d60ba80d70d1634b20bac0d70d160cec0ba80d71b9b1a2c4214d239b322eac52d417581ae1a2c46b81751a461c7c8978147227936de2ed86ce958f0bb417c8ac6815713f40554da78cca37a2481c2ff1205342e451917a948f0cdc523486b95e621ac199888490f721ec6858337112d361e19b8331125d35b61a5823e93c70cdc19988809303278c4c0885f0542276a6b4c32b0652212251ac325065e28d269ec337049d34be8d682149a5b210c06b8d2b8d16321419d4d27864e0ccc51a417581ae05d2691c30105da035c4b341458b6a033201ec03d00820512689c5e70439342e152833310f533e60748c348a3f0dbc0ac851e99cb0be44af4ce185f23366180894e99a32f4c4ce4b47889e12f45a34be1869a2f8249cc687127133061808850990b1c140a58eb2990345342da4c5d896612e46974875865e0cc443a4c0d897212cc6984c058d3e35a25fdc3d11c692fe6523832917f12b5e5ac8783a29a1e0a094c337025128a61448e9e81af0bfc51480d7189529ce1ae850c945329cc2bf80d705fe3132434c86915ae0cac19b8a2897d7007c00c81ac97b7053c1684a0b85f2256a06bc34d01ad243e4878d8681af035c1b6828d14e6161e6db8587134d07fe50581fe92ab25541998327125929ce51580d70d0a29cc1a68be517b62fa68978a4d05a52f961a68eb297c305ac1b7495592920ca4494477d8efa25525edc9590b1a2e1e17c894c92b31a2c1808958916b0cc445a4b798cca179c415475f8ebe39ca519c32f146525c600c8970914703244514ad7866221a2539ca2b05fe29ca55fc6ab0a2e189a553c5d71f692a263d8917a94b729a452d478f8f1e0892539cbfb130d296e1d48be894ab195424c89189457070c284c6850f550d161988f0c81af1a2c452868b012a035c34383450d1615ec0e181d50a120be45f240d78d1622943458095068a162466c81c3068a16242598ce50d0a035a3bbc44b09f21dda4a1c34924ae211a1a2c68b114a0d14343868b0af602540e181d50a12346249ecb590036037c13e48a3818200821a2c34511452426223896c868b334c34580950d0a1a2c0e18dcd19be035e27c844b05a60b5c19c80d70689234e06f85908a1345ec284878691471a2c452477f867a13d43da473b8382067c10846d592120b9c17e896687eb369c461833515c50d061fa91c886770cec1a045b1a2f644bc0cf81a70e2e199c34f89010b621c2c5e7852f01821bb22d8c90111a50d060ba8aa7014e44bc0c78d230cd60d0436a852b1876228c3c98339061e06cc10b85b08dab0bb45cc4341814e44bc8bd8041031e0d04691866b0cb61a7c36a873b0d1e129c3bf80c11bfa2de46fc8069033e0cdc2f3893d101a10846f982ed172d24f667c80d48eff12e4689473b8cb61f445bc87bd1bf11b568bd866b018e344c693917b018e344c897818f1a4619ac3e7879508ea18ec8bd80b309721b5239cc4550e151bb689781a7227a45ec35cc0af019911ce2f38c5287ff0ce45ed434182ea1c5c6fe42ad8bc62ee2096cc5d0449029e05388d7173a304442183ff11d204b46768ce705430cac1a0894309e60424156412d99ea304415088e919ce0cac1a08109127a1cec1a1812d0a0e336a096cd99097a2fa4059812c8543)))) (q (q (ReplayFast.packedGroup 6 0x14442c380810f5a09541b6833923221b02721c11b031e00ac38b8c850b3e341c2668cbf1c9609540e586e11c77269c4d48a25135938ae45085fb1ba3434c692ce47221932fe2669193197d341e34d8587199f228431984ff219d32fe2668d650bf9046e015811b02fa32fc64281a90342342c00e83850bce035426187171c560254040846b232a2b0265fc11b0056068468583851ae20a2c90b825507c6139c8f146c18dc2333c4d541c79142376208dcd71034200ac38b86670516093412a811b1bca025404087ad038e45ec12a86670d81071e0158de5099a02540409217180610f465f81c7146e2d2c5e98369029a06cc2574cbf8056199c8bd89711145300e273841482370a2c01587170b4a19f48ae8e3f00560a2c38b85a50cfa45740d0811b038e39f44b64b5397a612ba08dc67d22ba45ec45e84691d3a046c1ca88a2805744bc01f802b1ae12b162ea890a805700ac897498182de0dba015c02b158a26041b48a81828e0c7c0534981930200ae54082071bc205bc01544af9716300c65184ae80572a0476e81a7040e07748bd80cd003a00ac326819f050e0a341b7834b16a532ee5e98cb5997632dc5128cb48a97152c7c085491f15153613880fd01e240742a69016994732c427c8cae96a708b430081be958b2a0410381f91c66392c16884cb197d0b1e7258edd1cc1048e32781550a6a0e541e591210c66048c82182c721252a0671d912f158a44d44b98a80958b2a043828b528a6f191429b81ac950344bc562802b22f6010406680af15020c8a1e0c3c1078d2b165628ca30866132c04a899c99af1804034826c994700ac34d81dd1bca19348bd80411946131c066851915962ef2651c3731a1227bc2ea8c8e958b2b1489a802b13de16942cf867d1c6645741b484c70d22146416a8acb03761acc2cf852f1e9605f40fa4ac58b4a199c8888e3300563424348869d0cce06a42cf852f028a29aa4c0c4cb0c4738cc5a5404380860eaa015c02b226a188a015c02b051a25ce1458de88c4700ac38f87051bd1159e21d86231d1a0f8c73e43c182fa0f042b38e7d0719152e2a58ac491cb010430448af9342267c52089ae90f326044b9448f8a9e32da0f8c1f103b607847c741f19f0a07c4840402b805600fc72c427184e2341a015d12f115e068c376802b10f2123c66b88e5199122be015848f115e328c34d86e51339328e2d288af19461a6a457d12f031e00ac2658cfd135633c41748b99144a1a0472588af19ed26de5e989b697532f4c5d448af9c6622f416a855f059622ba1acc3590755340e20b83e2805700ac643c03f225d302e83580ed2089190e00e8019019900ae321802b0d1610cc2658175133b38cc6ec402ba25e00fc0158e330866132c3218b4b02d2376404a81a302de0974219899c958317fc2b94643a25e190c01581fd0346166c37680a7117b1a1445e499d99b623a45318d3d19d9190e01585a48b9b132c2198132805700ac71d85cd1bca392c34d84a7225e072c6f086430dc2340c26b46438d360774325912f1bc245ec02080cd015e37942fd8ecf0c8614643a182551779190e0ee912f13de37948bd8041019a00746f08e4b03961a6c2538e3b1a12190c1f084d703c7267472181e3158126760fb81e1190e42642d5908c8db3146c1b945cd8b9a44ba26bc9671342268c26b899c8b9b1b6433e915d098e173472748af8cce1564004917b0b6a2d622e6c6d9005617fc33e915d098e17341b78519115e1d0c12a8290915f19f4328800d1c6605f416a81bb1e95173633e857b06d20b2c1488d250352095490b82750cfa4574263818f0cce0334719801d015e0b5c1d58ecf0b9a0f9c3288e8d1ba222bc5e98cba915f0f5c2f188af0c1e1ee43ca89611876302a692c15514d50b2e1b48667232a1564165917b16b216d405080ed0139333e4d689a1199e269a36cc59f005745ec3628edd1c8e0d4c72b8d25225e069c8bd8075033e392c2fd81d11bc21bb451b80cd0306007405783ab1cc207e436c80fd01e2409c80a902f205a0da401590368db3391c34d85fb0db23db428d80ed1ef12b065608f828db344bc0c185fb0db20f9c5e98e5f1c8539860e782129cbf32ec65b857d196939660ef80350d31395e6f5912e9c9f05bc1b94835906a03b41638f6e9c9b20241b64e49808601140ef4e439f523e342d58fb28477340467a85dd081e19d42f1823b144539062ee8075081d1e0601f878100a938fe237917a862b139c6c38315044a0e8406087869c7747a48f681de9c73167c6f5c2071ae3473c1b64c1b837644ba4b6c66722f614cc4b64ba3a5362e8a607c14b1a1114ce298853297bb2e5c2be8b9494ef14643a148db9836086c53b48d9843629fa457c89f11b6236445783d711c219dc223852b17ba288a5d1cd7109f22e8a530cccb1736303c6f58a609c6b45543094e33a25e45ec02091169c5b159416b45f1808617c400e80cc9c571c5c2d24d9b8d0235261a68b6e92db11a432b47bd8cbe0cdc0ca87bd1a9225b2684c29106e5340e2cf81dd0c8637a2472c90911c932862be8c938a52201a364c3e70d913206271843b18cd2fde37e882a8cdf19b43378c7c948b0d6c307431782120c5a519c7cb194113762278314896b28bc25a8a45064a28ca15ec52b08ee137415e4a4597ee291258bd151189924b6267849a907b) (q (ReplayFast.packedGroup 6 0x78c724802d005645ec45e823d018227bc034860103e9078e897807d008e00b401581a7033e08ec0f18e61042645ec060869d0cce361c0348657059a0db20f1c04700fa08ec109819f005a078c0e3802b15d2361c685826107960cec5318cf511d2336c673865d066e112c27c90fe84c314bc34e86670ada0e5211dc047033e01f401681c70d3a00ac33381f90476361c685853504c211a4016823b0056011c0cf81a71a1601f41ef8441038e07e429a82610c020dd400e823d069a27bc1688cd70ad605240ab8c7284c3231c2d980a713d2401211dc04703f2485c0cf81c7005a00ac11d8d871a1614d41ca83c70a6a0e5422082610d560874266816f1be61482130c66707820d1a11ec84706922f6a11dc5d31805078e0d18ba4838f01f4023802b225e14440ee8de51c96063c0cf8a37058e06ec89086331c862e841b482c482d30c8c053407da25e37ac023c047225d01b66b2869a808f199c015802d0d3a011c35187a100da2fac8bd80c91d6e0f8429b406d851614fc3824047805a00ac0b4804700fa01b4360823c80fb00ac0b4804700da00b434e86670baa1eb465f81e280db38fc34d404782d200ac0238a37005a01f404a806d0d3a199c2ea87ad197e071a03ec169005a00ac0238a37031e144434d8de514fa10f48bd80c908da2b2c5f5807d196a0f845e94169805600b434e85a50b3e19f44b687c0808f00b4015917b02d21694023846f047608f604a8425115a333a11dc02b08de1a7433385d50f5a078e04a8cce808f00ac01681690b4a142c04a81e3149a3adc45e87e70f5619a411d8047094e08f43708bf922fa26ba11ecc1705a20da4138423b899a341a0f1c50b005a1a7401586670baa06843d68cbf1a0e14bc5bc4169a2f645e42368acb1b35046e30a89e0812720d407880fd203e40642d59026805b00b489740779b2e13e46bd402d82d200b43b9811b005a05a403b8045084a01d4375407782d201dc015811b01260354327915d1ad9024e0b4802b00ee130c047cdfd1bf501de0168169023645ec31680770dd61dcc212407782d2046c015807701aa193c6a44077805a05a43b9802b02d2130c016811b22f618b441c850b09c2199c5268beb1d6e22f42d0858707ca01dc04783730dc20524668408f8102185c60b848e80ef159c36c402d8236024c0158169005a011471f84e103c6067c18a8d0b00ee17741c2874301120034047880906d202820f1ce3f0cce46548888511067626bc14886e0812700ac016811b02d238fc8bc84e10a96024c46388a501021d0c2ee84030a4a053464d40938056046c0b4802d1c7e45e42a584e1084a293404a88bd010217ec3a184030a4a0524692904b01e23eca016c02b02d2046c01680d51b0e0354327915d008e01b68bd80c91d6e0f62023c0d50c9e45ec06487ab0302179a016c11b02d200ac270917b0c5a130c4b4802d008e024c452806c812700ac049816909c245ec064804712d2046c0f18213158205f47208e7d0e85078e0fc8e4e8127011c015802d12d205a4270917b0986046c31680928307078c1748ba881270254036c0810e860cec67f823b19b5011e015802d02d2130c28d804680bb229413840478dba0dba016c969005605a48bd811b0c5a26dc26184e10a02199c1e2804702fa103c2ee8e230e86060c04080f50222022406e810d0dca00b4049830b00d9011e0e88501008e22f445285fb1a4a433486390c31fb63ecc1f8841b005a1572023c1d106a607e40c381c306e622942fd8d250a2a05240a390cd1fb6427c85190d5008e0174130823d013d0f162808beb012a293404088bd0e860f142fd85dd07d2349486690c721863f6c84c8fb3083600b40f0855c936f05a428d81fa92d300ac0b484c30a961694103836d0dbb0d2c053462da42e47822a5c5a50b3607f445e437797a625a20b4d12f02d21af41bb44698d12195a1bbc54b00560ddc266811b22f611a4683456b899a228416083c70a9b13fc31990c51f56434484981e10ad5152e1bb85a1023600ac8bd84698192043c75b88bd07b34014053437782d2456c1bb85991f72380a1bbc16922b6181408d802b06ee1a6c8ae91790c9e192c51b81cb17d62edc8bd83c501920ea403e8eb7043a44841f2843f0c660f64668437782d2456c08d802b0cce129c23481dd1c96192c51b81cb176e45ec064846f08da01f45f58eb7087e0ddc301862c86ef456c0ee864b176e181430b837689af09c42a6854a891f123c0f18cd0891f2f4c65c4377878a44841f2863301320dda234c11b00561a4433384ff0c6605e423481ad019245ea1ecc0990c3614fc1b9409981323e1c5ea8fa3091e3ec204cc1e101310dde26b89b681334224843908f2116425c83e837701320f62234d12508d21b720b4c1691c7638e4452859b199d38e671d81691c721a6a71dc169099a38ec6b8820703ba392c51b91210bf634943198fb101e2412271dc4cd02d2063c2cf8e4b1c860ba471d4e43972e2e545128b9a82d3046c72187c11142395c7128e591cbe2ba40b44e5f8236395c7128e430f8222840fe88bd02d328dc67a88e919b6298c67681690cba34f272cc7c103f222f46b6cd6d014d395e72187c1012a16946674e438236133476e8e43181f303c1b64e438236133476e82908d8311bc36e411ba25e32140158e430236063c38b86670b3e) (ReplayFast.packedGroup 6 0x1e2c2b681f1007914de2d2810f083514ce33384690082067c09f85570aca084a234c2150ac60832206d17b004a01ec1a58443081a1e7c0f2921700821724207440d869601ec012802b0cce1a0c2218469225e485c0208de9034208f434a8906869701ec015840d06960dca206c07b081a25cc015871f069705341a54501a42e110c207440d80f61034452859b099e1e2c4ce440d805601ec8bd912f0082006c341890112590e4e221840d0bb6174c720407b80f6023a091d12511ca156c32b8b810bb60e4c206407b804a139c66a83151c7e3a240608469225e068c0cf85910b36398490b8443081e0f7c46580a6804b00ac3338123225e45ec2858687004a0a0c72581451c660b5c0fe85592321009601581230d0e199c012838d078600ac091912f22f6142c012807b0d0e13b633381451c6638b203dc6870cce0e3422780c117010096091850b22f600ac1d38123004a00ac03d86870cce113c070818880f700ac091850b22f60e9c2998e1c804b048c03d8457114a166c285917b00560e9c03d843d024645ec897871707b600ac70e80c10c020744285802b08fa1e1c03483751a4a3f6c86390cd004a3eca24ec9d905a5115e8978e1b0055108622b912e8247048c897849d1ae200ac14184ed04aa1082276c02b050637a224ed12f0246115e015867f1bd60772210c4ed0bf907960f286988247048c210807b087a166c897818f0376229419d81cd1a0233ec5ce8cf514424242091c46908ae01ec24e84211836048a24ed17b0056123e06480c11b4d109621281de88e310948974469805616c405344218842115e03d844b899e1e2c1124421a2f601ec21080c1019200ac8978da7084b067c2cd8e60884345ec06080c900f600ac89785a51b4e072e0e5841b8dc200f203dc07b005619fc717828312e635c2049c28b0786024a03dc02b1ae20a34145807b225e45ec1bbc3771bd10e9e33384cf12790dde3438667089e23921a5c149099e12720c1c6830dfa15e203dcd71051a0a2c6f4807b22f5024e60b8d27029a129203dc07b15020dba03dc0c1019235c4146828b182e306c015843f00f6199c1b4834b08361084212823116960e9c23687430c2e18840c18377012621e2212c4d3118a2efc1e1442186d20a341458c17183600ac227807b0cce349c56c8683074e11b489787a10c2e27bc2d0848e88370f8c89987a108da2b62012c02500a11026014805084fb1a1c16b818104fa24041c6856d0785100e34e91310d4e192c3298513235612940a7814087e3025404043d9947e1e2c09943c189ca1ac427e8ee4824b049429243ab826e363a1d3c46f074d0e1e34180cd120205140568557094908f634e852f027d08961d2823c836f1744317413f88ae1ce401041238b0e168421e833b007a2e740e681b719f501f634e852f084100f619d89ae805700ac01e803f03bd00ae01e802b0186015201ec02b007a01f409191c5098e44bc3999213027e094c148820703ba192c308822182b2102209fc02b00fa04fc8e284c709d60884399413f805604fc112921309ca05c40ef8a351235089601580c3027e1ccc90984e502e244bc5048a46844305c4523413f805601f4096d1c5098d048e03e802b099a05c427287330996031c0a8813e80fb00ac03e830322f6031c1bd9179146e44bc3e0869b007a167c10383730276048c51383c0824701f48ae864b0d3644bc01e87c10b3e081c1b9917b005604ec333836d0d5a04e48bc85f7034607f418180c706f602cc51b818f025a10f42ee812302fa32ea03ec02b0442471418188a1026644bc022807d007a0eac00e8387044a11ac45283c59f5a03f46ec814920d50896333802b044a0c0c3b080a6844b0884015812d808e0e9430c80c70dee381c112407d807a1694015822106062284096859b118e24ec1c3912f034604cc33385551d4a01f2096c02b044200f402385a5025a0e921e0c5fb1a4a3ebc0789046831b08c40c642cd9f5a03f4835423d86760b1a110c02b06060b34015823d0cce1d841108433026615dc2e9803d225e0f0405388c7114a38aa1e0c2cd005608f43338761044210cc09985770ba613ac718803d012a029c7158a4d11790b36015823d0cce1d8401e85a50b36231c053423d805600f411e8441143908f60158221086600f411e82c70676035c66742c7887a362a11ec03d00561694897820703c507366808cbd086233b201ec03d005608f40e68e4922b6471426383a50756484c39986f1003e0e1473e834d039d073671f84ca808f13a427583a4807b08f433380470f4200ac01e915b238a131c0b8893724261ccc1a681cd0ace09860ac8520807b00ac26584cd018e1bdc384817112363644329803d0d4601e211ec23d00560c0c023869b238a321433387a1000244bc0538261058b05ac38f4261a2f602cc34d8433149a22f42c38fad212a0784457423d808e00ac8e2830306f604cc3a1862103c705ac1b9407d8002029a023d17b0056139435386ab0cce04ec3f484ff0c6605545d0402d8bf22502015c02b0f0200ac333802d008e01f43d0871f051a14fa03ed12f008e00ac0f1819f038e01f46b8423b9bb204040798f6a838f0e14685407d808e07e40cf81e3038e01f4016869d0056199c11d8d0b003a0e0c11e86890ab508f634e86670ae645ec23880a70b72401211dc04703f2))) (q (ReplayFast.packedGroup 6 0x13fc5d08b4b01121a441384359801e44bc0cf81a706b10da60a78155063d0d6668585350bce1a7433386570cfe210a18ac29315250b3661d8ef31b850b2e40f8a5884fb3e4c078903083cb0f8c1ca41e39b8e49dc6e041e188161782044c0891745072e4f78cd6837708b464741ad9aba249c6d18703187d06260c4800c811b123404641898d3a17ec9138207040a02020c1c3df0d7d05a62f38144827714d40fa411b9aae12dc6d741119a9e30d46ca409987363572046cd9d186a355a044c0890a8615f472840898a8615f4487402ba12a076c850400f990e003a012c38d0941003e012800f005600f61a68732805700ac0078025238a45ec897803d011e392c04c820701120a2c5568beb224639f2044c00f225e00ac01291c5007a023c725917b0132142c10386a70b3e046c11b81a104a60224478814b1065022604483bf011a0fb41c2892a811b041c23e80f5011a110c088411b8d3a2fac08783e71cf90266726813906e500f6012917b007a02646538c9c813300f4007917b00561a1c285912f0cce02643bd8e2f021e239424582d68133003c0158687007a2dbc2858025238a199c34a917b225e1e2c26780990236043c47282d714aa161c16690951f5a42fc09d81e119aa2f2a08dc00f00561a1c285917b225e199c38f81cb033e127462f827c813300ac0078687007a2dbc19c802522f6142c8978667013206b408788e50b42061416b8499023625743a1861b1a2d02662bd8025001e4714267878b00561a1c333803d225e063c8bd893b0e3e072c1c6815d02763d7466a84ef03121fac3da867319f500f6007850b005600948e28667225e02640d0871722f602f40928a750be614d42cf8e4b00790266007802b0d0e3522049ccf119ee286467e403d8bf61e2c2678099114a3742007c0250056003c0b88303242600f489784fd03763b942018e7c807b0094015800f0e66484c33384db07820882007c02b004a00f48bd80c7011e39a4897800f0e2e04948ca80930b3e0a2c38281391c99024e32883bf25ea3cfa007c02b004a00f48bd80c7011e030c89786a70c961a9434e865302d238bc1ac8beb012604e4007918507c5024e8ad8e2f0056024c1b941698056009401e917b018e023c734912f02d60dcc1038d08811f133c1ec403d804a023c01e816b0e0900f6012802b02d2023c73481250e2e11542cf83bf02d619fc01e4169811e0094092801f003a00648e2844b08861c6a092d12f03422a22053d17b000204ec6c740998cce16942cd87391275023e04781e30049023e012802b225e023c1468beb22f61ec404c8e69014e44fc1d58000813344bc047828d17d600948bd87b1030a049406183591d6e00ac30281bb031e199c2bd86250c3618843f4857704da247c0aa800107ca05640538cd10ef6456c2538489031202645e984f31961023e897812503760094015866722f602f40618169035a0614047877b1cd212242cf86b30305062666e8cc319d248546594169804a45ec06180bd0376063c01586671276081c39c8e69114a1e2c2679095067633d467d8b9d14423402092d1c5004904365308cfc807b0dbc0aa8b38804b00ac0128dd7007a043438b8c8500f50436092803d225e45ec012802b1bae04343168e4d031201ea092c025007a00ac34f812480bb12f439e838914b500f6012816f03f60094727802502de00f41458025051a0174015403d804a00ac6eb912f007a068c8ca85a508360094897803d0352199c12682550f5a45ec012802b1bae03340578168807b00947278025005600f4165836900bb37a425e84e10a3d00f6012912f05960da401e82070056375c71981e50b620172165c98100490796012802b024b375c053403d8056199c25e8315097a1384092402580560094325917b225e00f40f2828303ba006c719875d05ae07f40e4855f059600220f2c03d004a07945f2810d821a0d343258be883cb00940f2807a86971a9c352869d001a29b468141e5807a00948bd912f00821c5c03a8e4d0313194434e81f91cfa081c898808112322292086d17b225e01040d18075051a20247e6403d804a45ec8978041005635c40dd8e7d007a0a0c62c80cc80f716941f8403d804a1a7c053400f801a043440481bb001d009601e802500f633540c4828b0a821c120c4c02b0cfe0a0c7178de880f700ac01e867f03ba01ec210859e80f700ac01e867f03ba0a0c012866700f645ec8978bcd003606a409f823d070e14c41f38501029a0dca091cb8d185a2e4203dcedd0522303a01ec07b190a00f4897807b03421c5c01586870a1645ec333812312020794719818883cb1a1c27683a6824700f4897807b0e2e0094015868722f6199c22784e70182110c091407b805600f4285917b225e0094333837700f61a8c267911704f901ee03d803d0056199c0f28ad70056199c285912f033e29d40f8c5350caa01a4267893883cb01ec01e912f033e00ac285917b004a139c70e80c100d21d3429c83a1072501ee01e802b0d0e009403d86a31bd2072e38f85950386127203dc03d0a1644bc015866708ae043c0d685a51f9629546b5403d807a01ec1b980250a82335203dc03d051a0a2c03d8de8807b0d2c03d840d007a07940ef84250b46072a0f2c4710b46072c0f2403da2f600ac1a5840d00f644bc02085330cce14dc0d08901099e) (q (ReplayFast.packedGroup 6 0x3a948e2801f00a242dc086857d17ba08b61728c4c827714a42a887c308e9004e18980471d4a00fc009849b238a076400783511a4a04ec263837b216504ee00c8667001e0d441c2800d0b3619fc34a40939ab6236460f4013807e47140ec8047003e0c4c7528051177e126c00783510836084400781d902760c4c0238ea5007e007c028849b0b3615ec5df8aa50026063c0494013801e0d4401f805103be004c8d683148423276c217413b8626126c0238ea503b20dd4007835103a2110c09d847d190e34947cd90ab214e1024857413b8626003c1a884ff081d01460d18d3a808f126c023838300a200fc8e2800f003e0c4c09d81d9045a068c108422d846608b209dc047071e00fc1d5801f062604ea028c71700a103c66928f9b01e240da028c03f0626011c1d58383238a11c400783eb071e007c09d4047807e0144007835107ce00341858667008d0c2e028801f062600fc00791c50e2e08cc18585310a2e0d62023c047074a031c36d846687d7007c119830b867e08b61a8841b087a34941168aa5215e429c84e8469085e0fec1f5830b14a111c62cb83588423321c108422d867e0f5c11643e780a20f8a116c351154a3494234842f00160fec85341d9801e0cfa028c01f062614d4028813b83d204ec2ea822c80a301441ac803f238a0f9c25381d90cfe0dea1f3c051062614d41ac8517007e321c1c8d1c5003e003c10881a3154a48b4238405186b20e141c8837509220144104912e80a310f401f91c5001e0d440e8833f00a20f9c1bd4051a15a3e5485490a50052014423e84ff0c6642c2238c3d708d20c141af84708923199c1ac86910921145e2cb85448a0314d400f81ba87570e2c49d4313801e0d4401f83ab0a02003418985168a4b0b241fc8b7b0622382a291c93b0a6a147e5df81828a2f00fc1d584eb0cce015c2ff4501875600fc28085170de2192c7174517807e003c1d58dcd238a1c8c28085d706a2133c3c58f130aed140601f893b07be17fa1d5c03f06b20eac27ec0ef22f6031c03644afa06a03c47cb43ab86b200fc1d591c51bc10eae38b83590b2e15ec00785df007e4714897818f067e2a941eb83ab0c6a304a252c6d122521fbc21244a18a6a1fb224ecf9901fa415a24dcedd06b112665178a4b0d42126220dc65d083512665168a3c892309a434e83e2891732dc52e875911c51226198887c885f33bc6798b95085e312a238c3f9186a36f21d5c3d705920c441d5838719de33cc2178b9488d30f5c6638ccb188610bc5c64457890244a46e0444b8b3622946444093a4ee024a212cc331b82327c1ea8dba884349dc89483fb1991106e32f8ee911b63532207c6331a4a42d2206ca59048330d444a40138bf634940099077213a09047ec4211839e08421d4cc230d262a2a1d3c62b0c4d005600a80e286ef41a40769042829b120450c887682030cdc19788d4811305840af8c96807f321c01f8089225e45ec0cf81a706b20404077814d019a02bc18f88450296148a0a6d15d0c9e45ec27088a318a611046334101807e0d646eb808922f60da489781a70e2e1a7c33384c3019a190c02180af227a0c7c19188452336052c0a68599176a1e8455f85170b8604020a6c089001e45ec89781a7007e0d6426180cd015e0c7c0a5871723362114191913d1dba375c321804306d21a7c33382931bf21a442da85bd0b8a3a3488a8101974202ae5e98ca28113022400780ab06a238cc19f810106a2106a055c71722f602ac04483590be2006c007803f1dba073c28d835123aa0d2c28c8667029a2ed402b840f05261d341068df9034e1a440a2414d8036003c01f8edd039e375c33385190a360d448ea834b0d5a052428a814d0f4212bc1f18bd2829b003c0a4801b039e0d448ea834b0cce0a4c2ee820d1bf2069c34881450b762d4a055d17b007e0d646eb8a43001e0e9a02bc69d00ad022638b917b011200fc270800f06a2199c06080c91ad208741bb83a9070a02ac0068149029a103421085fd01de1772210cdcd06a21c8c080841ba06603c47ca440d8f421cda201cdd71085040607981011ec102ae01f8089015627dc5a543f188821492055c0ab007d0dde1d0878683cb0f1c0f24089807e130c1ac403f8e2e00fc1f886ed07e20224643800f054305cc311408987e2133c15081df06ee003c0b9808914d50a861f884cf054200d41bb869885430fc40078e3305410c56149846906290fc601f823f225e067c6858c87003a003c15080e30506210a1f6c529070d0a861a88173054100fe38b803e874f0d44150c33f0247048c07e80ed1ec1048e80d80f11ee10226263849106a20cfc09181730111048e09182e517da31241508c4682472e4c0918b6680db131c267867f1c5d00fe89781a722f601b4719819f001e05cc33383a7007d0f9e33f849a874f0334058801d031e1a7426384cf0cfe08f40a283a70a4e21a41e184a509de0cfc1eb86d1059207743f783110af6459c23a8b94878316646f0403f807e2d2a1d5cc4b1882316c25143a7908a30921c3c65d24310dde1048de08113297c5e2905480db321c34e80890ba201b4897819f1a1600740078173070e0dda036c5fd0b3201b21c9c69d0d9d0e1e1418359801e210a044d12f033e069c68585e706b202221bbc0e3193102260078c87003a038c29a869d02e6199c32b8c990cfa) (ReplayFast.packedGroup 6 0xda21c2c66b0d1e1f3c3b6879518760bfc5fe43838c4a0832077c07501dd00361ac800f0cce0e2c8e2886907261a1c22783c3094e45ec060912f0f0e104c1c18385071238040ac800c8787035c408439387260d641c584a7001e04fc8e283c31b9621a406b912f033e069c2f380d5072e196c5488e6b19ed0f0e406839386b20e2c8e2800f10d2035c1c9438b827e0d64007912f031e45ec05983cf0716003c1ac813f225e063c8bd80b3079e1a2c69a80d7001e0f0a1e7c0d707fa12644ed40bf8d16129c09880d3091a30641e78c5d0a3a0cf42f7821b09de02fa1b2c68f0f9e1db43ca85e50f9635f468f83651aa50ff68be86350cda0e1c5bf434f883607f40fc8523034e067c8bd840f019904fe1ac83fd027e0d3c213cbdb063d04fe897813f06b247141fe841b0312174434e80d7001e21a408e880d102104fe3458359225e0ff420d8433027d106e0d3819f0d3a199c3438a7505ae14d446943fda25e069c0cf81890ba21a741ac80d7001e199c0fe806107fa47142f3811d1a1605cc29a8657059f0b3c13843fd8cce44bc0d383590d3a067c1fe8a7503fa07e40c4868b00d2103e8bd86670d3a29d429a85d107562b240f843fda25e01840fe835901ae0f16345843309960f121f5c1f903fa18a20ecc0690a3e00820c4c359145644bc0cf840f040e0d641f583fd03b244bc8e2800f10d245ec0cf80c10d0e035c3338413038e06242ad4413831e113c25380d70d161cf410e86a71c3a149c1c38de6881f0d641f583fd081345ec201c0c101921a740348e1c87fb44bc0c781d9001e0d641f591c51626035c1fe83972252372a1fec3eb225e069c0cf85e703b2129c34580d5114102ae06080c90cce00841c480aa87e3018413843eb86b228ac0ec835901ae1a2c007912f031e046430383c31a650f9e50c8a1f0f8d0f0e1c3852905fe23321e0c1590eb90eae0588938871712e451741d986b228ac1ac81d9238a035c007838a872b077c064851f114607042cd8d14872311d418887d507221a3a1c9c39122f907661ac8a2b06b244bc09fc18f22f602cc00780d70cd61a3c3e7876d03b204fc40841d98f2a11d43e5863b0eda118c0ec439185fe19ba1c5d12f031e0e2c336887710210e3e294855287171a3c3e7879522fa21d42408ef310ed0da632d86d081e711bc0794359801e37321a8c5d307250c560b3815f122d0226044821902ce245a189cdbf1a3a36ec45b8d96861732a449280510e3a36ca13ec4270bde26fc3f7423f98ea0cbc53f422f889e314c4518e7484434544652410182020884527422599fe17bc67d418b810e062c10342218202122210cc08911a9084629283fd1b2d081e1178086840b23545278c971906022469e41e5995201ac52741d994f22d8463741d7994a31941cd8efc839f0cbc91c41a3983e0c9463a413784f619ea096c46f0085048e3aa8412821b35446cb8c33123a25ac64f405199520cc4492404780a2011a077c43b222a2c9c20940438c86010a063c4a70d8e2282055c0c91a25029e261879701a900fe2298202802b30cc10d8aa280271e7c1e1838f09810016333803f000a139405387a100263bfc11f4013807e001433380a7002600545da864b1c5e45ec06384cb190100560078005007e139433380a70f4244bc0d18013002a126c42185990a2238bc8bd833f074a193432780ef06a2321c08683e5015504361d281e481e70f1c1ca40f19ab628bc5b68d5681c7302c07980ff2049029e0538717047e029c01f8369000a05b434f80f10026038c3088c870442048a078c03f014e45ec24d800f000a1c5c34f8667067206cc00980e30c222f7c09b8c870b7e03c41498df881e3001401f80a722f6321c1b4800f02da2d2c8e2912f074a0ce418f81350936067c0e7820701e2144c5d086b504fa0d6c2e58def16e903c62728e1117a613bc6588caf1716086465640e3814e00fc1b4800502da471424d859b114a132c2198c0a814f00fc49d8005021a375c053800f0936321c19f801d01c60d442fd80f0821b126c05385fb001e37341a887230895029e01f893b001e0d4401f917b018e00141ac912f0d3a18442e98dd709360f1c19f8c870cce02f407180a70d36129c1c840a78a6a174c1d28dd70412029c1ca864f22ba02ae09181390a2a146c05584ae814f174c34e84e504d21a440b683f080a30ca41978c00802700140078402800b00fc33380130d3e44bc49d8717033e00041b48535021a3a9400285d103d20e2c1348845025a073c02886890b3218a4053820509ae150c5d0412d8716165421f8a64800b1c5c897819f001e001409681cf03ad04b6028803f0026471409690e11caa1c5c000893b021a3a94112412d80a204b401f41d78526075a028c66700261a7c01f893b0e2e000429a800f03b2210a002c013007e1c5c000893b021a3a9429a836906ea44bc0d3819f238a1a7c33381d1041207f41ac805103b2131c1bd8079078e13fc2a686331bb6431484990d1000a3eaa0ecc4551fdd04fe63f8c35256104de34f831f036604dc2dc410d807e004c49d8717000214d489781a7033e471434f866706b20f043008051a1c204fc2634013807e004c49d404794720c945274013801e00fc00984fd1085004e1898047007e004c24d81d9001e0d4400f8ea500a247145df841b04223a94692800f06a2))))) (q (q (q (ReplayFast.packedGroup 6 0x174c033868722f6100c19281bb0caa44bc0d386870ba6033405682d502b2004c38c4067801e1c5c006917b021a0974059886900da1f8c3ef80670ede439c0468b650bd247ac0e78358821b006c00287170182032403481d9033e0e52079cc3918663bcc61f40d3983e308c3e48c2e80db32ac493867b02be06b2033c10d041215f461c8ca51aae3674246896a803744bc00d80f30009006e00d8067225e069c0cf871712761a7c333800500da29d429a803a80db019c38b912f033e081c00d8067238a44bc006871722f602cc0c7869f001e01b42e88c0d0992395427f87a505320e9485e406d84ba01b408880d30cf61234197827b21ea0b2410b8311064606cc77981030672365c2838d7a822303c41978189155d03c612e82cb0592355c6a882ab1ab9019e002912f01e6019a03bc15102960502033c0670e2e006c897818f238a0034007807681331ff407840778532011c18940678036199c34e8067000a45ec89780c3017a067c0348a7480cf006c006800f00ce0264002871722f644bc059818f033e24ec03b8fb90942011c12e8e5509920f2436882c909fe1e9416587ef062243146ab8d511a9634dc3e58549161901de1d2837b098e0b1c340807715c90266033801b001a003c33384e50f42001438b917b225e02cc0c780f3008e0262079c68103ba01de0fe87aa80cf471400dc01b22f602cc38b912f034e067c0c7869f001e199c0438207042e019c002841b14ea1a1c0fe85270a6a01a468580df0eba0ce40798e2f15ca129c1eb80770da20c1416487ef06be0c442458f8902220ae425140f380360014033912f033e1c5c8bd8207034e199c34f8a7500d2037c29a8d0b010e170420d81fd042e02cc0c7800d001e07c429a8bf501e62afc3d04077829a21d2033c01b225e019c8bd819f034e1c5c1038077074e001203bc0c10bce01a447f800480cf44bc38b917b0166063c006800f00ee019c0068717225e003c8bd80b307b613842368173114213fc3d2839280cf006c8bd8087042e44bc0cf8717040e02cc0c7800d001e199c03387a101e7097414c8101114a04fc1c282c908ae2a8c027847a80ef097414c8101086608441c28d5080cf00340028667003644bc0d3819f0bce1c5c8bd8207018201a46858087031e003c3d088a50b36019c897831f084e053c0a383f080cf1e84452869f0672019c1cb821d0e2a03ca033c60b020244a422b8c9f1b7601dc13d83b48037006c002871722f629ec03381b50d0e199c192912f16b238cc03081f90f0620243ae4325800a38cc16b401b803600140da8687225e2e1420d401b801a019c14c801b001e1c5c1d783248037019c8bd80b3000a06d4007871710d2006c1c5912f034e106c06681f903fa103a1c5c00d001e0ebc04c43158cbe024c77c429f80d20e2a033c1b505060eac00281b5001e1c5c434800d22f602cc53d829f0cba2d1c0338315078630e44908af11b390f0e67f8cbd17f6339a1d5c005081206d600281b5044b1a043d58b85225d06d6007800d036a1c5c434822485271384633422588160894149432590d20c4e14f865d06490a7e24983128133097436882c90fde0c442128385086e3bcc04c41b5836a0014897829f074f1a047198b8505ad0a7e8bd912f031e06d438b800f10d200341d3800d000a1c5c12e819f001e21a43218e330756248c66d829f19cd0eae1f087ec874f097445286d1059212943f78311086e1f2c21241b5800a1c5c34e800f001a45ec0598a7b036a17447dc811d0f4a13fc0b984cd11420e4e033831520d10e2e34e87ab0cae07042f3429399ea336c673865d042713e42d641b5a2f6032406080690d3a199c897819f0bce195c00286810b36063c38b800d001e321c10981b51a0233d43e38cfa84270a4c10941bb838206ea04cc0991a510e1618282c906be0c44251863b0a5211946ab4015802a36fa1c1cd7f1aae12a46d7410d9af604342568d50827f097409f8caa86b3320c6188c74864b449c25188eb0a52370a036c06d19550826490857d1239019e0b9810100cd07966558c9f03ca32920ebc331064a2302033c067149d06265378aa914fe3284551413f993e075c63a406d993e04c46528c65194231d2033c8d518ca0864033403f87c2088a010c021120202b424f400d8e2e062400685951c4a001434281c30839003609f800d007744bc0cf8206801b0d6406b8189001a00fc01d91c509ce1a1c2eb866722f60324060806d0d8a01d410483a1082a44bc71b80810c4a07f440482d2841300842c881c107061cea036d17b0182032427391c50f0e0e8403a83ac8077003c0c4835901ae04fc006803f007601b425a868b151a34e44a8418d875e0e1a01dc5d7087600ec8978c0d017f461c1d3403b89c6175c01d917b025a190c364406d86b200fc0c4800d0bae035c34580bf225e01b42bb808f04123cea05fc03f031200342eb813f06b201b401d86670d4e2b5a01dd17b0c86010c1d591850076033201fc189001a02fc8e284e7031a10ec633803f019204b403a8838807f139c8e281890876175c09f8123007d06360068359017e04fc34584cd22f60da40e087ab0c9a067c0c64369819211cc45140bf8312003409f868b001e0da472a843b09c602fa1b4c189001a1a2c2658c81027e0d64007917b016644bc0c780d70cd61a3c3e7838513b6) (q (ReplayFast.packedGroup 6 0x2aca10dd12f002e2564106821b00a904be17c895901ae015410d865b06020e4c494884b19d6383202ac947060212e44af8637129d005e10680390d16005c17c80550072035c897812f043a060c38384f103ad04be01c912f01ae015432d830510220d0c25980ff01f62c3c445812f1401015601c80d7225e086c02a889105f21b5c5914055a25e086c106805510f606340cf863706f5015601c912f04360152106c03906b2035c897820d12b2099c33284e1069e08743d08186869f0d3c1bb4393860212cc4a9438b8f2a1c4a1bbc2f901ae0dda133c66b04ce251a1bdc2f902a10d3e06b821b069d083601c835901ae44bc106823305f20dde3458dcf10210d660b78704869f251c335895904cf099c0cf8d8919c1099e36b8946841b00e48978203043608cc02ac0d705f2099c4084017850e1bcc1a480171082083200bc2870dce01545628257002e08d2119cfcf0439086e25e8d2284070d3437941df90f6286c45f41d9801e069a0c1ca01066e222a090c005158d045e17682f9119d041617682f909722ae201cc80b0675007600e8502806f20ec0ec40358a6a060a019c45118a500660298033236e00dc00b8105006a077c35386530072080c7228b3d0d3a1a7c1198ebf1d8a0064352918507ca3b2470c83ef022e3a1c09088ed043622c2192c6851bc50c7e2568908826304c42e743158f9e1f545be8313910e258456742cd866a0c9c42742778cca09da163c9770bf2256a15ac66509d2089a0f6cb710b3a07b2155c795160e385429587a916120a7e2f185ae84ef1a742ea87ac805b174433284e11c4600b2133c4b915f50976757905a828746f417b8074818b13a40628142830f0d243f38187084d08be0a482d0844b0c044aa421d9102278c19a88668413113c3a4878f041108466cc8a69089e12f4104cbab1272032a103c349046908165948b1d24462c820fec16b06d507c625c894683cb0a1c91341e393fa0ca456741d996d228120ebca03066e22320e7c88912c22b420ddc335064e226a0dacd63159906b613391b2834f069c17b82e112cd069e4a682eb1569057e0af888e833f12e40c6c18d066a0ccc437418d93fe0cdc444415182a2221a0c4c66b1445057e19b83351409054619b833513f905362588ffa805b00b489984d2827f1a746884137817a199c0d087b10ab620b42c240d381a631aa098c0050cce1822091c07513aa12c44f341118daa1ca2069c277195609dc069410d800a2aea079cc6519520f4464640f19a9636ac6d98d7300da21ca077c301000a240a069c279149d02fe0ca83868133112415a409787362a4203fd12f0342342a03ac4bb0966272a036cd4b0736346a033cc75066223f201dc0e11f9500360648da6800b00345158004804b075c46a832b1801006e2619178801b0014112800c8027138c02b400d8cce004c34f80050e2e44bc0cf81a7001a29d400d8b2f00d200ea00dc013225e067c38b82070026001489781a722f6006c1a886b9012d0036009801b0cce009426f80130e2e44bc0cf8207004a006c0098c0506a23954007800d1c6605cc26484ff0f4a0dda012c01322f602cc38b801b001a003c3338025238a2f7c03f8c9f154635ec6a8832f095a0f4a012c013225e067c38b82070026003438b912f034e063c8bd801b001e0d4412e810101661ae4191831f042e0ce430580f121ea04dc09840158452021a009c6670026019c00a800522f644bc34380c3033e01b403a8a891202133c02a83d901c2009203ac01b0bae44bc606843b017d01b6007800d00ce01d4897818f0e2e097402381e5114a1f8c0f18423059a01b203ac0130e2e148c00d401580ce006c009800d001e001438b917b225e02cc06180bd04ba063c0cf81d900ea005472a80470596026200ac5d7225e303400a864b0f5501d63888075195630fc5578dc11b8e102c19e853a80eb01d45278c9f194a30046548ef304361e4471e40758e2201b403a80d301de370c205833d0f3103be779879321ce0f52069c71100da01d419e860b1432086c6e14075987228e4079857d1bea47c2036cc331b762a8c6df827b0a59019e8e280138026019c0368075225e00148bd81a70d0e006c2eb800f0cce2fbc71983250eba492c1f54075800a01b403380130e2e006c1a7912e80db019c009800f0e2e003400d806d22f602cc89781a701a6395403a40d38bae138c077407590d209743f1876f01a60264102833d14b20f4c31f83a880db019c00987170036003400786670d3a2ed472a825d10d205cc26484ff0f4a41a410c835d08164882033c01300ce45ec0368005225e032408681f9033e1a1c00d85d70e2e199c11788a31c7e01d460180e10c0638dc913875c821b0014056c687011b038416b406da2f603240608067000a1a1c333829e80cf44bc0d380670e2e004c00d84e70bae01b421d80750246105a036c00d001e05cc45084cd00aa13fc3d2906901fa3eaa033c717003645ec06080c903b2007c3c3401583f207f43b44013801e1c5c434800d002617ec3888231002a0c54897818f0fc61f7c21190e7084a229403340158026001438b806d0462003438885fb001e21a4452859b1e8a427c70e80150a4e0632036d12f031e003400987110bf6003c38b8869114a166c7a1871103ca1f8c21180f30816203a033c2cd03c5004e00287170036) (ReplayFast.packedGroup 6 0x1f3487387cf0f2a19ac14f8d8906ca0e443e581511a6235146378bd918390b1615b912f22f6068468591c50cce05d43458075056225c42668c87026501d61808074857b30d425589c905fa31da15bc2ad02ea1a2c5f2839c85631a2c0ba85a0855b05d434585a4845707c470687cf0eda1e544a3866b1b1208ac8be82af19b109961808ce48493199c3428e3316b23f2c058855900c204cc32b422b928e099475384750c76118c1588cd884472094111420d8fb2290445a420581be0f0426241d9800a3a620ebc1490ae105d6101817482ef05241b94175800a3b3201ac4e7006a0e841ef82510829050693b8b06824f19ac06b868b1caa1a3c3eb83810f9a439c3e787a90eda20440a08175024e063c12c8217040a05dc47d8c31166d05de06b91d1160e2a6c04d88b882830abc0a0412796922ccc592889309ea049c3e4417581ae1a3c3e787950f9625bc2f2889306562c1c54d8ada82831db43ca87cb08ea25bc31d83350562118c47b409ba4460342038c5d300e2026c2e983a107be1d92057c07309d61f940578140805b003c016410b80e6174c48584eb02d6042a082c7e31c420e1a016c02d06760b140d340d19c1a1f5436983210f9e1e5433585290f9639bc2c184fb0bd2154c2a8817723f61a5a057c0af01a103be00f8adc813708ac48a402d820a03bc082809b02ea15fc2c4868b05b60bcc35488d7045200b404d857b020a162434582db02ea15fc17985f9154e1aa410b847f1a8e0b9c15b4105801e041401681d706750416695809b0b1a15fc08282e1067605d4106894c820b026c2c4817506a615fc2c682ad0d1a19745c68ab5172235bc50a40a9952e387a04dc09b01de02a404dc00f05da00b4082809b12220cea04dc1d9005a0414273866b0cba026c3f187df22fa108c2538ab50492197493b82a9057907660168351020b04140ec431390b20cac4bf410586260014082431386760014408886b1152235a0edc1db0f8d0b1e70687cd21ce19ac3d389750e7d0ade01683e90cba285444f8ab51722209c5c98829033243d4335816309e616b420f850e855711fc2ef85e913ba1962115c22b0365075e48888d68377075c19a81d7066621c204dc1bb013500b60168dcc82a3175437d822907fd00b6007802c8243043404341178f962ebc3c9402d85f200b41768ab6805b00b41a98dcc805b00b42bf811705c22dd400b833b05c205d464281ab039e2e5a08bcae3005a16342bf8175002e1a2c08b820d1e3d045e2bd87e1058e06aa016c0a9157a005c0c7802d022e0cd417092771731045e0168b07002e063c61d92770f2a19ac51181a7022e3214090402d957a005c0c7865b005a0cd41708a3122520e1c3f184a7072e0e6c31e872f056e02cc0a88b8d043e43620a8cc79171900b655e802d06260d3c579831502a20aac0da4315805a0c4c18a834f90d6005c0c787cb0f26439c19d8eb306722bfc62a8b0086270d3c18981a6869f005c0c783870a522c1218acb050627073c19d402d805a0cdc4fd81a705d70a1c8e786f2805b005c0c78a3122520e1c2538397073614a457d827701aa193c582802d06750ab6426889d114e073c45542ab97660cea02ec69d0d0e199c02e429f85fe0c044c4427f97ce3832133c2ff1981005e8978016835b0e6c232412f91862fb46228777188d005e00b8ecc80ab14bc415401780aa005c8978958802f01540d6912f002e0c044a7833510a9005e180827f025e035c89781ad00aa005c1338e05053e0cd416682af10c20054218845910bd0a7e8978e0504ce212c4af832b12921f9c00a8217160e38f447a82ac84ff04bc89781ad190a08740a3c847028e3fe2133c957066a216a0d6c301002e0154097912f035a035c25d881084cb2c4417b89b4843714a421184390f461f2a0d6c2f912ad05464ad82eb158504be02a8dfc81372ac4195887e80cb06641c3405580ca035c02a80050c710196032805501360cd4470409b800a2c0a032c01700aa3c1c408405585f2015425d8017000a2c0202ac21b00ca05d42c486bd00a9019610d81d1002e0d4c70687d50f9a1b4c8738065064e0cd419988df013604bc0a888ef100620044588265002a23b20a8c353066a0ccc097832703a205444738e0d0fae0e043e690e70faa1b4c3e784050cd60ab437c84f715ee30845dc8805035905461438e0d0fae0e043e690e70faa1b4c3e784050cd607441a980551d3e1be427b8af718422ee43ff81ac825f38343eb83810f9a439c3ea86d30cd600140e8887b0ff21fec43684f715ee30845dc81651f81026e00b821b00ca0cd446f8e0d0fae0e0409788dc80cb38343e690e70faa1b4c3e7821b000a07441a9865b04ce01940a8881b103a2c64189823704ca0054583406584ce38343eb83810f9a439c3ea86d30f9e1014335821b000a074400b83530cb60a7c11b82870556169c02a8e9f158a22e418a806515ee3bac610843109ee17b41f983f7013613cc13f837907ba3054392429f800a21aa133cc85043600141198116843720442bf82f90435073e2e881ce843705d406b833b000a08362e881cf1609077e0cc8a30839f16544eb412fa2be1de202ac00503bd00e632d868f0f9e073c4108312802f0be401c912f002e0834097895901ae086c3358301072601544af894f1c1a09dc3e787d5160e1ea4369852b053e))) (q (ReplayFast.packedGroup 6 0xda401a84a7060217944d54029806644bc8bd80410342179c33380c101ae00340148c8701022fdc007866b238a00141338d0b09c2063c01f8055094e035405583970d0e11e4894879306620cac873830f189e2c5c603403fa25e06848bd8041001e179c06091c5031e035c034805d007e048414a403f801e197425380d5072e071c8948b5f066204ba014c033001e00cc00280290bb6175435586a5225e06840c7917b0082199c03991c51a16179c1338055094e01d434380aa805300cc89781a1000a199c00680d7007e00a48e2807309d615dc4b28081046a2a82039c0330cd644bc0c7800501ae021414f4029807e00cc335868b225e06840c7917b0082003406b8073005203347198643016202a45d883390f16133c3f584ef168102a60b9868b1caa13242f2891320d500a61f481730d1644bc0d0818f22f6199c06b845b1a160da41d084a70bca244c75c905f190e13347bb847d0d0e00a41c6826920c641941be8a99073d01ce01f80330cd644bc0c7800501ae0a7c03980858f5e0b82039c033000a099c01f912f0342063c8bd80410cce003406b8d0b0bce015425380750d0e321c04089711c3a0e3429385b7070e13bc0a98efb06622c54767827d1899015633580d71c1a179451887cf11a20cc43ca831b146500fe019912f034245ec34e803f238a02f454485770066035c345869d0cce44bc8bd804100d21d4472a8e0d0f9a439c335818f000a0a7c0a88d8905ce177c3af40458d3a015201ac1a1006a342a01fc033000a19ac89781a122f60104059866701ae00fc35c8741008a08f416240458d163954106917c807f00cc00282670d3a44bc0d0818f22f6010433380d71a16179c4b885350d5e01d41c88a311c1a14a419887d718fa324401cc381029900ce7668033007a00fc02289471d9a321413280d70072341425c82c6807300fc7668045019e003401980d7153600e4271822701f2398a01cc947097200e2022c00d1d9a321401f82650066035c13b8d05008a176c00b818f18761e540c440458cca1eb402d8080807f0bac76640339d9a035c0938287007e00cc2ed822a80673b340938287007e07c40198c8504ca09d406b822b1c1a13ac03987d50da6184c0b5842d015e105a01fcecd024e0a1c01984e9190a099413a80d70d160ad4682852b0bc61cfc32480c707161ee2019cecd024e0a1c01f803303e23214132827501ae204439f819c807f176c12a8016806719940068ecd190a049c143826501521a1406b866b0286113c01f801709ce016c0408d6b008a3414163831d0bc6129c3f986b71cea00cc3c784ef004101162978174807f113c33282750d0a035c07784d5010a09340228081094e35ac39f81af1a0a0e8c01f4143801a3b346428127050e099413a80a90d0a035c0a18e0d0e7e1f5468286d30a5e19242ef834702fa15ba0cecd05153606740da4175889e1994415412785263b32054cecd190a035c0548275050e099412d866d024e07c434787d50da617a432441279d9a02a4143825b0a5232141328275024e035c34584e90bd219243dc87bb0f2a1f4423b8e0d072e031a054c12701523b3464280d7175a05d4132825b0cda08ac2f484e903da17541b683731a0a0ce48768799094e050c10b8a490e9107b60548ecd190a05d4345825903da2e1a0bacecd015200340ba82151c5217541b68207235a095a093c0a91d9a321406b8017024e09d4143826504b614a42f486490f721eec3ca87d108ee38341cb84a7028613740f841279d9a02a400b85db190a035c0fe826504b6083c0f8812708fa0342107cecd190a07f4132868b0152005c2ed825903da096c06b84e7043e11f410780d0843f17a40a180d11d5613d44d241fd8152005c2ed825f001a34ba054cecd190a02a414381fc8153063c06b826504b602a40a1868707cd07f676681fd1d9a3214101821e824f3b34642812685270d341b6421f831e035c13284d504b602a425381430d0e07c4022c6650e92087c22786a7008a2ffa12dc3011415083e2538208807f14bc01f419d85ee0b320bac1c1033a083a062c06f0189003615e800f001905c627292130e6605c41298a46801b1a2c0ba800d057a096c2d082ad225e068433381a9047a45ec5a38293017a2a245e783bf056210ec38d42b1874a0f8c4864293920238cc7e58563054d096e15e868b0cce003415685d9190e096c8e285cd09b5096e15882bd0d1644bc8bd825b099610cc124425b85620af434282ad001a1764335912f034245ec33380d709c2342c08e87a11dfe1eac11a855f04b60e8439a82531071096e2ec8295094e0a4c5e1862504b50a5658a917c80131a143338b591c6602c47e582d50abe156432b829500110b9e34e85d5105a0d1a15ec1750d160e740068359055900e633582f900710ade34e882d09a5003615b800f057a1a1c15b912f0342063c8bd80410d16199c0ba80d70cd60034158823d0f16133c64382e1049204cc09b829e85c317946c48766858b1a1c08fd12f1c66464416b400d8d1644bc0c780410cce035c8e280c104ce168411e8c87001a05cc04180a11226047c93b42bd856e003c3458175055a0adc16284c91caa44bc0d0818f22f602cc2ec80d70cd638342f287cf0eda0ac43428249190e2a245e781330f5620b42af81e9057a332216dc0bd0e3505463458e551c1a) (q (ReplayFast.packedGroup 6 0x35d454a41478cba1f8c397830506fe018c066804503fe11241e58dfe812f1e2c26780968287002c725804d069a0db4070820105a104666a5816111f9027e14c8812809b00740058d9309923954006865d09fe1e94026906901460c141b8809f1a6e03b433a8484813f03dc165404d82d6364c2648e55000a033c54784ff0f4a403a00ec00b069a00745c4800a803b002c00e834d1f99007600e800b001a0464515809f000a28ac02684e70412129c2cd88a50cba1c442fd83051e8a0e040a18e6b072e3a145eb8e1c828736cc37a91831249027e006865d0da21fbc04f404d809a00da097c34d01c215c2094c6350a561bd435d411997c2002a04fc71103c100761a8801c808b2d3c54e819918c50076022800b001a051c1a68fcd009a0d343798601069a001404f86ab06de05245cf82d11246070487c81bf003a07d204fc60103fe14041f0404d869a15c4070804c808b002c006834d0089013627f87a5087a073445084cd2195011602280e10eb9011633284e90f4201340e184830089026e1a486f3030d025e452859b2021018e5a28d9d18562a542948730809b166c45284cd1142004e27f87a5219d002e0ec801317923ee400281d10cba357c04b8d250232343c3f186d10ce6031c0058a170b5a304c011852908721ee43f7806304d63a04307809b009a027a093c7b90fde026a07fc5e301fd03e634087aa812f15f408c401383b23ee40098dd7000a025c14181271abe0464294857d01f2312457184b7015611246b040f98bd219cc17891ef1602059c5e08d60812f2f240ec401383b21a047dc8663000a04a407c81dd179215ec08c8d5f00262bf42f4865d01fe2bfa009c09705e204bc0098c56825f17a432e80ff1ac104a60ec8681000a03e48ae84c3024d03e60ec8bc91f72001432e80f90231049e6c68c4281f303e41788c5118921f7462240f995fa2c2407c8b008213042457c4119960a0bc4626410985e23102082c2850359025e32e809681ff19d410940f98cba1f72077c7930f2a439c3dc809a81bf2d8c2be8b5c81af0abc1938335143222ea06acc6115c20cd446040d181a2283c1948ae081a30ccc1938a38819b355c6ae8b2b14fe14a42be80648177197418383bd1616304453188e9033202ec14d40cb89ea1902063c5e9185102c627a8a7324e1026e2f4809a815f19d427a9241049d02ae1c382b314b102a6628832d1611026e5228f88810b1e145954075848a10c415140738cba0b243f183110ede01d464a807280eb2d8c2308d5c80e7355c2308b5c80af17a4307403f8cba2a4452e9059160900f665b839b198d00de2fd843d114a166c38881cd219900d661e830a806723a46738109182100be32e912915220acc5ae40178cba0b2418887cb00aa2d72006c03f001e00cc0068017005e00fc2538303033e197417c80ff01f612e44ff8889163e0c14578834315a23f240944033805e00fc00680d7006600f418080748067005c01f800d01ae00cc17c803508fa20440c6823310f606ec10e80d104fe1d3c58d403581ae38344088183037613c410e4033807e00f40174017805e00cc00b8b4705f20e4a00bc02f007e00cc2538303001a197401a801705f203fc07d84b311162cb45788ad2806700bc01f800d01ae0c04019803d00e900ce017803f001a035c01e8017043a204200bc4e10cca0d240c3842706da015c0fc8016805f00fc007802f0f5e00fc00680d700660be4042830100ea383440887cd043a08cc873874f10f6026c4fa4033807e003406b82f900e62cec0198e0d102200dc3a78fcf09e22d240688b4c80e700fc01782f9001a035c70687cf0eda1f5c1c0881100e60ca48ef80a880e727fc0398a0281532b4456a8073986e01c607b8778805f01c4017800d01ae0be41808075010a01cc50188650cd613cc0b08ee0810b057c40840759c0a2042039c02f01ae003401f82f91c1a20443e6821d04660cdc873874f112e026c449402f805e01c617c84bb160100be01f800d01ae00bc8ef8225102100ce1808956805f003401782f913f500be019803f001a035c70687d707020be4017874f153e0d240008071085a01cc8c48b0080e72cfc3238b42805f0be406b8e0d0fae0e043e690e70f9e00fc1a9800d05822044338803715aa205440b8a710ef210ac27981650fd609cc0174033807e003406b80331c1a1f5c1c082f9140a280c4fe877909e63bac0ae871f141900ce01f91df01ae0034019803f1c1a20443eb80370652078c1c08ad509e61de4775815d0e3e34b202ec1c31f95015632e8104807f003406b8ecd000a015417f8301109200fc36b898a807f0034766800500aa0c0442482ff007e199c06b805d0d0e113c5348d990e7a03041cb813f1cd6265a02ec00d05fe3b34002830100aa212433580d70ea6263202acecd000a035c8e2917b01660bfc180898b131e12e413f403f9d9a001400680d7007e099c17f80550f9e383418084bb1321015632e8301155624ba01fcecd000a035c8e2917b01660bfc3b18e0d0f9e1db4180898b186a263a01ac68714d2366406580df05ae070c10840118f2a1cb40f7801080670ccc0ef40299a862c1a006c033001e00a4019912f0342063c8bd80410cce003406b8c8701020f1453a852708ea0c443ea8e0d05fe0462014c033225e06840c7917b000a035c33580290bb6) (ReplayFast.packedGroup 6 0x2c03182fb0d0245742638e4b0b2637a43408663225e45ec5f591ed01861ec475b810f030a0b4c16b8495092e1a7c34e918701ba036c08391b50a9e0122031c007004e015c02780390d024574253865d238a0a0c17d8c4516263ff4461403980162694340915d094e392c2c9857b001600e44c3806307da26a2031ce4b0b2615ec3318849107a0cbc8bd84df126a24fc0598c93126500e6340915d094e392c2c9857b001619748e282830072214c4d084f5068900e6141800b132a21444c687cb00721e6a027c057000e018c027806b05f63144340800b0b16310c51d84b70f7a230c034d12f22f6030c08787aa809f015c003800b134a19744c38167135a24c4197896f05921d140278963174e0cf44bc40638016001c013805700c601a4035c2fb189101a60058063238a05cc14b82fb238a19745898c51118628ec2c5827902c206e412590f520a617d41c38c4d1882085c1928c4f0a4e20da031c65d238a21244c38823135a24c44298aab04f61d1487a8367042e0ce419e81b312f1017e17d82f513f1015e003802980ae0bec014805680bb0bc44c340578016015670b8986808b011417d82f515d901164ab82f1132100fe17d82f5110500f617d802985ea2b8a013c18f225e001c005870f05f63722011c1c90f5500763198410800f003c5f080291fca002c725857b043a0a4c105804d003a001c011805700a9008e10e8dc9007d001e7f28e4b0c4245e4105821d001606ac25386630506001c01e80a505ea01140ab84350046413a003ce4b0c4245e4105800b0356198c00380a5004e01167298a6a804f002c60b402381fa3dea003c2831c96186c312915b22f2082c7f28231043a129c0c98ea302c2001c535846d1756466c09683ad07ca008a003c1931d4605840a7834d02ae1df41e3804500be3dd4830905520a2419c8368027085209ac0034057819e064c751819503d6058459e8f5080ab0bd40a0404d8d0220bc93e404589e6064a01ec1931d46058401e403fa4ee26aa01ec65d032606540cb824f140100be1a680e105a100a600e915b0ba2392c014861b142603e2014c373069a1a0493e40238cba064c5e98023032a065c4fe4023849e26c200ec29300160a4200bce4b0b3e002e002800d0016005c7dc8e991f7200147e7871f02d6035200bc005002e3a6400b800b003a0014054401d8016005c00e8023179200140148ae306aa0d84582857d231e2842011c00b17921a0419682af07ce313200ec01d002e002c00285d500461bec3a0822906722f24647802f04ba1964155803d0afa3e240c787f313a23a7a01ec2290baa0014647802f14321962017c535022a01a40d2806f1775008e002800b002e36e200ec017001600141a04017801600140068017003a008c14386f324260d2406a401d801a002c00b801d000a3b7404d8be1117e0874379833901ae06d200ec005003a008c1438a9b24260352011ced901a20d243998dd311310076002917917c209bc10e8b6b0a322b2a00bc2030016005c002800d1db20344423874f003a044c44c401d908e040c0068333055e2a745578aa91de617a454a815b0f25005e005800504de2dda005c00b002e05bc0fd401780162f84005802317ca008c005828d002e05dc02e4017803a001400680231f722a3c00580cf005e01142eb8fcf1f72001400b857b0c061d6a00bca8f002d008e005800d003a00bc02a820300463b746cf4023800a008c547803e8047001472591790af6129c01188fb167a2c6c210806b03322c1a011c03d009a0fec15c839b1c8e008c5284055803a0014067802f0016003402a8a8f00ae08dc14385db012e133c3c581c30a8e07441608e5b1cba3ffc8018263037a48fc3938ef71fda15043564057805e0074005800d00ae1d3c0028055099e2a3c067878b0176024c118900080af003404b8055800a3b7472591790af617ec02b8fe500aa23ec59e8b1b00d64a1a02ac4a700a9015e14386f303ca176c2fe854116d5015632e83050fc61f7c183835f0e5e48d41dd804d186a302457f8ce314ae0c6446e404d95f601540cc8a52807b19741fc8e6b1522354a017c01d001600340178be1007901163c584cf013d00f66428fb9000a2a3c7dc878b1f9e073c14680050cba1f8c3978045002e15ec0db842d1d1e05741b54017802e018c042402f8016046400e800d007a00bc6cf403f8cba1f8c2118151057e121c2be8c9500da01d4063402f8016046400e804d007a0034002865d060a0e04097803f005e35046a580f701f61de2017c02f0172037a017ca830a5219741828381005e117c22e80ab169e01c45a2403f8016007408c803d001a001408591df019a018c0a380df0cba1f8c397830506be01cc29e8356807b1a743318edd1c96359c2bd803f0baa2dac09e8ac5031e44a41c38529007900fe2bd800500ae0ce44b787ef007e0ae47c4803c80af15ec002836d04ea25bc3dc803f0572015c01e4119803a0014067804d001600340a18a8f02321e2c26781cd087a40220a8c65d002e0e14543839b1a41051e57a857d023504660028a8f0d0e250c06781470f16133c7f6811901760a1c1b54097800a2a3c067809680c719743f1872f008a0c141af8c3700c5051e0a3834d03ad051e2e98005151e1a1c4a186010406197406681ff028e0c143f183cb01be0dfc39780450dfe)))) (q (q (ReplayFast.packedGroup 6 0x45ec00e407380e2063c035800d0006040400e865d0fbe0c1c1c390e7079a0eec2948ca5124236bc6e28d7f1552058c5ec8ba7182101c6897801c80db1c44851406b801e007202fc65d070e1f8c31d85290ede355c1c1846280b701e44044057823629646ab4055a38a3954264859d0025013e34e846b039101162ea82290df604ac19c87f724e100fe223867509ea013a01ec1990666024200ec003001a007417a8b0a803b000c005800d135d000e340800303ba45742618663001600742c9802700aa00fc022803d0bb20a2c382921300b6146435680cf1916022a022cdd700161a048ae84c303ba164c01384a700be011417a8afe808b0bd44fd8b0515fa20fc33984f90f261e6c3ba835f19f2121201fc00b0d02000c8ae84c303ba00742c9802700aa0bd457d4027804e008c0d0912e803b1a0400181dd0af6457426184a71bae002c2cf806b007e0074007917b016601c48978575031e011403687710622015a036c2411aa9015e61d928a808b003c036401d800601ac340915d0986129c6eb800b008a00744cc826f17c2017c47d84630ed6455c17a8b43166e2b7c1cc8896803b000c6eb806b007e0114340915d03ba002c2bd84a70cc6015c6bc80730aea01d45f8801d2516042427c81b080eb197400e8db901fe4a2a039c3f500e9015e001806b008a2f8402b405f8892111c17a8b2c80af09bc340915d094e375c03a82f503690116001868122ba130c6eb865d008a09bc5f08072807f1a048ae800b0986015c34081dd0af6457426184a70cc6002c01f8be100be26646bc8195008a48540848bf100be17d413c81950cba23244b7838721ea1ee4084928b0a4e085c5b9860e808b0bd4022403f801606ac340915d0986033c042805f13320a5c01f819504f23fd404980b70089024e17780b4810b1a048ae84c3094e375c137821d0cba01cc03ac65d060a0d7c645840c80e701cc17a8b1e80e70bd44448ad10eee2c72035c0030d0245740ee800b0b3e15ec2618dd700aa003c035917b225e063c038857500ea01cc4e24075813235543b88311187626aa039c00b1316270c61d92770f2a0d843dc85e30c1d01c6340915d001e130c00481dc80d71a048ae84c300af01a46f44055801601c4005805500061a048ae84c3094e375c005826f0cba015c04c865d00d60b34189895310961ddc4a4407197c20152035ca8514b1015e4de885713761ddc4bd401f8f660d743df401d95fa0bbc6224007a25e05cc71983f105ad000e00f800f00ae01ac02b800b000e007400f917b225e068400781a9031e02cc34086631b2624040018e4b0b2615ec16280bd027e01bc17d928b188e30ec3908c3680df0bec6378c7118d22f8c3398c3b09e61b2a00bc355022d000e003801f003a015c6c98681002e0774331912f034206a411e917b120211f4643800b001e0b040048bcf024a1abc47f8375077e041c11a80dd00ba151c1dc8757235205ec06d855f0006178c945406d85f6310a031c6811bed017617d8c5080af002c4d2800b003e001c8bd912f0342003c0d4818f003a1a04331805d00c6240402b8e4b0af6164c16280bd027e261c4d485290f960e1c3c9835521ce045c62a88f880af001c00f800b003a015a031d12f03421a04263802302fe26b202ec00b000e007400f860500af003c4c380570d0207748bd912f035206844808c870b3e00245e786af02ce0284221813902960d2a02bd17b0166059c4cf87bf1341013e02780f701da37c43e4404f888e14343e9878d01d21342014c58b0ce617a410d87bb0c1e079c0ed401f8052001c5f2800b003e384a022c2fb15cd007e00e8007001609bc00f82f5161209bc8bc84a71c9615ec0228be10369011632e830505922bec1af804507362be42ed831d160e359c374404596f618ec613401f934a2534031865d060a0d7c4cf92071345007600e91c5001e05cc0038c870cc62d6c03f84510d0245ec060813f225e063c00f800b008a25c418d8083014208d40ee8283122603742bd84ff24ee0c240bc83630dc501163408022803b001c00e8045009e00f2022c00b009e011434081dd0b26457425382830092017416c8a9f0672208c02b405d80160a0c34081dd0b26013c024804522ba129c02e894b12a625240b3877e80bb002c02e404f8d0207742c9915d094e002c141870502ba3acc19c806d009e0a0c382815d1d660ce417a91c30f6a19cc33a8b3280db01244d280578e561ed2024c6730cea273a00ec007003a002c022803d0d02382400582830cba01244a6832d130d012618287df00ba0e04873894b0162254a00ec0490016392c2bd9179094e1a044a1801d05ea2c22024c00b1c9615ec8bc84a70d02250c00e8049009f0bd458040498016392c2bd9179094e1a041418943003a012402782f5036a2bf4274867509ea2b2c4828b06809f0a0c32e804f05ea2bf2024c65d032e079c02480570bb6477421a8e3480af13fc8e181b50d9a031402b4049809e2bf200ec2830cba00744f289d31306013a00ec9a50506253432e801d0baa0124031c32712f1007627f801d064e0b344be86cd018a13d402bc05902f1013e27a8675049e1f6c91040498da226844d586751445007632e87df003a439c0ae836f067249c44d0403981de1f2a013c069023d001e013800700ae013c01c806b000e009c02b804f0072) (q (ReplayFast.packedGroup 6 0x44bc0d081a922f60024480800700d6000c333800b001a004c00b80150af6007c05e87b10e160c6c53381d50d4e018401081f301ce094c30e80770695008632e89e71336271c4ef8985096e13cc8bb401f802e000c00e8009000244bc0d481a122f638cc321875d0d0e05642678020802b005c00e8009000e00042ec912f0352199c0d08013047a45ec48080030016005405e87b10e160c6c11a8aa1011d005600b801d0012000489781a90cce0684009823d22f61a1c0c7800300d6002c0068e330c8600540429277004a1a7c2b484ed099e39da00bc01d0012000489781a9002645ec001806b001600348e2848f02e60164050882305f60862009c01d000244bc0d081a922f600244808687031e02cc03580030cce002c0068013058a02f409f858708fa005c0428c3b0f26439c187801f18761e6c1af8793061e49dc0d182fb192e329425b8c370ce617bc70786a1076e04ea00bc99b13da27c429485ef002e0e1a009c01d000244bc0d081a922f600244808687031e000c0358667001600348e280c10b4204fc02c85870102195c2938013002a021461d879321ce0c3c00fc2fb04410056022927713e1004e012838680130024342801d000244bc0d0917b016601ac0018667001600342848061002a132472a80870266004c0fb82a1017a04dc2ad82991f41004e001800d003a00048bd912f0342002400a84c90a12018472a8133001601ac05980870352063c003801f0f6200ac15b804900261a84666401fa25e05cc719824901c500568e28034801301ac004801d22f602cc001800b001a01cc00a91c5010d005603989d50246266c4f3865d008a02ba009cd5b1b0632a400f8db280130074000912f034206a40c7917b0166001c035800300160034011864b0c9a00242648e55010e00540158049007e004c02880f100de48543508da080a31c043a0810d0c3604d42e3403f80ae068c17d88070a523292015c66709d60b6c30f8012802b00340058003003a45ec05980871caa132489781a9031e1ae400a874106463b3c5b885a1005500560068003004a017a004c00b003a0004897818f00d6000c00691c5001200fc022801500a230ec3cd838105f6325c641814d11a901164cd833110c500fe004818f007e279c4cd886313aa49dc02289f08013009401f800880930bec632403f8cba0152000c00100d60074005807117d600fc343804922f61ec40c0808c809301ac00080710016000c00e85871bd2000c0068101007e063c005804700fa01240c58eec8093197418383bb0fbe48d403c81f305f6012203cc99b10c626144f8831713bd01ce2c08092807f00340058003003a01cc8e2917b00d239540598685010e160459a8daf007e355a039c00b001a000c00e810100e6160403c868510621eaa03cc65d166a32946d784b1015d012660082471951011e02489448003001c001801d00d6002c00680790d0e022c8e2912f22f6063c5f580b301861ec40878eb705a60ce404886a90002011c4b783870fde04a2048c18f0122012402b8047047e16a4197913f08921bbc0818ed109b102464cd8945065e0222045c06b00f2000c00e800b001a01c40488de9031e040403e92770115024600e800b012237a2049c2fb194902460c78003001a040493b83870a4e14a470e869d1b8502261f689ec80af0e1c31d852900ad01e6001801d0016003403c91c5225e45ec034818f008202cc3428eb701d6011c02f408793ce266c4e3801f13a901e6001800b001a1974080805500e70404411865d13ce048c12789d480ab0bec64b8c83043212c4127404985f6293a004c82313ce266c024812313aa1dfc4c2400780d600740018667001600340048687000e44bc8bd80bd008200dc02a812508aa04fc039857b0a0a17fc53340738cce45ec05e912f00821a1c0928455027e06840c791c500e617cc18d86a5046a2a8403d40738b3a17ec3888f4515d60e2486183e71d81015608780ac806f32ac17d89f2800f000c005809500121a1c001801d00d6002c006805522f600dc003912f008203046d385a500b2020201bd12f034245ec02089010d0e199c2ce82c5018204fc02c8037010236da02ac00900d60074001800b001a034c14b807500aa01c40c78bbd00822d646d3801901cd015614b80d30b3a0222004c003001602540044035a25e14240308667114613fc3d2817912e10026035801d0006002c0068009238a44bc8bd84c91caa02cc0438035024a0154342850900c213fc3d2801302f2157c09b882d05ce434486485e301e60bec4f8403581a60a5c03490a10d0a1672004c0790d0a0074039917b00d6000c333800b001a142401a869f12e201fc003c009000d00d689780610d0a45ec3338035010225c403f8006806b009489781a1031e45ec059865d0012157c45182e724ee00d203cc07300d601e2036c5fb00d900a60148ca4810f32ac6da8d5d003e361203cc00b0006167400e912f001a05cc04880790112093404340918016007489781a1004619340b9800d000616740c7802524ee022c2ea807901121804126826c811305cc044905280f3002c001859d003a44bc0d4827500f205540298270811727c4042c2fb195101e6005801d225e06848bd802300061674006807923d21274370835b133501e603082ce80e701c4039868500161eac087804100eb) (ReplayFast.packedGroup 6 0x66c1d9800d0f8a0aec38640118002006c34d8de503ba129c327864b0cfe006401280270fde1fd43b6838105be00442888ee31719004600082df0cc637845c984f5029a3bac44f8b8b15d613a450a8bdd00222e52013c025003a006c0ee867f00323794007800105ea0b7c5cb89671f12488c19c8b930de61ccc288889f10d60c7c5c64025803a003c00d8b03001e000455a82e9129a379458285e90afa00843c987b71de6183c0c78275042a26cc8d6823904ae27ea00ec001003a3432010c5e90cee439c18680211f11008e33b87e3182610e4010c2c3071d007e0008d76803b000400e800517a2259a00ec2e5000200145e889868037006c007801c80370074002801a803b2c2400082df1735006e02e89ac8033006c00c8afc8037000416f8b8e8033000400289a1001e31141718b8e801719740054017956a066450a401580022ad2009cb9d135e0b74585400d84c6074c741400980020442001c4a909ea111c58687470fde1fd43b6838101ca30c2000c003000a000400792908007000c0008d808007000c00092a6800f19e42c785528007080c00180011a31000e0018007000200246eb80148013000c0098001002a001c000826f0036281c5f0800d0012273418f885c801b270417a8b228007006400380010006375c5ab8dd7002d000e0008019003a000c00b8b568007000400186811f7207745e4800d003e15ec0008b5505021b447df8aef024e2d4200fcd5918d90066003801f1bae006200fc001003e2f84448401f80022c0c00e8001003e35ec7df8d50803f00048bc84a717c2389c66283d319a500760038001003633d200ac01513d5001e0008d19000e00660008cf4802f0004787401585ea2d5a009c0011325003659882f118f5002e3308b02800f00049538001000e3b746c0400985ea2c0a003c0071f720d340044007800e018a004c36f009a0db2003c0070012392c100802e801345e400384bf000209bc503836d0672000c3ef90e70012337c62a8cee801336a47c48da4800f392c0038201069a08bc1b74007a2f2129c137836d06e6057419c8001140e18cc67491730c621ed2001c65f0cc22c8a000c001003a002c0038009000600340928455077e0a9a006d17b018644bc087803a800700240038001003a000c005800d002a45ec8978b471c663f2c3ae80610086004c03d80f502b2052c3ce8298802744bc0d4917b16b21a1427682048013001c3428001003a000c005800d002600248e2912f22f6030c034818f034202cc2848061014600644d78085002e0b6c09b843b00f5005e00b802a803305c489740098026001c3428001003a000c005800d00d60054284912f00c2006471982d50012021400f809d0296479a00fc00d000600ac00e86851c6645ec89781a9031e142403080b30cce002c0a28559003e012421986a0803f199c5da85db006e162c0104009808a002200cc01d002a44bc0d4800722f6142403081c500060034333807f0bce25c418d80330105005600e800b002a37a200bc105009100260048862802b001c00e800b22f644bc28480c9021d004e003868500020074333800b0d3a14bc32b8013225e45ec2728069026e1754111825102da1582009c01d000e1a1434e852f0f56071433386570a1605a48bd4007800200740018667001600340098687001e00548e2912f22f61394061818f0166005c00f85a10342001c03980291cfe0064040400793da27c44ef89c707ce11244f98105039226e421d8006803f1a1c00e80030cce002c006865d008e007c08782d30672008c0398085005600948c3828f0e6a014c02d402582622ed42228bc70091008e4cd89ed13e20cbc5b64017803a0054897818f22f6030c05e800109ca002c009800f0d0e000c333800d0f4204fc01b85050b3a11544808017024a060414b8022802b002c00e8013002a0b1200fc505003d00560008b4700270004001801d0cce002c006806b002a4714897917b004e063c059864b002600d428280731cfe2ed40128046806b00a473f8bb5008e0094042804900561b0c5c186a080570bec63a4025933627c44e389b9065e1b0a009c00b003a00548e280270c9a193c897818f22f6030c05e800109ca01ac0018667001a1e8401b85050b3a005c00981a1009e00943008700804b17540e58023a3d21b82009c4e50cce1e842ce80c3021e0a5c009401580d60004001800b00ea00542c38003001a0074059866700161974012912f031e0684011864b005217645da811d014600ac042804918762f1c1888067059100ae0228088805300dc3888017010a0a7401440258006003400e800b020244bc0c7804123d2043c04485a1051e1b8200fc59d01a60a5c03640158006002c2c3869d00ea01ac000801d0006199c005800d002a1754897818f03520684011864d0392007c5da811d1c66190c09082d10672014c1f0864503d227bc2ef80250b421b82012c11713d9007e00e912f0342002c0e4818f0006003401b859d002e007c71982d106720bec50c8ca4804308ec53b8270803f06842ea81c90352030402c86e1049a335a00ac07500d6000400e80030cce002c006912f1bd2063c27087a1006e005400bc99b007227b200ac66709c21e8414b859d0082043c009cc870dc100264ea831f138d001e003814b04c1001e168814902ae1482000c01d0002))) (q (q (ReplayFast.packedGroup 4 0x192004c0010011008e0008bd080131a2c0044021896e37541cd88f2802f1814001400d801a005c4a6400d801e0032009c02100262c0a010c001172a001400789a705c6312a009c0012579001e00383b0801300b4004400b8012002c007801280170014005401d800237744b3400b80162c2a009c001034e004a00cc00f003900460008d0c801b00046d6898680133a640028008800f10fc73f84408007000c003800b85f2000469f400780060074007800106762c2a001c01d001e000400680031dba4ae2001c01d001a004400d859f001e15ec581800b001e2c142f48001156a00843db860f04ea1e4c64a83971de61e243b58023003203640018b01242622146f680a715f5000e018800f160a17a43068529103212c40a68bb923ba000c27a9223019622141cf87470fe20ecc6b3874b089a10e4025800680472c142f48001156a00843db860f04ea1e4c779818f0c1a375c58091dd0046090c4fd85db0bd5003600e80010036003400c8dd70ef60a0c25380171dba0b7c5cb8b9517262e3405c803d194228545c582870bb62fcc512401780020bd46ef400d8022007400d857b001e000417a82df104e20a44b38edd172e2e540068f8906721bcc00b8a24801b17a429486790cc21fbc3f887f30f2a10e43698ef31d02154c30782a90322) (ReplayFast.packedGroup 3 0x28ec009801106822b8c0158025001a00a47dc8db08023004c2948a3b002e00243318005001a00bc0dc85810056230c00d8aa5238a137c4598c47002231040108c48802f00640058009002e006c009865d0bb21744016801d160e0d0458280231f7239ec5b64023805a005c00d800b160a007457185d913f6004c018800c8017002400b915b003500260098009001500460088005001e262a00ac00d001f0ba400a800f0045005617a801480630cbc015402f866e00aa016c2a50021007600780118006007435e8010803b00340e882e9003900ae2948581017d00961998024805315f400d40278bb2166420040258a52)) (q (ReplayFast.packedGroup 2 0x2e5c00e822c8007001400885470012003c001800d0c061062002c003002a006c00480130cba19cc0088005190a009c14484191f72177c00c869d002e00243318e230dbe101c003401b8012004c32e86730022003c0068005190a10647dc8a290bbe006619f8db91825004600a8011000a007a008c01d0012) (ReplayFast.packedGroup 0 0x800b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42642 : (runProg 6 (evenMask 217) (s42642,get4 s42642 0) p42642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h63 h64 h76 h79 h89 h94 h100 h109 h114 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s42642 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4077,Z7114,(R u1 Z4 1)⟩,⟨Z1003,Z5199,Z1003,Z1003⟩,⟨Z1959,Z5519,Z1959,Z1959⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6020,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z303 7),Z4938,Z7584,(R u7 Z303 7)⟩,⟨Z1205,(R Z5277 u109 109),Z1205,Z1205⟩,⟨Z2198,Z5622,Z2198,Z2198⟩,⟨(R u121 Z3048 121),Z6228,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z5027,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R u28 (R u12 Z1414 12) 28),(R (R Z5356 u36 36) u100 100),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨Z2454,(R (R Z5705 u36 36) u100 100),Z2454,Z2454⟩,⟨Z3452,Z6512,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z840 65),Z5111,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1678 1),(R Z5437 u114 114),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2670,Z5811,Z2670,Z2670⟩,⟨Z3737,Z6811,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4287,Z7198,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1046,(R Z5216 u114 114),Z1046,Z1046⟩,⟨(R u7 Z1990 7),(R Z5551 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2917,Z6066,Z2917,Z2917⟩⟩,⟨⟨Z387,Z4955,Z7728,Z387⟩,⟨(R u57 Z1248 57),(R Z5300 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2239,Z5643,Z2239,Z2239⟩,⟨(R u62 Z3190 62),Z6300,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z657,Z5049,Z657,Z657⟩,⟨(R Z1497 u94 94),Z5375,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2504 u128 128),Z5744,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3534,Z6636,Z3534,Z3534⟩⟩,⟨⟨Z895,(R (R Z5129 u36 36) u100 100),Z895,Z895⟩,⟨Z1743,(R Z5456 u109 109),Z1743,Z1743⟩,⟨(R (R Z2716 u100 100) u114 114),(R Z5833 u109 109),(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,⟨Z3787,Z6859,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4635 u109 109),Z7280,(R u65 Z69 65)⟩,⟨Z1082,Z5238,Z1082,Z1082⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R Z5587 u36 36) u100 100),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6112,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z476,Z4977,Z7816,Z476⟩,⟨Z1341,(R Z5321 u114 114),Z1341,Z1341⟩,⟨Z2274,(R (R (R Z5664 u36 36) u100 100) u109 109),Z2274,Z2274⟩,⟨Z3318,Z6360,Z3318,Z3318⟩⟩,⟨⟨(R Z702 u94 94),Z5069,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u63 Z1566 63),(R Z5393 u109 109),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2582 u54 54),(R Z5766 u109 109),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3611,Z6708,Z3611,Z3611⟩⟩,⟨⟨Z945,(R Z5151 u114 114),Z945,Z945⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z5478,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨Z2758,(R Z5860 u114 114),Z2758,Z2758⟩,⟨Z3831,Z6917,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4918,Z7471,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5255 u36 36) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2157 u46 46),Z5604,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6160,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u79 Z538 79),(R (R (R Z4996 u36 36) u100 100) u114 114),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u28 Z1398 28),Z5338,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u126 Z2386 126),(R (R (R Z5682 u36 36) u100 100) u109 109),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3375,Z6440,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z771 12),Z5086,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u28 Z1617 28),Z5413,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2648,(R (R Z5790 u109 109) u114 114),Z2648,Z2648⟩,⟨Z3677,Z6755,Z3677,Z3677⟩⟩,⟨⟨(R u28 Z978 28),(R Z5172 u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),Z5499,(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨Z2826,Z5958,Z2826,Z2826⟩,⟨Z3875,Z7069,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4121,Z7163,(R u1 Z10 1)⟩,⟨Z1012,Z5203,Z1012,Z1012⟩,⟨Z1966,(R (R (R Z5524 u36 36) u100 100) u109 109),Z1966,Z1966⟩,⟨Z2885,Z6030,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z316 7),Z4942,Z7615,(R u7 Z316 7)⟩,⟨Z1221,Z5282,Z1221,Z1221⟩,⟨Z2217,(R Z5628 u109 109),Z2217,Z2217⟩,⟨(R Z3069 u127 127),Z6244,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z609,(R Z5032 u109 109),Z609,Z609⟩,⟨Z1455,(R (R Z5360 u36 36) u100 100),Z1455,Z1455⟩,⟨Z2472,(R Z5717 u109 109),Z2472,Z2472⟩,⟨Z3475,Z6532,Z3475,Z3475⟩⟩,⟨⟨(R u65 Z853 65),Z5116,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1695 65),Z5441,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2677,(R Z5818 u109 109),Z2677,Z2677⟩,⟨Z3758,Z6816,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4323 u36 36) u100 100),Z7212,(R u1 Z39 1)⟩,⟨Z1058,Z5222,Z1058,Z1058⟩,⟨(R u7 Z1996 7),(R Z5562 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2926 u128 128),Z6076,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u1 Z404 1),Z4962,Z7778,(R u1 Z404 1)⟩,⟨(R u28 Z1290 28),Z5305,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2243,Z5648,Z2243,Z2243⟩,⟨(R u126 Z3205 126),Z6320,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z675 u46 46),Z5057,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u62 Z1509 62),Z5379,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 Z2509 57),Z5750,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3550,Z6656,Z3550,Z3550⟩⟩,⟨⟨Z907,(R (R Z5133 u36 36) u100 100),Z907,Z907⟩,⟨(R (R Z1761 u100 100) u114 114),Z5460,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2731,(R Z5840 u114 114),Z2731,Z2731⟩,⟨Z3803,Z6872,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4904,Z7291,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1101 u54 54),Z5242,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u57 Z2089 57),(R (R Z5591 u36 36) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2952 121),Z6124,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z486,(R Z4983 u109 109),Z7837,Z486⟩,⟨Z1358,Z5325,Z1358,Z1358⟩,⟨(R Z2291 u76 76),(R (R Z5668 u36 36) u100 100),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3322,Z6380,Z3322,Z3322⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5074,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1580,Z5398,Z1580,Z1580⟩,⟨Z2619,Z5771,Z2619,Z2619⟩,⟨Z3620,Z6725,Z3620,Z3620⟩⟩,⟨⟨(R (R Z966 u67 67) u87 87),(R Z5157 u109 109),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5483 u109 109),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2767,Z5874,Z2767,Z2767⟩,⟨Z3840,Z6927,Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z268,Z4924,Z7483,Z268⟩,⟨(R u7 Z1141 7),Z5261,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2166,(R Z5609 u109 109),Z2166,Z2166⟩,⟨Z3018,Z6176,Z3018,Z3018⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R (R Z5000 u36 36) u100 100),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u28 (R u12 Z1402 12) 28),Z5343,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨(R u126 Z2393 126),(R (R (R Z5687 u36 36) u100 100) u114 114),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3384,Z6457,Z3384,Z3384⟩⟩,⟨⟨(R Z782 u15 15),Z5091,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1640,Z5420,Z1640,Z1640⟩,⟨Z2657,(R Z5794 u109 109),Z2657,Z2657⟩,⟨Z3696,Z6761,Z3696,Z3696⟩⟩,⟨⟨Z983,(R Z5179 u114 114),Z983,Z983⟩,⟨Z1924,Z5504,Z1924,Z1924⟩,⟨(R u63 Z2830 63),Z5972,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3879,Z7075,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4205 u36 36) u100 100),Z7168,(R u1 Z17 1)⟩,⟨(R Z1020 u92 92),Z5208,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1973,(R (R Z5530 u36 36) u100 100),Z1973,Z1973⟩,⟨(R (R Z2902 u54 54) u64 64),Z6040,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4946 u114 114),Z7625,(R u7 Z337 7)⟩,⟨(R (R Z1231 u72 72) u87 87),(R Z5288 u109 109),(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨Z2222,Z5633,Z2222,Z2222⟩,⟨Z3105,Z6264,Z3105,Z3105⟩⟩,⟨⟨(R Z625 u15 15),Z5037,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1464,Z5366,Z1464,Z1464⟩,⟨(R (R Z2480 u46 46) u64 64),Z5722,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3505,Z6584,Z3505,Z3505⟩⟩,⟨⟨Z873,Z5120,Z873,Z873⟩,⟨(R u65 Z1703 65),(R (R (R Z5446 u36 36) u100 100) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2691 u36 36),(R (R Z5823 u109 109) u114 114),(R Z2691 u36 36),(R Z2691 u36 36)⟩,⟨Z3763,Z6837,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4437 u109 109),Z7247,(R u1 Z45 1)⟩,⟨(R (R Z1073 u69 69) u87 87),(R Z5227 u109 109),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2044,(R Z5573 u114 114),Z2044,Z2044⟩,⟨(R u57 Z2933 57),Z6092,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4968,Z7791,(R u65 Z422 65)⟩,⟨(R u28 Z1300 28),Z5313,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u12 Z2249 12),(R (R (R Z5655 u36 36) u100 100) u109 109),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u63 Z3229 63),Z6332,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z679,(R (R Z5061 u36 36) u100 100),Z679,Z679⟩,⟨(R u62 Z1516 62),(R Z5384 u114 114),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u121 Z2547 121),Z5756,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,Z6672,Z3568,Z3568⟩⟩,⟨⟨(R Z915 u114 114),Z5139,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1765,(R Z5467 u114 114),Z1765,Z1765⟩,⟨(R (R Z2741 u54 54) u61 61),Z5847,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3809,Z6882,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4908,Z7431,(R Z164 u36 36)⟩,⟨Z1108,(R (R Z5247 u36 36) u100 100),Z1108,Z1108⟩,⟨(R u121 Z2117 121),(R (R Z5595 u36 36) u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2958 121),Z6138,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z490 u76 76),Z4987,Z7850,(R Z490 u76 76)⟩,⟨(R (R Z1388 u89 89) u92 92),Z5330,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨Z2306,(R (R Z5673 u36 36) u100 100),Z2306,Z2306⟩,⟨Z3331,Z6400,Z3331,Z3331⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5078,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z5403 u114 114),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2634,(R Z5777 u114 114),Z2634,Z2634⟩,⟨Z3644,Z6733,Z3644,Z3644⟩⟩,⟨⟨Z970,Z5161,Z970,Z970⟩,⟨Z1879,(R Z5488 u114 114),Z1879,Z1879⟩,⟨(R u126 Z2800 126),Z5894,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3860,Z6957,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z291,(R Z4929 u109 109),Z7499,Z291⟩,⟨(R u7 Z1148 7),Z5268,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2180,Z5613,Z2180,Z2180⟩,⟨(R u57 Z3022 57),Z6192,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z5013 u109 109),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5347,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨Z2402,(R (R (R Z5694 u36 36) u100 100) u114 114),Z2402,Z2402⟩,⟨Z3390,Z6472,Z3390,Z3390⟩⟩,⟨⟨Z800,(R Z5096 u114 114),Z800,Z800⟩,⟨(R (R Z1656 u94 94) u128 128),Z5428,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2661,Z5799,Z2661,Z2661⟩,⟨Z3712,Z6784,Z3712,Z3712⟩⟩,⟨⟨(R u28 Z987 28),Z5188,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1937,Z5511,Z1937,Z1937⟩,⟨Z2837,Z5988,Z2837,Z2837⟩,⟨Z3883,Z7080,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4267 u36 36) u100 100),Z7190,(R u65 Z23 65)⟩,⟨Z1027,Z5212,Z1027,Z1027⟩,⟨(R u7 Z1981 7),Z5542,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2910,Z6048,Z2910,Z2910⟩⟩,⟨⟨(R u7 Z341 7),Z4950,Z7632,(R u7 Z341 7)⟩,⟨(R u57 Z1239 57),Z5294,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2230,(R Z5638 u114 114),Z2230,Z2230⟩,⟨(R Z3121 u92 92),Z6284,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z652,(R Z5043 u114 114),Z652,Z652⟩,⟨(R Z1472 u61 61),Z5370,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2493,Z5734,Z2493,Z2493⟩,⟨Z3524,Z6600,Z3524,Z3524⟩⟩,⟨⟨Z882,Z5124,Z882,Z882⟩,⟨Z1720,(R (R Z5450 u36 36) u100 100),Z1720,Z1720⟩,⟨Z2710,(R Z5828 u109 109),Z2710,Z2710⟩,⟨Z3780,Z6854,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4461,Z7266,(R u65 Z65 65)⟩,⟨Z1077,Z5233,Z1077,Z1077⟩,⟨(R Z2055 u36 36),Z5579,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z2941 57),Z6102,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u12 Z456 12),Z4972,Z7808,(R u12 Z456 12)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),Z5317,(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,⟨(R u12 Z2258 12),(R (R Z5659 u36 36) u100 100),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6344,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z689,(R Z5065 u109 109),Z689,Z689⟩,⟨Z1553,Z5388,Z1553,Z1553⟩,⟨(R Z2556 u114 114),(R Z5761 u109 109),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3593,Z6690,Z3593,Z3593⟩⟩,⟨⟨Z938,Z5146,Z938,Z938⟩,⟨(R Z1789 u36 36),(R Z5473 u109 109),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2749,(R Z5854 u114 114),Z2749,Z2749⟩,⟨Z3827,Z6909,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u100 100),(R Z4913 u109 109),Z7463,(R (R (R Z191 u67 67) u76 76) u100 100)⟩,⟨(R Z1124 u94 94),(R (R Z5251 u36 36) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2131 u109 109),(R Z5600 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2965,Z6148,Z2965,Z2965⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4992 u36 36) u100 100),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1393 u89 89),(R Z5334 u114 114),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5677 u36 36) u100 100),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3351,Z6420,Z3351,Z3351⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5082 u114 114),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1609,Z5408,Z1609,Z1609⟩,⟨Z2643,Z5783,Z2643,Z2643⟩,⟨Z3651,Z6744,Z3651,Z3651⟩⟩,⟨⟨Z974,(R (R Z5166 u109 109) u114 114),Z974,Z974⟩,⟨Z1894,(R Z5494 u114 114),Z1894,Z1894⟩,⟨(R u126 Z2813 126),Z5918,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3866,Z7008,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z4933,Z7554,(R (R Z296 u69 69) u72 72)⟩,⟨Z1195,Z5272,Z1195,Z1195⟩,⟨Z2187,Z5618,Z2187,Z2187⟩,⟨(R u57 Z3032 57),Z6212,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z5017,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u28 (R u12 Z1410 12) 28),(R (R Z5352 u36 36) u100 100),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R u63 Z2413 63),(R (R Z5699 u36 36) u100 100),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3441,Z6489,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5103 u36 36) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),Z5433,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2665,(R Z5804 u114 114),Z2665,Z2665⟩,⟨Z3719,Z6792,Z3719,Z3719⟩⟩,⟨⟨Z997,Z5195,Z997,Z997⟩,⟨Z1951,(R Z5515 u114 114),Z1951,Z1951⟩,⟨Z2852,Z6008,Z2852,Z2852⟩,⟨Z4053,Z7088,Z4053,Z4053⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4079,Z7124,(R u1 Z5 1)⟩,⟨Z1006,(R Z5200 u109 109),Z1006,Z1006⟩,⟨Z1962,(R (R Z5521 u36 36) u100 100),Z1962,Z1962⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),Z6022,(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z305 7),Z4939,Z7586,(R u7 Z305 7)⟩,⟨Z1206,Z5278,Z1206,Z1206⟩,⟨Z2207,Z5623,Z2207,Z2207⟩,⟨(R u121 Z3058 121),Z6232,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z599,(R Z5029 u109 109),Z599,Z599⟩,⟨Z1447,(R (R (R Z5357 u36 36) u100 100) u114 114),Z1447,Z1447⟩,⟨Z2459,(R Z5709 u109 109),Z2459,Z2459⟩,⟨Z3454,Z6516,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z843 65),Z5112,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),Z5438,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2671,Z5812,Z2671,Z2671⟩,⟨Z3738,Z6812,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z35,Z4299,Z7199,Z35⟩,⟨Z1047,Z5218,Z1047,Z1047⟩,⟨(R u7 Z1992 7),Z5557,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2920,Z6068,Z2920,Z2920⟩⟩,⟨⟨(R u1 Z389 1),(R Z4958 u109 109),Z7732,(R u1 Z389 1)⟩,⟨Z1256,(R Z5301 u114 114),Z1256,Z1256⟩,⟨Z2240,Z5644,Z2240,Z2240⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z6304,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z658,Z5051,Z658,Z658⟩,⟨(R (R Z1498 u89 89) u94 94),(R Z5376 u114 114),(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,⟨(R Z2505 u128 128),Z5745,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3545,Z6644,Z3545,Z3545⟩⟩,⟨⟨Z901,(R (R (R Z5130 u36 36) u100 100) u109 109),Z901,Z901⟩,⟨Z1756,Z5457,Z1756,Z1756⟩,⟨(R Z2717 u100 100),(R Z5835 u109 109),(R Z2717 u100 100),(R Z2717 u100 100)⟩,⟨Z3789,Z6866,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4641 u109 109),Z7287,(R u65 Z70 65)⟩,⟨Z1087,(R Z5239 u109 109),Z1087,Z1087⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R Z5588 u36 36) u100 100),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R u121 Z2949 121),Z6114,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z483,(R (R Z4979 u36 36) u100 100),Z7817,Z483⟩,⟨(R u28 Z1346 28),Z5322,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2280,(R (R Z5665 u36 36) u100 100),Z2280,Z2280⟩,⟨Z3319,Z6368,Z3319,Z3319⟩⟩,⟨⟨(R Z703 u94 94),Z5070,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u63 Z1568 63),(R Z5394 u109 109),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2585 u54 54),(R Z5768 u114 114),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3613,Z6709,Z3613,Z3613⟩⟩,⟨⟨Z952,Z5153,Z952,Z952⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z5479,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨Z2761,Z5864,Z2761,Z2761⟩,⟨Z3833,Z6920,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4919,Z7472,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5256 u36 36) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2159 u46 46),Z5605,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6162,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4997 u36 36) u100 100),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u28 Z1399 28),(R (R Z5340 u36 36) u100 100),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u126 Z2388 126),(R (R (R Z5683 u36 36) u100 100) u109 109),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3378,Z6444,Z3378,Z3378⟩⟩,⟨⟨Z774,Z5088,Z774,Z774⟩,⟨(R u28 Z1618 28),Z5415,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2649,(R Z5791 u109 109),Z2649,Z2649⟩,⟨Z3689,Z6757,Z3689,Z3689⟩⟩,⟨⟨(R u28 Z979 28),Z5174,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u109 109),Z5500,(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R (R Z1921 u69 69) u103 103) u109 109)⟩,⟨(R u63 Z2827 63),Z5960,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3876,Z7071,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4123,Z7164,(R u1 Z14 1)⟩,⟨Z1015,Z5204,Z1015,Z1015⟩,⟨Z1969,(R (R (R Z5526 u36 36) u100 100) u114 114),Z1969,Z1969⟩,⟨Z2888,Z6032,Z2888,Z2888⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4943,Z7620,(R (R u7 Z317 7) u15 15)⟩,⟨Z1223,Z5283,Z1223,Z1223⟩,⟨Z2219,(R Z5629 u109 109),Z2219,Z2219⟩,⟨Z3071,Z6248,Z3071,Z3071⟩⟩,⟨⟨(R Z620 u15 15),(R Z5033 u109 109),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1458,(R (R Z5361 u36 36) u100 100),Z1458,Z1458⟩,⟨(R (R Z2475 u46 46) u64 64),Z5718,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3498,Z6572,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z856 65),Z5117,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1698 65),(R (R Z5443 u36 36) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2679,(R Z5819 u109 109),Z2679,Z2679⟩,⟨Z3759,Z6817,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4371,Z7224,(R u1 Z41 1)⟩,⟨Z1067,(R (R Z5223 u36 36) u100 100),Z1067,Z1067⟩,⟨(R u7 Z1997 7),(R Z5564 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2928 u128 128),Z6080,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u1 Z405 1),Z4963,Z7781,(R u1 Z405 1)⟩,⟨(R u28 Z1291 28),Z5307,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2245,Z5650,Z2245,Z2245⟩,⟨(R u126 Z3207 126),Z6324,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z676 u46 46),Z5058,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u62 Z1510 62),Z5380,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u57 Z2512 57),(R Z5753 u109 109),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3560,Z6661,Z3560,Z3560⟩⟩,⟨⟨(R Z912 u114 114),(R (R Z5134 u36 36) u100 100),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5462,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2735,(R Z5841 u114 114),Z2735,Z2735⟩,⟨Z3805,Z6878,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4905,Z7292,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1102 u54 54),Z5243,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u57 Z2095 57),(R (R (R Z5592 u36 36) u100 100) u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2954 121),Z6128,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z487 u76 76),Z4984,Z7843,(R Z487 u76 76)⟩,⟨Z1384,Z5327,Z1384,Z1384⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R Z5669 u36 36) u100 100),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3325,Z6384,Z3325,Z3325⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5075,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u79 Z1582 79),Z5399,(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨Z2620,Z5772,Z2620,Z2620⟩,⟨Z3632,Z6726,Z3632,Z3632⟩⟩,⟨⟨(R Z967 u67 67),Z5158,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1871,(R Z5484 u109 109),Z1871,Z1871⟩,⟨Z2769,Z5878,Z2769,Z2769⟩,⟨Z3854,Z6929,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4925 u36 36) u100 100),Z7484,Z269⟩,⟨(R u7 Z1143 7),(R Z5262 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2171,Z5610,Z2171,Z2171⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6180,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u12 Z551 12),(R Z5006 u114 114),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u28 Z1403 28),(R Z5344 u109 109),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u126 Z2394 126),(R (R Z5689 u36 36) u100 100),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3385,Z6460,Z3385,Z3385⟩⟩,⟨⟨(R u79 Z787 79),Z5092,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5423 u109 109),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2658,(R Z5796 u114 114),Z2658,Z2658⟩,⟨Z3707,Z6762,Z3707,Z3707⟩⟩,⟨⟨(R u28 Z984 28),(R Z5181 u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1925,Z5506,Z1925,Z1925⟩,⟨(R u63 Z2833 63),Z5976,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3880,Z7077,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4207 u36 36) u100 100),Z7171,(R u1 Z18 1)⟩,⟨(R Z1021 u92 92),Z5209,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1974,(R Z5534 u109 109),Z1974,Z1974⟩,⟨(R (R Z2904 u54 54) u64 64),Z6041,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4947,Z7627,(R u7 Z338 7)⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5289 u109 109),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2223,Z5634,Z2223,Z2223⟩,⟨(R Z3118 u128 128),Z6268,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u79 Z628 79),Z5038,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R Z1469 u61 61),(R Z5367 u114 114),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2485,(R Z5725 u109 109),Z2485,Z2485⟩,⟨Z3517,Z6588,Z3517,Z3517⟩⟩,⟨⟨Z875,(R Z5121 u114 114),Z875,Z875⟩,⟨(R u65 Z1704 65),(R (R Z5447 u36 36) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2697,(R (R Z5824 u109 109) u114 114),Z2697,Z2697⟩,⟨Z3775,Z6838,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4439 u109 109),Z7261,(R u65 Z62 65)⟩,⟨(R Z1074 u69 69),Z5228,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2050,(R Z5575 u114 114),Z2050,Z2050⟩,⟨(R u57 Z2936 57),Z6094,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z440,Z4969,Z7793,Z440⟩,⟨(R u28 Z1302 28),Z5314,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u12 Z2252 12),(R (R Z5656 u36 36) u100 100),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u63 Z3230 63),Z6334,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z680,Z5062,Z680,Z680⟩,⟨(R u62 Z1518 62),Z5385,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u121 Z2548 121),Z5757,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3570,Z6680,Z3570,Z3570⟩⟩,⟨⟨(R Z916 u114 114),(R Z5140 u109 109),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1779,Z5469,Z1779,Z1779⟩,⟨(R (R Z2743 u54 54) u61 61),Z5848,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3820,Z6883,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u76 76),(R (R Z4909 u36 36) u100 100),Z7442,(R (R (R Z188 u67 67) u72 72) u76 76)⟩,⟨Z1114,(R (R Z5248 u36 36) u100 100),Z1114,Z1114⟩,⟨(R u121 Z2119 121),(R (R Z5596 u36 36) u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2959 121),Z6140,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z491,Z4988,Z7851,Z491⟩,⟨(R (R Z1389 u89 89) u92 92),Z5331,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨Z2310,(R (R (R Z5674 u36 36) u100 100) u114 114),Z2310,Z2310⟩,⟨Z3335,Z6404,Z3335,Z3335⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5079,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1606,(R Z5404 u114 114),Z1606,Z1606⟩,⟨Z2635,Z5779,Z2635,Z2635⟩,⟨Z3645,Z6741,Z3645,Z3645⟩⟩,⟨⟨Z971,Z5162,Z971,Z971⟩,⟨Z1885,Z5490,Z1885,Z1885⟩,⟨(R u126 Z2806 126),Z5898,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3861,Z6968,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z293,Z4930,Z7510,Z293⟩,⟨(R u7 Z1149 7),(R Z5269 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2183,Z5614,Z2183,Z2183⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6200,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z5014,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R u28 Z1407 28),Z5348,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u63 Z2404 63),(R (R (R Z5695 u36 36) u100 100) u114 114),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3425,Z6476,Z3425,Z3425⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z5098,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5429,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2662,Z5800,Z2662,Z2662⟩,⟨Z3713,Z6789,Z3713,Z3713⟩⟩,⟨⟨(R u28 Z988 28),Z5190,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5512,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u63 Z2839 63),Z5996,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3884,Z7081,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4269,Z7193,(R u65 Z31 65)⟩,⟨Z1032,Z5213,Z1032,Z1032⟩,⟨(R u7 Z1984 7),(R Z5545 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2911,Z6052,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z342 7),Z4952,Z7641,(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),Z5295,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2236,(R Z5639 u114 114),Z2236,Z2236⟩,⟨(R (R Z3123 u92 92) u128 128),Z6288,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z653,(R Z5044 u114 114),Z653,Z653⟩,⟨Z1487,Z5371,Z1487,Z1487⟩,⟨Z2498,Z5736,Z2498,Z2498⟩,⟨Z3527,Z6620,Z3527,Z3527⟩⟩,⟨⟨Z884,Z5125,Z884,Z884⟩,⟨Z1729,(R (R Z5451 u36 36) u100 100),Z1729,Z1729⟩,⟨(R (R Z2713 u100 100) u114 114),(R Z5829 u109 109),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3782,Z6855,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4463,Z7267,(R u65 Z66 65)⟩,⟨Z1078,(R (R Z5235 u36 36) u100 100),Z1078,Z1078⟩,⟨Z2070,Z5581,Z2070,Z2070⟩,⟨(R u57 Z2945 57),Z6104,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z459,Z4974,Z7809,Z459⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),Z5318,(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,⟨(R u12 Z2261 12),(R (R Z5660 u36 36) u100 100),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6348,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z691,Z5066,Z691,Z691⟩,⟨Z1554,(R Z5390 u109 109),Z1554,Z1554⟩,⟨Z2563,(R (R Z5762 u109 109) u114 114),Z2563,Z2563⟩,⟨Z3595,Z6696,Z3595,Z3595⟩⟩,⟨⟨Z940,Z5148,Z940,Z940⟩,⟨(R Z1790 u36 36),Z5474,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2751,(R Z5855 u114 114),Z2751,Z2751⟩,⟨Z3828,Z6911,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),Z4914,Z7464,(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R Z1126 u94 94),(R (R (R Z5252 u36 36) u100 100) u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2136,Z5601,Z2136,Z2136⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6154,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4993 u36 36) u100 100),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u28 Z1395 28),Z5335,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5678 u36 36) u100 100),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3353,Z6424,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z754 79),Z5083,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u28 Z1611 28),Z5409,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2644,Z5784,Z2644,Z2644⟩,⟨Z3663,Z6745,Z3663,Z3663⟩⟩,⟨⟨(R u28 Z975 28),(R Z5168 u109 109),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1895,(R Z5495 u114 114),Z1895,Z1895⟩,⟨(R u126 Z2818 126),Z5942,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3868,Z7036,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z4934,Z7565,(R (R Z297 u69 69) u72 72)⟩,⟨Z1197,Z5273,Z1197,Z1197⟩,⟨Z2188,(R Z5619 u114 114),Z2188,Z2188⟩,⟨(R u57 Z3034 57),Z6214,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z5018,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R u28 (R u12 Z1411 12) 28),(R (R Z5353 u36 36) u100 100),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R u63 Z2415 63),(R (R Z5700 u36 36) u100 100),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3443,Z6492,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z823 1),Z5105,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1668 1),Z5434,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2666,(R Z5805 u114 114),Z2666,Z2666⟩,⟨Z3722,Z6803,Z3722,Z3722⟩⟩,⟨⟨Z999,(R (R Z5196 u36 36) u100 100),Z999,Z999⟩,⟨Z1952,Z5516,Z1952,Z1952⟩,⟨(R (R Z2872 u103 103) u127 127),Z6010,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,⟨Z4055,Z7090,Z4055,Z4055⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4105,Z7127,(R u1 Z6 1)⟩,⟨Z1008,Z5201,Z1008,Z1008⟩,⟨Z1963,(R (R Z5522 u36 36) u100 100),Z1963,Z1963⟩,⟨Z2878,Z6024,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4940 u36 36) u100 100),Z7602,(R u7 Z306 7)⟩,⟨Z1207,Z5280,Z1207,Z1207⟩,⟨Z2212,(R Z5625 u109 109),Z2212,Z2212⟩,⟨(R u121 Z3059 121),Z6236,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z605,(R (R Z5030 u109 109) u114 114),Z605,Z605⟩,⟨Z1449,(R (R Z5358 u36 36) u100 100),Z1449,Z1449⟩,⟨Z2461,(R Z5711 u114 114),Z2461,Z2461⟩,⟨Z3456,Z6524,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z847 65),Z5113,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1692 65),Z5439,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2673,Z5814,Z2673,Z2673⟩,⟨Z3739,Z6814,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4319,Z7200,(R u1 Z36 1)⟩,⟨Z1049,Z5219,Z1049,Z1049⟩,⟨(R u7 Z1993 7),(R Z5559 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2923,Z6070,Z2923,Z2923⟩⟩,⟨⟨(R u1 Z392 1),(R Z4960 u114 114),Z7772,(R u1 Z392 1)⟩,⟨Z1288,Z5303,Z1288,Z1288⟩,⟨Z2241,Z5645,Z2241,Z2241⟩,⟨(R u126 Z3197 126),Z6308,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z663,Z5052,Z663,Z663⟩,⟨(R u62 Z1504 62),Z5377,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2506 u128 128),Z5747,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3546,Z6648,Z3546,Z3546⟩⟩,⟨⟨Z902,(R (R Z5131 u36 36) u100 100),Z902,Z902⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5458 u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R Z2718 u100 100) u114 114),(R Z5838 u114 114),(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z3795,Z6868,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4659,Z7288,(R u65 Z71 65)⟩,⟨Z1088,Z5240,Z1088,Z1088⟩,⟨Z2083,(R (R Z5589 u36 36) u100 100),Z2083,Z2083⟩,⟨(R u121 Z2950 121),Z6116,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z484,Z4981,Z7827,Z484⟩,⟨(R u28 Z1347 28),Z5323,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2289 u100 100),(R (R (R Z5666 u36 36) u100 100) u114 114),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3320,Z6372,Z3320,Z3320⟩⟩,⟨⟨(R Z704 u94 94),Z5071,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u63 Z1571 63),(R Z5395 u109 109),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2586 u54 54),Z5769,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3615,Z6712,Z3615,Z3615⟩⟩,⟨⟨Z958,Z5154,Z958,Z958⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5481 u109 109),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2764,Z5866,Z2764,Z2764⟩,⟨Z3835,Z6921,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z247,Z4921,Z7477,Z247⟩,⟨(R u7 Z1137 7),Z5258,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2161 u46 46),Z5606,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6168,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4998 u36 36) u100 100),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u28 (R u12 Z1400 12) 28),Z5341,(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨(R u126 Z2390 126),(R (R (R Z5684 u36 36) u100 100) u109 109),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3380,Z6448,Z3380,Z3380⟩⟩,⟨⟨(R u12 Z776 12),Z5089,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u28 Z1623 28),Z5418,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2655,(R Z5792 u109 109),Z2655,Z2655⟩,⟨Z3690,Z6758,Z3690,Z3690⟩⟩,⟨⟨Z980,Z5175,Z980,Z980⟩,⟨(R (R Z1922 u69 69) u109 109),Z5501,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨Z2828,Z5964,Z2828,Z2828⟩,⟨Z3877,Z7073,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4197,Z7166,(R u1 Z15 1)⟩,⟨(R Z1017 u92 92),Z5205,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1971,(R (R Z5528 u36 36) u100 100),Z1971,Z1971⟩,⟨(R (R Z2899 u54 54) u64 64),Z6036,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4944 u109 109),Z7621,(R u7 Z335 7)⟩,⟨Z1226,(R Z5285 u109 109),Z1226,Z1226⟩,⟨Z2220,(R Z5630 u109 109),Z2220,Z2220⟩,⟨(R u28 Z3091 28),Z6252,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R Z621 u15 15),(R Z5034 u109 109),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1459,Z5363,Z1459,Z1459⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5719 u114 114),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3500,Z6576,Z3500,Z3500⟩⟩,⟨⟨(R Z859 u89 89),Z5118,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u65 Z1700 65),(R (R Z5444 u36 36) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2681,(R Z5820 u109 109),Z2681,Z2681⟩,⟨Z3760,Z6827,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4393,Z7226,(R u1 Z42 1)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5224,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2030,Z5568,Z2030,Z2030⟩,⟨(R Z2929 u128 128),Z6084,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4966,Z7787,(R u65 Z415 65)⟩,⟨Z1293,Z5308,Z1293,Z1293⟩,⟨(R u12 Z2246 12),(R (R Z5653 u36 36) u100 100),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6328,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z677 u46 46),Z5059,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u62 Z1513 62),(R Z5382 u109 109),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u57 Z2518 57),Z5754,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3564,Z6664,Z3564,Z3564⟩⟩,⟨⟨(R Z913 u114 114),(R (R Z5135 u36 36) u100 100),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1763 u114 114),(R Z5465 u109 109),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2738,Z5844,Z2738,Z2738⟩,⟨Z3806,Z6879,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4906,Z7340,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,Z5244,Z1103,Z1103⟩,⟨(R u57 Z2099 57),(R (R Z5593 u36 36) u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2955 121),Z6134,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4985 u114 114),Z7848,(R Z488 u76 76)⟩,⟨Z1385,(R (R Z5328 u36 36) u100 100),Z1385,Z1385⟩,⟨(R (R Z2293 u76 76) u100 100),(R (R Z5670 u36 36) u100 100),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3326,Z6392,Z3326,Z3326⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R (R Z5076 u36 36) u100 100),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u79 Z1585 79),Z5400,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2623,(R Z5775 u114 114),Z2623,Z2623⟩,⟨Z3635,Z6731,Z3635,Z3635⟩⟩,⟨⟨(R (R Z968 u67 67) u87 87),(R Z5159 u114 114),(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨Z1873,(R Z5485 u109 109),Z1873,Z1873⟩,⟨Z2770,Z5886,Z2770,Z2770⟩,⟨Z3858,Z6930,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z270,Z4926,Z7487,Z270⟩,⟨(R u7 Z1145 7),Z5264,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2175,(R Z5611 u114 114),Z2175,Z2175⟩,⟨(R u57 Z3020 57),Z6184,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z5008,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R u28 (R u12 Z1404 12) 28),Z5345,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨(R Z2396 u109 109),(R (R Z5691 u36 36) u100 100),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3386,Z6464,Z3386,Z3386⟩⟩,⟨⟨(R u79 Z788 79),(R Z5094 u109 109),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5426,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2659,Z5797,Z2659,Z2659⟩,⟨Z3708,Z6763,Z3708,Z3708⟩⟩,⟨⟨(R u28 Z985 28),Z5185,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1928,(R (R Z5509 u36 36) u100 100),Z1928,Z1928⟩,⟨(R u63 Z2834 63),Z5980,(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨Z3881,Z7078,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4257,Z7187,(R u65 Z21 65)⟩,⟨(R Z1022 u92 92),(R (R Z5210 u36 36) u100 100),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1975,Z5537,Z1975,Z1975⟩,⟨Z2905,Z6044,Z2905,Z2905⟩⟩,⟨⟨(R u7 Z339 7),Z4948,Z7628,(R u7 Z339 7)⟩,⟨(R (R Z1233 u72 72) u87 87),(R Z5290 u109 109),(R (R Z1233 u72 72) u87 87),(R (R Z1233 u72 72) u87 87)⟩,⟨Z2224,Z5635,Z2224,Z2224⟩,⟨(R (R Z3119 u92 92) u128 128),Z6272,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z631,Z5039,Z631,Z631⟩,⟨(R Z1470 u61 61),Z5368,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2487,(R Z5729 u109 109),Z2487,Z2487⟩,⟨Z3519,Z6592,Z3519,Z3519⟩⟩,⟨⟨Z877,Z5122,Z877,Z877⟩,⟨Z1706,(R (R (R Z5448 u36 36) u100 100) u114 114),Z1706,Z1706⟩,⟨Z2699,(R (R Z5825 u109 109) u114 114),Z2699,Z2699⟩,⟨Z3776,Z6852,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4453,Z7262,(R u65 Z63 65)⟩,⟨(R (R Z1075 u69 69) u87 87),(R Z5229 u114 114),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R Z2052 u36 36),Z5577,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z2939 57),Z6098,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 Z452 12),Z4970,Z7795,(R u12 Z452 12)⟩,⟨Z1305,(R (R Z5315 u36 36) u100 100),Z1305,Z1305⟩,⟨Z2254,(R (R (R Z5657 u36 36) u100 100) u114 114),Z2254,Z2254⟩,⟨(R u63 Z3231 63),Z6338,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z683,Z5063,Z683,Z683⟩,⟨(R u62 Z1519 62),Z5386,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u121 Z2550 121),Z5758,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3589,Z6684,Z3589,Z3589⟩⟩,⟨⟨Z917,Z5141,Z917,Z917⟩,⟨(R Z1787 u36 36),Z5470,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z5850,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3823,Z6885,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),Z4910,Z7458,(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,⟨Z1115,(R (R Z5249 u36 36) u100 100),Z1115,Z1115⟩,⟨(R u121 Z2123 121),Z5598,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2961 121),Z6142,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z492 u76 76),Z4989,Z7852,(R Z492 u76 76)⟩,⟨(R (R Z1390 u89 89) u92 92),(R Z5332 u109 109),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨Z2313,(R (R Z5675 u36 36) u100 100),Z2313,Z2313⟩,⟨Z3337,Z6408,Z3337,Z3337⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5080 u109 109),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u28 Z1607 28),(R Z5405 u114 114),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2640,Z5780,Z2640,Z2640⟩,⟨Z3647,Z6742,Z3647,Z3647⟩⟩,⟨⟨(R u28 Z972 28),Z5163,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1888,Z5491,Z1888,Z1888⟩,⟨(R u126 Z2807 126),Z5906,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3862,Z6980,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z4931 u114 114),Z7520,(R (R Z294 u69 69) u72 72)⟩,⟨Z1182,Z5270,Z1182,Z1182⟩,⟨Z2185,Z5615,Z2185,Z2185⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6204,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u12 Z557 12),(R Z5015 u114 114),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u28 (R u12 Z1408 12) 28),Z5349,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨(R u63 Z2407 63),(R (R (R Z5696 u36 36) u100 100) u114 114),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3427,Z6484,Z3427,Z3427⟩⟩,⟨⟨Z811,Z5100,Z811,Z811⟩,⟨Z1659,(R (R Z5431 u36 36) u100 100),Z1659,Z1659⟩,⟨Z2663,(R Z5802 u114 114),Z2663,Z2663⟩,⟨Z3716,Z6790,Z3716,Z3716⟩⟩,⟨⟨Z989,Z5193,Z989,Z989⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5513 u109 109),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u63 Z2840 63),Z6000,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3885,Z7084,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4271,Z7195,(R u65 Z32 65)⟩,⟨Z1038,(R Z5214 u109 109),Z1038,Z1038⟩,⟨(R u7 Z1986 7),Z5546,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2914,Z6056,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z343 7),Z4953,Z7659,(R u7 Z343 7)⟩,⟨(R u57 Z1244 57),Z5296,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2237,(R Z5640 u114 114),Z2237,Z2237⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6292,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z654,(R Z5045 u114 114),Z654,Z654⟩,⟨(R (R Z1495 u89 89) u94 94),Z5373,(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨(R Z2501 u128 128),(R Z5741 u114 114),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3528,Z6628,Z3528,Z3528⟩⟩,⟨⟨Z891,(R (R Z5127 u36 36) u100 100),Z891,Z891⟩,⟨Z1732,(R (R Z5452 u36 36) u100 100),Z1732,Z1732⟩,⟨(R Z2714 u114 114),(R Z5830 u109 109),(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3783,Z6857,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4575,Z7271,(R u65 Z67 65)⟩,⟨Z1079,Z5236,Z1079,Z1079⟩,⟨(R (R Z2077 u100 100) u103 103),Z5582,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u57 Z2946 57),Z6108,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z472,Z4975,Z7812,Z472⟩,⟨(R (R Z1339 u89 89) u94 94),(R Z5319 u109 109),(R (R Z1339 u89 89) u94 94),(R (R Z1339 u89 89) u94 94)⟩,⟨Z2269,(R (R Z5661 u36 36) u100 100),Z2269,Z2269⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6352,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z693,(R Z5067 u114 114),Z693,Z693⟩,⟨(R u63 Z1557 63),(R (R Z5391 u109 109) u114 114),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2576,(R Z5764 u109 109),Z2576,Z2576⟩,⟨Z3609,Z6704,Z3609,Z3609⟩⟩,⟨⟨Z942,(R Z5149 u109 109),Z942,Z942⟩,⟨Z1791,(R Z5475 u114 114),Z1791,Z1791⟩,⟨Z2752,(R Z5857 u114 114),Z2752,Z2752⟩,⟨Z3829,Z6912,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4915 u114 114),Z7465,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1127 u94 94),(R (R Z5253 u36 36) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2145,(R Z5602 u114 114),Z2145,Z2145⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6156,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u79 Z531 79),(R (R (R Z4994 u36 36) u100 100) u109 109),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u28 Z1396 28),Z5336,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R (R Z5680 u36 36) u100 100) u109 109),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3372,Z6428,Z3372,Z3372⟩⟩,⟨⟨Z758,Z5084,Z758,Z758⟩,⟨(R u28 Z1612 28),Z5410,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2645,Z5786,Z2645,Z2645⟩,⟨Z3672,Z6749,Z3672,Z3672⟩⟩,⟨⟨Z976,(R Z5169 u109 109),Z976,Z976⟩,⟨Z1897,(R Z5496 u114 114),Z1897,Z1897⟩,⟨(R Z2821 u114 114),Z5954,(R Z2821 u114 114),(R Z2821 u114 114)⟩,⟨Z3873,Z7038,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4935,Z7575,(R Z298 u69 69)⟩,⟨Z1200,Z5274,Z1200,Z1200⟩,⟨Z2189,Z5620,Z2189,Z2189⟩,⟨(R u121 Z3046 121),Z6216,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z5019,(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R u28 Z1412 28),(R (R Z5354 u36 36) u100 100),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u79 Z2434 79),(R (R Z5702 u36 36) u100 100),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3447,Z6500,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z828 1),Z5106,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u1 Z1672 1),(R Z5435 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2667,Z5807,Z2667,Z2667⟩,⟨Z3733,Z6806,Z3733,Z3733⟩⟩,⟨⟨Z1000,Z5197,Z1000,Z1000⟩,⟨Z1954,Z5517,Z1954,Z1954⟩,⟨(R (R Z2873 u87 87) u127 127),Z6012,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,⟨Z4057,Z7092,Z4057,Z4057⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4107,Z7148,(R u1 Z7 1)⟩,⟨Z1009,(R Z5202 u114 114),Z1009,Z1009⟩,⟨Z1965,(R (R Z5523 u36 36) u100 100),Z1965,Z1965⟩,⟨Z2884,Z6028,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z310 7),Z4941,Z7609,(R u7 Z310 7)⟩,⟨Z1219,Z5281,Z1219,Z1219⟩,⟨Z2216,(R (R Z5626 u109 109) u114 114),Z2216,Z2216⟩,⟨(R u121 Z3060 121),Z6240,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z606,(R Z5031 u109 109),Z606,Z606⟩,⟨Z1450,(R (R Z5359 u36 36) u100 100),Z1450,Z1450⟩,⟨Z2463,Z5715,Z2463,Z2463⟩,⟨Z3458,Z6528,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5115 u36 36) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),Z5440,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2675,(R (R Z5817 u109 109) u114 114),Z2675,Z2675⟩,⟨Z3756,Z6815,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4321 u36 36) u100 100),Z7201,(R u1 Z38 1)⟩,⟨Z1054,Z5220,Z1054,Z1054⟩,⟨(R u7 Z1995 7),(R Z5561 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2925 u128 128),Z6072,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4961,Z7775,(R u1 Z398 1)⟩,⟨(R u28 Z1289 28),Z5304,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2242,Z5647,Z2242,Z2242⟩,⟨(R u126 Z3198 126),Z6316,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z664,Z5054,Z664,Z664⟩,⟨(R u62 Z1507 62),Z5378,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2507,Z5748,Z2507,Z2507⟩,⟨Z3547,Z6652,Z3547,Z3547⟩⟩,⟨⟨Z904,(R (R (R Z5132 u36 36) u100 100) u114 114),Z904,Z904⟩,⟨(R Z1760 u100 100),Z5459,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2719,(R Z5839 u114 114),Z2719,Z2719⟩,⟨Z3801,Z6869,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4715,Z7289,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1098 u54 54),(R Z5241 u114 114),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u57 Z2086 57),(R (R (R Z5590 u36 36) u100 100) u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2951 121),Z6118,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z485,Z4982,Z7832,Z485⟩,⟨(R u28 Z1349 28),Z5324,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z5667 u36 36) u100 100),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3321,Z6376,Z3321,Z3321⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5073,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R Z1574 u15 15),(R Z5397 u114 114),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2613,Z5770,Z2613,Z2613⟩,⟨Z3619,Z6723,Z3619,Z3619⟩⟩,⟨⟨(R (R Z964 u67 67) u87 87),Z5155,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R Z5482 u109 109) u114 114),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨Z2766,Z5869,Z2766,Z2766⟩,⟨Z3837,Z6924,Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z267,Z4923,Z7480,Z267⟩,⟨(R u7 Z1139 7),Z5259,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2162 u46 46),Z5608,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6172,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4999 u36 36) u100 100),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u28 Z1401 28),Z5342,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u126 Z2391 126),(R (R (R Z5685 u36 36) u100 100) u109 109),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3382,Z6452,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z5090 u36 36) u100 100),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1630 u64 64),(R (R Z5419 u36 36) u100 100),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2656,(R Z5793 u109 109),Z2656,Z2656⟩,⟨Z3691,Z6760,Z3691,Z3691⟩⟩,⟨⟨(R u28 Z981 28),Z5176,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u109 109),Z5503,(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109)⟩,⟨Z2829,Z5968,Z2829,Z2829⟩,⟨Z3878,Z7074,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4201,Z7167,(R u1 Z16 1)⟩,⟨(R Z1018 u92 92),Z5206,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1972,(R (R Z5529 u36 36) u100 100),Z1972,Z1972⟩,⟨(R (R Z2900 u54 54) u64 64),Z6038,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4945,Z7624,(R u7 Z336 7)⟩,⟨(R (R Z1229 u72 72) u87 87),(R (R Z5286 u109 109) u114 114),(R (R Z1229 u72 72) u87 87),(R (R Z1229 u72 72) u87 87)⟩,⟨Z2221,(R Z5632 u114 114),Z2221,Z2221⟩,⟨(R Z3092 u64 64),Z6260,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z623 u15 15),(R Z5036 u114 114),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1461,Z5364,Z1461,Z1461⟩,⟨(R (R Z2478 u46 46) u64 64),Z5721,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3501,Z6580,Z3501,Z3501⟩⟩,⟨⟨Z864,(R Z5119 u109 109),Z864,Z864⟩,⟨(R u65 Z1701 65),(R (R Z5445 u36 36) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2684,(R Z5821 u109 109),Z2684,Z2684⟩,⟨Z3762,Z6835,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4405,Z7237,(R u1 Z43 1)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5225,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2038,Z5570,Z2038,Z2038⟩,⟨(R Z2930 u128 128),Z6090,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4967 u36 36) u100 100),Z7790,(R u65 Z418 65)⟩,⟨(R u28 Z1299 28),Z5310,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2248,(R (R Z5654 u36 36) u100 100),Z2248,Z2248⟩,⟨(R u63 Z3228 63),Z6330,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R Z678 u46 46),Z5060,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u62 Z1515 62),Z5383,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u121 Z2544 121),(R Z5755 u114 114),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3566,Z6668,Z3566,Z3566⟩⟩,⟨⟨(R Z914 u114 114),(R (R Z5136 u36 36) u100 100),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5466,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5845,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3808,Z6880,Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z141,Z4907,Z7408,Z141⟩,⟨Z1105,Z5245,Z1105,Z1105⟩,⟨(R u121 Z2112 121),(R (R Z5594 u36 36) u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2956 121),Z6136,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z489 u76 76),Z4986,Z7849,(R Z489 u76 76)⟩,⟨Z1387,Z5329,Z1387,Z1387⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R (R Z5672 u36 36) u100 100) u109 109),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3328,Z6396,Z3328,Z3328⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5077,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u79 Z1591 79),Z5401,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2632,(R Z5776 u114 114),Z2632,Z2632⟩,⟨Z3642,Z6732,Z3642,Z3642⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5160,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1876,(R Z5486 u109 109),Z1876,Z1876⟩,⟨Z2771,Z5890,Z2771,Z2771⟩,⟨Z3859,Z6931,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z290,Z4927,Z7490,Z290⟩,⟨(R u7 Z1146 7),Z5266,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2177,Z5612,Z2177,Z2177⟩,⟨(R u57 Z3021 57),Z6188,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z553 12),Z5009,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u28 Z1405 28),(R Z5346 u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2401,(R (R (R Z5693 u36 36) u100 100) u114 114),Z2401,Z2401⟩,⟨Z3388,Z6468,Z3388,Z3388⟩⟩,⟨⟨(R u79 Z794 79),Z5095,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5427,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2660,Z5798,Z2660,Z2660⟩,⟨Z3710,Z6780,Z3710,Z3710⟩⟩,⟨⟨Z986,Z5187,Z986,Z986⟩,⟨Z1931,Z5510,Z1931,Z1931⟩,⟨(R u63 Z2836 63),Z5984,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3882,Z7079,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4259,Z7189,(R u65 Z22 65)⟩,⟨Z1023,Z5211,Z1023,Z1023⟩,⟨Z1976,Z5538,Z1976,Z1976⟩,⟨Z2908,Z6046,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z340 7),Z4949,Z7631,(R u7 Z340 7)⟩,⟨(R Z1234 u72 72),(R Z5292 u114 114),(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨Z2225,Z5636,Z2225,Z2225⟩,⟨(R (R Z3120 u92 92) u128 128),Z6276,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5040,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R Z1471 u61 61),Z5369,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2491,(R Z5730 u109 109),Z2491,Z2491⟩,⟨Z3521,Z6596,Z3521,Z3521⟩⟩,⟨⟨Z879,Z5123,Z879,Z879⟩,⟨Z1712,(R (R Z5449 u36 36) u100 100),Z1712,Z1712⟩,⟨Z2701,(R (R Z5826 u109 109) u114 114),Z2701,Z2701⟩,⟨Z3778,Z6853,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4457,Z7264,(R u65 Z64 65)⟩,⟨Z1076,Z5231,Z1076,Z1076⟩,⟨(R Z2053 u36 36),Z5578,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z2940 57),Z6100,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4971 u109 109),Z7796,(R u12 Z453 12)⟩,⟨Z1313,Z5316,Z1313,Z1313⟩,⟨(R u12 Z2255 12),(R (R Z5658 u36 36) u100 100),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6340,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z685,Z5064,Z685,Z685⟩,⟨(R u62 Z1520 62),Z5387,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u121 Z2551 121),Z5759,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3591,Z6688,Z3591,Z3591⟩⟩,⟨⟨Z926,Z5144,Z926,Z926⟩,⟨(R Z1788 u36 36),Z5471,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2745 u61 61),(R Z5853 u114 114),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3826,Z6886,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z4911,Z7459,(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R Z1123 u94 94),(R (R (R Z5250 u36 36) u100 100) u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2125 121),Z5599,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R Z2964 u89 89) 121),Z6144,(R u121 (R Z2964 u89 89) 121),(R u121 (R Z2964 u89 89) 121)⟩⟩,⟨⟨Z493,(R (R Z4991 u36 36) u100 100),Z493,Z493⟩,⟨(R (R Z1391 u89 89) u92 92),Z5333,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5676 u36 36) u100 100),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3341,Z6416,Z3341,Z3341⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5081,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1608,(R Z5406 u114 114),Z1608,Z1608⟩,⟨Z2642,Z5781,Z2642,Z2642⟩,⟨Z3649,Z6743,Z3649,Z3649⟩⟩,⟨⟨Z973,(R Z5165 u109 109),Z973,Z973⟩,⟨Z1893,Z5492,Z1893,Z1893⟩,⟨(R u126 Z2812 126),Z5910,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3863,Z6990,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z4932,Z7538,(R (R Z295 u69 69) u72 72)⟩,⟨Z1193,(R Z5271 u114 114),Z1193,Z1193⟩,⟨Z2186,(R Z5617 u109 109),Z2186,Z2186⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6208,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z5016,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R u28 Z1409 28),Z5350,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u63 Z2409 63),(R (R Z5698 u36 36) u100 100),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3428,Z6488,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z814 1),Z5102,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),Z5432,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2664,(R Z5803 u114 114),Z2664,Z2664⟩,⟨Z3718,Z6791,Z3718,Z3718⟩⟩,⟨⟨(R u28 Z990 28),Z5194,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5514,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2848,Z6004,Z2848,Z2848⟩,⟨Z3886,Z7087,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4273,Z7196,(R u65 Z33 65)⟩,⟨Z1044,Z5215,Z1044,Z1044⟩,⟨(R u7 Z1987 7),Z5549,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2916,Z6060,Z2916,Z2916⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4954 u36 36) u100 100),Z7687,(R u7 Z344 7)⟩,⟨(R u57 Z1245 57),(R Z5299 u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2238,(R Z5641 u114 114),Z2238,Z2238⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6296,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z655,Z5047,Z655,Z655⟩,⟨(R (R Z1496 u89 89) u94 94),(R Z5374 u109 109),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨(R Z2503 u128 128),Z5743,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3531,Z6632,Z3531,Z3531⟩⟩,⟨⟨Z892,(R (R Z5128 u36 36) u100 100),Z892,Z892⟩,⟨(R Z1734 u36 36),Z5455,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2715 u100 100) u114 114),(R Z5832 u109 109),(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z3784,Z6858,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4633 u109 109),Z7278,(R u65 Z68 65)⟩,⟨Z1081,Z5237,Z1081,Z1081⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z5584,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R u57 Z2947 57),Z6110,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z473,Z4976,Z7813,Z473⟩,⟨(R (R Z1340 u92 92) u94 94),Z5320,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2271,(R (R Z5663 u36 36) u100 100),Z2271,Z2271⟩,⟨Z3317,Z6356,Z3317,Z3317⟩⟩,⟨⟨(R Z701 u94 94),Z5068,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u63 Z1560 63),(R Z5392 u109 109),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2581 u54 54),(R Z5765 u109 109),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3610,Z6706,Z3610,Z3610⟩⟩,⟨⟨Z943,Z5150,Z943,Z943⟩,⟨Z1805,Z5477,Z1805,Z1805⟩,⟨Z2755,(R Z5858 u114 114),Z2755,Z2755⟩,⟨Z3830,Z6914,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4917,Z7466,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1128 u94 94),(R (R Z5254 u36 36) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2151,Z5603,Z2151,Z2151⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6158,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z535,(R (R Z4995 u36 36) u100 100),Z535,Z535⟩,⟨(R u28 (R u12 Z1397 12) 28),Z5337,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨(R Z2321 u61 61),(R (R (R (R Z5681 u36 36) u100 100) u109 109) u114 114),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3373,Z6432,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z770 12),Z5085,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1614,Z5412,Z1614,Z1614⟩,⟨Z2646,(R Z5789 u109 109),Z2646,Z2646⟩,⟨Z3675,Z6752,Z3675,Z3675⟩⟩,⟨⟨Z977,(R Z5170 u109 109),Z977,Z977⟩,⟨Z1903,(R Z5497 u114 114),Z1903,Z1903⟩,⟨Z2825,Z5956,Z2825,Z2825⟩,⟨Z3874,Z7068,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4937,Z7576,(R u7 Z302 7)⟩,⟨Z1203,Z5275,Z1203,Z1203⟩,⟨Z2194,Z5621,Z2194,Z2194⟩,⟨(R u121 Z3047 121),Z6224,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z5025,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R u28 (R u12 Z1413 12) 28),(R (R (R Z5355 u36 36) u100 100) u109 109),(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R Z5703 u36 36) u100 100),(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3451,Z6508,Z3451,Z3451⟩⟩,⟨⟨(R u1 Z830 1),(R Z5107 u109 109),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u1 Z1677 1),Z5436,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2668,Z5809,Z2668,Z2668⟩,⟨Z3735,Z6807,Z3735,Z3735⟩⟩,⟨⟨Z1002,Z5198,Z1002,Z1002⟩,⟨Z1955,Z5518,Z1955,Z1955⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),Z6016,(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩,⟨Z4065,Z7103,Z4065,Z4065⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42642 ok42642)
