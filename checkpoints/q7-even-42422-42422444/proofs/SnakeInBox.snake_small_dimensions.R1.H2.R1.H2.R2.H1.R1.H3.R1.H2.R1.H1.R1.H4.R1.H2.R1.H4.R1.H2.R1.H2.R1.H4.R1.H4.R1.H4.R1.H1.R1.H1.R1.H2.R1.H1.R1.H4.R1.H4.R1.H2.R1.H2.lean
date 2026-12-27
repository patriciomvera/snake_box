import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s34188 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85770966892555) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 1116992771199516712) (lf 22542605918217) (lf 22542605918217)) (node (lf 5839167571) (lf 101165808132128) (lf 5839167571) (lf 5839167571)) (node (lf 8855513644349823500462) (lf 7969786164642314584102) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9887580933094851559428) (lf 1053936877918584843) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 132504104607889) (lf 8043681230626878980140) (lf 132504104607889) (lf 132504104607889)) (node (lf 5973385289) (lf 1044926382142177288) (lf 5973385289) (lf 5973385289)) (node (lf 141303956185305) (lf 127557845844056) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14295474325) (lf 1026938371845161046) (lf 14295474325) (lf 14295474325)) (node (lf 15235326147) (lf 8634058111277509328950) (lf 15235326147) (lf 15235326147)) (node (lf 1585318752055656480) (lf 7305793435686459179020) (lf 1585318752055656480) (lf 1585318752055656480)) (lf 3490077)) (node (node (lf 2214846487) (lf 8486322014807327686684) (lf 2214846487) (lf 2214846487)) (node (lf 48933703852041) (lf 8486529204579442917448) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108608659657) (lf 127553415806998) (lf 128108608659657) (lf 128108608659657)) (lf 3490135))) (node (node (node (lf 1335429) (lf 954848888546885643) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 1080973869248479272) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 7305541231908302716936) (lf 1744981) (lf 1744981)) (node (lf 141303419314353) (lf 7969885243834116915238) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1302663) (lf 1053942375476805643) (lf 1302663) (lf 1302663)) (node (lf 30239992635415) (lf 8855401020266358947884) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765570287955625001034) (lf 127555697967112) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 17181802716) (lf 8191327255104513048646) (lf 17181802716) (lf 17181802716))) (node (node (lf 14563860629) (lf 1117012562409111563) (lf 14563860629) (lf 14563860629)) (node (lf 14295802051) (lf 8486403099391829803072) (lf 14295802051) (lf 14295802051)) (node (lf 15772475619) (lf 7305631310497920057364) (lf 15772475619) (lf 15772475619)) (lf 3375405)) (node (node (lf 2214830097) (lf 8633977032190565351452) (lf 2214830097) (lf 2214830097)) (node (lf 1044953874296242312) (lf 8412697198885266473044) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 13355938164705535475786) (lf 7305703374689027883040) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3424613))) (node (node (node (lf 4630683653) (lf 105557411561483) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577741) (lf 1080983764853276712) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232775721031) (lf 7231799291609604079624) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023651) (lf 999900284157935664) (lf 2023651) (lf 2023651))) (node (node (lf 5436219409) (lf 1026926274868150283) (lf 5436219409) (lf 5436219409)) (node (lf 2039993) (lf 9150666019036560490540) (lf 2039993) (lf 2039993)) (node (lf 761885) (lf 8191264170624869285896) (lf 761885) (lf 761885)) (lf 3482023)) (node (node (lf 972865490509791368) (lf 1117021359509012586) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 47834058006599) (lf 9150548936441364922432) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108474179749) (lf 909808493958610964) (lf 128108474179749) (lf 128108474179749)) (lf 3440961)) (node (node (lf 1351717) (lf 8486484144393913319452) (lf 1351717) (lf 1351717)) (node (lf 15906463885) (lf 8486484176279750525014) (lf 15906463885) (lf 15906463885)) (node (lf 16175177963) (lf 909815091028377632) (lf 16175177963) (lf 16175177963)) (lf 3309935))) (node (node (node (lf 1122439) (lf 131948911853579) (lf 1122439) (lf 1122439)) (node (lf 35737416622121) (lf 8412535047308448284716) (lf 35737416622121) (lf 35737416622121)) (node (lf 118211661586583) (lf 7969714090555602108424) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798647) (lf 1044957171152568368) (lf 7986798647) (lf 7986798647))) (node (node (lf 46731190509587) (lf 1035937874518523976) (lf 46731190509587) (lf 46731190509587)) (node (lf 106115288670369) (lf 8855337975369133785142) (lf 106115288670369) (lf 106115288670369)) (node (lf 6376087639) (lf 675616915288408076) (lf 6376087639) (lf 6376087639)) (lf 3293455)) (node (node (lf 33537319477261) (lf 7084324429206577840156) (lf 33537319477261) (lf 33537319477261)) (node (lf 127008023109831) (lf 7896161336625625464904) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407277777063) (lf 792716003158392854) (lf 131407277777063) (lf 131407277777063)) (lf 3195211)) (node (node (lf 30239724216359) (lf 900814488306286632) (lf 30239724216359) (lf 30239724216359)) (node (lf 6375989319) (lf 8634112174264247173210) (lf 6375989319) (lf 6375989319)) (node (lf 7584211023) (lf 1044931881579446308) (lf 7584211023) (lf 7584211023)) (lf 3539321)))) (node (node (node (node (lf 548869) (lf 109960223064075) (lf 548869) (lf 548869)) (node (lf 1333088032240467976) (lf 981890277923356712) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 6107619411) (lf 101166881873968) (lf 6107619411) (lf 6107619411)) (node (lf 1974385) (lf 882806693175001126) (lf 1974385) (lf 1974385))) (node (node (lf 11611021453) (lf 1116987274648551468) (lf 11611021453) (lf 11611021453)) (node (lf 8855301943827497320592) (lf 8855337969871575646252) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 119311441764553) (lf 7305703361494888349704) (lf 119311441764553) (lf 119311441764553)) (node (lf 1153058410315186360) (lf 130857454469230) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10256632915856606773254) (lf 1053959967663112203) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14161633475) (lf 8634103147273783115830) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 7969885229540465754124) (lf 1859683) (lf 1859683)) (lf 3244321)) (node (node (lf 6375596055) (lf 7379562406379015110684) (lf 6375596055) (lf 6375596055)) (node (lf 119310502125765) (lf 8634112164368642523208) (lf 119310502125765) (lf 119310502125765)) (node (lf 136905372803301) (lf 1071984264730230806) (lf 136905372803301) (lf 136905372803301)) (lf 3473755))) (node (node (node (lf 1597575) (lf 1026906483658555403) (lf 1597575) (lf 1597575)) (node (lf 11068532865974057410596) (lf 1026937269984591912) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 102762974726248130400518164) (lf 1044912088490803208) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153054011731837104) (lf 972868784883367974) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1695903) (lf 1116992771199516683) (lf 1695903) (lf 1695903)) (node (lf 135252279746726) (lf 8634058105779951190060) (lf 135252279746726) (lf 135252279746726)) (node (lf 1558297154224275530) (lf 882780299124572168) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 17249018049) (lf 972888576092667978) (lf 17249018049) (lf 17249018049))) (node (node (lf 14563860617) (lf 1080989262411497479) (lf 14563860617) (lf 14563860617)) (node (lf 15369576645) (lf 7896161332227578953792) (lf 15369576645) (lf 15369576645)) (node (lf 15772442787) (lf 828753600833699860) (lf 15772442787) (lf 15772442787)) (lf 3506477)) (node (node (lf 12953329823) (lf 8043735265026314502172) (lf 12953329823) (lf 12953329823)) (node (lf 14698537163) (lf 9150566961834990714964) (lf 14698537163) (lf 14698537163)) (node (lf 1630363545429098570) (lf 891813892027105312) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3359079))) (node (node (node (lf 13221568645) (lf 116557292929064) (lf 13221568645) (lf 13221568645)) (node (lf 7449485359) (lf 1080989262411497512) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151174) (lf 7969669054559328321544) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 991349) (lf 882802289357127728) (lf 991349) (lf 991349))) (node (node (lf 10805715081) (lf 1053947874981527616) (lf 10805715081) (lf 10805715081)) (node (lf 4094009373) (lf 8043645207327418089526) (lf 4094009373) (lf 4094009373)) (node (lf 14832853149) (lf 999873890375827464) (lf 14832853149) (lf 14832853149)) (lf 3227913)) (node (node (lf 10671595667) (lf 774704900767809564) (lf 10671595667) (lf 10671595667)) (node (lf 56630687948871) (lf 8855419045659984740416) (lf 56630687948871) (lf 56630687948871)) (node (lf 1062977070777794724) (lf 1044953870738587668) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3195205)) (node (node (lf 10773348921001831055364) (lf 8486529180390187106332) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 120959836651660) (lf 8486529212276024311894) (lf 120959836651660) (lf 120959836651660)) (node (lf 16175177957) (lf 1044953871543894048) (lf 16175177957) (lf 16175177957)) (lf 3457393))) (node (node (node (lf 1122313) (lf 819749693805658119) (lf 1122313) (lf 1122313)) (node (lf 62125695672361) (lf 9150404810258172526636) (lf 62125695672361) (lf 62125695672361)) (node (lf 8191327264458147414166) (lf 828752500516749320) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130743) (lf 972885284000301124) (lf 16712130743) (lf 16712130743))) (node (node (lf 1243039678052057092) (lf 963886877550231636) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 106115221553312) (lf 8412670160794827784246) (lf 106115221553312) (lf 106115221553312)) (node (lf 122610245099727) (lf 7305649320498383061004) (lf 122610245099727) (lf 122610245099727)) (lf 3227925)) (node (node (lf 10478164998020239958028) (lf 8043555121041219354652) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8486466157489772093574) (lf 8855392028460266979400) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407143526599) (lf 999900282413105174) (lf 131407143526599) (lf 131407143526599)) (lf 3178833)) (node (node (lf 56628540137507) (lf 1026915279751708712) (lf 56628540137507) (lf 56628540137507)) (node (lf 14966972619) (lf 9150639022727563657306) (lf 14966972619) (lf 14966972619)) (node (lf 7449960495) (lf 7305793448880598712356) (lf 7449960495) (lf 7449960495)) (lf 3391869)))) (node (node (node (node (lf 286731) (lf 85764591550475) (lf 286731) (lf 286731)) (node (lf 15772016813) (lf 1080969471201902632) (lf 15772016813) (lf 15772016813)) (node (lf 14295916739) (lf 1071953476190060592) (lf 14295916739) (lf 14295916739)) (node (lf 1657386792662171728) (lf 972878685722574886) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 774704907479523460) (lf 954863185621057590) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1507492) (lf 8412670155297269645356) (lf 1507492) (lf 1507492)) (node (lf 14564384969) (lf 1044931879700398088) (lf 14564384969) (lf 14564384969)) (node (lf 958525) (lf 1044943978355015748) (lf 958525) (lf 958525))) (node (node (lf 14429642899) (lf 1117010363385823243) (lf 14429642899) (lf 14429642899)) (node (lf 55531042021443) (lf 9150620988537844842550) (lf 55531042021443) (lf 55531042021443)) (node (lf 6778806307) (lf 972854491232206860) (lf 6778806307) (lf 6778806307)) (lf 3162407)) (node (node (lf 14966595743) (lf 8412580074508629049372) (lf 14966595743) (lf 14966595743)) (node (lf 128106595147913) (lf 9150639012831959007304) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579048063176) (lf 738678305187987488) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3375457))) (node (node (node (lf 873787397950718084) (lf 1080949679992307723) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 90673421238059478307602444) (lf 981902372551442472) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 119311307415701) (lf 7305577260705321746440) (lf 119311307415701) (lf 119311307415701)) (node (lf 958563) (lf 8191327237512327004198) (lf 958563) (lf 958563))) (node (node (lf 1140957193) (lf 954868683179196480) (lf 1140957193) (lf 1140957193)) (node (lf 12953526455) (lf 8634103141776224976940) (lf 12953526455) (lf 12953526455)) (node (lf 14967070923) (lf 8781532959386884407304) (lf 14967070923) (lf 14967070923)) (node (lf 3195139) (lf 127558247759952) (lf 3195139) (lf 3195139))) (node (node (lf 14563942549) (lf 1053968765702455398) (lf 14563942549) (lf 14563942549)) (node (lf 15369674949) (lf 8634031095177303195712) (lf 15369674949) (lf 15369674949)) (node (lf 13134604257418382426148) (lf 891813891221798932) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3309873)) (node (node (lf 2617548835) (lf 8855392004271011168284) (lf 2617548835) (lf 2617548835)) (node (lf 15772377291) (lf 9150611997831264501844) (lf 15772377291) (lf 15772377291)) (node (lf 1941613) (lf 127555698163744) (lf 1941613) (lf 1941613)) (lf 3359083))) (node (node (node (lf 11074183301) (lf 125351036780551) (lf 11074183301) (lf 11074183301)) (node (lf 1450159) (lf 1080992560946429992) (lf 1450159) (lf 1450159)) (node (lf 122610110882003) (lf 6051252706886319079432) (lf 122610110882003) (lf 122610110882003)) (node (lf 991351) (lf 7969885249331675054128) (lf 991351) (lf 991351))) (node (node (lf 1543675923) (lf 1116998269764829248) (lf 1543675923) (lf 1543675923)) (node (lf 450607) (lf 8855301946572114755638) (lf 450607) (lf 450607)) (node (lf 1826911) (lf 1044953869933281288) (lf 1826911) (lf 1826911)) (lf 3178765)) (node (node (lf 1794205) (lf 954848888546983964) (lf 1794205) (lf 1794205)) (node (lf 98531217821735768159698950) (lf 8855464081656258527296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400242012121219110) (lf 7305649325995941199894) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3227975)) (node (node (lf 15369281699) (lf 8634112140179386712092) (lf 15369281699) (lf 15369281699)) (node (lf 129757137633420) (lf 8634112172065223917654) (lf 129757137633420) (lf 129757137633420)) (node (lf 15906676909) (lf 7305658340891777351716) (lf 15906676909) (lf 15906676909)) (lf 3424627))) (node (node (node (lf 9740205138888510980100) (lf 900814492534374444) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 62125695639569) (lf 8043645201829859950636) (lf 62125695639569) (lf 62125695639569)) (node (lf 9076798001593970114710) (lf 6494001586253917896712) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1117028512710705334) (lf 999907981276201030) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 117108525670547) (lf 1035944469373550603) (lf 117108525670547) (lf 117108525670547)) (node (lf 1153027619828400288) (lf 8043744286519220420662) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 122610177982622) (lf 747674509326467084) (lf 122610177982622) (lf 122610177982622)) (lf 3227927)) (node (node (lf 10805813389) (lf 8855211860285916020764) (lf 10805813389) (lf 10805813389)) (node (lf 48933166964805) (lf 8486466154184659615816) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266394310) (lf 7453376400973216923670) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375445)) (node (node (lf 88859811120685952352403462) (lf 1116987273641295912) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040845519) (lf 9150621013826612281444) (lf 16040845519) (lf 16040845519)) (node (lf 132507192090855) (lf 8191246171619522560036) (lf 132507192090855) (lf 132507192090855)) (lf 3506557)))) (node (node (node (node (lf 548899) (lf 864776899422322716) (lf 548899) (lf 548899)) (node (lf 1433763) (lf 981894675969933352) (lf 1433763) (lf 1433763)) (node (lf 14430134419) (lf 5903588682303826657288) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363561) (lf 7305793449980110340134) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1187975) (lf 1026920777309929479) (lf 1187975) (lf 1187975)) (node (lf 12349374612) (lf 9150539918246993887276) (lf 12349374612) (lf 12349374612)) (node (lf 16711885013) (lf 909828288926007304) (lf 16711885013) (lf 16711885013)) (node (lf 1711431637323710524) (lf 1044953873959813188) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 7896026205551422750854) (lf 1053962166686400523) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11953940559313576148996) (lf 7822320312737077985344) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15504023779) (lf 7305586274501646270484) (lf 15504023779) (lf 15504023779)) (lf 3375401)) (node (node (lf 1318945) (lf 9150449837458353291292) (lf 1318945) (lf 1318945)) (node (lf 1044953874296258756) (lf 8486466160781729382484) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1117024664621465800) (lf 747685504442744864) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3514795))) (node (node (node (lf 4630585349) (lf 94560953106443) (lf 4630585349) (lf 4630585349)) (node (lf 15906218149) (lf 1117010363385823272) (lf 15906218149) (lf 15906218149)) (node (lf 972894631594852500) (lf 1044916486537379848) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 811091) (lf 1071984265803972646) (lf 811091) (lf 811091))) (node (node (lf 3288473609) (lf 981890277923356679) (lf 3288473609) (lf 3288473609)) (node (lf 136902151184567) (lf 8855473077860397006892) (lf 136902151184567) (lf 136902151184567)) (node (lf 761947) (lf 8191246156226359771144) (lf 761947) (lf 761947)) (lf 3285391)) (node (node (lf 14563942537) (lf 1117019160485757030) (lf 14563942537) (lf 14563942537)) (node (lf 8412670170696942895236) (lf 8412679173491640680512) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108474425541) (lf 891794095449096212) (lf 128108474425541) (lf 128108474425541)) (lf 3309887)) (node (node (lf 15235063971) (lf 8486466129995403804700) (lf 15235063971) (lf 15235063971)) (node (lf 14832722117) (lf 8855491114249139077204) (lf 14832722117) (lf 14832722117)) (node (lf 7584194661) (lf 891800692518862880) (lf 7584194661) (lf 7584194661)) (lf 3506539))) (node (node (node (lf 73735) (lf 126450682626059) (lf 73735) (lf 73735)) (node (lf 1958063) (lf 7379517379178834346028) (lf 1958063) (lf 1958063)) (node (lf 122610110881943) (lf 7231844327605877866504) (lf 122610110881943) (lf 122610110881943)) (node (lf 974951) (lf 127555160637488) (lf 974951) (lf 974951))) (node (node (lf 14161191059) (lf 981894678989979720) (lf 14161191059) (lf 14161191059)) (node (lf 4362575921) (lf 8043681236124437119030) (lf 4362575921) (lf 4362575921)) (node (lf 778327) (lf 1071984263790706696) (lf 778327) (lf 778327)) (lf 3162383)) (node (node (lf 119857371906194) (lf 1053928081825529884) (lf 119857371906194) (lf 119857371906194)) (node (lf 118211393167559) (lf 9150620994035402981440) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108608643271) (lf 747680006884605974) (lf 128108608643271) (lf 128108608643271)) (lf 3408201)) (node (node (lf 15369281669) (lf 9150638988642703196188) (lf 15369281669) (lf 15369281669)) (node (lf 7449747535) (lf 8486529214475047567450) (lf 7449747535) (lf 7449747535)) (node (lf 7584211051) (lf 828759099465662500) (lf 7584211051) (lf 7584211051)) (lf 3424633))) (node (node (node (lf 106507) (lf 981879282806915083) (lf 106507) (lf 106507)) (node (lf 132503030849709) (lf 8855301941074556616748) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426882133) (lf 7453232278088559411208) (lf 66526426882133) (lf 66526426882133)) (node (lf 1693419988264583256) (lf 122058139484240) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14295408773) (lf 1117009263874179079) (lf 14295408773) (lf 14295408773)) (node (lf 6644359235) (lf 8855401025763917086774) (lf 6644359235) (lf 6644359235)) (node (lf 6376071201) (lf 891813890684928012) (lf 6376071201) (lf 6376071201)) (lf 3375389)) (node (node (lf 88521223348365) (lf 7822239228152575868956) (lf 88521223348365) (lf 88521223348365)) (node (lf 48933166964745) (lf 8412697192288196706376) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266164902) (lf 1044943975268007958) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490133)) (node (node (lf 1035927981061849222) (lf 981884780365135912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436416017) (lf 8855491124144743727206) (lf 5436416017) (lf 5436416017)) (node (lf 131407411994831) (lf 1071984265669754916) (lf 131407411994831) (lf 131407411994831)) (lf 3408255))))) (node (node (node (node (node (lf 90117) (lf 9060024331) (lf 90117) (lf 90117)) (node (lf 26940786663433) (lf 900825483422728232) (lf 26940786663433) (lf 26940786663433)) (node (lf 6107603027) (lf 792723702222815268) (lf 6107603027) (lf 6107603027)) (node (lf 1080995317913600174) (lf 8191147093527231856678) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 9887652990688889487364) (lf 1080958477629521964) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 864788446912544912) (lf 8412616112101741101100) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8120901717) (lf 8781397851398063046664) (lf 8120901717) (lf 8120901717)) (node (lf 141303956185273) (lf 1071975470918910040) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14295408773) (lf 1026938369496236043) (lf 14295408773) (lf 14295408773)) (node (lf 13624729795) (lf 8855419040162426601526) (lf 13624729795) (lf 13624729795)) (node (lf 1585318752055590944) (lf 882782498147827724) (lf 1585318752055590944) (lf 1585318752055590944)) (lf 3522845)) (node (node (lf 270367) (lf 8633895967397272535068) (lf 270367) (lf 270367)) (node (lf 12101460473106039095364) (lf 8634103157169387765832) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 136905372803303) (lf 8191327228716233981974) (lf 136905372803303) (lf 136905372803303)) (lf 3359067))) (node (node (node (lf 1597573) (lf 963856091224653852) (lf 1597573) (lf 1597573)) (node (lf 33538393350181) (lf 1117002666804314152) (lf 33538393350181) (lf 33538393350181)) (node (lf 46734814781461) (lf 630578719991365640) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153054011731837160) (lf 8191246172719034187814) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1433735) (lf 1080963975187660854) (lf 1433735) (lf 1433735)) (node (lf 3691307031) (lf 9150548925446248644652) (lf 3691307031) (lf 3691307031)) (node (lf 1558297154291458130) (lf 1071957875511640072) (lf 1558297154291458130) (lf 1558297154291458130)) (node (lf 909407) (lf 1044953874094030918) (lf 909407) (lf 909407))) (node (node (lf 12416458903) (lf 1035953267681312868) (lf 12416458903) (lf 12416458903)) (node (lf 15369543875) (lf 8633977051981774651456) (lf 15369543875) (lf 15369543875)) (node (lf 15504007363) (lf 720657309608706068) (lf 15504007363) (lf 15504007363)) (lf 3391789)) (node (node (lf 4362346525) (lf 8855337961075482624028) (lf 4362346525) (lf 4362346525)) (node (lf 1663051) (lf 8486484175180238897236) (lf 1663051) (lf 1663051)) (node (lf 1630363545496281186) (lf 792721500716531744) (lf 1630363545496281186) (lf 1630363545496281186)) (lf 3457381))) (node (node (node (lf 9463472261) (lf 109955994943495) (lf 9463472261) (lf 9463472261)) (node (lf 1062946280693858444) (lf 1117012562409111592) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232775720983) (lf 7305586267904576503816) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023635) (lf 127555698294832) (lf 2023635) (lf 2023635))) (node (node (lf 9731940489) (lf 1035933476472012864) (lf 9731940489) (lf 9731940489)) (node (lf 16711688377) (lf 7379562420672666271798) (lf 16711688377) (lf 16711688377)) (node (lf 6241820701) (lf 1044946173351772168) (lf 6241820701) (lf 6241820701)) (lf 3514795)) (node (node (lf 972878684649324680) (lf 1117021358502264843) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 56630151028807) (lf 8412697187890150195264) (lf 56630151028807) (lf 56630151028807)) (node (lf 1062977070778040516) (lf 972858889278717972) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3506497)) (node (node (lf 55528088969251) (lf 8634058096983858167836) (lf 55528088969251) (lf 55528088969251)) (node (lf 14832672909) (lf 8634058128869695373398) (lf 14832672909) (lf 14832672909)) (node (lf 15906726117) (lf 972865486348484640) (lf 15906726117) (lf 15906726117)) (lf 3375473))) (node (node (node (lf 1237127) (lf 136347495235591) (lf 1237127) (lf 1237127)) (node (lf 62125695688745) (lf 8486322023603420708908) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804653068487) (lf 8191075019440519381000) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986667575) (lf 1071984266475061296) (lf 7986667575) (lf 7986667575))) (node (node (lf 46731190509573) (lf 1035937872303685643) (lf 46731190509573) (lf 46731190509573)) (node (lf 141300197695665) (lf 9150485880549023481910) (lf 141300197695665) (lf 141300197695665)) (node (lf 6376087631) (lf 828750301761896460) (lf 6376087631) (lf 6376087631)) (lf 3326223)) (node (node (lf 51129505521677) (lf 7379472334386467536924) (lf 51129505521677) (lf 51129505521677)) (node (lf 7896134315035445444742) (lf 8043735289215570313288) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805324288199) (lf 891813891356016662) (lf 135805324288199) (lf 135805324288199)) (lf 3244363)) (node (node (lf 56628003282983) (lf 954857684640038952) (lf 56628003282983) (lf 56628003282983)) (node (lf 7449731143) (lf 8855473103149164445786) (lf 7449731143) (lf 7449731143)) (node (lf 7584210991) (lf 891813892295540772) (lf 7584210991) (lf 7584210991)) (lf 3187075)))) (node (node (node (node (lf 286727) (lf 117656804573195) (lf 286727) (lf 286727)) (node (lf 1333091880732508168) (lf 1026926274868150312) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 5839151123) (lf 891809491094913072) (lf 5839151123) (lf 5839151123)) (node (lf 62129856946257) (lf 891813892429758502) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10537246853) (lf 1116987273641295883) (lf 10537246853) (lf 10537246853)) (node (lf 1080969475564880016) (lf 9150485875051465343020) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 136903762043093) (lf 792708306576998408) (lf 136903762043093) (lf 136903762043093)) (node (lf 1153058410315055288) (lf 891820483728162884) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10256777031044682629126) (lf 1080981567373705302) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 15235375299) (lf 8855464076158700388406) (lf 15235375299) (lf 15235375299)) (node (lf 6913040483) (lf 8191246158425383026700) (lf 6913040483) (lf 6913040483)) (lf 3391779)) (node (node (lf 778271) (lf 7822284264148849655836) (lf 778271) (lf 778271)) (node (lf 128106595147973) (lf 8855473093253559795784) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789388489) (lf 6125057710773940551712) (lf 132506789388489) (lf 132506789388489)) (lf 3490139))) (node (node (node (lf 1335443) (lf 1035913685262712860) (lf 1335443) (lf 1335443)) (node (lf 11068532859376786243596) (lf 1035944469373550632) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 119311307530437) (lf 5903624711100845686792) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153054011731804336) (lf 999890383050244134) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1695919) (lf 900825487650652224) (lf 1695919) (lf 1695919)) (node (lf 135252279746710) (lf 8855419034664868462636) (lf 135252279746710) (lf 135252279746710)) (node (lf 14967087323) (lf 7969876220142187741192) (lf 14967087323) (lf 14967087323)) (node (lf 17248952513) (lf 127556905467978) (lf 17248952513) (lf 17248952513))) (node (node (lf 14564139159) (lf 1080989263955099748) (lf 14564139159) (lf 14564139159)) (node (lf 13490495621) (lf 8043735284817523802176) (lf 13490495621) (lf 13490495621)) (node (lf 1876069) (lf 747678907372978196) (lf 1876069) (lf 1876069)) (lf 3522861)) (node (node (lf 12953329821) (lf 8412670146501176623132) (lf 12953329821) (lf 12953329821)) (node (lf 15772278987) (lf 8486529211176512684116) (lf 15772278987) (lf 15772278987)) (node (lf 16040943843) (lf 101165807829024) (lf 16040943843) (lf 16040943843)) (lf 3408231))) (node (node (node (lf 10000375941) (lf 116553870016523) (lf 10000375941) (lf 10000375941)) (node (lf 385063) (lf 1117018059967332392) (lf 385063) (lf 385063)) (node (lf 103367511432038939215151126) (lf 8191029983444245594120) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958565) (lf 7969876242132420296752) (lf 958565) (lf 958565))) (node (node (lf 11879456905) (lf 1053947873035026443) (lf 11879456905) (lf 11879456905)) (node (lf 532535) (lf 8412580088802280210486) (lf 532535) (lf 532535)) (node (lf 1810645) (lf 127552476282888) (lf 1810645) (lf 1810645)) (lf 3260681)) (node (node (lf 1302685) (lf 819740897712603164) (lf 1302685) (lf 1302685)) (node (lf 98530627489893313900199942) (lf 9150566950839874437184) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 828750302432985110) (lf 1892455) (lf 1892455)) (lf 3227973)) (node (node (lf 10773348923200854310916) (lf 8634103132980131954716) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129755929673868) (lf 8634103164865969160278) (lf 129755929673868) (lf 129755929673868)) (node (lf 1974509) (lf 8781623044573571514400) (lf 1974509) (lf 1974509)) (lf 3482023))) (node (node (node (lf 40134925950981) (lf 819749693805658123) (lf 40134925950981) (lf 40134925950981)) (node (lf 62126769446957) (lf 7379562415175108132908) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798002144061571222) (lf 7305649318299359805448) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 127556503666756) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220755) (lf 1026937272333533268) (lf 1220755) (lf 1220755)) (node (lf 140750441873584) (lf 8486457137089800208438) (lf 140750441873584) (lf 140750441873584)) (node (lf 122610245099679) (lf 738667310071709708) (lf 122610245099679) (lf 122610245099679)) (lf 3277077)) (node (node (lf 10478164998020038557708) (lf 8412490002516081475612) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 8486466157489704943750) (lf 9150539933640156676168) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 127008828350631) (lf 127555698081814) (lf 127008828350631) (lf 127008828350631)) (lf 3211601)) (node (node (lf 56628540203047) (lf 1035922479140667432) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040714443) (lf 9150666044325327929434) (lf 16040714443) (lf 16040714443)) (node (lf 7449927759) (lf 7453376408669798318116) (lf 7449927759) (lf 7449927759)) (lf 3416479)))) (node (node (node (node (lf 548875) (lf 774704900767711243) (lf 548875) (lf 548875)) (node (lf 1417379) (lf 1116998268757737512) (lf 1417379) (lf 1417379)) (node (lf 14295916691) (lf 118759604789336) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792662171696) (lf 999900283486847014) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 385055) (lf 963870384875814966) (lf 385055) (lf 385055)) (node (lf 1507476) (lf 8486457131592242069548) (lf 1507476) (lf 1507476)) (node (lf 16711885015) (lf 8781442887394336833544) (lf 16711885015) (lf 16711885015)) (node (lf 893021) (lf 7969903274725300846660) (lf 893021) (lf 893021))) (node (node (lf 14429708439) (lf 1026940568519524363) (lf 14429708439) (lf 14429708439)) (node (lf 55531042054213) (lf 8855491097756464660534) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181492323) (lf 999876089399083020) (lf 7181492323) (lf 7181492323)) (lf 3211559)) (node (node (lf 1302679) (lf 8486367050803601473564) (lf 1302679) (lf 1302679)) (node (lf 128107668906181) (lf 9150666034429723279432) (lf 128107668906181) (lf 128107668906181)) (node (lf 1117024664621465828) (lf 6494001599448057430048) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3408225))) (node (node (node (lf 872488965) (lf 1116978478555529244) (lf 872488965) (lf 872488965)) (node (lf 11879686309) (lf 1026938369496236072) (lf 11879686309) (lf 11879686309)) (node (lf 121510330671253) (lf 666607517010395144) (lf 121510330671253) (lf 121510330671253)) (node (lf 958547) (lf 1044953871946547238) (lf 958547) (lf 958547))) (node (node (lf 2214731789) (lf 954868679756480523) (lf 2214731789) (lf 2214731789)) (node (lf 1515703) (lf 8855464070661142249516) (lf 1515703) (lf 1515703)) (node (lf 14698569931) (lf 7453376393276635529224) (lf 14698569931) (lf 14698569931)) (node (lf 3227907) (lf 1044957173836922968) (lf 3227907) (lf 3227907))) (node (node (lf 12416360585) (lf 1053968763756265483) (lf 12416360585) (lf 12416360585)) (node (lf 14295801989) (lf 8855392024062220468288) (lf 14295801989) (lf 14295801989)) (node (lf 13134604253569890156580) (lf 101165002522644) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3359031)) (node (node (lf 10699552943005363372067) (lf 9150539909450900865052) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 129206509461699) (lf 8634112170965712289876) (lf 129206509461699) (lf 129206509461699)) (node (lf 7584194667) (lf 1071957877122252832) (lf 7584194667) (lf 7584194667)) (lf 3391851))) (node (node (node (lf 13221666949) (lf 125353386082344) (lf 13221666949) (lf 13221666949)) (node (lf 11879702695) (lf 1117021358502264872) (lf 11879702695) (lf 11879702695)) (node (lf 119311441748167) (lf 6125039683181291503624) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147495) (lf 8191246178216592326704) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422740499) (lf 1116998268757737483) (lf 3422740499) (lf 3422740499)) (node (lf 450591) (lf 9150449851752004452406) (lf 450591) (lf 450591)) (node (lf 6376087639) (lf 8781623031379431981064) (lf 6376087639) (lf 6376087639)) (lf 3195149)) (node (node (lf 1302675) (lf 981870486713860124) (lf 1302675) (lf 1302675)) (node (lf 113812943986883) (lf 9150611986836148224064) (lf 113812943986883) (lf 113812943986883)) (node (lf 13208400238163494748198) (lf 7969732112650693017622) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3260743)) (node (node (lf 11611185285) (lf 8855473069064303984668) (lf 11611185285) (lf 11611185285)) (node (lf 5436465227) (lf 8855473100950141190230) (lf 5436465227) (lf 5436465227)) (node (lf 1941677) (lf 747687703466000420) (lf 1941677) (lf 1941677)) (lf 3252619))) (node (node (node (lf 79791760605864921497911300) (lf 954857688062918700) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 91880723694654925561987088) (lf 8412580083304722071596) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1777753) (lf 828753600028393480) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 127556637884486) (lf 2039929) (lf 2039929))) (node (node (lf 1286293) (lf 1053958868151468043) (lf 1286293) (lf 1286293)) (node (lf 4765294659) (lf 8412679167994082541622) (lf 4765294659) (lf 4765294659)) (node (lf 122610177917086) (lf 7305703363693911605260) (lf 122610177917086) (lf 122610177917086)) (lf 3277079)) (node (node (lf 10537312397) (lf 9150359765465805717532) (lf 10537312397) (lf 10537312397)) (node (lf 40136939708425) (lf 8634040106774604464200) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266394278) (lf 891795194960723990) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391829)) (node (node (lf 127005875298467) (lf 864791188308672552) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465225) (lf 8855491123045232099428) (lf 5436465225) (lf 5436465225)) (node (lf 132507192090831) (lf 1044943976207532068) (lf 132507192090831) (lf 132507192090831)) (lf 3539325)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864776894657298443) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1925295) (lf 1026930672914726952) (lf 1925295) (lf 1925295)) (node (lf 14698569923) (lf 6124949611188743929864) (lf 14698569923) (lf 14698569923)) (node (lf 132507192074417) (lf 882796791798988838) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1302673) (lf 1026920777309929483) (lf 1302673) (lf 1302673)) (node (lf 1499191) (lf 8043744281021662281772) (lf 1499191) (lf 1499191)) (node (lf 16711885001) (lf 101164197216264) (lf 16711885001) (lf 16711885001)) (node (lf 2105581) (lf 7969903275824812474438) (lf 2105581) (lf 2105581))) (node (node (lf 10805764245) (lf 1080983766396960858) (lf 10805764245) (lf 10805764245)) (node (lf 11953940565910645915652) (lf 7896107289032050409536) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772459235) (lf 675621313334919188) (lf 15772459235) (lf 15772459235)) (lf 3408169)) (node (node (lf 35736342749213) (lf 7822320292945868685340) (lf 35736342749213) (lf 35736342749213)) (node (lf 972888033719779464) (lf 8634040113371674230868) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1117024664621449416) (lf 1044926383752790048) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3539297))) (node (node (node (lf 1409392645) (lf 100064618266664) (lf 1409392645) (lf 1409392645)) (node (lf 15906218125) (lf 1026940568519524392) (lf 15906218125) (lf 15906218125)) (node (lf 990909030104334484) (lf 5903633718300100444168) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 811059) (lf 891813893100847152) (lf 811059) (lf 811059))) (node (node (lf 5435957257) (lf 981890280943468608) (lf 5435957257) (lf 5435957257)) (node (lf 16711622839) (lf 9150620983040286703660) (lf 16711622839) (lf 16711622839)) (node (lf 6241869909) (lf 1044943974328483848) (lf 6241869909) (lf 6241869909)) (lf 3318163)) (node (node (lf 14564139169) (lf 1117019159478976523) (lf 14564139169) (lf 14564139169)) (node (lf 1630279) (lf 8486466149786613104704) (lf 1630279) (lf 1630279)) (node (lf 128108474425509) (lf 7969885233938512265236) (lf 128108474425509) (lf 128108474425509)) (lf 3350935)) (node (node (lf 1368227) (lf 8634040082585348653084) (lf 1368227) (lf 1368227)) (node (lf 15906463941) (lf 9150639019429028773972) (lf 15906463941) (lf 15906463941)) (node (lf 7584194605) (lf 7969885240535582031904) (lf 7584194605) (lf 7584194605)) (lf 3539307))) (node (node (node (lf 188423) (lf 128649974317067) (lf 188423) (lf 188423)) (node (lf 16040452263) (lf 7822239236948668891180) (lf 16040452263) (lf 16040452263)) (node (lf 135804250415303) (lf 7305631303900850290696) (lf 135804250415303) (lf 135804250415303)) (node (lf 974935) (lf 8191327243009885143088) (lf 974935) (lf 974935))) (node (node (lf 1237139) (lf 1026930672914726919) (lf 1237139) (lf 1237139)) (node (lf 4362575905) (lf 8412616117599299239990) (lf 4362575905) (lf 4362575905)) (node (lf 6376054815) (lf 666609716033650700) (lf 6376054815) (lf 6376054815)) (lf 3211535)) (node (node (lf 1286173) (lf 1080949679992406044) (lf 1286173) (lf 1286173)) (node (lf 127008023060679) (lf 8855491103254022799424) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608643239) (lf 1044926383081701398) (lf 128108608643239) (lf 128108608643239)) (lf 3457353)) (node (node (lf 1026915284114751620) (lf 9150666010240467468316) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302214727) (lf 8634103167064992415834) (lf 5302214727) (lf 5302214727)) (node (lf 62129856929839) (lf 7305703376888051138596) (lf 62129856929839) (lf 62129856929839)) (lf 3449251))) (node (node (node (lf 614411) (lf 1026915279751708683) (lf 614411) (lf 614411)) (node (lf 132504104607919) (lf 9150449846254446313516) (lf 132504104607919) (lf 132504104607919)) (node (lf 5973401673) (lf 747672310303211528) (lf 5973401673) (lf 5973401673)) (node (lf 206716307144792) (lf 15570763856) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1745045) (lf 1117009264881107028) (lf 1745045) (lf 1745045)) (node (lf 13356277955) (lf 9150548930943806783542) (lf 13356277955) (lf 13356277955)) (node (lf 6376005665) (lf 909828289194442764) (lf 6376005665) (lf 6376005665)) (lf 3391773)) (node (node (lf 121506572181645) (lf 7896026204447548293148) (lf 121506572181645) (lf 121506572181645)) (node (lf 48933703852101) (lf 8634058121173113978952) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076870067985174806694) (lf 909809593470238742) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359063)) (node (node (lf 1035927981531652230) (lf 1026920777309929512) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7583965201) (lf 9150639029324633423974) (lf 7583965201) (lf 7583965201)) (node (lf 131407411994799) (lf 828759099599880230) (lf 131407411994799) (lf 131407411994799)) (lf 3441023))))) (node (node (node (node (node (lf 155653) (lf 100064618266635) (lf 155653) (lf 155653)) (node (lf 26940786647049) (lf 954868679756480552) (lf 26940786647049) (lf 26940786647049)) (node (lf 5704933443) (lf 792724801734443046) (lf 5704933443) (lf 5704933443)) (node (lf 1080995317645164718) (lf 1044931881713664038) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 9731940485) (lf 1080958476085461003) (lf 9731940485) (lf 9731940485)) (node (lf 1080969475564880044) (lf 8486403088396713525292) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 66526426865737) (lf 828759097586614280) (lf 66526426865737) (lf 66526426865737)) (node (lf 136904835801273) (lf 127558248497246) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1237015) (lf 1035945571099918422) (lf 1237015) (lf 1237015)) (node (lf 14161600707) (lf 9150566945342316298294) (lf 14161600707) (lf 14161600707)) (node (lf 1585318751787155488) (lf 7969876222341210996748) (lf 1585318751787155488) (lf 1585318751787155488)) (lf 3178785)) (node (node (lf 6375612447) (lf 8855256896282189807644) (lf 6375612447) (lf 6375612447)) (node (lf 12101460469257547055112) (lf 8855464086054305038408) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 132506789404873) (lf 1044953870872805398) (lf 132506789404873) (lf 132506789404873)) (lf 3391835))) (node (node (node (lf 1204359) (lf 963856087935844363) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 963886874261880872) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726248130400632900) (lf 7969624018563054534664) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445818464107210014896) (lf 1044943976341749798) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1695879) (lf 1080963973643681803) (lf 1695879) (lf 1695879)) (node (lf 11437512780695877238806) (lf 8412697176895033917484) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558297154291458122) (lf 7305793433487435923464) (lf 1558297154291458122) (lf 1558297154291458122)) (node (lf 210014640652382) (lf 8781623065464292442182) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14563942551) (lf 1035953265466703883) (lf 14563942551) (lf 14563942551)) (node (lf 125908377182403) (lf 8855337980866691924032) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007331) (lf 7305649324896429572116) (lf 15504007331) (lf 15504007331)) (lf 3440941)) (node (node (lf 4362346513) (lf 9150485866255372320796) (lf 4362346513) (lf 4362346513)) (node (lf 12175256455500754599946) (lf 8634058127770183745620) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1630363545496281162) (lf 1044931881311010848) (lf 1630363545496281162) (lf 1630363545496281162)) (lf 3506533))) (node (node (node (lf 10000343173) (lf 109960223064104) (lf 10000343173) (lf 10000343173)) (node (lf 3288719399) (lf 1035953265466703912) (lf 3288719399) (lf 3288719399)) (node (lf 48934106488855) (lf 7453160220494521352200) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859795) (lf 1071957878195994672) (lf 1859795) (lf 1859795))) (node (node (lf 10805715085) (lf 1035933474257109003) (lf 10805715085) (lf 10805715085)) (node (lf 4362575917) (lf 7822284278442500816950) (lf 4362575917) (lf 4362575917)) (node (lf 14832853205) (lf 8781559980984648679432) (lf 14832853205) (lf 14832853205)) (lf 3178761)) (node (node (lf 972878685320429704) (lf 1117024658043895920) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 56630687899719) (lf 8486484164185122619456) (lf 56630687899719) (lf 56630687899719)) (node (lf 1062977070778040484) (lf 127553281589268) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3522881)) (node (node (lf 55528357437477) (lf 8855419025868775440412) (lf 55528357437477) (lf 55528357437477)) (node (lf 15906414733) (lf 8855419057754612645974) (lf 15906414733) (lf 15906414733)) (node (lf 1941739) (lf 127554086895648) (lf 1941739) (lf 1941739)) (lf 3408241))) (node (node (node (lf 1368199) (lf 136348502523944) (lf 1368199) (lf 1368199)) (node (lf 35737416605737) (lf 8633895976193365557292) (lf 35737416605737) (lf 35737416605737)) (node (lf 135804653068439) (lf 1044923083607244808) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130791) (lf 891820490707484740) (lf 16712130791) (lf 16712130791))) (node (node (lf 1243008891726479364) (lf 1080973870792310856) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 141300197695649) (lf 7896161326730020814902) (lf 141300197695649) (lf 141300197695649)) (node (lf 6376087583) (lf 7305631306099873546252) (lf 6376087583) (lf 6376087583)) (lf 3178773)) (node (node (lf 10478164982626875768844) (lf 7822194192156302082076) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 8486430125394151096454) (lf 8412670170690432434248) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805324288167) (lf 101165136740374) (lf 135805324288167) (lf 135805324288167)) (lf 3293515)) (node (node (lf 56628540153895) (lf 963864884028997672) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449862223) (lf 9150621008329054142554) (lf 7449862223) (lf 7449862223)) (node (lf 7449960551) (lf 101166076264484) (lf 7449960551) (lf 7449960551)) (lf 3219847)))) (node (node (node (node (lf 548871) (lf 126452897726475) (lf 548871) (lf 548871)) (node (lf 1333091880732491784) (lf 1035933474257109032) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14430150867) (lf 972874284387729456) (lf 14430150867) (lf 14430150867)) (node (lf 62129856716849) (lf 909828290939273254) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11610988677) (lf 864791193073483830) (lf 11610988677) (lf 11610988677)) (node (lf 1080969475564863632) (lf 7896161321232462676012) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14564384981) (lf 7969786148149640167432) (lf 14564384981) (lf 14564384981)) (node (lf 1121531562716496056) (lf 7969885260326791331908) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10256777044239291965446) (lf 1080981565829988363) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8338874188302428700867) (lf 9150611981338590085174) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181475939) (lf 1044943974596919308) (lf 7181475939) (lf 7181475939)) (lf 3195173)) (node (node (lf 1319071) (lf 7896071240443822080028) (lf 1319071) (lf 1319071)) (node (lf 110514274869385) (lf 9150620998433449492552) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835899593) (lf 6493992592248802672672) (lf 136904835899593) (lf 136904835899593)) (lf 3539291))) (node (node (node (lf 1597587) (lf 1035913683047514123) (lf 1597587) (lf 1597587)) (node (lf 11068532865974057410572) (lf 1080980466318344232) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 117112149942421) (lf 828743704423596040) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153054011597586608) (lf 127554489548838) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 927837191354318982) (lf 900825483422728203) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1107986675685179542) (lf 9150566939844758159404) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14832853195) (lf 8191237149027105013768) (lf 14832853195) (lf 14832853195)) (node (lf 141303889133760) (lf 8191327257303536304202) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 10805747849) (lf 1080989262411497483) (lf 10805747849) (lf 10805747849)) (node (lf 125908377215173) (lf 8412670166292385923136) (lf 125908377215173) (lf 125908377215173)) (node (lf 59930162520133) (lf 1044926382947483668) (lf 59930162520133) (lf 59930162520133)) (lf 3178801)) (node (node (lf 12953329809) (lf 8486457122796149047324) (lf 12953329809) (lf 12953329809)) (node (lf 14698504387) (lf 8634103163766457532500) (lf 14698504387) (lf 14698504387)) (node (lf 16040943819) (lf 972878685319921696) (lf 16040943819) (lf 16040943819)) (lf 3424615))) (node (node (node (lf 11074117765) (lf 117656804573224) (lf 11074117765) (lf 11074117765)) (node (lf 7449468967) (lf 1053968763756265512) (lf 7449468967) (lf 7449468967)) (node (lf 103367511405016791359471638) (lf 1044917586049024008) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 958549) (lf 7453376415266868084784) (lf 958549) (lf 958549))) (node (node (lf 11879587985) (lf 1080969472745799744) (lf 11879587985) (lf 11879587985)) (node (lf 532527) (lf 8486367065097252634678) (lf 532527) (lf 532527)) (node (lf 14832803997) (lf 1071931485487497224) (lf 14832803997) (lf 14832803997)) (lf 3293449)) (node (node (lf 1286291) (lf 864776894657396764) (lf 1286291) (lf 1286291)) (node (lf 98531217785703672605851654) (lf 8486529200181396406336) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808136231) (lf 7305631311597431685142) (lf 61029808136231) (lf 61029808136231)) (lf 3162439)) (node (node (lf 11611185315) (lf 8855464061865049227292) (lf 11611185315) (lf 11611185315)) (node (lf 129757137682572) (lf 8855464093750886432854) (lf 129757137682572) (lf 129757137682572)) (node (lf 16175177901) (lf 1044957170078826528) (lf 16175177901) (lf 16175177901)) (lf 3359091))) (node (node (node (lf 40134926016521) (lf 864785695515344940) (lf 40134926016521) (lf 40134926016521)) (node (lf 62125695672337) (lf 7822284272944942678060) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076770979996205891734) (lf 7969732104954111623176) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781943) (lf 108863999836230) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408787) (lf 1026937269984591883) (lf 14295408787) (lf 14295408787)) (node (lf 140750441873568) (lf 8634031089679745056822) (lf 140750441873568) (lf 140750441873568)) (node (lf 122610177982670) (lf 828753600296828940) (lf 122610177982670) (lf 122610177982670)) (lf 3162391)) (node (node (lf 85837127663781805736230924) (lf 8486276978811053899804) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1646665) (lf 8043744296414825070664) (lf 1646665) (lf 1646665)) (node (lf 135805726941383) (lf 7305793441184017317910) (lf 135805726941383) (lf 135805726941383)) (lf 3244369)) (node (node (lf 88858040197222780681601030) (lf 1053936877918584872) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14966972615) (lf 8634112179761805312100) (lf 14966972615) (lf 14966972615)) (node (lf 7449927727) (lf 891802891542118436) (lf 7449927727) (lf 7449927727)) (lf 3441021)))) (node (node (node (node (lf 286739) (lf 819740903148535836) (lf 286739) (lf 286739)) (node (lf 15772000419) (lf 954873077803057192) (lf 15772000419) (lf 15772000419)) (node (lf 14698602707) (lf 130854232694894) (lf 14698602707) (lf 14698602707)) (node (lf 1657386792527724592) (lf 127555698212902) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 647215) (lf 981884783385329718) (lf 647215) (lf 647215)) (node (lf 12349374612) (lf 8634031084182186917932) (lf 12349374612) (lf 12349374612)) (node (lf 136903762026697) (lf 882806691161735176) (lf 136903762026697) (lf 136903762026697)) (node (lf 892989) (lf 972885277557784644) (lf 892989) (lf 892989))) (node (node (lf 14429905047) (lf 1035947767908483083) (lf 14429905047) (lf 14429905047)) (node (lf 55531042021381) (lf 9150639002936354357302) (lf 55531042021381) (lf 55531042021381)) (node (lf 6913024067) (lf 127552744718348) (lf 6913024067) (lf 6913024067)) (lf 3227943)) (node (node (lf 1826975) (lf 8633941003393546321948) (lf 1826975) (lf 1826975)) (node (lf 119310502109321) (lf 8043744303011894837332) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080992019110461640) (lf 828753601639006240) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3440993))) (node (node (node (lf 1409359877) (lf 1116978477548142603) (lf 1409359877) (lf 1409359877)) (node (lf 11879686285) (lf 1035945568885194792) (lf 11879686285) (lf 11879686285)) (node (lf 990910679573217476) (lf 7969660047360073564168) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 974947) (lf 8781623047872106397734) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 963875882433953856) (lf 5435957261) (lf 5435957261)) (node (lf 16711622839) (lf 9150611975841031946284) (lf 16711622839) (lf 16711622839)) (node (lf 999920078253867210) (lf 891787498379329544) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3252619) (lf 1071984269159415896) (lf 3252619) (lf 3252619))) (node (node (lf 14563844233) (lf 1080990363466727526) (lf 14563844233) (lf 14563844233)) (node (lf 15369543813) (lf 9150539929242110165056) (lf 15369543813) (lf 15369543813)) (node (lf 107598678076771388835266596) (lf 7305793440084505690132) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244351)) (node (node (lf 11208532131) (lf 8043744272225569259548) (lf 11208532131) (lf 11208532131)) (node (lf 129207314768067) (lf 8855473099850629562452) (lf 129207314768067) (lf 129207314768067)) (node (lf 7315742821) (lf 7305793446681575456800) (lf 7315742821) (lf 7315742821)) (lf 3441003))) (node (node (node (lf 13221798021) (lf 125351036780555) (lf 13221798021) (lf 13221798021)) (node (lf 16040468655) (lf 1117024657037197352) (lf 16040468655) (lf 16040468655)) (node (lf 122610110881991) (lf 6493974564656153624584) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147479) (lf 909823887121399856) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 954873081225707592) (lf 10134659219) (lf 10134659219)) (node (lf 1432179869500162078) (lf 7822320307239519846454) (lf 1432179869500162078) (lf 1432179869500162078)) (node (lf 778331) (lf 1044957168468213768) (lf 778331) (lf 778331)) (lf 3244301)) (node (node (lf 1794207) (lf 1026906483658653724) (lf 1794207) (lf 1794207)) (node (lf 118210990497987) (lf 8634112159970596012096) (lf 118210990497987) (lf 118210990497987)) (node (lf 13208400242012120989734) (lf 828753600967917590) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3293511)) (node (node (lf 15369347237) (lf 9150620974244193681436) (lf 15369347237) (lf 15369347237)) (node (lf 5436465223) (lf 9150639020528540401750) (lf 5436465223) (lf 5436465223)) (node (lf 1957999) (lf 7969741127546529169444) (lf 1957999) (lf 1957999)) (lf 3375481))) (node (node (node (lf 13490069641) (lf 954857684640038923) (lf 13490069641) (lf 13490069641)) (node (lf 91882494582086001678942224) (lf 8486367059599694495788) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5973401685) (lf 7231871349203642138632) (lf 5973401685) (lf 5973401685)) (node (lf 1693419988264583256) (lf 127556906319946) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14295474325) (lf 1080980467862077524) (lf 14295474325) (lf 14295474325)) (node (lf 5033730115) (lf 8486466144289054965814) (lf 5033730115) (lf 5033730115)) (node (lf 122609909481630) (lf 792710505600253964) (lf 122609909481630) (lf 122609909481630)) (lf 3293463)) (node (node (lf 14832345237) (lf 7084369465202851627036) (lf 14832345237) (lf 14832345237)) (node (lf 48933703852103) (lf 8855401035659521736776) (lf 48933703852103) (lf 48933703852103)) (node (lf 8781695141208057757862) (lf 7969885235038023893014) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424597)) (node (node (lf 819750800901554310) (lf 900819985864507432) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7583965263) (lf 9150639028225121796196) (lf 7583965263) (lf 7583965263)) (node (lf 132507192090799) (lf 972867685371740196) (lf 132507192090799) (lf 132507192090799)) (lf 3359103)))) (node (node (node (node (lf 1106053) (lf 900805696441352220) (lf 1106053) (lf 1106053)) (node (lf 1925283) (lf 1035937872303685672) (lf 1925283) (lf 1925283)) (node (lf 14698569875) (lf 828739306377019400) (lf 14698569875) (lf 14698569875)) (node (lf 141303419363505) (lf 7453376409769309945894) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1433745) (lf 1035927978913873974) (lf 1433745) (lf 1433745)) (node (lf 3691405351) (lf 8412679162496524402732) (lf 3691405351) (lf 3691405351)) (node (lf 1117012018962530504) (lf 972878683709308936) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 2105565) (lf 972886377069412422) (lf 2105565) (lf 2105565))) (node (node (lf 10134659209) (lf 1080983764853276683) (lf 10134659209) (lf 10134659209)) (node (lf 13490495683) (lf 8043681241621995257920) (lf 13490495683) (lf 13490495683)) (node (lf 15369789635) (lf 7969669061156398088212) (lf 15369789635) (lf 15369789635)) (lf 3424553)) (node (node (lf 2214846493) (lf 7896107269240841109532) (lf 2214846493) (lf 2214846493)) (node (lf 1044945627757707400) (lf 8855401042256591503444) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1925227) (lf 8781397864592202580000) (lf 1925227) (lf 1925227)) (lf 3375461))) (node (node (node (lf 4630618117) (lf 100059182333963) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 1035947767908483112) (lf 97318390243469) (lf 97318390243469)) (node (lf 990910679573102740) (lf 6124994647185017716744) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 679987) (lf 101166881570864) (lf 679987) (lf 679987))) (node (node (lf 3288604689) (lf 981890277923356683) (lf 3288604689) (lf 3288604689)) (node (lf 1581241) (lf 8855491092258906521644) (lf 1581241) (lf 1581241)) (node (lf 6241869853) (lf 909801896888844296) (lf 6241869853) (lf 6241869853)) (lf 3326211)) (node (node (lf 14564139145) (lf 1080992562489983082) (lf 14564139145) (lf 14564139145)) (node (lf 47833655337027) (lf 8634040102376557953088) (lf 47833655337027) (lf 47833655337027)) (node (lf 125909316706469) (lf 8191246162823429537812) (lf 125909316706469) (lf 125909316706469)) (lf 3375425)) (node (node (lf 15235080355) (lf 9150548916650155622428) (lf 15235080355) (lf 15235080355)) (node (lf 13624713357) (lf 9150666041026793046100) (lf 13624713357) (lf 13624713357)) (node (lf 7315693613) (lf 8191246169420499304480) (lf 7315693613) (lf 7315693613)) (lf 3342701))) (node (node (node (lf 319495) (lf 131948911853575) (lf 319495) (lf 319495)) (node (lf 1450033) (lf 7896026213243641315372) (lf 1450033) (lf 1450033)) (node (lf 119311441649815) (lf 7453205256490795139080) (lf 119311441649815) (lf 119311441649815)) (node (lf 974903) (lf 1044953872617635888) (lf 974903) (lf 974903))) (node (node (lf 1728659) (lf 1026930675263766600) (lf 1728659) (lf 1728659)) (node (lf 4362477601) (lf 8486403093894271664182) (lf 4362477601) (lf 4362477601)) (node (lf 778319) (lf 828744804203675660) (lf 778319) (lf 778319)) (lf 3244303)) (node (node (lf 18143888187405) (lf 1116978477548240924) (lf 18143888187405) (lf 18143888187405)) (node (lf 118211393151171) (lf 9150639008433912496192) (lf 118211393151171) (lf 118211393151171)) (node (lf 135805726957799) (lf 828759098526138390) (lf 135805726957799) (lf 135805726957799)) (lf 3490121)) (node (node (lf 1368103) (lf 819749693805658152) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 8855464095949909688410) (lf 6375989323) (lf 6375989323)) (node (lf 7584211047) (lf 792723699739787300) (lf 7584211047) (lf 7584211047)) (lf 3473785))) (node (node (node (lf 1155085) (lf 1035922481355735084) (lf 1155085) (lf 1155085)) (node (lf 132504104607917) (lf 7822320301741961707564) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120901719) (lf 7969741112153366380552) (lf 8120901719) (lf 8120901719)) (node (lf 141303956300009) (lf 130854232637520) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10537312389) (lf 1117009263874179083) (lf 10537312389) (lf 10537312389)) (node (lf 13624713411) (lf 8412697182392592056374) (lf 13624713411) (lf 13624713411)) (node (lf 5973352481) (lf 101164465651724) (lf 5973352481) (lf 5973352481)) (lf 3440925)) (node (node (lf 990879889489035404) (lf 8043600157037493141532) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 44535120437257) (lf 8855419050058031251528) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404901) (lf 972859988790345750) (lf 132506789404901) (lf 132506789404901)) (lf 3408215)) (node (node (lf 8486322024707295297670) (lf 1053942375476805672) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12396716465226540187664) (lf 9150666050922397696102) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1080995317913796814) (lf 7305703377987562766374) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3473791))))) (node (node (node (node (node (lf 286725) (lf 105562176487435) (lf 286725) (lf 286725)) (node (lf 1333091880732508196) (lf 963875879145439272) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5704933395) (lf 1071947978631921702) (lf 5704933395) (lf 5704933395)) (node (lf 1076488969238724782) (lf 8781442903887011250214) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10537279629) (lf 1116987273641295879) (lf 10537279629) (lf 10537279629)) (node (lf 1080961229026328720) (lf 8633977040986658373676) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8120901705) (lf 7231916385199915925512) (lf 8120901705) (lf 8120901705)) (node (lf 1153058410315186392) (lf 1071978769453793374) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 47830836371475) (lf 1035945568885194763) (lf 47830836371475) (lf 47830836371475)) (node (lf 15235342531) (lf 8486529194683838267446) (lf 15235342531) (lf 15235342531)) (node (lf 1585317652275527712) (lf 891789697402585100) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 3211553)) (node (node (lf 253975) (lf 9150404801462079504412) (lf 253975) (lf 253975)) (node (lf 12101460473106039078920) (lf 9150611991234194735176) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 136904835915977) (lf 8781623039076013375510) (lf 136904835915977) (lf 136904835915977)) (lf 3440987))) (node (node (node (lf 1335431) (lf 981870486713761803) (lf 1335431) (lf 1335431)) (node (lf 11068316686594672459788) (lf 981901273039798312) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 102762974726248130400632852) (lf 8190984947447971807240) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1085498367919587504) (lf 909818389563260966) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1433759) (lf 1116992772206690358) (lf 1433759) (lf 1433759)) (node (lf 101167352037526) (lf 8486484153190006341676) (lf 101167352037526) (lf 101167352037526)) (node (lf 1558296054712647754) (lf 7453367386077380771848) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 17249018097) (lf 1044957172628963398) (lf 17249018097) (lf 17249018097))) (node (node (lf 12416376969) (lf 1053967664244621323) (lf 12416376969) (lf 12416376969)) (node (lf 14295834821) (lf 9150485886046581620800) (lf 14295834821) (lf 14295834821)) (node (lf 15772442819) (lf 738671708118220820) (lf 15772442819) (lf 15772442819)) (lf 3457325)) (node (node (lf 10625612834976808796176) (lf 7896161312436369653788) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12175328513094792527882) (lf 8855419056655101018196) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1630362445917470794) (lf 882806692772347936) (lf 1630362445917470794) (lf 1630362445917470794)) (lf 3539301))) (node (node (node (lf 11074084997) (lf 109955994943499) (lf 11074084997) (lf 11074084997)) (node (lf 401455) (lf 1053967664244621352) (lf 401455) (lf 401455)) (node (lf 52232641372183) (lf 675614716265152520) (lf 52232641372183) (lf 52232641372183)) (node (lf 16510632146) (lf 7305793455477668479024) (lf 16510632146) (lf 16510632146))) (node (node (lf 11879456909) (lf 1053947873035026439) (lf 11879456909) (lf 11879456909)) (node (lf 4362575901) (lf 7896071254737473241142) (lf 4362575901) (lf 4362575901)) (node (lf 1810651) (lf 972852292208951304) (lf 1810651) (lf 1810651)) (lf 3211529)) (node (node (lf 972878685320413320) (lf 1117024657037197323) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 56630687883331) (lf 8634058116775067467840) (lf 56630687883331) (lf 56630687883331)) (node (lf 1062975421309026468) (lf 1071938082557263892) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3547567)) (node (node (lf 88255274378863047984037892) (lf 9150566931048665137180) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129757137682628) (lf 9150566962934502342742) (lf 129757137682628) (lf 129757137682628)) (node (lf 15906726061) (lf 8191327234213792120864) (lf 15906726061) (lf 15906726061)) (lf 3441009))) (node (node (node (lf 1630343) (lf 136347495235595) (lf 1630343) (lf 1630343)) (node (lf 26941055115281) (lf 8855256905078282829868) (lf 26941055115281) (lf 26941055115281)) (node (lf 9076798002144061571270) (lf 8781370829800298774536) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130775) (lf 107764488208452) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182981046450943836164) (lf 1117002667811340360) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 141300197630113) (lf 8043735279319965663286) (lf 141300197630113) (lf 141300197630113)) (node (lf 6376054815) (lf 720652911562194956) (lf 6376054815) (lf 6376054815)) (lf 3195157)) (node (node (lf 10478164998020239958036) (lf 7895981168451274506268) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 8486466154191170060422) (lf 8634031099575349706824) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608413863) (lf 972878684648833046) (lf 128108608413863) (lf 128108608413863)) (lf 3342667)) (node (node (lf 30239724199971) (lf 981879282806915112) (lf 30239724199971) (lf 30239724199971)) (node (lf 13893198023) (lf 8855491117547673960538) (lf 13893198023) (lf 13893198023)) (node (lf 7449960527) (lf 127555698196516) (lf 7449960527) (lf 7449960527)) (lf 3375485)))) (node (node (node (node (lf 155659) (lf 131950455947275) (lf 155659) (lf 155659)) (node (lf 1433773) (lf 1053947873035026472) (lf 1433773) (lf 1433773)) (node (lf 14698586323) (lf 127555160940592) (lf 14698586323) (lf 14698586323)) (node (lf 62129722499121) (lf 101166210482214) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11611119757) (lf 900819990092513334) (lf 11611119757) (lf 11611119757)) (node (lf 12416491669) (lf 8043735273822407524396) (lf 12416491669) (lf 12416491669)) (node (lf 136903762043081) (lf 8191147077034557440008) (lf 136903762043081) (lf 136903762043081)) (node (lf 1153058409375531192) (lf 8191246189211708604484) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 12282159251) (lf 1117010364392734806) (lf 12282159251) (lf 12282159251)) (node (lf 1613893) (lf 8855473083357955145782) (lf 1613893) (lf 1613893)) (node (lf 6778806339) (lf 7969903243938975268876) (lf 6778806339) (lf 6778806339)) (lf 3227941)) (node (node (lf 10805829783) (lf 8043645193033766928412) (lf 10805829783) (lf 10805829783)) (node (lf 128107668906183) (lf 8855491107652069310536) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803273) (lf 7305649331493499338784) (lf 136905372803273) (lf 136905372803273)) (lf 3318163))) (node (node (node (lf 1597603) (lf 1053928081825431563) (lf 1597603) (lf 1597603)) (node (lf 11068532865973856010252) (lf 1117009263874179112) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 121510599237829) (lf 7231790284410349322248) (lf 121510599237829) (lf 121510599237829)) (node (lf 974965) (lf 1071947978161913894) (lf 974965) (lf 974965))) (node (node (lf 1187857) (lf 954868679756480519) (lf 1187857) (lf 1187857)) (node (lf 135252212498582) (lf 8486529189186280128556) (lf 135252212498582) (lf 135252212498582)) (node (lf 14967070931) (lf 1044942874816839688) (lf 14967070931) (lf 14967070931)) (node (lf 3162371) (lf 127557845057616) (lf 3162371) (lf 3162371))) (node (node (lf 12416458901) (lf 1117018059967332363) (lf 12416458901) (lf 12416458901)) (node (lf 125907571875973) (lf 8486457142587358347328) (lf 125907571875973) (lf 125907571875973)) (node (lf 13134604257418382426180) (lf 792714903646765076) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3244337)) (node (node (lf 864779649745649808) (lf 8634031075386093895708) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15772246211) (lf 8855464092651374805076) (lf 15772246211) (lf 15772246211)) (node (lf 1071986469458690250) (lf 999900283084193824) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3457383))) (node (node (node (lf 13221601413) (lf 119852807553035) (lf 13221601413) (lf 13221601413)) (node (lf 909359) (lf 1117019159478976552) (lf 909359) (lf 909359)) (node (lf 103367511432038389123694614) (lf 8781325793804024987656) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023543) (lf 891809488611885104) (lf 2023543) (lf 2023543))) (node (node (lf 792721505079361672) (lf 1080969471201902603) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 532511) (lf 8633941017687197483062) (lf 532511) (lf 532511)) (node (lf 1810589) (lf 8191327221019652587528) (lf 1810589) (lf 1810589)) (lf 3326217)) (node (node (lf 14698127507) (lf 900805692213231644) (lf 14698127507) (lf 14698127507)) (node (lf 98531217821735768226848774) (lf 8634103152771341254720) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13208400242012121219142) (lf 720658409120333846) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3211591)) (node (node (lf 125905692565667) (lf 9150611967044938924060) (lf 125905692565667) (lf 125905692565667)) (node (lf 1062970471896088716) (lf 9150611998930776129622) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1941733) (lf 828753601907441700) (lf 1941733) (lf 1941733)) (lf 3391859))) (node (node (node (lf 9740061023700435124228) (lf 864785690750451723) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 62126769446953) (lf 7896071249239915102252) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798002144061472918) (lf 1044925282630533128) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577650871) (lf 972886383511928902) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537312403) (lf 1035944471588290644) (lf 10537312403) (lf 10537312403)) (node (lf 140750441808032) (lf 9150539923744552026166) (lf 140750441808032) (lf 140750441808032)) (node (lf 1004422578034032798) (lf 7305658327697637818380) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3211543)) (node (node (lf 10805813397) (lf 8633850931400998748188) (lf 10805813397) (lf 10805813397)) (node (lf 44535120453701) (lf 8412679177889687191624) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805189808295) (lf 882787995705966614) (lf 135805189808295) (lf 135805189808295)) (lf 3342673)) (node (node (lf 88859811084653856798556166) (lf 1080958476085461032) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040714439) (lf 8855473108646722584676) (lf 16040714439) (lf 16040714439)) (node (lf 110620845065368920025317422) (lf 7969885242734605287460) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3473789)))) (node (node (node (node (lf 548883) (lf 819740897712504843) (lf 548883) (lf 548883)) (node (lf 1925293) (lf 963880277192015912) (lf 1925293) (lf 1925293)) (node (lf 14430134467) (lf 127558247948382) (lf 14430134467) (lf 14430134467)) (node (lf 132507192107241) (lf 1071957877524906022) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 81605370723245044590002182) (lf 981884780365135883) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1343636) (lf 8855392013067104190508) (lf 1343636) (lf 1343636)) (node (lf 14564368585) (lf 891813890416492552) (lf 14564368585) (lf 14564368585)) (node (lf 761917) (lf 127556502814788) (lf 761917) (lf 761917))) (node (node (lf 118209782145171) (lf 1053962166686400519) (lf 118209782145171) (lf 118209782145171)) (node (lf 11953868501719538221060) (lf 9150666024534118629430) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6913024035) (lf 8191327223218675843084) (lf 6913024035) (lf 6913024035)) (lf 3309863)) (node (node (lf 14966579351) (lf 8855301932278463594524) (lf 14966579351) (lf 14966579351)) (node (lf 128106595131529) (lf 8412679184486756958292) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117020816129425608) (lf 7305658338692754096160) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3490145))) (node (node (node (lf 2483101701) (lf 94560953106439) (lf 2483101701) (lf 2483101701)) (node (lf 11611185293) (lf 1080981565829988392) (lf 11611185293) (lf 11611185293)) (node (lf 990910679573217428) (lf 8191020976244990836744) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 974931) (lf 1044957170481479718) (lf 974931) (lf 974931))) (node (node (lf 2214731785) (lf 963875879145439243) (lf 2214731785) (lf 2214731785)) (node (lf 12953526455) (lf 8634112148975479734316) (lf 12953526455) (lf 12953526455)) (node (lf 1810525) (lf 7969885227341442498568) (lf 1810525) (lf 1810525)) (lf 3260675)) (node (node (lf 14564139157) (lf 1080990361923141643) (lf 14564139157) (lf 14564139157)) (node (lf 125908377182341) (lf 8043744292016778559552) (lf 125908377182341) (lf 125908377182341)) (node (lf 13134604257418382180388) (lf 882786896194338836) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3277119)) (node (node (lf 1351843) (lf 8412679153700431380508) (lf 1351843) (lf 1351843)) (node (lf 1053962173398212802) (lf 9150621005030519259220) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315742765) (lf 882793493264105504) (lf 7315742765) (lf 7315742765)) (lf 3457387))) (node (node (node (lf 1105927) (lf 126452897726504) (lf 1105927) (lf 1105927)) (node (lf 1433767) (lf 7084369473998944649260) (lf 1433767) (lf 1433767)) (node (lf 135804653084887) (lf 828750301493461000) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121147447) (lf 972874282441506864) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220755) (lf 963880280480464968) (lf 1220755) (lf 1220755)) (node (lf 1581121) (lf 7896107283534492270646) (lf 1581121) (lf 1581121)) (node (lf 6376054863) (lf 8781650052977196253192) (lf 6376054863) (lf 6376054863)) (lf 3326221)) (node (node (lf 1794195) (lf 1035913683047612444) (lf 1794195) (lf 1794195)) (node (lf 127007083520195) (lf 8855473088855513284672) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407277777123) (lf 7305658333195195957270) (lf 131407277777123) (lf 131407277777123)) (lf 3342663)) (node (node (lf 125905692565637) (lf 8855491083462813499420) (lf 125905692565637) (lf 125905692565637)) (node (lf 6376005711) (lf 9150666042126304673878) (lf 6376005711) (lf 6376005711)) (node (lf 62129856929895) (lf 1044926384021225508) (lf 62129856929895) (lf 62129856929895)) (lf 3408249))) (node (node (node (lf 900799099506311300) (lf 963864887317676076) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 91882494649641645491159056) (lf 8633941012189639344172) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 48934106603593) (lf 7305658325498614562824) (lf 48934106603593) (lf 48934106603593)) (node (lf 206716307161204) (lf 118759604551760) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1220741) (lf 1080980466318344203) (lf 1220741) (lf 1220741)) (node (lf 5033746499) (lf 8634040096878999814198) (lf 5033746499) (lf 5033746499)) (node (lf 6376071249) (lf 1044931879968833548) (lf 6376071249) (lf 6376071249)) (lf 3326231)) (node (node (lf 14832345229) (lf 7379517370382741323804) (lf 14832345229) (lf 14832345229)) (node (lf 44535120453641) (lf 9150548940839411433544) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076843046387410583718) (lf 8191246163922941165590) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473749)) (node (node (lf 1035923583015338118) (lf 954863182198259752) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7583965257) (lf 9150666049822886068324) (lf 7583965257) (lf 7583965257)) (node (lf 132507192058031) (lf 127554355331108) (lf 132507192058031) (lf 132507192058031)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 954848891969896476) (lf 1204357) (lf 1204357)) (node (lf 128654538801314) (lf 1053952271081603112) (lf 128654538801314) (lf 128654538801314)) (node (lf 8043744303020015894674) (lf 7231754255613330292744) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507057856689) (lf 891803991053746214) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1695889) (lf 1053942375476805639) (lf 1695889) (lf 1695889)) (node (lf 3691405335) (lf 8486466138791496826924) (lf 3691405335) (lf 3691405335)) (node (lf 1794139) (lf 999900281473581064) (lf 1794139) (lf 1794139)) (node (lf 1941725) (lf 127556637032518) (lf 1941725) (lf 1941725))) (node (node (lf 12416376981) (lf 1117012563415990362) (lf 12416376981) (lf 12416376981)) (node (lf 125907571876035) (lf 8412616123096857378880) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789603) (lf 8191029990041315360788) (lf 15369789603) (lf 15369789603)) (lf 3457321)) (node (node (lf 4362346527) (lf 8412616103305648078876) (lf 4362346527) (lf 4362346527)) (node (lf 1044953874296258696) (lf 9150548947436481200212) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 61030211084363) (lf 828759099197227040) (lf 61030211084363) (lf 61030211084363)) (lf 3391845))) (node (node (node (lf 2483200005) (lf 105562176487464) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577765) (lf 1053962166686400552) (lf 130304007577765) (lf 130304007577765)) (node (lf 1761367) (lf 828744803935240200) (lf 1761367) (lf 1761367)) (node (lf 13651122103079349665842) (lf 972878686393663536) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 5436088337) (lf 1026926277217255488) (lf 5436088337) (lf 5436088337)) (node (lf 16711688377) (lf 9150638997438796218412) (lf 16711688377) (lf 16711688377)) (node (lf 761941) (lf 7969903241739952013320) (lf 761941) (lf 761941)) (lf 3350935)) (node (node (lf 828750302433935496) (lf 1080992560946429963) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 56629748359235) (lf 8855401031261475225664) (lf 56629748359235) (lf 56629748359235)) (node (lf 130307766132901) (lf 1044943975133790228) (lf 130307766132901) (lf 130307766132901)) (lf 3408193)) (node (node (lf 1859747) (lf 8412697168098940895260) (lf 1859747) (lf 1859747)) (node (lf 14832722061) (lf 8412697199984778100822) (lf 14832722061) (lf 14832722061)) (node (lf 13429734148749317144620) (lf 1044943975939096608) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3285391))) (node (node (node (lf 581639) (lf 131950455947304) (lf 581639) (lf 581639)) (node (lf 26941189365801) (lf 8043600165833586163756) (lf 26941189365801) (lf 26941189365801)) (node (lf 122609976631495) (lf 720650712538939400) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798679) (lf 8781623053369664536624) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220629) (lf 1026930672914726923) (lf 1220629) (lf 1220629)) (node (lf 1441187618913386528) (lf 8633977046484216512566) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 778271) (lf 7305586270103599759372) (lf 778271) (lf 778271)) (lf 3260687)) (node (node (lf 33537319477269) (lf 6715389547731715719196) (lf 33537319477269) (lf 33537319477269)) (node (lf 127008023044291) (lf 9150666030031676768320) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777095) (lf 7305703369191469744150) (lf 131407277777095) (lf 131407277777095)) (lf 3162443)) (node (node (lf 30239321546787) (lf 864785690750451752) (lf 30239321546787) (lf 30239321546787)) (node (lf 7449731147) (lf 9150612001129799385178) (lf 7449731147) (lf 7449731147)) (node (lf 62129856897071) (lf 7969786163542802956324) (lf 62129856897071) (lf 62129856897071)) (lf 3506553))) (node (node (node (lf 80999653353768227677749252) (lf 1035922479140667403) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132503030833297) (lf 7896107278036934131756) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426882121) (lf 8191102041038283653128) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775456473) (lf 999917876880851032) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 117108525670533) (lf 981902375571374166) (lf 117108525670533) (lf 117108525670533)) (node (lf 14161584323) (lf 8486484158687564480566) (lf 14161584323) (lf 14161584323)) (node (lf 1585318752055656528) (lf 999900281742016524) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3473693)) (node (node (lf 1302559) (lf 8412535038512355262492) (lf 1302559) (lf 1302559)) (node (lf 48933166948361) (lf 9150566955237920948296) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835916005) (lf 999881586957221910) (lf 136904835916005) (lf 136904835916005)) (lf 3424599)) (node (node (lf 26940786663461) (lf 1080963973643681832) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728595) (lf 9150666053121420951658) (lf 1728595) (lf 1728595)) (node (lf 1080995317913796782) (lf 792724799251415078) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p34188 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e5e3cc87968f171e643c547818f321e023bcc7990ef11d763cc875c8e031e6438047b18f961eda3d7c7cb0f5d1d6e3e5875a8f471f2c3d1463f8fee18fa3d4c7f70f611cee3fb87a88b7f1cec2df476f8e761dba3c7c78f0f811ac63f286b08e931f943a4470d8fca1c3234cc7f30d311f9e3f886988f9b1fa434c47bd8fce1a62385c7ef0d311af63f686988c7f1f3431f45bf8f7a16fa0d9c70b0365006e35e801a8d6f1adc00d46b38d66006a358c6b100351abe357801a9e571a9c79541f580ca07d20fcc06503f107de03281f683f701940fd436580ce0d9208cc063023101de030807686cf019c1b3436980ce0da21b1c06706c53cbe3328f2e9dfb0c0c77e4ee9808e3ba20fec06503f93ffe38481a69ffb173c3504ffb8d5a1a827cac0b90dce3e52393c7cb0e4d3fe605c8f949fef199c3434ff58ba60f1a1b5c06706d51ce63c787389fe71a741754ff189b22a6a7f7c11d05251d9e39d87669fdb03440844feb81ae00c27f4c1b503b53f9e1ad846c9fcb096430346df80c2011c03b40978dbe025a3dfcf8f01051bae3df86ea9fc7061c0034fe185461ae27efc74d0d891b6e04b87610db51cc604b87310db53f763a787618fca1d827edc25101591d4613f80ac8e631f943b083a48013016400446dd812e1cc408546d9812e1b6436e87e30fa61b143a8800980e200241a547b38f661fac7ecc7f90d493f5e10180078546001a7eac09f05153f4e01980829fa3025c36c87e30ed20ff2371c6e3012d3f3e02c810a9f9b1b6404b4f759eea07ba7e5c10108751f3e3f587cf0c7d3e1602c8201006e01ba397c6c90e5d3dfe05b8203048a001a38bc2b3055509de16e8276800f01647c2878f0e2e07b400a80071efd3e1602c86cd0dea3e1239bc7bf0e6d3e0e00d80971f061ac27e4c2550c0d1d2e3e9874a8eaf1cec3ab4f8f9f1e025a7e3c6db012d1b9e37380e49f5f3ebc16f4fc5818e0a0a7e1c31f1dc53f0636486d49f7f12e47dec40909a6128a7b5c0651ed53eee7d18fb9840e1c7c3ee4fa38c923e8a7dbc2c504ca0b7a7dac2b305253ece02c80b70302069c08486f10e113ec6063823d05053e46063823d1f213ebe3ec87409f5b070414b4fab8cee3ea634c87d70fd61fa238fc7cb0e3d3e9e175812f05dd3e9615e82928d871b0c3bc4f6b84a63daa78bcf170a013e8e32886769f430af41484f9f8ff21e163f587848fb31f6c3ec46e18dc2025a7cec0df05251dce3f587729f3703cc1494f99857a0bb20bcc2f1018a05e2373c6e70fca1b1a7c6c0c31f193e5e2c2862c8e2b1f4c38a46c98fa61b227cac05d040600d403746d38fca1b4a76ec63f0d323b743e64f939d9e1e727c8c04d01213e3e36c87e30da13e3602180908d7f1d5c04b86bf0dc53e2e36e80969f13025c1a686dd1f0f1f4c3a84f8580de00140844f6f8e62025a35cc6b9012d1bc63e986f08e631bc43e986dc8d731ae436f46bb8d761cc20bcc1791ed91bb63f186ec8de7016c01b80b700de025c7b786c48d731ae437981088e231f8c388474d8fc61d327c1c7e50db51c160d380971ede1c127c0c09b05053dfe084806f0dda1f8c3624f7d8fca1b9a7bdc6bb0e2d3de63fc8f778fd61eca7bac717012e1aec37046b58daa1ad437480e49ee709cc7b8c0970e5a3dbe3f186d89edb012c0484f6b836a07d27b4c7fd0f93184c360c6c10f913d9e24383f71e353d9619384cb086906f60de86468d871b0c3ef4f63822a0ab27b0c08707a13d7e32986749ebb197c1a284489eb719a47acc2b50d153d5e33486a905721a2a797c6a71e5d3d5608a846c9ea73bfc0184f518a02193420087950eea109a7a7c26f15653d360db804d03b53d2e0798f468e671fdc3994f4981be3d1e16082929e8b1dcc3f587929e87103424684cd01ea10da7a0c2bd1e7f03ec1494f3d898e1a8279dc66709263ce63548f37857e1a2a3e8c7d10c7d1dd63ed87749e6b01440ed4f338ee21e0e3fb87829e631e0c3fb87d49e5f160c3434f2d819a0a0a795c58f0d0d3ca62248f278ee21dee3fb877a9e4b0a0413d80ac8c2f185c3504f23837e096410f4f2184ae087a78fc4cb0b9e0cc41e34f1d8b8a131c1d883c68feb1a9430887f50fee1f0a78dc6751e3313fc78bc7d90fb61e5278ac5430d3e10d2789c64d08ee10042124f1187ce0c0c1db4f0f8136027c2794f0d86ea32ea785c7bf0de53c261b285598ab2158c3234f07832213ca782c0a500613c0e2dc864b0a6e3c0634c87a10fb61fb277fc1b90c8d3bf603383e706c53bee1f483b69df3199c276441f81b2107a77bc6a90d1d3bd6332868c9de713542814ef1813202840d74eef8ba61a82776c0a7035d3bae2cd85950cca191a774c061019601da773c061072e01da278c0eb039a00c2237c2550c0911a6237864308d113b627880a909d93b9620b841905223b8e0ec81d100613b862e98edf899e1a8276ec7f70fcd3b6e32486770a623b663eb879f8fd61e7a76bc2291dab1a6439387cb0fdd3b4e321819305553b4625c84a29d9f1fdc3fa4ecd81ba0562765c47d09062e72764c649090e19ea33cc6490cae19e2763c2c7059229e2762c997058a25c2761c411082600c2760c5b714a107f60dd825703f93afe25c84d30812128275ec47d090e2c6a75dc47d090e2b5a75ccb4108f62c9a75bc26b0b7608a233ac6490ce9) (ReplayFast.packedGroup 6 0x1a841fb86a7126d3aa62c8893b00f61a843538ea907ee24da86ac7790fcd433682c86a0a12b43344924ead80f63ab48219094a1a7199c79b4ead9d5a425626389149d5b1e143c987870eea120425b869d0d3e164449d840309aa109427f830f06260fdc49289370b12150c32086869a2f132c836891500f601e421e8437081a241c270847b09da3ab41de8d16a1231354846c4b90a0141b6262840f086d16462c8905d8fae3e8a2c8d091124a3ddc2c88933208f16d482b45918f0a01ec82e8693211a41743498f770b22411c3c29095122a1a8437d86ab118a4144836509580f6424a82ed05d20df12e4260906d122941763c2864900f61e64849891520de41722c8c78500f6164425b908d898e42522c8d091124a24dc2dc8f770f0a1e7c84686510ce601e486988f1095210ec21b830f08e614bc33a85090fba416419386c111c616441fb86110baa16bc1de8d14a1a7424449285b90f0a01ec25f84832086245486790d18ee61e7c2978639084912a603d83ff081e103448a890709c212a2867c30f1e3942962d990a4a19b429c35050cb881e10ea853c07b0b6217242e190a7126d42a62c58542a12301ec7d187d70f0a423484888f120862454854906f10fe43260ea8296a18b023c1e850a9a18a0c3c03d8fa30fae1e14846909111e2410c48a84bf0c921e64864887f0b6e42a2864c07b1f461f5c3c2908d212223c482189150df641b482888c503aa431e15e8298a18b01ec7d187d70f0a423484888f12086245425f85cf09061f547678f770ee61bec21283ff0c72131c85d89330b4e1a840a885b3105a24dc82886ab118942ee26386510a360ec425a90bb0b5d424603d90c72122424c48a84c52189431e25b84b9122a103c862c3310875430e33782aaa1830cb485fc40d087142f6196843ca177175426886a4a1731c2c3d885a6a16b103421b50a99e3a24ca846d08d216a23c4261882d2152054448a50b5820242d441650b78662151a85ac4c1211942a684684bd097642a2859c66f022a0aaa858c6bd215f1f647d150ad859203cc41650ab8fb219da854c82d020223c2853c933214b17642d250a38a3616ba850c4c7076212d284fd08b122a0ffc20a8427120e42763b984d921371e4c27f4f15865a3c5284cc51f0061423684680fb11e1425e07a882ca12b2454849c4d50949424603d83ff081e129c48a508fa0921e52846c0df0906422c48a865100f601e40a8882d211a109c31c86750fae1bec7bb816b0d2a169c82f8932a11b19443bc87df0ce9422e03d9089a086100c843c787210b1dd421350838b4e24ca840c4c71ff941fe35586a0a0fb1e4c3ca87730fb2109c31b8674a0f718d4297507981fe10ea83bc51f0a3a00c2828c4c120a141d63d487bca0e7120c212830f07a141c620784b48ea3190c25a427984f21d42821c4bb208541be164906d82a220b2835c1c120d3040414b50478b62411a833c26b045941963818698a0c73ea433a5061899623c282fc2c920bb085c43f505b836e087a82cc5c50b9e24cc492905780f6411282ac22f038a2162829c7d90f69414603c904f858e068c0b4504d9f7e41243c3504b83320bb2824c7d90ce9411e03d85c90b82249449990458a1a169a821c403094d410602e87551f0e3dec008cf8b002207ba81fc0c501591c1e17d838906c501fe0d3870700fd40f6369874ea077091c16e82d4a07314842d75037848e0b74370873905a940d601c8373069a3f7e7ef80709c97392c728837f1c8d392e1b983791c9540ce2748415096940c62e983ce895f12bc766502f8a42180a816cef7035d40ae0658ee780923b9a2b6c1870546042201ec0b5007a020a2b4c5690ada191a814c307060a191a813c2e70d41409617186a0a0470a1c35582eca0430e2c1b2501380660df4809501f8b96407631086a0a0371884340859aa033146c2a1501784aa0a0a80ac3d91fa1404e7e68070a0231b44040500f8b961a82806c5cb1dbd402e244840d1ec94026179834aa00f17cc056500581aa0462383c6d30e0d400e3f88338a0031ba436a4fed9efa039a7e9c53b0c8d3f3e0848f0d9e1a03927e6c6c70da602027bfc6090b293dd678586b69e1b1bb43724f0987de0bec1b247ef81720e043f74ec78b721e62762c5c50d413ae678085349d6f173c76f47f78a820ce23f9c2fb06711fc618082ff0c8d1fbe30683d907f91fb63f3879709fd1efe03c87be8fd701747ba47e980ce3c22379c1810de513c607b84f084ef091c13b47e59d7a3ae23f1c1811fd91f6e0c08fce8fa706047bf47d180f23f4a3e6c3811e1901ce02c807280df0164037407180b201c2299c64b0a6514d6325853483db01740f6408380f2020a1a6c05f069901fe03c807e874f01ec1d3434b80be0d2a1a8c05f06a10d3e02f834e83e301740f841ef80ba07ba085c05b0215043602d810c8213016c08443a580f60e92040c079010110a63268428884f193421346778c9219da33dc6490cf5109632684248f973b1c76247c1858a3ada29bc64b0a6d14be325852e8a63192c29847b78fb61f423d6c7db0f591dfe3ed877e8e3b1f6c38e47a18fb61e823ccc7eb0f9906ce3f581b28e471fac39146fb8fd61bea359c7d30d651c3e3e9870e8dd31f4c374475f8fc63f32357c7e30d5d1d1e3f1875e8e8b1d1c3a2472b8e8e1caa381c7470e05)) (q (ReplayFast.packedGroup 6 0x18e431b87b30b410a3626a85b3051a44ea8a0c5b9097e120489fc31321a144f61d883cea2471464891508b8b721764286908b0b4144ee25c84d5094144e62eb85130b4144de18f832f006144d62de82c5038a0994118513385d6097430951318bca1542897c7a10f8d44b60f28e14a2571994894c6a90d1135766ae82a31bf5449e32484870982418a892c5cf0671448e2c08542a243071429b5101857a1aa4880511f8cca1a2288ed05f0a01446e3bc8424a23317243505117899e0f3288ac7990fae19ea889d07d0a013eae3248faaa2231434298510f8806109a2abc5570c8d443638586c10c211f263e4870aa2171c2c3d1852ea2131ec42d15075a0ea168a883cee905e1441626a84a2a20700cc0388fc10fa144060d582eca1ff1b0c21350fd8cce1a2a87dc6c10e15421684286bca1ab435421250f98c92418a87bc257037607da87ac6350c721122879c1bf0c8d43c675f847d09a643be3c287930a0143b60da81f6a1d701740d886aea0430bec81050e9819a0b8414150e787be0bdc2a68350a1cb092c0c58f8a999313e427e8cc8a1c703dc14c50e1819a437e0c880aca1bb39a41be8e76a1af0fbc1b450cd8b721eea856c50d1db5429e29b909f9db219da231c41708c60c1c323506180c6418229ac50d0a69425e02a9002a12b184c841c6c10fb93f7e7ef834aa0df3e7c251506180ce11a282fc7970fcd416635886c68dbb016c36e505780aa00c2825c523201f19b43234f6f813e027430141198326036c08c4d1f88aa34761f68368922b0f9c48a4d199a3a347c22a8d189e9306047b7810c9d5312fc83e84fe851b1e2c3ff87890f6217642d086350d490a16146809d050924ee267808f02f924de2ee861292671a5c3dc84d90ee2249676786a491e3136482588c58d2e11d47a8487f8f721dcc176879303321402416c7a30f77142c29847b9880211d421346fd8bba385a2c8c5510e761e721e0c6a90d4108ee33485890d4e1a220b2c0790b2224ec830882d20de08ec3dd870307820b1c46286a9057e0a4c06f904b02c90f0611d83c10f7108ee11d869510fd08ee11d83c18e023d2211dd06f078223c4326823b10fe1f9a11dc3c111e241642c8893b00f61bf411d900f1d521a9c49b90a50b7224cc84a89249d53164449d8ea90d1d403e2c8893b0b1a163c49285b9126d3d268379061105a164449d80791d5b3d240b546fd8d2a41bc830882d0b2224ec03c86fd20a205a446289078332238e35490968dfb11cc837859112761bf438187750efe1e6c24d849311c6241c26c84011e263ab427f43c18b2224ec24c83c09a1f1bec3c943c18782132c8078d0f12490f06837887f0fce4164394807b0c620f04841487fa0c220b42c8893b058e0b2482f88c510fe24cc15f90570522075449243c1a0be01e4325864d124a23c428d83c103820754117887e8783164449d82970a8a151c2c684310781417e830905f1059425628d83290a8541662d89058a0c303cc2c88f471275403e11d85911276429c196858d1ffb10d432285429a1f16e468789369d5b11cc2c8893b0cb611241b7849b11c53a4e2078f649a23103c21a4d0f8b2224ec254c6a7201d08ee2c8893b00f6238c11d80df1a1e1a9c49b83f7095223c425f8481213e34443c987731eee109c21490a508020c4c4998907124a146c68bc6670c8d34462c8893b1a1e12a447884bf0476238c24086a7126e0fdc35488c500f2141c0d1882d02e6344248ac30306c912a647185911276343c353893707ee1a741e08435081e10342548915120e1e1425c84d508f6426a687c8e31a1e3ab48304d0f9a1e3bbc43f4d0fa15a0f0468788f11d263ff44924d0fa15a08ec06f88e30c9a343c25f8d170e160c4c3d89094a15b42b411d5097857e0bb2781c5d10d413a4e21a84a90f121c9c7494ea98b220b0449d43c19d5223c411d8433078221fc2e98f030d41422e29790558f421ed2781cea911e20cc449283c110fe0c3c11d88e30b2224ec35486a7118a24dc1fb90551e06130484b4f038b72192c2e987e71e061e6438081c10f8a414430a882d04ba023c1215055858e425a754c3c110fe174c187823b01be238c2c8893b00f63ab425f8481211610a475489150eee0ec43d889330d421a9c85289368783238c11d83c111e2343c85690549a1f3ab42c8893b0b6216ec687505591c60c3c11d80df1a2f193425f848121aa10a21e0c591127610cc19883c1124a192c2de8101105a345c35488c5098241948284d178b7a345c749c5bd00f2415268bc7210f52433242cc5c90c590f06164909684770f042e990d711c6345c4788ead078208ec18989250b9e21641e84d0f926e341635386a090b3164449d82370d42152434182988477238c68b88f1078212047568591127601e4682823b0d421a9c49b83f71d290f064718d1711e2120425f8ead0c9a164449d807b00f221fc42c8925062616f46878e931a0a0f0435086a90d4e231449b82c504d6436e1fb90d98e161b0430a4d0f91c6345c478848100f601e486b83bb078a343a42cc8e31a2e23c443f8ead0b9e3eb486c885921ae150a42cc591127601e42c4893710b20fdc2dd82690c2a08ac39187c4a1b3164449d807b0a12146c35089330d521a9c2db85a7118a24dc3dd872b0f81435e4718d1711e212047568591127601e475483bd1a22) (ReplayFast.packedGroup 6 0x324c662824500f60bdc39848ef80c223bc2a68ca30276319a477c93911de24d649a867a994f0bdc8738fdd074924c61b7837706ea0fcc0f4806119563254656848d194d21f649888ef1272230c43e864d097e19ec16285b71f51330605280a100c213cc6678c9f195a018403280a5014213cc63f8cd7049a018c6258057004a056409b813b02fa30dc63183bd01a20604660807b205e1ae2653c06106de018c1bb8c4106ea32ac1b6849d027604dc21f8c59185e0604068810b0dde1d84890849f0962329c8afc2f70749448605280a109e543d62e586a12003028401284cf098e056249ac7df0f2e24d27a8c4c50d413c9e02b82a3049620147a44ea786ee018464f8e85891a468a71bc0812002039a46ec06100f201ec60e83bd1931217e12682451946186c64241e99c6e46040f488dd0d0a217c24c836d01460264033806500c200a400e8e85192e382c89483390b124674145915e9d0b0db4051809900ca0184014801d06ee0dbc6398c95067216248ce8541051645c273cd129192d31360308ca0927b1dcc3c98935897e1402491c06300c23132475c06118c923962e585c51279237671b885f19aa460405280a1092613d242fc1e923020b048bb88dd22fe217a46ec49b2301220e0cc813e83d30afc8c084990d5207a43448e791d09217e24d888e903b17242a146af807201c418c87490d8d07a68bb81e91c6e460424980a501420194753919e83d307a406f8e3723021aa424d86af0052007419c8473014a02840338061092620742c1885f11ca23d4495890b097e0c4c20084270eee1e8c41688830ba61a8426384ef195a0ddc747482d8b7a448240ed181092607a406f849b08e620b446e892312022074475482d83d24604098849301be1aa424d86af08e624d446a88e511ae238425f8f510802109c42288710eee16f40e2882c926b07a48c081310926037c71b86a909361abc014801d0672019c0308027126a23bc47488f5068a3d4442481db10e607146f4837d18d524d6354918108e624d425f831308521ddc3b887a30ef63d44793850b0a5e16f443b84011eb93c9e482887d0b7a3c9a7a8c27d05e13c9e8c0847308023d741898e37014a0284030852f228a43d449883771e3a13bc65646af9c6e46040f486a90936037c1fb88d511ba124c32684bf0b72235c3dc877511e21af20f4d181093607a48c084731c6e00a400e86af185e0ce42bf858909260fdc47a8935926a242c40ec4bf08023d7479387b88d5f07a48c0847300c6018446a8493027e12fc46b81991ea107a68bc803500c2018c09f81ab0332460424d8e37017611cc0338057005200748d081e90b0615fc19c912910122354038881d108a239446e84bf0d8e03842dc850123321e4c44790d103be0c4435841e9a30245e401a91a100c6124c24d8e370176019c02b91a31ce235a41bb80d1101201c446b88e10d8a0d1c35781e92332223a8d1c0a5014213d28d0d181092602940508065233f13d47095179a30202940508061092645e2617c067185e0ddc1be8d34985f019c0308c3106de30ba42fc58310bd46161fb88a2a2d74614424512986ee0df47324ea7a2d6467215cc669057244a266ac06700c23a9c1bb8cd4a307019c0308ccf06ee3a828c0d181230546762c6858910bf21141fb885ea3373e1436281eb0ebd465e2008424a307460c1608e7ea307019c031806123064604234884d08ea11ec4248845064e0e6a8c1d19b057e1aa4345866521fa46647a09197230611d48c2519b80c601841608145028603cc77851998cd20ad48b3519780ca4604709519584de0b7a8b5c57f0b1245ac1fb88a303ca24d281ac2f32069464e033806500c231dc8c8cdd1040a37f28c7c06700ca01841ba838118ed374e032806118f6374c1028dfea31b11d424088d6a2d715fc2c6916aa317223413788a2a31307fc1008c8ca2fb0294050806700c613d48be84f2a30f019c031840d08d9461647781e5112139e605280a10cce13d271bc2c11c6e460473c5183920a224c0f2884ca3030294050806700c613d4279866722fb1054236517989ea327a8adc061193540be03180610546312a71bce370d0a0294050849309ea39e271bc2c10926126424d847322ee40bc71b915b113938de81780a1014a124c27a8499093611cc8bc917b22fa45fc33083451c6d45fe16588aaa2fb0b2c461502f814a028c03380650cca1a242bb85790d4e40ba8bdc6a905da04c47a34e378142029427a8065120a23a425f84ff0f223b3c352854d1c6d45e60338e70a2ef019403182a6992307fc648517584660a0a8b9c06500c2332c71682011bed45c663481ff190945be032806118e637ec1028dcea2db080c1008dd8a2d7223c0f288e0a2d30754148516780ca018c156515b911e224c8ad8890a2cb0a8c22551638a3215da8b0c06700c2325c1008de2a2bf019c0308c97040638ea8aed1412135456e25f84011eba13fc3bd879080131b2c3a98377001140ee0c1903aa2b3008c014802f1d8610e28abc74b0ec545561f783648f1f36941018d9a8ecb027c04e86068bdf0e9c2f7878f0ec91b8602d81890dc1454e18586468c57026417e80530061189e313869b0c55454626383a92065453e0618076a29b1ec43c4514b8fae1e7c2975149881a451e3378646a28b0c4c8a1c50d0a5d0a362d984d5051a))) (q (q (ReplayFast.packedGroup 6 0x239600a81e900ca018c0308c7b188e23946638487090211ec47d890f230e19bc15188a691cb018400a8137193521f62cd85990a32151a228c0a30132187c2cd85d1050d069e0d38451026e11440d3801510fa0de4491867b0fbe1e5c282828f00ca239449549458a1614ba495c0b700ca018c6be8e290302092c003492390fa0de422881a7002a07a4032828f10ca23966fa82011c5121f622881e910fa121c24080fb11f521f600a80671d39114600a84511a8915e60338d388aeb15e4320857488a3005403384511a711fde26590b488a3069c00a836d03d201940318057003a009c1b983791a3634ac69b8d4308a210bc19887f71a4e076c2cd82210ba6182435086210c3204ec6978d471a4602e4101824504ea0f8c0c088031ee11fde0328d2b00c6346c0f482010fee34bc40188650b3619ec30d87df1a8e1e5c1f1824d0de614123fbcd4300ca34ac12280b90402018c68d813b1a460604003445186f20db41b98d3700ca34ac0f485391a4e080422841a7802a34cc0d38131002a39dc033801506f239b20d3c06300c205140d3836d03d212742188067002a1c26736853d86e6399a0d3c01506da0194014801d091a069c1b98e0f1b56399c73d80b7067214e42958de5006e248a29cc029003a1fda228c8651d5221220d3c0671cd900561b6806700ca0184014801d07f21afc00a8c971c160e048948e6f1ce6069c6988431067214ac2a081c7a2c2378c01b8f850362071a0d3c01500ce1afc0308c97070244a41be80631ac6019470583f907ee0db40f480d1187a01840338c971ce639bc0328e0b005200747c28ff91bc638ec2a0833908a2166c217901c802b1afc0338063002a21f46bb4015802a1afc29e80a50142019c0d384f51a7910ae2a0823d03b5069e00a836d03d20fe435f882b0a721274210813b06fa02840338025006a034443e8dbd1d1e0604215842f11ca342c0d3815b077a12d40ac41a780ca019c71180350146039c37486eb0e121b2c0d38f851ff20b5c6f88fb11ca523960ae8e3690fb00548d145398702029405085388a7b005405280a110560e0409b853989ea460a228c5b10b9623944a2892b0a1a452c33d4015887e20ac1be83810d7e0fcc1fc836d00ce01940318029003a009c43e8451002a0ce47468c2f1ada386409d80d11b6a1f6c3778f0b0da61b2c7c28ff91bd2391c29c81da88a302940318061091a460c0a0906d1e0d005600a843f06fa0e04033806500c63a347478c2f1ada3a4470c813b08ae11440688db50fb63c2c3658f851fa637a229cc221047a1f446804015887e0e04033806500c6005466a8e251af23a8c69f845708a204ec0688dbf0fb63c2c3658f851be614f4323401580ce019429c8541188a0054711845708a2191a625c3c30d4100562a0852b00ce018c00a8d191aa200d4491c1b104023e140e3c6c70e1a072200ac13b0a5610fc0338057030e248c11080151f0a363c69280d10fb61bbc36987d119d20ef4498807b1bd5005603380570d8a1b1c376870d021604340078005002a03443af8d2503c2071a491c0a30132019c49186c51f0a363c6928ff91bb60a0c15b8f26988b019c03280631aea388469d8def01a23e1461ec6c518731bb42b64c378ca21a92613c3b10b5d21f6415837d07021afc1fc836d03d221f2498c2a304963d2243ec43f00ce00a400e8137025e3a8c7468dbb126221f419c493180c6019c6ba818100ca38842a08def1f0a1b14491c6ed0546043243ed187066219ac2cb482b8d7e07a40338061105611cc243848109fa11ec48788fb18b6132c09790b490571afc0308067197220ac1f983f9014a028465b8137027630c462d887d11df10fc27a487d80c2019c0318c43030203440328c7704961b72415c06100ce0294050807b1966203e25884f28e63174c86246bf87e60fe41fb81e906ea0ddc1b78731128a19ec3eb87d50fbe1dcc7678797105621f447a84bf1e2610942808637080e1014477880f00ca018c0308057187a1a940c1824b0a9a1afc1a848ef86da060408586f70eae0d442a5859890fb0ddc1ba806110fa3a9c64e487d8e62132c41581e906ea0dbc1bb836d11de123409b887d014a02840308cad0876103c27748ef86da0184655887d8662166a415c1e907ee1cc44a283750cf61f5c3b9837700c23354650882b00c20ddc1ba8e8519a120ae030837506ee33441b783f307ee0db40f4849d11ea10fc25f84251056100c48d473186ee0fcc05280a100c21cc466a8ca1234610fc279882b86ee01841ba8cd1026e30e44918cd5105604ec475482b8302127c068810b0dde12c43b0915f19851cc61b7837706ea0fcc1fc836d03d20294050806300c2015c87a869d0c321884660882b0e6213d46678c9f195a312c647849d085604dc09d84b5186e318c068818110fa40bc66b82490d7121f60308079077a309a398c3f907e60dd41bb90f50d561864310836d06de1a6c34e8cc110561cc4498482b893e0194031806100ae31f46398c7f187a320c63884b1049231e403d82f7074a1d9c37181810276314a398c415087e127c0318061105612c443e8731189e329c622487d99a6329c65f482b80ce018c0308cd708e21534337866b205e2272398c49f03d200a400e848d06720f3429c857d0b5e23bc0c087310a9a230c43e81a3011e20aa398c06100ae) (ReplayFast.packedGroup 6 0x387c05b80a30132135c7c28ded04660af414144d78302034405b803500ae1b1436386ed0ebe3df43ed80e7087e108426b81e90939066e610800f016e02640338063003a056c0ae819b1ae6341c0c08091046a018c0338d7300ca387c6918e4e8337003c0ae815b184202dc033836d013201940318057003a0df41c086f31ac6355c66f8d6d1aea35e404883c30d0a0ef411083431ae2357c125807b07a63fe410186c50d9a1d7c35d819b04e51bce012815b0142003c610837d02b20574033836d00ca33cc6488e0b19de38647128685098e0d0c1de8dfd1c3a01ec1e98cad1972374412386f299e7060400780a102b6009461081590702057405b806706da346c67c8d0d1a121a14263834319e6348e1258fd69a43131c1e64d1b9842003c04c801d012208d468d824b03020df405b8067077a3f5c7234d1b8496060405b80671a420fcc68d4d2180f63f5c7264d1b830202dc01a80570ebe1b140378cad1971340600780df00c6018409f4cdb8de203443f181df0d6533267e08ff88d6b057435a8c3899733404033919318b708046ed4c4181460264812828298430184033800f192e31046108c5b196a32de27d80149873057461c4cad8132007463ac2370121310e01d8c3981660202610c06700c2308409d8cb698431204030806700c611cc06f80a1004a31d461c8c2102b205c40a04c39807601840338063188603440328c77014200940ac815b01ce30e43724c7588e6019c031906d11d211a426881e918c3121c47d4c598a86191421d4c4180c2019c64b847b196e04ec62d8cb509f6019c030843f014a028427a8cb8986718643504c3180ce018462c8c5f06de316a60fc06700c232ec657836f19950b8e611836f183d069e643836f1915003e0d3800f00ce01841718cad192d30be34d83d09263018c0308c4106de311a171c00f034e0b8c09b8061185e30ca3aecc7506de31ea2bcc4cf0875069e498837d034e30c43ae8578986324c41be800f00ce1c22616c225010524c60d3800f05c6019c73281371a69239628c8542834f0ddc00780670e120b8c007837306ee04dc69b400f801e0b8c09b81a6901701940308c7b017e314a1a1c4511855069e472880b034e018c1a184471a350d0e47281a710160f8400782e300ca018c4988d451a3634ac0c4834319b60f0c1de83c51a8230ac697807b00ae34f2615d025203a33121a1c36d0d0a00cc05883431a5e1144800902500ca34ac051809900ae3314141861b0442351c12687be868702c401980651a56015c00e8027040609141a187bf1a4e08842a081da9263018461948e585c6003c405806106ee069c27d813b1855202e00782e3034e019c4058d3909f604ec69041ed836207b2405c00f0ebb04dc17146e18bba153a0e3c75d0705003e171806700c2003c2188c2d1a620ddc699400f80c20b8c0d3836d00ca018c02b81c707c21b846998c9b1aca383c0c484471cf614e40988de51b5600dc10080b700de1b143a686ed021a1f6c007801723360d42370c1a7038e01841718377185a04c462b80bf00c204c462b8063187e111c46e83e100c2018c61f806518e6015c49841c785c6019c6988e6d026201840338c97038e36a2221c443192e0dfc732444386f20dc464a44338caa19d2171c2e3034e1344830806719aa239409786e1199210cc6a18e9c88670db40338063231a0dfc1c08e8b1ae610cc22188e88dc31344097906106da0184370918d06f20dd4220837111d210cc65446e189a24184032806318c20ddc7148d7d051e111c6fa820110990b8e0d384d120c20194031806105c633544728c311a7e0f846918c8d198e312463e80c1048a111c405828f0dc231b47bd81b103fe0a8c0f64d239a7e01841ba812f1a4534fe0338061196a13dc65b4c3199aa1344830806700c634fc6488d77070235cc7278443186135de0338e9d025e350e27d8dba9a7f1344830806500c60de41bb8e291afa34ec72b4d3d8172080c122875f0dba1b14002806e9a77111c618c20310990b8e17188e580ce23946188d3b070234e2618c37906ee350a472c06700c223946184d2389f2317a171c2e319ab019c66a8d2306f20ddc73b4d239cde0e0473642e3834e019c0308d2305c633143108d19186a32ea68cc0611a1634641ba8cca9a471a840978d231a4b172c6624d0b86f2342a691c36d00c2349469e8c6106ea0b0c2288d2298c3018463084fb198d34f61f084d120c20194031805706ee0de46e18e291afa02dc223880b126134961b68067199230d4161845099931344033806118b6332465b4d2386f2332a68cc06119a1342e1bb8eae9a030974101919299d3393c1c08e508fa70a8c3e94cd780ce018c6ba83811ae533560338061192e32741ba8c9a868709140d882250f7e020c1a186d50e2a07ba662c0a301320a2a661c4bb221d071e014801d06da0ce429580b700ce01941bb8e731c1614e40e34cc1805200748924cbf9b560ddc6d44cb39b6a0ddc6db4cad992a0dbc64d49258cea24943ea4ca786ee3a52651ccb71d1a0df474e4c938cde0aba648c06700ca38848c78e1e990737bc1c08dec986b3a7c1c08ea291cb30d41ba8c32834f018400a81a711ca30ca3a9c7531f0e3c2c7c5800f0215313e28685b50a6123960d388e4988b14642a2492b8c8a19042364923992232023aec75d0fbd)) (q (ReplayFast.packedGroup 6 0x4407381df0d0a0cfc0f083431c910cfe7c2842e83c3077c02b801106ee00d406886c50dda1f6c19e83c5077a30ac72a8ddd00f643aa0efc0b706ee0dcc01a80d100ae3a5c8b98df700de06c436286c70dda0ef43ed8eab067a01ec35840e780ae00441b9837701ce3a5c1e28e59047a3102008c181016e03447fc8203048a1b1436486ed0e221f6c1a283410021039e0c080b706da0dcc1bb80d100ae1a1407383431c923fe410182450d8a1b244018f8b0dda0d043ed40e7816e0db41bb803501a2015c07483c50dca1bac61586ed0d960ef40378ff91caa01ec073409386da0dcc1bb803501a2019404981df1a0633c468a80e90d0a1bac36583431ff233d20efc37706e603441b6806503be38b419f8e1a83bf057403c80b7006a034402b842b00de3c34073c181016e00d406887e30fb607840ef833d06823e0a049c0b706ee00d4068806500ae1aec0738e2d012637da35dc0b706ee0294050806519e233ac7c286c50dda07243ed88ef1a25039e34280b706da0ddc01a80d102ba1aec35f806f0d8a1b1c3768f7d0fb6039c21f842109391afe1a18dd28d771a1405b836d06ee00d40688057012610ac7fc842f86863772215c15d006a0344373409380f2024a0f7c36d06e60ddc01a80d100ce019402b8cb31b3237140f78ce700f202c419f8d91012706c40498f85067a416219fc0b1006a0074013854101d2076c37482210daa1f420f7c0651b3200d40f78d9101d20f143758c2b0d963fe46d141ef80ca366401a805703620f141de8c2b1b82368c03d82f720b23fe2049c1b1040201e40588f850d8a1bb438890eb02160cfc04981ee8483097403282031c5a374c29c8e1a8337001c0f3842b033613442239061085d066e003842b06da09041bc800f06ee00d406881e701be028404c806500c601840f481411a3238a435d81af0336056c1a18f951cad1aee0328e2905c2395c101886489af018c0338469014a028435d442b801e09040038377006a0de406880df00c6018433d81410fbe06643cb85050a0e072425f84c11fda1bba120c007001e037c12084450856121c26b46bba0da13ca26bc1e7085f0b04487442b80ce018c23487f709a207a42408c608483003c06f806300c20504030800f01be079c06880071a32331c1ea836f195601840508099085606bc217806518fa015c12582a3030e090435c80c1191a066c615442f80f205c4612442b80ca018463e805705c2323412280c10546061c35c82b710090a263cb874284830db403280630d3e33042e58437230a190c15741e7800e003c0318061003a009c1208c3f01a2326c1b783d5189a32542178189088e135c64281e7007600fc60e842b18d1079e35d806104820db40078063187e034466a8c9b000e0f541b78c95085e062422384d7190a079c37786d31a0231340328c730146026402b86bf198214e463481b10d620bdc64c83b9077a409c60e80b501061b74110885f05111afe0308063187e0194639848d054e0a8c44946bb848201840038c9b06de237464a44d780c2018c61f806518e6091406088dd0db910be1208061000e1afc64d41e7848201840078063187e0344032856d18e5042601d807901a2060461c80b30daa1b4437886b30ebe079c0844241800e0ddc73d842f0172001c1bb8e3d085e02c4003837700ce1c2467e83c3203e019c00383770e1210bc0588cfd016e32fc051809905160a1c1738241189510be0038377001e0db40338065003a009c26b8cd50e12383c73d8f851ff2379471e85390a8210bc0ed823f20361a8226bc6c50dda001c1bb800f00ca018c6b28ce51c1d09d6031814283930624223810a800f001c610800f00c6019c6b180d11cda02ec0e48e7103120f5c03180671ac601947058057054e092c15188050d71072600380671cda134400a4007800e308403386f319e633a4679836d1972003c610803500ce00a400e80b919ae034426b8c2d1922080c1228ff90d8a1b1c36687111efa1c3435d80e9190606c40f7854b04ea0ce429581c884eb026400e84210662039c0ad809104423dfc13a4c2d80ce30d226bccd701a2019c0328c2d09ae3892616ccd701a202e401a836d00ce32447fc86c50d8e1bb43698f7d01d230b468383811a1130b66168cee81d314e421080e899e704ec0034cef80ce018c6a88ce581a215b265cc0071972308266fc26b058a0b7a65cc6f300ce0194031813b1c9602e466f837f1ada32e470c4cdf8172019c03280631aea388465cc203048a3f8a379c6f305c2349261ece9106fa3a7a379c2e1033630ac033813b1869066e0508099099e06ba003cc21001e019c0cd8da90de636840038cb90482019c6df8c2b078630f265cc0670146026400e8091099e36fc615861f050d30f66da837d1b71001e0338ce50162018c6a680d100ca365c0518099030e092c151856d000e1bd410087391b1e0b5416b91748de7003c03380630336353406880651b2e308426bcc3d1ff1066e0cd86f31842003c1b6806700ca018c65b8e1f1ae6393c0688ff90406091436286ed0fb611ec74e880309ad1bce65b86f303363084007806700ca018c70f8d7301a232e416b82a31f6532e606f80a3013224ec14146f38336003c06f806300c204fc0a08c21001e0db465b86f290031a141a146f39002019c0328e1f0496018c0338d7300ca) (q (ReplayFast.packedGroup 6 0x1bd261ac57b0ae6161c1b14c3186862e3a616c5870ae530ae02a83d09853120423a8b72984b0cac1e84c23866a075c2a341e784fa079a610c33507a102ce0d180b2983b0adc1534c1b8b721a6260cc5a71267415429849318b662fda492c48109062e1a477c48109062e42475c26f21b123763288eda91ab0964313485fa0a6429242bc00711a91f8e32587e290a70fdc30a48338346059a415cb9708f62d92407c47b1735203612c86249017068c2838d0f02cd20160d18b5e90071204241847516ed20060c681ae8fc716d428690b88fa32ffc2dc8bf48f9b096430147b988fa418a2f7c3df0bdd1d762e290ba8dc3196437040098176002239cc05d21c91cc632d8932877f19541df428d8bb20a32388c5b522891c36263913c8e13064427a47078972424a37ac5cb0c5902d605a901284ef02f413b46f389723bca0efc3d303bd05760ca815c8de306540f046ef807630e2375c4cf0e6114d62da85348dcf16cc89c46e5897e1ee236cc49321a51b3605887d08d97170c85146bf81e63ed2021c043229d12be0ca84ae8b5716ac79146bb8c72129a35bc3f10bff096405645fd87da11543834591836a07d22b6ced5045914e6248846888a307142de87ba889b094c0fd40038db2000c0098fde83f306d40fc442fa0a619d2215c51b0b8615121e2d005028d0f0e54a85bb17710efe23c840108990eee337866d06cd0ee61bb8c3c868717742ec8b8886830d0466587cd19a10d066858c34867f44bc30942e3836e076a120c0b507b21efa11ec525006107be328892483cf1aac31441df85ea0e920d8c55f22a9066e0dd8f20830b46441018c5a82bb0fa440741098d4e0b0434440e98b8a149c1d785ae812b17f405585fe80ff142c86685dd0b2100fe02780908023194c285914b0ced003e241847d11d1001e03180070022003c01f837906ee35f201fc06300c231241ba8c46801f018c030801103ce001c007803f027630ea01fc37700c604ec6a7400f80c600440f38007001e0db4032807f006a0ddc01f90011ab236046708685068630e46648d60807f02541e1803e812b02dc1bb8063014a02840328057007e35646c083c5077a30ac6bd8d6100f60f6c17b82451ff21b143a3875f074a061424f84f31afd024e267817c80ff01840088063196e311a01fc06312620dcc1bb8d6e8037132c21d40158976100c2124011a002003c003819b03ce04ec008809500fe042400a801b016a01e41ea836d00c220040ef8c55007e0624074403f801e001c0f3819b002201fc04a882b0211006e032806100ae23ac0498c80802b001c00781e70336004403f809502120f541b6813b00ca018400a880b18f2306c640807b07861a1400d834318e1006e03080650276314c0c080d10036091c36e401b80c2019405280a1087e111c27a8c7e802b001c00781e70336004403f8095021204ec00a843f091a32dc1b683d501a20294051806100ae3174475807b05ee14e4628803f0362006c3ab876721ce0d441d38c670a9616743034015800e003c0f3819b002201fc04a810907aa04ec068806102ba317460c88eb00f60f0c00a83f707f20624223890b0dba172c1228c2b18a90576003800f03ce066c008807f012a32dc084c13b00ca018402b810918f6024c62f40b3a0be141a049c03b00f203440c080b3012630e2084c36d0276018462f8c23078604246458801199504260c08061197a0f6c03d806518f6034402b80bd048a3f8204ac19b00fe00440f3813b001e0344003806500c2015c1dc83bb077a07bc120823d05c631ec62f818102ba02cc62180938daa1b4c37880930216025419e810885c700440cd81e7027630ac65b88ea847b00440cd81e70276018411e424180c201e46158c2883df01fc1de819b0022079c09d806103de01e411ecc23196e30620f7c07f077a0ee40cd801103ce04ec003800f01be0284030802503de317c62a8c1907aa23ac06080e90312318c258817d02b103a601d806100ca314c12280d106da015c04987bf1efa08940748c5083df01fc1de801100c2077c65b8c2283c312c40ac41df8302004400780d1000e0194030805702ba02cc62186d3196e024c63d82451915069e0c080bd0db9024e37780931f8d01fe003801100c201fc0d3819b03ce003c0ef813b186203442b682a30dea1ce481d40938682042a03fc0110336079c09d8007001e0db40308c31183e0604342845103c2024c662887d04420b5c11e82e300760574059807e83c3018400881e7033604ec61881ef000e018400881e70336307c30d833f03be1a1409d8c3104ba0db41b78343048215f41df81e110a60c4c2658848877f018403c807b18460efc65e41e1801e010400382f307c609340c0801100ae078466d8f8b0342133c419433f999a0dbc6584241800e004400781e70336077c60f8685027630c4030825d00ae15344068857127207840f7ccb71951078606882f300823e8c3ee871f041a06c435b8f0b0ad9077e03280610eb9024e0518099050d0046003837706e6003c01a819b03ce04ec068836d014a0284032900103de02dc04980111c5a386c34281df00de0d0c6ff8dd3048203a424686e50dda072427a8e2a83bf0ddc1b980651c36034405280a10d8a1bb43a381c90fb638ac21f833d06820ef42778e2701cf127c1d24011816e0db41b9837700ae) (ReplayFast.packedGroup 6 0x3eca146c4d5051a351c85484870cf642ae3ec8deea1532edc2be8bbca1471f5c84fcf771e4d368e3268b7f1502368c58e47c984d61f2284ec2b505252e7e0e88b9ea1371e0c251509983b20a5a849c481213a3c4a847cb37058a2a6a844c7870eea00526abc65b09b2355a83cc49b05863bda839c4d919311b66354847509021b645ba506384de279a82fc26f13d541661878014a08b44dc2a1503b85761a32817cb3105962bb2812c65916e1407e1358612a03b184c80dc7c50f863ddc76786a50c6a168a809c5d90cba1a927ecc7991fb1401620a8ea6a0033aac8418f5e9ff31f743d785509fef17248544fcb8cd63f2a7f6c25b03e93fae0db8f329a670d6c6994fe38b9234f27f0c4d1186d3f5e2e485489f970d6c2bb4d0989aa342489d4fc988063b42649c11519253f1e2ec86109f8314648074fb3880644127d8c51f0a3a3dfa1e1c3c30b6616dc54b4faf8b7643e27d4c6570ca62baa610c4cf0b9e022c6104f9f84d23b527c2c2690451117e33584f308be0fc42bd4eb389022b8a74ac4871631319e1d483c696d713b473f48039006319c5b54c41897e31026e4ceaf1b9213ec7594b9f9f0a3dfa5b5cb9f08f62daa185c331099a0c2c2078fca86173a541854f958d36150a74ace951e3d3e16051821e86170c2c75b8f410d590c2e2e484cd1e3e0c2c85b81d103b2040406e843a9eff05340184f71813e13ba7b0c6570caa2b1a7a4c0ab013e0a1a799c251043d16ae2d586469e63176461b4f278a263c8e2f285a29e433c845f385b715553c862d985bb15512fce5f985b70b662b0278cc57f0d193c362db85b314cd3c1e26680f5092e10f2779c4d9166d3b5684a8fa29d5717743084ea99f461f5c7bb85a29d4f15dc2b98e9d87de0d8a66bc5cf19ad3a5626685cf06620c2c35085430d0210f40b983d09d1f12e43de87830e0d1d0626c847d03dd0c2e322830a845b1c943a082df033205f403e822c9d1b126c77a4e858f32343639f82de927b11d449e4bf397fe16ec55f448b881a122a55ecabd0b7616e45584abd97e616f455e430b89960cc421d85cf0052147c18583b701ae02a468681589ce3130425c89c2906713044194e6788fa121c5b9480b8982202a732c2651f75343e26a8d0e8d770aec154448b89161aea72ccb0505962d2a72bc66d0a4a191a72ac04b1ca7031c0484e4d897213044e34e4b8996022c71bc33307a134362658d0d00620bf41e88173087538ae25c8afc9c53172c265907e9c4f29c475f8a6e9c4712e44a94e1f8972263a70eced90ce9386e26089989c33172428c857d0a8537f633586469b1f16d46c74df787d6189a6fac4c5081e37c602a8051087537be3c387069a9b17246a64ded8cd2191a6f5c4b915cd079e2e681e69bd312e426089a89bcb3c6433d4de38b6a427c8a14ddd83823b6a6a3cd471ef236e26edc5bd0f311e9618987a52285374e18987110f4b446c3d24dd1899e3d82692cd250ce9370e0fa857a9aaf355c3524dc189020c4c2124dbf80aa0ce26dec785208536e62f286590d4936de2018d709b6b071476d4da38906194416290629b430b143f34d998d4e163c3474d91818a02426c7c5b714e536061f586229a7f34fc3d24d7f89b21a9239dc73b0fa935f62858d7b8ca63b6a6bcc5490a8a0cd484c4d7783460b7a6bacfc90c59318e3cb87810ef2196c20084d918c535ce2498ff69ae3193486a4d6f818e189a0b6c3d100fa05b26b6c5830d1135962c286f49ac319ac1ad84669abf16143114d59882a119a6abc5d50c45354632986769a9f0c248a94d4d8d4e16243114d478a2617942d04d459daa08ba6a1c007111d350676c867a9a7f1de42144d3d8a3215f42a24d39834633e269bc3eb0c5124f626c893d0dc934d623a8bce9a6719ac2b84d3189b24472697c39900920e7a5dfc40308022efa695c50d0b6a349e780853081bb0c2406e8f05076d344e04d8d129a4b1f5c3c28ebe9a4719942bd4d1b8cd615ea68cd08f0a01345621a843705fa3faa689c159013e00b41db4d0f89b22efa686c4cb066641e2473c00711cd342e00388aa9217136448547b98caa1ee2684c7852135341e2418ce90cf5340e2d990b89a030fdc3084ceb86521baa014c02919d533f620b803099f33ebc33a4cf58b6a4112679c1150a7133c628084270332037c49d4cef8cae19da675c0a5076d33a626787d70ee641ca673c66b08cd32fe28986530f9e32fa35dc66708cd18c635d86310c66169c8a684a68d771ef485c87830d7510be329842f0dcd339664c8ce1a15e1fea66dc4190061335e194912299ab06847e84ccd855633260c980db02b13316187854699833afc79986e4997f1f5c33b4cbd8ca242ac3da4c838afe14646414cb989024222472c57f11c932de7bb8cb38f8a1842658c4d520863e7c64cc6590bba1a92648d0cd0c2607fc2a84c7b98f62ee2646c667091e119a641c6650ae131fe5ad85dd16a931ee2ee8bb298f338f46cf84fb1c812e2e2ec85e5171531c62ec85e517692e5626a84d91729319e23e848716c1310e201913b0ca2310a631c42508920dbc27f4c618062317e20c864698bb179424381ee98b717940f74c4d89aa2fa2625c0c11fa1312686e8c9c988f1e0c3c84c439e6219da620c48308510f161e28144983316d42868c18987b144c2f285a8987713642804c398b1e))))) (q (q (q (ReplayFast.packedGroup 6 0x11f42418a8c845b08b429a8c5b06163682116c10105260af41168101052e3a3c6de81c10d7e3d0c8568a5d059629ba856c651215a2cf41658af6a15b16f48564e8f845a040414b815103821afc7478b4705962c02888c5b5224136f623e8dbc9d1f3d0c74786550cae2bc2747c50d0b6a3b6a116c10105260af41164d2b80aa0b8a116c22d1e96040414b8d2b16ba0b2c35f8b149a5712e47a58f790382192c28685311a561e743c1911c845b040414b815103823d2c7478be9155a2d2c7bc84cd1486099411687a1222144767df8f4316820b145514e8f96960b145564da1890605446db8da115522d1c2de82c51d1d36862da84830ca2450262dc30b18b644946d085349bbb161488e4da18a1a19446ee45358a6a3d2c0148da122a70c2c5a94da1976219345fa8ab5097e36843c581511f662f7a8a7c5cb07a114d61858534a29b105c2918dfca297176411145359e963de435f8534a177105c8254f798b7a16d455f45359e9614d453d8787859629a229acf4b2296054425f864b0a6a2b4c58a8b051b421e2c7d945358a6a0b2c5ae453582a20b2c28684bf169613547d98f790f0e1e245af87a10f6233d41d184cf0b9603cc14b81c1217614d28a5c30b22953de62ec90131ef2168a806c6ab2019452e7a58b3505961afc57751458f063f228a0d121227b07047b45139a1fe19ea111c5bd0c9641e411187c51eee42e276cc1c51db219ea6eec0f31bba0a5a892c5bd0b6a2a52890c6751db33b6488850e58f3e1dcc88890e5084d44761ad8574a237066c154510f8b6a09bc19f91109e57126c79551098116024a882c7a12199439e0e290e6a14712048514f938bb21a947c99110a1eb133c25450eb85b61402873c265045135b63538669056a35b2872c0df1f59123e333848f1e5543760288fe89da318dc76850d584de184a869c1c1052124ce247868c844714343098223126642e255ecabd0b6616dc2da8ab2a18b135426c8bc49fe313547f84ef389aa3bca85cc50d0b4542be78091428f4f1cac3d3456d84d615b2854c48106260052851c3f722b932ce8a08cb2a0f31c2c2869108a09b144c33085d7209307942a8502f864e3c1a80ec3e909dd406e5a182c515491e9624087a49f8f29c40e28a089f8740a41b54fb18c9634aa7cfc09f09e936862db8da0805305440144f6981e60a5a747c64d097e44526dec6552099368e1328ed69aaf105c7714d4784d609a45024d0984de29aa5bfc5bb16fd2e7e1d183c696ff17747cf4b7b882e0d541864a3f8bba3da464c49418ff2355a48dc26b04d22822429c613213e1f12014c02906170af47cd428d8b1a41e2014c28d099e0ca475b8c210b9e214c356858b078e00a418548538b1a150c2a4851d173d0c2e6108fb10b923fdc185854485130a247db430b829a3f0a146c30b1e962504146891b16fe2e945bd8aa9147e23bc32886750fba1b0475b86ab17ce3c844294b7f92360a344a0830b16fd32e62dd8c5d84d208aa5bfc651097213546db8b671ece2ee45bec6ab1d6d246e14689411e960c2c5dd8b9119722fa2146cf4b12820a3448d8b7e96c709a4309491b86162d8c2438eb70d563c8433d891b0fba289c5478ba70d82214e1348852923712fc79084870cf61f5c3ee87df0ee63ddc3608c631e4e246c1fb8fc69237173c610891b178a2f8c7d88c5d1a8d2d8e5408b63143216dc2418eb70d562df433d85d904d242525bfc28d1e962504610830b155a2ea448f8b7f0b6e12fc2408fb11d6e173c6a386ab0b322fac2ec8d0120361f1426c8773178e3176335864707fe106420b84251dc60c3c43e4c1f882e191a146cf4b12820c2c62e8eb70d560a3247ac5d91da90a362e784cf0ca212e426a8db70786307c7b388f51a8e0a341d183c7079a15040b98296983f29f450a8c1f16d131767a589411d6e1aac5f9830b09aa317465c8bbd07ee176480d8610997312e42e784cf090232e41d183c7061e342265cc4b91972323e06f8fa498bb2fcc5c98a8b1446307e2ec8269203925061858941183e316e35f902e983f25047a58eb70d5a0c2c60f8ba916c62a3c64784870b6e15f433d90a31745307e25c8eb70d5a0c2c26a8c1f191e15f462e85b71b463a5462d8b2e98bb29f462e8a929b4719246d1848714fa0b148584da38c9207bc88a85e5058a2a4a647c8571a8d307e3048eb7166a23ec54c8d470b6e0b1485486190c4217946dc8a2f0ff20994608879892833d2c60f8941168e0b2c35f8b009283100c47784bf1d6e1ab42678db712822e4455f8b5d1a8e18845298265191e342600a90af0ee1323e26a85cf061e0f441e38043074634240ae837d191d307e7a58eb70d5a307c6d185b714e20b2c35f8a5e9b47307c25f864d1b4612047478dbd0afa19ec88a87d71eee3c9c5a282c5154d3a3e556891f16960b146a387bd0afa1ea47938be49b7b001c6a3c5cf029a30847d885430a8a0c8c7714c1f8b9e133c26a8db71a8e16dc5458481183e15f455d8db90ff21dcc6de90c5002936de25f8651090641243c38fb29a8f13542e784cf2172120460f857d1a8e2aec6db82c516b136de25f864d1d1e36dc862c3a321770c3c1e34d479b72351c3fc83a30ee641641e34c1f8902135425f8c211f661e1c3c287750f26005427f830f06fa150c60f8fb0a17312fc3268b2715160b143de90af8f06) (ReplayFast.packedGroup 6 0xd2a3e6c5ad0f9932ce1fb85b919653dee7bd81f0a3ff0a2c63451fd91a207a433391fb89b222d28f9c4bf23e6465a8fcc06700c6224c29c888e88170344205844a9c630e8c2d748d7800e235a6c1c06500c638c41518d82983b01940318c1ca3ef125c83651f5880211228f9c30f073547c61b98e9691ff136426a88fea3df001c8f6c4d911ad47ae26c8892a3d3121c78b8f5ea3cf12fc2418d18a3cb13548565083a10619da8f1c06700ca382c2238e12a1ff43fc33a51e1888e00128efcf77216d47763eb91db8ee6465a8ecc66d055d475e33691669923142c2dc87f90ff61ff43cf87ad0d8232428eac2690b763b528e9c7d71eee466e2dc850d22e717642d146af85e61aba8a1c43f001e11d447d4833858e20ca03fc65900fd43c625c90f0a173023c8cd50b78b6a42e281bc4cb22e537a625f8de89847174c6114c398d4e30e27efc5b522853c2e2e790b68e1b17143864c1f8ba2307a688c4c51a211ae602d86b88ea7060c81b43cb80b61d4a1e4c3cb0d3e0f22004c37d007201c2002c00906ee3c2c3ed8017000a3f7a6edc64b1bb547463258798a39f148c1b151cd838214da8e4cfb713f9471e12a90e0a387068c26085009aeb35d431151c18906121c5b351ad814e02a43015093897e424a85ac51d064a150a844c66f08d93ace3368576990b321475940878292021a60fc51f039e151246cc4d523591fb63378c1e866f13643f640f1a112410a043c33708e6133c0438101216a03c4473800708fa235a043c337201a236419b84cf010e00a48e091bb8906215a46cce950d7e0b2c759433791b240348dd80f18b92133c08083372386021c078817c866f10ec32291c681e30cdc83481d101de04ec07851c7a38610ec2a384131dc5470e19284110875317e3358c5e91b3133c04385c907a2473446c88e7201a133c04385c9238e0f342e491c91cb6470a8e6c8d911ce021c26791c1829a17248e08c212397087401847658eca189a8e4c5c91bee470a46cc029099e021c8e485c90cf61f5c3b9814d079a146c2a1830f0a8a0bf41d888d91dc5472626785c9010e0f448e3c5411ed1471625f850691b3215c003801511b1470e8e1851d0646150a8e1c3b7029e3b8c6bc42838132028c14151c186460f42802c643200946fe2ba91831df9451e20a91469cb702ac72d51bd83ca2d1280bc0550a853e060538f809f331d9480b4e5b813e0a0a667c6ab1f312df66678e310406396a0bbc2fd0061021e5be85c9010e05dc26681010876191420884130a8e3b8c8ddc6bf10e3001c68582cb111d05de0b881490b92021c014851b0a8e07448de91bb100611cc610804310e2239c0798141022200c40bb86a10c3203a2438c5c9010e00a428d8547237a3e8c3eb872310e132162438c849aaf355c8a34871838200a403e8eb70c3203a4438814d1dc546f62e48543011e146c01451bb8292172404380290a36151c0a681770d4218648de88e7237546f601481c100fa19ec3eb872310e246ee0748ee290e321c44228d0b22db0b148dd4d57a34a355a727cc9d1c7e080c7084e4981e6050a6e3c47308d2200a69ec3ad078d322e1da86ca9157371c16e8e5a8e4b133c1d783c68be71354564417b991639241b98e4e829307547b44087866217241de80871a7a08dc01485f10d95021e1de85c9011e00a428d86cb0be617d40bd8545038200a410e83bd0d96013c1878323010e22ac0a887251006052405084f320c11c968aa804311560d0403e86bf02921c9443848ab80fa11cc35f814902a221c40038725908a1c944554c8595aa120c5714725858a099411387250fb21dd433d82cb15de005472c417b8b921504619817b052d03be77180ef052531a66428c6922da373a8ddc265044d46e61328206a36f07947dd51b581de00c28d9c48314f944563249114a3632a2c2408a98a35f065c0a24cbf8c9232fa8d5c4d5155932168d58c84908b001c42251ad89b22f1a0a4c031029202b28d5c20503fe31ca8d4cca11c86469e1018e14a34b19bc62f4f5d881213847ae51a389aa27e2078c4cd1d8600c40788436a34313446704f638cde3d8a88bc08f222d3ace7598aee9d2b3a54593848116693a562418e94990b37ec8b68c848007017c001519f89aa2d2a8cec0d90c8d2f2e3288bcaa337133c8184ce199c230da8c9c5d90fe946461288286a31f0c4c857518d880612ec8b851838cd615ca438c00710e1169e1d185a6a3030bec1b351538cda15ca59bc40308022cda837c5d9212a19ea80dc5d9221d1e9e3d382309797196c32e8afa845b196c270840920de1a92014c22d0052406c8a9815117b63d2c5fa8dbd1e862f2a8a9c0291e9608b480d8bf5175a05446db8bdaa0370c2c8a98f432035454e8a9822d0052054435f91810596460a80dc6bf045a00a40a8901b1c5612e48c2c2cb1685406e0a89153045a00a480d91851b1e16dc8c3c2cb14c146163dc8b3905962bca5cbc47d172d460e5748db715f946065968db716851ee632487b8a037406c6de8b39058a2a728a9c22d1e9600a48a9917f85961afc58651798cd6191c11ec523047945ce2e58327078d45c63f3878b0945395e72b8030a2c3066c2ba515d89c23a3a8a0c3210875447601781daa15b100c747c7d70f0a128a6dac50d0b6a36d26d0c0bf1fa135066a0853098b7091c0608f728a6b)) (q (ReplayFast.packedGroup 6 0x4bb497881868dfb0adc859418795322a4c32986770faa1ccc76787dd0f5e14d423e89e3240e296c0f286fd0baa15542a8863b05f20a940c3922f255d1bf654989e30536079437e81f91f411bf615e86fca5e34bb453e8a990a6a18242c08a910b724bc415e8c9314b6195c67787d70fba1f543cf86c11d9e4bd48c1850925ef434c29852f58baa184427b86a4a5e34bb453e858125e23e82979c11b05d14bc68208256a5db1204243836d236211ec54682c125d94bbe14990dd05214bb679d8a6d059642cc52d52eb892643f2890c47d22414aee95d8572a5d311f421947b38bb21eca002c3d50009463e2da918e87e7121c1f984dd1bc94b0e2e7856f0e1a06dc026823725854b9e2b0922ca5a70ca492643e987d24b4a972d02906c54b8e0299002a5c3013c80152df87a2131c1db83c8a597162c2154cfd8b16151206cc0d919f9395e8258e569ea317347a850efa0ee07549654fe781ae05626c9c0d7031a05626c6d02906cd362e20e841b1dc531562488fe6988f140462384a0894712e426a90ef0945309e2e28c2698a7120c87c4c5198a2314c62a82011b25314e10281ff18a531466c68c510406362a83cc02b003e076a19fc5bb0bba0cfc22847a78f4e14c26fcc5b520f1336671c8df904023362968c0fd25a13ee633b826f1f71401e24d86690d1917d62fa9006a5bb1a741e847eb8fd6483296dc2b321c54b6607e8296a34b355c8d281770a8d4b5e1598290a5ab0d6c8b152d385fa0eda968c1d3052d437e1f490dea03b065480e52cf8c860aaa966c27d05d549161939244a59717442a3515d88124572964c5c3043a44dc80c51cd852e0c3c8e652c7861e1baa081c1031bea0a5a962c1d302060a5a961c091013a3c7410f5279898249e2960d2c100614ade04592b725833b0c1908578a57f17142e98028a57b1a7434d83c6a31b19348c651178ba6445a95dc64105514ae61e485d31e22131c1e852b781163dfa95ac3ab2567171481c52ad88fa120c59444ab895605628bac251255907de128917480e70ddc03941bd837a07da2b7c51b0a8d06c617d81b08ad715ac2b78646a5630f641278f8a869b0f8c2a6834ca55f0f2c1a5500986de402237bc6f70eae0d3a956c233050d0dae1f7836a87a70f4c17a83a6a557183462552a980c2032c05650578306091c3af4efb8fe2415a663c3f10c0532ae04e809f0c0901ce05d80728abb12c477d45578aba155a0d8c38b0361329e6638ca71955331e1b78373198d4a9e2418a5aa54b116c2298646a547142c2a952a194da120c53d529f899e0f1a94ec0d10d714a6e3b083a681670b1c05951e1802e0d2a6f3cde71c2a08046504c659c1e36547098d551c1631cc1eb91e08f1f1e3c63250878806421c2505299897e13044a8528b8812112277cc6a70b821a849458687098e3be294bc1632269409632d902492c70b141638962a5174a3c263928aa52b0ddc1b78caea527065427a5291819601260248076a51f124c276528d804200bc19c528b8b823412944c40d1bf90a5615982948fef100423c8426891b123407d87f69abf172c6af5287858224ca742c1a31d09440e0589102816713040595285898e13ca6bcc5cf1af14a0e2ec91d4a503173c2a1527f8982262a93ec4c11031387670e8fdea4f748243ee5279897e26ca93bc4c1097e26aa93ac3d1079a0c3c1d1908a9c3f130470f5273864e0f42938c0f5127549be109926aa4db0c8469e526b82ae00c2934c5b321f1499e148829300a24962932c2c909821e62931c5b90c2549860ee855088471f3c2118532a14f16e485344678676119a92fc50b2215002605d8008a15f16d4857525d801e243a492c9251761496e4928b649baf375c3115183a306346c1ad859aa4b3085c10e81daa09319848244625a45a1134312423b856a08ea6b5ce15054635aa92bc1c5189d495622a8efca4a717440ea8c44a38f17442a24e05a34a00c26ebc3f1238d31be26384b49247375c4918c6e9baf375c10182011bc1375e6eb82051c0909ce4f1826f152d01be037820504e53d563378f54986f135461b52518e22121470e524f80a610d2794d19708023ca2926c5cf0a91492e2f89038a493190c1545247816201ca768c4d51d9e1e0c76886a4a48b132c21e52438c9a130c3cc5083a1061852037c03700dd490601b8070a47f0af40a2472f893e0562139c72f04e548f6339859a80df0814037523b84961d7a91cc2f707b60d3291bc03300e148d62dd85b9150548ce1d184b4a46314642bf854484af06ec12b81f4a43f2eac2418bf087cf0f9c181836aa0833fa43f5c2b1003301441494013a0820d3400980190fd53f5612a8fd508dd0f961f283d909fd3dd6152921f00b63dd2917c5e109ba1a92916c25b03f54236269908ca4570f4c1fe49338cce24ca914c031244f03ac1495139880211e489c52258b72192c87c86351a4d488e07d84970871488632985e50d49487e1528187021513262648d04a43b17743dd879f22671f148994c5b87ae062c62d521b83520ba290cc1dd0551485e20a875c838f071c33a5215876a12d2909c1ab05d148461588292a41f0754481520d85620a42754c5d90a263aa2905c0c107ae3dca904c7b1216d32de65b85a0a40f0acc85950798c9641e28eec47923ba19ea902ca1d143e175c51052038a9a39ca900c3db05ee) (q (ReplayFast.packedGroup 6 0x42c2631c47718c531563358c54821b06040864dc1897e37026bfc65b1afd421e25d9086a28316cc8b950c18ca64a8a65ac6451969413e260904ea0e30f6c8af4e2f8d5238ba7a8c6ab1ea1401e15d9006a0130f54804501d8ba63cf267ec5c919f93d3611b8f4ca033132c8a05005816248da3e6c033248d0fae1f587cc9f6712248604f93898a41c26c9c16f1b253d4e2e190189d171704925445f882a117a73cc5b51f251e9625f87a490170b1c4054c358cca30d23a9c0bd0ea532d620d90049953131c69e4c67898e319a259c4bb1f65037625980dc96db021461245ff89b22db21f7c5af07de17fa653c4b1203932960288f528957065406b81750955096612c85ad20b50ab632182ac9947328c653837906ea0dc46544ca3994632941bf837b196932967458381194939b673c8e6ca30f173c898c329078d40b681683c4a2573eb429b50bd892e42f286ec4a107464a7a858cee100513d6624c8f588cc7198c1a2850b03ca154a78bcf170865428e3328c8322c6311412d85909fff13046fe46e98802195424184bf0cea479c3eb87d50fbe1dcc3bd87970fee465c225840b09fe01040c080e5017e1ba47ff50958c1a36ca842c60d05bd41be2c3912a98c712fc631505f8baa3382663c51922c615c412d8cc6993312fc8514c918cb217746488c989f0b19348424f37a12a19da746c649216138be3328f369c0f142c8244e03859216ec35e4dfd858e1af26ebc3311c3136760f28e249b2f161c7464a8d8d564b3253ec5bb1f0928fe2d9906e911322245fe85e517fd22262ec85dd17f5221e2da85bd14ed21ce159922901ee0a4a3e3c51322610cfe134833e8ecf146c043874f86523fda36dc5af04b21812316cdd70c59183e28c8dfc8adf17242a24467856a0a42139c2bf0521061e7ce842682ff1e2c3c287e70f26057c2804075a5da01d40bf818708ea119c1398a7f0b1a2a72139c4671e7609cc90386610b1a461a233c2c108ce14ac23990fd0d5209cc2b785870c1e19861658a588c1f0a4484e90dd192515be2b792070596298a2b7d2070b724abc16382cb1e96257a233c5b908ea29fc1608587153e177430986610f8909ce535858704e629d21fac5c51dbd061e0bf807525da11cc53e858d0b0e2a444f18a930a1616e432c85dd1922184c6bf8c990f8e2a3426884d50f5a199c54786e1082a119a0bfc17f0906061c53684830a6a0b2c9038a5a830f4bb40bf848314fa14d403a8609030e16c42dc83c315221604194856f1526278c0e086fd1f76079452d418782fe1944241818706163eac1a8c4c112c9061e0bf848306a2296c29a80750d2e061c27b82bd052603ac07b83f5147e2a4a1fac87322f20ffc20a8cef1d1e2a3a1a8c17f240e14d20c3c6572105051e079814682ff05fc9508a9908ea2a8c903878682ff2a6423a8aa300ea18249038a6902fe2aec0c385dd13e2079412b8e0704a20a1c0d68d9d09fa38ba0c3ca9908ea2a8c903817f030d0be62e1856e830f01d43048abb14d227c491681e504b2181404f83f1050e380c27b8dfe82ff46c454c84751546481c53482bd030e05fc2fd92fc82ff2a648d884751546481c335835b13e229a415e92f10a4205fa0c3c075153246c423a8aa3240e19ac1ad8581156a27c453482bd052207040c392f10a4216442bd41878b72175430987c50f861e7c7678531189e18d455f82f90d4901d69768187090611d482f8aa300ea481c5344075a5da061c82f92fb25420af40c3848325da417c4f892fb254211d455191b1097e097497880750b72183c55a858115760be464c87ff0f2e140c0cc82e885f3134497c91aa80eb12fc241905f08ea2a8c4f892f104c609c423982f9157619ac1ad807509a235648d54075890611d455189f125e22aec290835b0cd60a6c03a85d502ff095c2bd407589062aec2c08ab50cba098c138847508e61fd435283f509fa1fe43cf878525ee2aec2c08ab50a422a8c1ad866b0b3a221c44588890c72143c1a881dd03fe15ec29b85fb0bf20c3c78e839b155a01d489d80ad074e05fc36d43519576160455a850f0c7216745518887111622243a783511b2e2ab489d83a70ece0b4c3714d978b8a14841ad866b082a309c26391510762315485085610bf60f340cb903f1b2d1d3e443888b1f0e0b4c7c542f98b3a19744f88887111618242a581e50bba164c97f8c990fea1fe43fd83f50f0a1eb4194855520923c7417c8639155a0d2c250929b0e9d4bfe2ee81e50cba137c26e84f70dc618443ab87c70f5a155482482f906954bc63048abf17e6176497e8abb0a2641243d787ad0ffa1f1c97852fd8c122fcc55f865d1112160455a8293052203ac07b81c122f23e4c20a91aaa55f177425f864d255d4bee0c3848325da417c13789f0a0bf11cc82f86650b0e3ce4535826f13c1417e23a847320be29fc54f858d153a27941378a6f1eae29740f2807f25eb07047d0505f9e764bd482f8a74a5eb09cc13792f4a55f1e6488687f9255d4bd64f0858d13d20b0497a52f9882a428297ac5b90bba19843e287f925e31844957c4f7193119863cf90d3219909ce79d8a6b0b1a29cc4ef85b90a160b0432c85dd1922326427b90b30c22295c3e387ad2091061e97684730c1229f44f1827304e2098c53681870b1a161c5488a931eae296c3308f3b151a41cc2ee8c90830f) (ReplayFast.packedGroup 6 0x3941418489110621b4474800f0caa4ba43ef8797116222fc40f81a31046470a45fc06300c205c445dc131052522c6050809900c6018413a88b1028921b643680a10132124444e8275116303cc0d7488390da028404c806300c2125c13a814501ea06ba244c0e510da122447d86c3892e03ec13a40e589120a0c072806500c60a9c16588a681cb0a0c436806300c212fc24180e50332068c44e813f1106037c36140e581ca120c43688bb0d7e459c32791e71047019c7788da900c6352c223882281cb120c43680e5116222ec8f888a31f36208e141806700ca018c0308ef11046352c6d48d9518ae0b1c69d8cf89177120c25f806700c6124429c827509a2037c88948b181ca0a0c43681990346220c44ec06300c212440a2488380c60184411817181e604fa072c483097e018c030843308021f5c3b9842701be220c20084bf090610cc3eb8773084e465c02080df0fbe1e5c21f80a10132018c03088a30a0e227400486c71efa04fc0d7815b016a0394068817119b9228e8f891e6913b019c0318061187e111c64b46c388661b0c3fb488d82020a4a436d17710e120fe26191dc8913466443684891a851816332868a89130a0c24485870b1e028c41f80a50c0a0264145886d113a20ec2ee918b1c8921b61658282907f0b2c451448990e224cc050809900c6018424d8e4920590a0e68588b1118622344688653050622ec2c988cd107e028c04c828b0912019c032806118d2075443685bb04d238ec6fd854d1e6d223645d80a305060264145883f1162230c46684892332163444688bf03ca45bc0e0807e916322c445dc2830912028c04c806500c220fc14591a8916322c414188cd0912028c04c801d0b0e1604468883f051622fc2dc88bb23ae223432b8edb0a1a496446448bb891222d6032806118d122c61418489014602640328061038247fc41f42839a1622c446185851176070441f88b1118601940338d0b0b0a15d42f888c9116a1944244806123520a0c929839f117e11cc88848bb891201940308de7107d22c64588489052122c682f801d004e342c5be858b03b617340e088bf0a16360c45a865300ce0184314869d117622c41938497073522ee24191110cea23243eb879f0a660c3c78e83c711760e8c621505f813207da7fccf9d1985360e45a806309120194153888d0baa194c6858b7d0b1620fc45f81e51aa2142c7fc4b7d80c6122403282a7111a44b441f48b59a16234435384890b1e47f434448198b6a4392403c06500c22df2382cc270c8a4282244cd0b0e0a201c244849111691226403847309b207a4468864909124ba40f7881924fa1f642ec8e031192085c4364807814a02840328063100e22d427a84d903d2234423e81ef1b06177444691d91185201e033806320c224ac268917d100e47f263ec20518f9201e4038ce51185201e033806520be346a382d327119a342c8fd88d1091248dc45a448982b6342c26c86e91162040424484b923ee22ea244d2e90fbe1e5c23e84d903de093c0ad880700ae122478b83e5017e060c38251fb891e47ec0f444898ca2342c9948f1b09a2136445a848920c14ca623e8f4311694c9e4669327116a342c91bc4911a16123c4688651014a0284033806300c248dc1cd90611256162c18784d109e622fc6708de30baa309c46453278566223440c8007100e015c93e84d903d22344974847d0fbe0b4c1688f1703de1e5c0d083e51fa213fa8f8c6550cae224a1dcc3b9199647c474f529589b234627fec59b0aed09d6030827487730ee494a8cba98b3173c19884cb18b11a1e77e86ca892b163419684950d0e1a6c34e8ffc9eb319a47ac44cd899a10f278ac6410c86125478a53258a3e06d42a25323a5b601da990c49d263f200c740531d82660a5a758cdcd09fa3ac298dcc8505963a52769ce991d460dbc75746f79da64c2c7f3410b8dee042a989c66926254c6649587eca62f09941378ac09f13192c3268bb09c0b3b0c21d43e385e60f8a3f6c7ed1c09049e093931721ed0f8e02f83e31f114c5e12b93158cda1c5a989c2bb05554c4608e8fb4a61f102459551218caa4482986c30910e54c2e3239309883a4c2266dcc55082e336a984c41b0061425684a8d9e86130c248255307857a0ba2093c11d024d4bc652a89f104d6284a093c127052510b62c692f0883f10b420f4ecb9d962f5c23a8bbc979b13645e65303813e026c22b84f4a5571634499503da01240f401e4dc5a5564c0c6e2530580b601746ad530389ee3722955c4f91b91480e74492031c29408e1ec92aa831f029c04d818f20463e0235ac0d100761ad2980c31d195127de500848313ed3f768388fdd2401491e2e8858b248e307c89b52ff9066130483247a7858a16f413281c50f4d00fe1e6803f078d3de67bc8ab50b6e2fd297ec3b125654bee972857aa48b125c9224e93892e3a4a97bc42b06521662857c64b215d46ae8d587d69abf17c46af52f186523d4a976c48319854b3606486dea55f12440a04c458b023112059c3f701654a8e2899048a537120c4c5527f92ba09bc4ed5247a48e150a925c5b51d19491e83b81d70a91411660f9044a46f019c1cf8d0aa3571dcc6615173897e49fa8afcb2f0bca2cc2858cb0b0b6a2c4a402c80513b503e620484e1089103b607680f90061407e2dd901e8f8f19643e343f587ea)))) (q (q (ReplayFast.packedGroup 6 0x242e32292fa920b05647f39079052d001e0038e048d6f001c35b4901800e4c6237bc0070ded23fe003930a91f7001c98447ed800e1fb2474c0072619239e0038cda91c3001c65240ed800e03b246bc007248d0fbe00383ee91a3001c8224873800e21ca316c0070c59233600392c89193001c6c548c3800e43ba45fc00721bd036600380d8847b001c11e48bb800e45e245ac007234922c60038e568beb001c2fa48a7800e4ada451c0071df5227600392c0912b001c9374893800e49aa448c00720ed223e0038c609107001c9144871800e3dfa0bbc00702ed03be00380ee90db001c6ab4865800e35e242bc0071a29213600391369093001c7ed4845800e438213cc00704f120ee003903e9013001c79244f1800e13c2403c0071dc51bc60038ee4815b001c0564031800e00c236ec0071d851b0e7bb87aa8cf34b1c7ef461f83464652244c4d31e2d0f2e2da85b9171d0bc64b18989059229aa173c5bd0b722a22172cefd0af50b861ff84b4855b1afc4cf42758ba60f0211fc5cb1e7907a62de85b5150d05fe269817f198645143b8417f82fe3f220c4c1c108cd05c6003821d1e3a0cd4191926a82870c84072c33301c9012e025804d052d04fe0e0810b81f60a5a07ec0072612485401840e5800e055c8e540a5944209ac4f040a38b8a3cf204cc0fb20d9019e16384bd22e1018e223903c80c3001c07e91b4801f07cc8a94007800e003c15f8291001e001c15f800700c2126c0078f3b000e47bc0f44061800e07a40078f3b1dee018426c806280c3001c0f4806700c216342a08ca323d9018e00780071c5e3cec48286a903d223fc0e08901203a131c24480a5243a242a012c2f3062d00762008f84800f0184033801d027e0264003800f00c600944248483097e0af40a2810b033214e407284d10146346209fc4730132007424b84910217003c15e80071092213432a86750fae1dcc7ce86e4814b21dc00740a38cae20ea04cc00710c9019634e82f080af16e4298401d908a001e00e88e7004a0074007806300c2001c21f9143093a4ba442b87d7097e10043b9842701be0af40a14007803a235c012801d001e001c04c91bb001e0af433c87dd0f5e1f5c3b9865710ae12fc003880900ce018c02b8f9d084e0ffc31c8407080a01942688f1b23ce07bc1ec80bf05a20b4c95886dd1f0e0d2c6b14065800e019c032806308e219ac47081e5209202863518e128133307444740259e82003a00ec025001e0af400e869d004f0a4c09882ec804b003c15e86c3004a0ab403380630a72007405280a12509009600782bd00c2018c0a2801d014a028401280e509ea0b8426388fe804b003c15e827501be0184031814503321b0c00e802511f6009c48786e50ee61e4c84684c7123d009e00782bd0d86009447d88a704ea037c0308063028a066400e84b700ce14e426885010f261dcc21383ff18aa24e40f283ca804b003c15e827501be0184031814503321b0c00e84b700ce009429c84d10a021e543ec867920fa2242012d1f10332019c03280631cde38446b38d190546111c449401d90e21b0c0308065001e1bc405182e505ce46a40b88291003a009c01281db0a8202640488c2e804b0184032800f0de2028c17282e72352018c15380250142029427a813f05221aac156836d00ce07542c9854b047e47ac6ae8e4f040604c46aa8d291c1603440c491e307c2042a11fc00f0de2028c17280250142029427a82ad11760b82051c00f057a0194030801d004e187c35080a3235214fc2e981da8147028c04c823f0b960a1a30fc6f100ca018445a8de71dde003c0518099050e187c81346f1801e0af409f802505221bc405080a509ea201c1018c79001e1aac04c91748de3003c0518099003a009c37886a0900f01946ca80b700ce018c0308c648de30bc411f886d050d04fe3788025001e0294050806109ea0af462b8c9f09f604fa378c6f1026204ec14946f1804a0ab4030800f057a3272156d14324b904fe0cc800f00c6018415682bd027d0ab60cc82ad026e456a156c00f00c6018491f402580ce018c29c802501cb003c0328063056e0ab407243cb80ca3842012c0a5014213cc20a84d1087e05c41b6800f00c6124462a82bd22fa227432781990796479c8b5802511210f2e0b8836d114e24e40f2802580c2019463980671c16018c6aa8291004a0b4c16886f1195a3834676920107b602c41e542e1801e201c1708e7e82e3003c15e817090ef172c83f4871857a003a436d11903b505c6007806300c206ac0b8482384de498a40fc4c52195067e34e8628801f003c159819f10e1205623e8f1689af195c7d544338c7214ca205c08f0ba6090a141c3d71895067e14182cb0506205421f84d708e6126c24b88a711224ba432a84bf080210cc3eb87d50fbe1dcc3bd8797232e010426c88a30896470c205819f1f9d135e26b806300c2050406f84331122018403180fb028110ce40a800f08ea1b943bc87df0866208a40ac4d70506001c0318061112647e424884d1028207a406f88a701f6224425f848320fa470c079881489af003c0038199027604bc40f889323f2135c268889103d2229c2418934903f003c097813b0332207c411c2c1114d207e033806125d211f43eb87df0ee61e5c846889520da47cc448448990ee16f448040e580ce018c2489088801f) (ReplayFast.packedGroup 6 0x12e426089bea46b48d426184bb12f948d657384bd12f148a62608990a42b264425e8b42a41712fc57451ff8982257a6f5c4bf1bd544ce2ec9132a3fb474c59851fb898626328fccb3d132a20fc59851f7a61e2ca28f9c2bd22d147c64a882c913c526c64d882c7166547be8ae91ed82a22caa8f2cacd058e260289bc69723c92a4654882c9135541a659c87f7165915e62ec8d7e82030404834857903b244da8f5c93f208e24b2761c23d1d85478e4f1826b1409477626385d307a2476e0468894a3b3120c23e8ae4a3af12fc26089ac9b4f13044bf4d4b897e13044d84ce38caa195c57940639b5e36ac6718da71b52018c6a551cf890611f45cd4153841e054c05651cb857a2a328e0c8d703aa03ac14b51bb841e02b28dac1d301ee0a5a266c4cd052546961ad81132263065429c46f58b924b4c194874f0dea3e4428e92de972f120c5cb4ff7909a3fda1ced1310c8222447cd839d0732053c788439d892204f41ce4f2593920b245574b8f9e4a2e3c4c84949a21625341628948a333462c4b682c51325462e16382c914e92bae2418aeaa2fb252c16489dca07b40f4969902d809a40b28bcc4bf15d901860308292a2ef12fc2608978a2df355c4c651618cd60d6c20a85ab22c145ae8b58a610b6a29928b5c5b70b7a2c228b3d05b0521221e4438d8f169d44968928a910b6e2eb28b1c66b25a9456e0d18fb6a2a71ea4793514596aa16dc53a491f8202247a8a1c5d5186d44de0e886dca233104c403511395120b244d141e983d22a0c2db8b82971f0b245394a87950e2e3c2db8a88950f16cc2dd8a86a1cb3f8c0e88e1900aa146433590e4a2170b2416389dea1df029c82d50e58fe2223a870c2cb13e9437e11e8572a1970b2c56d48098d560bac17681a9101142fe098813705d942262e881d50a9141f61919280a0ef02241e6506d83e60aa2830c51922c60bec753503d8b921d3c194851d2079417e1989280a08b23ec25a439d873a0f9c7e1929f0792027c0484ec1852e147479e49ef9d8227ba72bc4831cad10ee076843a91ab087c12888d4a07f29c4164898e9e0f0cb47834765818e1d9281ec3c925be396c6fb502d81223e443b2501f929e3df450b4fdb9e82127206ac0d5052d3f3e96f8d819b020f227cfc0eb100d3dfe0e888729efb13648e14c6798ce13d279ec51f01d906be04f80a9035d3c9616282c712d53c5e87b8c929df700bc01181da837b4b3c0de4ef182360a9a776c2b1241a41041544ee585622a32771c09b1f3d3b7e2e085f10c453b0e20786469d67476c3fc4e5788fa2892724c0551af3014c14b48579af2215a71dc2b30526381609082aa887b132c21e8437086a0c84076443d8996104436e80ed066610f26f3c5250c8a148c0768436810b131c69084b5010a23ea6c5c5750ae60fb48e74d83878e4b841e6417d80c205f26bcd24f086d359e32884b909aa3c6a6b1c3e70739357607d92449aaf13643744d43897a457269dc0df1f69346633682a884ab19b412a92ba971307cc7594b8191f622c2244c1a30911229e7da82b3099b13c41484231858e490a0fac4171175040e45381f50ca2040c1188a89171e36d4510423182063e8c3ee87af0fae1c8c3cf88a705ce07d4328802923a62b7c54389a10592166c50f91d504d2133441681c50baa3eec118830f1db6077403e8509237e0f22081c10315b30af49334935897e13044cd48a79f461f5c3cf81f5114e085c5c78c4f03823e8408148a7820607d47d187dd042e32942cd8f412382287c12b8fa1057a08cc7408293026a46a2266c3431c0e2e220facfa30fae1c8c56d8b85020607d426682e715063a3445389350982267a49ad069038229f450d44cd8fae2e1410b8935099a229e5b2830b2486267a266c7d51d9e1f5c7bb84cd1702085c5c185d9202613448a085a50a120e8c9448f9316de13845bc41f5820607d454182c90616267a0fac6951f461f5476787dd0d822b6c5c288df11b6040c16b8221042e2e0c2ec90130c26184416982d104ba482c109820f03ea166c15e8fa1260e4b348d444cd8fae3ddc79382d9842e2e0a081c2d91a762c7c59285b913123e8c3eb8f77099a0bc47469243096e12f458c8b1d0206466c59185c5043a49b444944cd9f461f5c7bb821723362c8a16cc1511a3241a40e0810105262b6416c86571a762c94853830f099a04ec4534d3b85960b6268cc2d905962c746db8b18995b0b147464ad985b20b2c58f49638d5a0fd216ccae115b62b0c2dc82d915b22b0c4bb82c71f463a343ee84b712c61b040818d1914b2407c2ea85dd0bb232b268cc5d324da225256cc977058e2b842dc8cdb15a90b6656d8ae102a216e416c8ad91d190b663288ac3058a296468c82d91e6d34662ec8d15842e2b7a2ffc4d50bfd342e3568ede99bb095c8df4cdb89863a32656cadf25fa2b72652c5d92411325e0e080df218d0b9e1739235170917ee2fc85fb01590b961729038855f33241574c798c96442a3f4d0290fd131960e28d7c98c313047d5448988fa122262bc2b31e7d2b6625c8ad898ab1e7c6274c3f8f3a1ea485b4c2f8dba10da60ec0fb217d0a5607d829496fb13044bb496392ee12f456c493988760a5c209841103a607340184935879616cc5c14933813a3bb248fc14d25a20a5c0e6889c914f04048348093036e229a487c0c70515)) (q (ReplayFast.packedGroup 6 0x3ac1d088c28bb708dc1e4400789960cc40e881d9000d01be165806e88ff2e7423f8b6889af010c8158242887312ec4c742a185424cd21d0c323070f084c01842a1a5aa0a8492187cb221641348c542a196662cbc8268a04838f434c6274101966e47da037c3a11d7a040432b86490cea1f5c3ee87d50fbe1ebc3bd806f003645cc0e38f0b070e3eac2db92d512c229b4535883f05420c3c70c9144870f49bc63182f0838f195c1d08ebd0cea1f5c037801b0ee6071c59481d5236a0a5c06f80eb1882081618788c2838f01bc0ea81010cae0e8475e801b22e619cc21c81c724d2265c599883f061e44420e3d0c90d2a0754339849d22e63af433a87dd0eb61f5c3b980df01ee03ac3fb88c3163226c418783f71ece0a440e39083070e281408f8447040a354a21cc06f03aa040432b83a11d7a19d43eb801b22e61f743d787731fc610e43fb80df219110e658c8b2f2612281200dc0fb066209542089119003501be1d086571d7a19d43eb879f11a23c4c080917300de221c21c8faa80df195c08083a11d7a23448b993390cea1f5c3cf8f130ce612743ef87970ee6135c08191b324d2166c0379069165a0fdc99b406f9d0216cc11086750fba14346a092090382176c1fb8297210604cc0378cd09e272c6c59c87111651135e08088d122e6195c1d08ebd0cea1f543bd87d70ee63eb426b85b5163e2cb478984d923ea0dbc78d4fad8cae3af48b993390cea1f5c3b9933d0b9a45cc33a87d70f0a378c93e830f1f7e46d45958d8f99522252468c6570742040424bc0fb1d7a3eb446888871f56125c5c748d181f6234475e8b1b167226342da8497224d234607d8fad1d7a23446c74fad9c3e207c1878de32451363e07d8ebd0cea135c2da84cb082224e419988951b1d234607d86750fae1e1424b8fbf021646d45a181cd02ae154e2088030892f1a542868fad1a8110e695b8b8e87430e8408086570c9219dc3eb87dd0f5e10e495684970aa62cfc78581d50ba2281c62293308aa745cc32b86770fba1ebc3eb87730aa64b043b991730aa61f2c985904d19ae46622a9d0c901be03dc07587f711a1125e8e0858b19ae40f221cc3a1082703ec24b832d217a10e48ac869f0c8a104c40385468743040432b83a10cee1f742a98b39194a2cfa2a9c6571aba4ab48b986770fae1e143b991b324d2154c8348b8f1f7e037c8da8b43052e07342e986afa602224a2a9d1730cae19dc3eb927d23f90e861b681010cae192433b87d70faa1dcc767877b1aba4ab48b9933907421e642da8b39118241a459680df107e154c26c91e723ea35fc16982d103420f8a2a9c6570cee1f743d7871f0a260a5c0e08a0b03ca0824103855301721aba1d0c6571aba45cc95686770fae1e7c99d8b3916524ac47ef8c4f0b9a0c3c0e0881905220a5c1d08b36a677195c6ae92ad22e64ce433b87d70ee64cec99ed06902be136440a533ba2e64ab432b86770fae1e143cf8fdf189e49f418781c124de3efc2e6829705222cac1d0c1370266131c1d083c7073616141f353398cee1f5c4c6899124fa262a99bc15f23894cd64a68997209a264a926d019100e2192888c5cf10fa493270eccd7165d363e8ae8b42997f465c18786eb0051040608088d781e6432401448d18ba2224446b88d1166628142c0904d165d040632b8101255a32fc70e8b2d1672314c20085b11b1e341e0478d069c3b19d43eb8f771c3a00a265fd2ad00521a5433a87d71eee32fc04785d3165a2ce42008d06820304048178ebc8203040432b86750fbe1e5c07a9111005224ec0a8819921222d0a888c657222104061988100a22341ac88853338b164b4a998d04d16754cbe02882e294a3291c2dc8a50a1ff18e487f532d8b9e0c8c654532b852207041144ed98b6e3b6296fd2df12954ca60e081d5189e2b2a675cceb010d4c9e0ea8254a51314649445319a0a220c2550c26515414c3e1348a6e8b4f19d43eb879f1fbe0c3c28685b51eee169c53c530d83ca1f1a985c649129a3b044ef53098a2607941a28552a5f7162c80c80eea45b162c043444d889a48b431452e18dd605dc88b52df8982445262dc5b30bb228fc7988c5b0c214b562db85b314f14b46356901ca59f3c9c5a252c9812a3a0a960cfab24d216dc53c52739e4e466270ec5b5197d0a862008657054132fe2868e1d12cb0c3c2d343bf858e0b144b242a18a2632fc1a2855305420efa8d9c7d7166612fc93e8b50a3630b1c162895e9e1729bc4c68ec18b6e499212acec11e15094e1298254820719cc08140f98cb603e2002c0b700093aa62d98ea890cb406443251638b02458a007c525001d41f62dc89449e2b163478a441f85fe107a80cc51d20f93e263248f888823104480c50dd89724372683c4bf1a0d33a625f8ce8988f12e46234c53897e314a811c2492045428e2659272996f16cc65b445f8c8a117a82bc57f214502f605e905680df02e403750b9a36646c23d2c5b50f4903be0778290a16342c42dc85b31611169e2d390b8a367121c8d949a7890611f44d352bb85922a5295bd27d24dd25d64ba82c914ad4ac653782c913194a1659886e5167949f62008818a4df29b4164898aa4db49b453b82c9132949b616282c712dd49ae321890aa4c72e6c8ae8ba4a4bb45745a344d7a1f2135c75d524f83824442923c415117548fe26089aea46f) (q (ReplayFast.packedGroup 6 0x1bc041847d0caa19d401485d3011e247c0718aec81c301bc041867301c2098456f8087010601bc7a18aed09062c2418980f30cf61f5c3cf87731b8218e414b81c10a6509863398261266633ac1ce4261810601bc2e580e11e862bb42418b0901e619ec3eb879f0052023c375829719d20c3c0e0843281c301bc0418af70caa11f433a87d70f3e03843499179097203d4580881f061e0cc48958b0881c3020c0378af70caa11f433a87df01c22b7c1308c6315d90986041806f15ee03d4014847d0caa24ec0cc929481c301bc04180e1205e2bb2070c65508fa19d43eb8773197d020e070808300de006c46b917681c3020c03780e104c2020c0378123005245da130c06f0106038434986970052369c8ff8ed925bd0386070812322ee482c32886788247123407d92451d75038625b867b01c21f5c07d891f0f3e369c7ef830f1271038633d87d71eee1e7c3499177241614344b28fde810701bc33980e100360e8424b8083190a335c57586531f5616dc953408380de03841d08497003619cc33d91150fae1f7c3f085b71e1a1bec3cb874514b6295c434886b11a2257c4ee81a32386471416f83d703160304130808281c301bc3398123062203848b5842322290386188812300de14b492580e08a5b0884188812300de19ec88a87d70fbe1f842da86fb0f2e1d14565889911362ba40a7897f034605a68e191c505be0f5c06082470316020e3af86d1034620cc04181688623048c037848d01f6491475d867b222a1f7c2da916b0f2e2b2c579891f1efa25fa091c06f0ce6125c188852d01c2476464284830d2a2b14163897901e624ec6a991b51ed20a4c0918fa9039a239a296c67b0fae1e7c3578f770ba61a5429686370d660b1c4bf88191fbe100c187897d19ea131c5cf46b3a36a3ddc3cf8acb2652206414b83ff01d622ec7938acc8c6f174c6838b370c6e19e40a88afc8d5f2b1457482c7189e44f44bc452d8cf61f5c29686af0d660b1c4bf927d12f51ace565927d158d1abe2e9808f1a0e038c31b867915e514b65628ae915ca0b1c32a867912f1125e01483148623123434a891f0621108e0708fb113ee07149534315a36225d2188c06f06220b1c085897b12fe070489043119ec2357424b40e189062ba2037c0e100de0c4418a801b082312fc91f43158596038403785cf0cae19dc3eb877300362cc424188c3062a36dc5a343158b9e131c69e40e1859601bc07088870cae0c54598802924da314a18ac06f01c2221c53b86570c9203ec24692451cce19d43eb831124ca2652188c02901c30e8407041c38b7208c2070c2cb00de26c45a780e1132a13042e98657236a19dc3eb86fb0ee6070c5988c530622037c14b81c1039a36dc5a388fb062a18f46e086af16450c5659886770fae1e7c324831502ae22ec5aa850b08450c5659886770fae192459e91f9080214b43e74311966213042e992ed18822d1c18784c707a201f40b541c3a36a03ec246810b08222cf40e6803102ae4972070c9950982232c46386570d2a46d450786770fae1f743ea87df0f3e1dcc38f87330f2e31bc598848321a20c5418881c301be057c0708297238a479c0e083d71db6144435886b30d8e0024106820901821ce20e1cb3111964a14372842707fe18e431e84070a6207040e182971eea03ac0f288bb16a931be26580fb239a24e24d8c2cb00de26c47a18b3118de2d6c32b8483097e19d43eb8cc502922d3a662c5b9258e43424d8c06f167a01bc32b847d0cea174c4d84c6f80de31bc7a18b310b9a195c2418675011e33a42018151168d31be0378b3d0b9a01bc32b847d0cea26c6047891f1662038e2008ce88107038c04148d1873a3da2150c41518dd01be165806e829f03cc0a691b5052e0734970406f998a3c2c2e7814f00de12344d8917325aa195c75e8fab0cee23443eb87dd0ee61ebc46182a103b2223e0e8866b0a32317c0fa888e93633c2c662814f00de195c2468ebd22e6173c33986770fae1dcc3c289b11f5616dc95088c31e26131c2598a709e27173c6db8a711a7b055c92688070a8234f24d8c6570cee1f5c7bb89b09d7b29b42db8ebc873b076426785cf010e335c194858b073a1d3a785ccc500de12340a788870cae3c2c8b986771f561f2c8e98b8e9e1733140a7806f091a195c8b988871d7a19dc7d58f0b0fae2e3c2018f7724a240fc93982f10b0a4582785c6771f561f5c5c788d110313af68b9926f1f553316014814f8742053a102c0df01ee03ac10284288873130c21c45a7878e0e8c67a414f80de053c32b86770fae1f743d785a7198a46d46db8a0b1686055c923930d1699331632b86770fae378c1878483091a45cc662879f189e07042da8f77236a0a5c109881901d6036420188bb259d33168a884c71eee33d41d1903102aa02248dd45a79eee1e7c2468b2d0b6a313c0e091b5052e03ac7938b2f03ea0e1a0a7c1491e8603cc0a786570ce63d0c1108ebd0b4e16cc6a992d11989354e33b87d71eee354a2d3cb510906169a75ecb2d0cf34b1c6f1414f8cae0a5c0ea81cd03a619e40a792e09aa714344b28de2998b174c59b8b428cf3172c33b87d70cf22d0c5968b378806341a33cc79f0cf126c634a90e524e52346243848305e249bc20680fb24463ecc1878de3171d230e14b80df01ee03ac214889119890e860ea91b5052e) (ReplayFast.packedGroup 6 0x6a47d280eb01ee0af4546924d05c506a6013818f1f420af43558ccf035a06a4149805105d60af413e861b036e0b8c424888307661b2a0c7c18f1f41203e70583771c1d063e15e829301d6063c9268ad9004d063e15e818e87df3bf42af86ca831f0fbc2cc880f0a7e14ec0ec81d1004e220c10d818f035a06a405685f9076616ba0c7c80f03a2076429d83ef0b32220c46381d5113e063a463c293209619b437b489f893a0fbe013880f0a7614fc10d86a9052615040ec81d11106238c09881ad03521a2c056864307660fbc186480f804e166c15f92668eef17fc73f4759819a464236cc2bf22f63bda101c6d9231231b41018dde8db3380463e8dd48c6f014c19c4027857a009c3558a8d05d609ec8b340458d660112301c0511dfe191c470851d03b514be2a0888680eb35a41518e12804f009c18880750c6e127436c82bd008a0c4477486df0eee027404f8bff0c0614ba36cc2bd004e011401383110b36010c15e86b30a7e150496e4311857a1b62013cfa100ea0c440138637101d0c4615e8293004e0c442cd85990a8207640e880750822037c3ac8ca316e62d9c89c8b90862301d416b86730621009e013849c910f447419c402788e601d4013475981d61d62415cf6b05d5206674c8cd106fa3aba3fac2fb06811f3e2b192e48eef0af4339932080eb01d415e804500ea1c4677492cd260d01d67d080750eee1c4415e87ce8e231fd40ec81d5057a150429f8711035a024440c8ff307a120663bb80750ce61c4440187f50b3214fc2a081d903a2075415e825d204e12dc4418651005a1d646518a8721f228fc88947118eee1fd40ea82bd0e22063e0c782e88e231fd403a8673260e16642a08710901f0af474047f5857a1ddc03a923d0f9f19cc98f477780ea19cc24e407784663faa022c299008a04b403b875f81964c1a3acc5630e7740a478292e4831f05140c783c48e233e440e888e907911b6635482730d674b348834679990e0dbc644453d9ca60f2229cce7b19420df4735445f9cda117c29e8c9a8a5f3ad472e860d1d5d14b66508e7b06ee39ca219c4331cd1125e1898d3f0e2111b626184bb138d01d615e807510061274236849716ee176426c8e831cfe46b41f884f4892f11b424e880307ee39da236c49d1006304c93c8b9313b62f5c5de8c6308da2fdc29791690fce0b24560446d88021e9203ac2bd0d52102c1398f390526037c71780951dee193c23685b3092e24d41a18e83182a16540ea80751f4e097430987c51d821e644ce87311335125e2d9827303821aa41fb8e77090211ec5cc85d7243a1fd44159081172911b615e86a904e60a4c24b8e2f1dee11b45b48b8b0db23a0a236c2bd08da31242a0859488db120423d8b9c88bf44a41b78c9487c7192c8c74311862214b415e8f4107c611cc33c8bff13b22eec359845f22d214bc3788a53157e0b2413492430f8a11b4444861288db16041ad866b198e358222fc6b307c619e415e829308e60af422f8889012a164c744445fa40e03dc07582bd06b608f433582910e764c1c90d811b0a7211b447381b508bd1cee7b591831ede45d2359cf4107c619e4357cbbb08ea2f521f1c2bd05260f8c33c8491057a1acc248835b0d5e03dc0759207234a095c22f88ba8d67222496446af9cfe339c20a8c4c87c73d0433c8bbb057a2f5420083e322d20a4c4ec8abf05920af429780df0d5d0f8e7d286790fa22fd45ea8bff06da037c1f146af9e822eec2618f8487c727647a08bbb0802130c4a182bd084e1ddc3b887730f463b3c3bd87930522070432d84d91afe14dc27f91f50a02060c12783fb0bba0f8a33cc2bd0d520a4417682eb035a45d2296c3111e8214b433c88ef177519e67a08f3b0c6f18dc5b9847516cd18de614880e8a5b0af4013852d13b22eec29784c30c9a2e445ff83f722d22afc16490d904d2294a299c0eb249914be8b48bf28a5b009c5c88bff057a166c1fb8e7a804f1aa415e852d004e3bda296c6a9057a102c7178273012a3a0c14985950a82125c6248c30892f04b48834433993a0dcc7374423880223c47c2440b9e8e1aa485f43838c9a1c2c3d183130a5e18e46b8431196ba2d6c18883830582365c5aa809518fe102c59e847509b22cc47438e9309d9102e9558b4f141e324427b8e7c873b07e4148438386222c8c240847b1662123459e431186220b0424d8d9718fe4b22188cb2316b6265426083f706222d3c50782c1003645a4598926d14ee193413485bb21b10c465918b5b07ee265426085b904c22cc489f8c99062632cc3ac84d107060cec84984d518fe2cf45a3866509263562130c2c11e7d081639d867682d32cb423c8b388247262c25e8b2a81c347ec594408388161bac88b81b700aa0bf4438406f80de020c56780e1130613040d1812300362bb4241867b0fae1f843b9874502d247245324169840a4322091c06f02d245ac0418acf01c2260c16384c10346048c66d8aec82d301bc0418acf01c2260c26081a302462bb4110848303461304163889f114219ec3eb87df0fc21bec3cb874502d1048e246812315ee195494a40e38d7a3eac3d0907a81c301bc04180e11626038c57b8f4315da45e4241826114ca125c2dd911484c30524037808301c62bdc7a18aed090645e40708b13161209845328497244a07144fe4261890619ec66287d681c7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f543bd87dd0f5e1c7c32886731956260c4ac89d718da07148ea826913a23b6c10385d50a1218e40ee91831376136423e9164995719448e98db512b53276643852b10931f244248fa0993730dc2ea85af074637ba648cc37156a44ea2fdc4c70b8a17ea633c4c119212db61d885c520160c9c7c9819518cd17ee5c88c7d184e087447d8b6d0bf5326629385291e3a0cac4494c958982388a648c4b912f932267d187d71bb63a342dc8a66990f14ac56c4c7f94b612cc52f4c7d984e42842ea91a095d70c4c5754c7ba57626ba0fac02d03e931de96b806e98e346ac33d4c6f838a08ba636c5dd1c0d038e32480e298d73d0451648098b0a202224acf150929314e25d90ac98930b1c97f4c418b72487261fc4d11b892e6e8ae8b9a910f221c7d5490b813e3dbc4854c3382ee411208bc117055530c68f18a2c956b175471844378c8e3cf421b496794de259c7f891c2830b061455a8c6a982743dc6094c298b6623d2609ccc9054d2ffe197831f10e12e7e1fb8d6697230ec46138cab007d2e2e1c9849c969f2d3c17c4b5b856601ba5a7c323052e08545454b3795160a5a584d2d7161109461288fc4962746649368ea90f952c267d08297052219cc03782f90856170c075811f01ee04dc10e81771516213436587f105fe0bec2ab867108d216642558c3295d7121400a4a518b163f5a51fca3f25e1283e4ef85b7141d06ae0d58a50873f04b41cf4ae5900e0be2567c09b1ee12ad60c28c7703fe3222478c895063a23c2172c52105c905069548140947f4c5c5af9317147d2a4e0e28b52951703ac07b8030950f29c46de8a6e90ef16ec43b4a77987e313a532c7f51d9928fe1348a7a93ef099469c49b18b02494a4d6ca9908ea2a8a4cdc5bb0b7227a21f7c58107dd1b9e0e282ec8d871b9c361904c932b34d45d8497ba5ee0be2244d237159625fc57e848915e524e60e8893892eb273c0d18b5292cb00b449c493b9cae28e423a8a2e927322447fb4935868a3672498c82b1c3e3eaa492c32d244521de1348f368f93131c43b4679898227621bfc5bb0f9105ee0bd837f0cf123c62e98d8e8fa31f442da893091d32eec26189d8879f353c1e748e78982273a471c6e5178d180e30192bc91a3441435e48c78c9a2cb245fc64b1d71227e5e786e517610ee61dc803080e746740184037806e01ca3e9cdcb1c6a334c6c387d31cbd0ee647d83b8911f486403f447f88fe11e42428b74910f18d4176442f973e10ba415c82b0b7616f45a8482b94f216e453948098be21484699437b96ba276438892fe86230c441bd8a7a833f067c1e3437b86220dea3fac0a7043d1f2616287c88eb3245478485ae8e232d7416389d882f305e456085b9156918b62658ec48c07353c01843c5a35e0f121aec35d0db514f68148f051f8514ce18e85c50e49141620b8d1688db31c463d44398c86190418643bfa4b6121c492437b858e25ca1b8ced306e23a5c1ba8e9086e30dec1b88e9e87730ed4186435386060d4c36d436188da2ea425e89b2824710e4091435f877e49ba188c2c9058a2662176c64b1a4d0a0655f82c913b109ee56082c913b508ce77882e8837326b41648a9282f316ec2de8bf6804f0af401387110521009e185802681b31fd414c406587ee1412013c0271e760194903802680cb0af403286ab05d60af4149817900ca09f42e586ab01b23d0472a8fa100a224541e4852f110d05e603280d9057a009c1b0880880cb03647a082bd046606e41498599057a3e840fc91a900a2245403282fb0fe60744441406580a20af41e4806503aa4af41884065828e0a640bc813100c906e615e8293004e03641198f41057a3e84028888f0fe601441af84f10b363fa40ed91a90372051c952829884670af41498f4101b208cc48a8fa11f2201441e482fb0fe60d940ea8f48846703647a082bd004e19ac7d08f9100a208cc0e681d51032400c95c423380a219ac1dc9079047a22ec95284610eb2051206cc2bd04661aac17580d904661aac2e582bd004e09ec14082911f220bb446388bf0c5a0f24221c5410b2d0ee637880eb0c0508ce15e8fa100320af414980d90b3214cc7d08f4101b21664119833909e20ee422142338b3207e415e8233235214b40a3423384663bea06cc0270cd60af429e86ab10ee0a4c14880511056036401581b9113e15dc30d8ff28a7b009c33582bd05220a4c02880d903a206e40da8ffc81b3036407588ba82f30f1c1e4869b0ba614f40bc48c78526046c0988468913f19ac11e857a8feb1fd419c488785f63c241b286231e9121f602a8886909343bc48248198a42203e62f877783ea00c23afc91522aa1b2a1bfc37d06ee391a14cc81905320dfc1bd8cca853332bc1c08e96835716d42d98a48828f040c5114027804e03cc15e8147004e0a647749212828f009c8808fdb004e0af40d58146804f3d0401346b38be2337474546058b92147c2a344438206288c5458b8717260cfc5c644339dfa435c36543b3901e31ca188cf9102f106b65c58c30831f1aa430240fd89da1dda022c4430865009e0c780270d560af40224027831e009c18882bd2641009e0c78311004e166c2cc85c301fa431c43e812d0ebe3b9a07ec02707de063c18882bd0d66011c36f81d10a821a744418ee3093a200c01680fd0eee06a673b8e6f06de39a20c7cfa1031e) (ReplayFast.packedGroup 6 0x15340de81fb1b290a2e3408d631ac236cc23980ab013e0fb46d58da9050e28842c18a1d0a9a43dc6ca42879b66300430490950c160a2c1438d2704ea3b8450c84b70996253c0bf8a149ac7358c1f88d609ad343845014d639ac210fc9494d6189b236ba0e4c6ed0e9a111c1f091e103912a5e54b826f04d229b254bca9704ca2cca6accaa113ca281c1358a3695432a849878b3e9aa73edc8ca8a889a7f07944b64d3d8fea0562550c26f154134e62c285769a670a4c02881d11a6621b269ac57f0d110ee61dc82651e9d0ee64f4826b14910d4e0ec80eb1122150c0e883530772304a667cccf05250dae0d191c486a716041f3858b06a60dac3654d338a3a045e33781170061147e2e8851f039e151a3dcc7b90e8211f43058de49a4f131c13a4d1ba1223d1466148658122007c02688649a2f173c28d8b9098b3316428f905e9a0f144c83a4cf5861e437262cd01901da3162675cc0f21b133a60a892c28933146c613432599d219a450a8a1909320c9221bc5bb0bba10da674c58d200d339e2dd8437a1f62d8a192c40f1a220c9421b4cdda0b23d4a4f7c4d516f127b64f785bb0b6627b266dc31d0791334e04a88891cc533462cd8de09827304c3368ccc81e31bac88b830f074603c2667c6690d4e1a2c09087169997176453b4cc788163d5a662c4750902285a63ccd710c7231e265fd2ef192532be2dc80b2995712647ac869d1bce103c6f64c9d8d4e163c34441bd8cd206f41534c9b8bca3f6264cc40108ee374a1c1c5b9070532267598d7e990f17748864c7f8cbe177426c8fd898db10242514c2b89960f1a5bdd0a1184e3b8c0ca86b696db11f44f24351897e0d424dac4c1097211f44da4971897e25c2386cf4d0e19176e18e83af0bb52cde2e3830920712bae1848e8a8c0f029c0548606952b188477046b38a421aca543c96f00de171402b852b1ed2022c92c47258b8a392c3e585c506421c924efcd63253d022e267808b1855275e267808b1849260e1d7803092e312e4595496f8616015a4b3c3af063a149c5bd49618b8a0eac94f435386ae0d4a07fc0ff221124c610e803088df3d2423747cb843a21c2373c651210517ee2f28a7681c716f437340578ce6015c03787cb042e148407185c50a5617ec3568ec5096e25841658fa30faa3b3c3ec86511262326c81f45fb8a42171426383b118fa0554321840f0bf6360a3e5c05700de085c339805701c6194433b87dd0f5e01bc3568ec5096e25843e5805700de19cc07186ad1d8a12dc4b080a30ca214ac165893092c3038c02b831519111f2e3e5894918da4662331c1c1166d0b8616f90230de5039610b806e81c7015c037821700ae01bc29580e501c617c46af80e90d3a2582071c05700de194433b87d70fba1e7c3d780e30d2a0c544a491990f76381c10e81c10baa0a5c0748a8a81c7039407182e10596198a4b0c21d15160a5c1718f4d00aa453a331c0e301ca0b8432886770fae1e144c18c7f12be297c81b900b03460e8c8788a5c85c3194433b87dd0f5e1f5c3cf80570a5625c470f8ddb14ea277c0f290c1067624146649131150d0396071805700de03942f885211d161acc1d1825705c2198c16282c71f4642ac4b4466380ae3e8c3eb87df0f2e0b2c6338ddb12dd0b8602b82e1207e42ac7d142e180ae387c03785210b8a3e8c74687d70faa16f43c28ecf14e2389c6488d1b07fe1562072c0e300ae194433b87d70fba1f7c3cf87730f5e1e5c07282e105960c52170c0e305c2194433b87d70f3e1dcc3ee87af0fbe1e5c16580e485c3194433b87d70f3e1dcc3ee87af0fbe1e5c0728057130625ba072c65100ae25c4072896113ad03965388a6b14ea277c57584870cc629b4246896681c7015c03783b11d16039410b805700de171478e84c707620f3403e830f05c20b2c02b806f16da194433b87d70ee645cc54a80112332038a54ac05700de19cc5b691730b7a29b4950842507fe326463e42e18ca219dc3eb86fb0f3e015c18a89711306413c4af40e580ae01bc10b805700de0ec474586510cee1f5c3cf82e101ca2a544b0c94908a24662072c2e105960b8402b806f076214ac74586510cee1f743d787d70ee629ac4b08a7513be039470384c1090e29b42ea8313085203a478e80df1b7e0a5a54ac3b11d1619dc3eb879f0596275e2de89d708a22c84893899293af26ec4a642e180ae01bc1d88e8b0ca219dc3eb87730f3e131c18a89711306298c4af8a5923fe03940d18a5b23d2370426882e09307194433b87e10e8a1f5c3cf85bd130611447db81a31301260e4dd894a92e32b3452b845113e508461d884c70b8a10548a890a1032a0f340448211015925be4af8a5914ae297c24384d523850396037840f18fa149c0728f1c8287050c78e48f1811a090a02bc0571f461f5c3cf897080af25bc6438f4100ad07d601385d31305015e8e58fa30fae1dcc3cf841111e20af48da8fa1052613340e080df00ae2ee493190cd03ea2eca02bcdb70906109c5f3863900ad23c601385d32602477419588f0937713047464983a60247724b7cfa30fae1e7c4b78971a5ea313a4b7cf4112de25c4643852b193a2af42608651152a120c15e8fa10526070406f90ff1db525c64b7852b190e327455e8fa30fae192c932496f993a321c7d1898312de474c4b84983990e32742958abd1f46)) (q (ReplayFast.packedGroup 6 0x136404785d3148e428c2bc8a290ff21ffc2008475097e1dcc3cb8cf0964b16cc8c94561852204bc14b425b8ac2096c8764b1b8d9240123dcc4d90f712b86448928095af127c2764a8986a600a253fc5c5007d0d4e158835324cd288635f8ccc8c0700c43f88602942f0ac46094353843a170c28d802724220ac4906886d01ae213435f835293473484787488d8926071a3cac6651e31171e2dd8b6288ff10ac7a9805503a220621e5c5c70796268c16586bf15c10f2e20f8b93004e2c9416384c11d1a11fc5c282e7042e0f2a23fc41f172628840138b251f461f7438f8b0907b60704544828504ca0b2c7dd820d00362b840ee8069240e0acc14982a708fe0484727477f85822232278c2c1213a119c65f90bb09e1107e20f8cc7164a19a415d90b30556041450b877f1e7e2da23bfc0e509b2196c23a840101fa112c0a8877f13461e548e14a1782420a4a4cecf1921ed171e0138b24883f107c57045918cca34d220fc02705962c92055c5190afe199475385910156096c1b18c8287b7075458440e581ca2dc420f8b6f07b60a440e092670bf62dca20fc3db22d229fc0138b1b058a0f6c072902505962b5c148829303b2035c87b8891054e49240c986bf1e7e37b47f3899d16c22ddc2618fab0b6e05c45b943db8566171a081c5e51e4e1ed415487ad24c103961ed841f166e2dd45b785b9020603942ea821716e6466c7bb87c521aa285a59bc41f16de03942ea85f116e615c45bb865124f619da081c10314fd2a862de8b628207107c5b785bd01ca17540138a17163607140818b770ae22dd45508b628d0f486410345718cca04262c181088207107c5b780e50ce6040c2b885f116e9107e07285d50b8e19b40138a1716361a1c53f8265083e2ddc58481c123aa3eec5ba81dd0afa418470c441f8cda14642bf82b5052234d40e881d91f821a6c47f8543083e4272550c2c50f8a23763918a7c8d0f0754929857f16122dda172c25705c915c65b9850d0b6a2372072c5c7004e2c6c50b866d01ca1a1c5bb85710b862c243288b9105ca07042be81dd1f722dd2343c0e5004e285c15a8d6d00e629fc55082850d0e2dbc0e28dd9155706dc00c81da8d0f1a1c6414073856a14843368293042a2cdc233805100e503960138b1b142e2dcc55580e51ada15fc5ba8b6f0bb2062488740e5942e2ddc0728a7f0ca24a0c6da8b750afa2dba555cb7315562ddc7d187d70f3e2e445b78c1d989e30060e092d6972319b40138b1b142e14649298b090ae629fc0e081dd1cc92aae15a8d6d16ea176474445c795ae009c1658b1a81cb009c07286731f461f5c3cf92d7038207545b78571189e2dca2b8c10316ea285c5bb8b6f1f461f5c3cf87dd0e3e15c410b8a7e8ae3495c0e2845116e62dc42e080270cda0b9458d81dd2371040e5bb8a1716de1824081859b1f461f743608aab0baa17742ec8b7116e6148433685730ae2077477e90390b8e29fc13481c51f752aae2dc861304de0f6e0138b1a87730ee45a88a0b04d229ca122caab04ca2902052cd53014a0b7a0ebc1d7039e00c20ffc05f00f60f6c7c541ed848a07fc0f64a1d8d364b72468c57f238d185e30c8616908f25bc037404d8c3606dc2e5884705c6007c195804d07920f4412c869d098e18a403b9267057a3e040ac461b836e186c2e5808b05c6211e3a7858b0a362352421cdb714511f1e5f28b0503ca290a30dc0290b8216ac04582e28b573d2c043424b88fa34920a1c5b911a102ce1d880b3162e3a2c5888151130e050c10b8a69059205c4586850b0b7a0a0c86788be81671824059824b0b5502ce78e80b30b5705444c340b38b562b4c1988aef0c9a0ec41438ae30742321453485bb016516ae1d88287004d092e58b8b0d0762050c125861b0f8e3c74187907d162214849598b7b0cd6085c2d547c78c96050c3d08e03042e29a230dc40f082a2bbc57d8475219e3222308c4c70b8a085c5c84143898612e457781431609182e2dd82c91dad175e4d880268a9f0ca4043451382ae4b0c10e8335186513168979256878b499468643258bae4822145c2c919cd0a1e19482f90a361d3c66b85cf0db6027c4b083c9009a31d2141c1c51401092e2ea85d90bba2c5497e8b1083f71f5c3ea87851d9e32420e3c6670d19029e2af90d68027029c511824b1b62071c2be8a1d00261824421884721ee36540fd85d50c3633846d58d9f048e062c141424b814e36c42cc859b04960a2c50f424b814e36c42cd859d0025071e0538a2314363e8c3eb879f24ce071c50f41fb9b661b2c48a854d1b51004e50f8013014e0a1c2398db11446287432986750faa3b3c3ee87af03f618242898843108e17943e392211b66153c0c5861b04960f846d58c4b1b3d004e50f8db1014e288c2a5857d144216cc7d185d911ea1f746d98ce1048e1b042af8561031618446d48d9507ae0304009428b9b6215f401382170515065e0138196814f36c40538a171e76280c16590b313e90a2e5018a21050a27841358d9e850f36b4511847d0906285c50a8db10b2e2c242a08c1c83f716646d841bd804e35a20cbc2cb1405029e21f80a71b5a11d450a84d91b5e3b8c276849f1a22131402483c51eb20c9465586a70b29029e21f84730d02358c6d98d610516065c27a80a7144210fc77182871b55065e2c18a1d06d213d46d480a7032e) (q (ReplayFast.packedGroup 6 0x383c1ec851f06da02bc2fe92551c1238341be807b18e604e406580c3025236546fd8ced1aaa1314124805b03023e3a28fc4110765131637781351a5110460618ced0192365409a81291a521ad46aa41e182b6035c0f043c5824235521a8cc731c1e0ecc1be90211c11040e9928fec811f023c93a40118206094c0088151059625c2192d0f50ecd0ae6353911e8207040c00881511bd509d62bf83c484a70c2c0084215857e41bc013413f99ae021a081c6bf0021013633486ba80230044081927700ae49e40268d4b0b9612dc682404d809a17546f485dd0bb2475c97e8410809b0044081927700ae49e425b804d082204fc8b9827506a20f042e58d4b25321314550404d8022040c93b805724f212dc8bb85c50782013209fc011059645da081c1030b9e12dc09f83c124f104fe08185cf1bd212dc83f8d4b027e17542ec8499082104fe6f48157027e008c0f9c807161104fe09f84b71bd2173c0ab86a11122151c0e7c807075a4af209fc4b71bd200448bb85cf020641fc6a5865d06460cd444a835110ee4a62081c01122ee01361659172802312dc00884a924f23e8c3eb8723009a0d442e586930d2e040c93b907f2532439c8b94103820637a425b8011095249e47d187d51d9e134425781711f8210446dc91d6820737a425b8011095249e43288103082204fc2f291d702ae01341a884b7002212a493c92991b6a49dc2be924c827f040c6f484b7002212a493c84111f461f5c7bb804d0d263c9c0cd91d70b4642dc336850924ee1d3c2be8e19228e4182081cde9096e00442e583b12142106c1e683c7043a013c449404d842e10440269277096e004425492790ca2378c1878fa30fae3ddc2e584b70b4d01366f484b7002212a493c8fa30faa3b3c0818411009a475c2be8e190a32307c19a88fb201d040e96182150eba0cd447d404d896e004425492791f461f5c7bb86931e4d004602692790206004412992768023040c8eb8d4b0d26013493c86530cee1f746f48011064a0c3c78e84108207040c02692791a9637a4349813f24ee48340e08651214e3b6c187850d0e1a104209fd2990cda013493c8d4b1bd2173c66b8519027e09741348351184623fc8a3851f039e07cc60f8b8b1006135c10142539a9637a48eb8ea90822146c308410382064a6209fcde90d2623d476a84110baa0ec481c4103a2e6013493c8d4b1bd21a4c13786ad11ea028c208404d9a964a6409f82b922e609bc02692770cd237a425b82b502061a24721869b04a6243c1e692750762104209fc2b52532013493b8d4b0206161c09f80271a964a641a88269009a49dc0e28669050a376477d9079213a23849779248827f352c0269277253212dc13a9173042e10442ec90d3221d040e33491d7027e040c1a8413f867e475a081c6590a161a4c10b81030821013694c84b71bd2173c1e0804d078a0ad409f43c58b9e19a44728cd70a320cd432388ff264a32d209fcd4b22e609bc8eb85dd1d123f54721404d896e173c35086690d021a0c4ce82a8800f01341d08006809b2fc40268b59078a275409f8bb7098621945fd85b505962c44163850d0ffe0c3c60088be8fff01345ac83c513aa04fc5db84c30c9a001c16387ff10ca2fec2da87bd0f0612cc80e8be490cb085c00347ff800e174c34e83c707461ffc0268b59078a275409f8bb709860b1c3f147ff842e2fea003c3c513aa001c2618bb7027f01345ac82cb18ae2c42003cabb05862fc40268a4f078a27545ac8007027e2fec28d817103461d3c5f28fb7171a13543a187972386120400d8bb6800f2aec0268b5917fa0a1400381c105220b2c1598b10800f0b0c5f8804d16b2293c13283c513aa0b1c3d2864d1812300c5db828f000d1e962dd8ed6858701345ac83c513aa192c2de82c28993100c3d243c5809a2d6416586bf16210a8e109821d005107f62d9865d09aa464a026c3c517e2293c02682331622085c0fe91cb0b2613244448095038238e466c8297054604746c444c9809a085c5fd888914ed0f168f9804d9e820c2c4ea84c115760b241198b11176e19340138a4f0cba01345fe85bb078a0ca4264888905151bd60ab924c8993173c4ea84c10c9a1f9c3c5851b25860c9c5f243c5949e2ff41348bf1038a182a026c2bd004e0134148432789aa410c55a8fd884670d4c90882b1241a43dc03b82328587293c13282c503460f1209fca4f15762d6413285b70b3a00a44ea82c30e7e1c8c1188bb7027e0b142db8228858700a44ea8a4f1576456c5ac416d8b16172419486f510ca3602032c4c900ca25542608a49146613645b487fb0ffe05b43ec8797141613fc1fb8a1b064e29147af8a4b0586349c24d8b6a864f130426c8b690ffe1e5c27f83f714361fec3ec83270586365a264ca4914662da45198475145205b47a08a0a80cb2924519865b00ca292c26485791afe41cc52385d5148a4acc1d183b1049628ea264ca4b14661fec3ec92e882db1fec3ec8a3302da25540328327a5d2292a0b6c7ff0f2e1fe437d84d9058e13048e181a308ea11ec5148a1b0ba6491419384cb01be05b2032ca3309b2132450d847b166e28a477086a714922da43ff879700ca06649384b698af22d8e10b8a46966f132450d821718c6291c3ff857921ea2922264c5d3205e28a423a8217166e292426480f114752d861d18c46966f) (ReplayFast.packedGroup 6 0x45a4971873b1162032c06a804500e6096c68c40458382038c02286df024e242a071cb65083e2c6480d8b6681ab0a4c3348e04819719a4702868c819309bc2dc91d10e361a1a061c39d000902f61c49056816b0b0414840b1804e02be28d874e81430b0402d40818a16038a038c2bb00b709ac16282d704420a4414281c118121e9201ec03d14a233f41c6832f072a24ac06a8890808f30fc7588dc8807b011c18f803d100d011e01e804715c100f6194803c80570af4015403d807a011c015c02d0056220a01ec4910566044420c807108d6016c1ac8f53005a049c8b1803d0b9235d434e855d230d00f60ea812722c63d4c943803c80e31904940405b9ea610640939163250e04cc0888f5512562074864803d857a0a140378a3f19a500de13b80bd0e5900962c182b8800b0014149401790b23ba42b74009a00a02c47e640059c1e001470884fd1b2a046c6aa8e0f000a38440128e130012382400b836d006e382c222805b072e31cc040849f096200f202dc0051c2200dc00b8e0f09fa0e7c6ca40379c1e001470884fd006e365201ecfdd1c1900de0128e13032200247048053006e0bec1f680ad01ae08640184025800a384427b8e0e801300147088e0f001213dc7094009804a365409680251b2a383c63980090d8a1d1c02d40259c1e001427e8e10800b383c00b8491026204d46ca8c73000a382c1c48e0900121b143a384fb1c260fb465381951c1a02842774005802e00141c98e14800b04846aa81311b2a383c09a8c73000a111c70980bf002e1244239836d006e382400486c70d9e1b4c3b7802519da05cc2558ca71fea3db200bc16102c602bc0b081211aaa005c24980e50192382421f803d05e6030a01ec0fb02c210fc09a8c730192382401c80b700e21b1c3a486c50e8e00f4239801101be0c5c20084270ee21dec05a8e0b1dfa383406585ff07ba039a065ce0b087e11cc70991f51a3e12bc32785690ab2362a05ac161026a31cc0648e09007202dc03886c50e8e005c0e48e13251e127c83881e0807b058409a8c73019238240ad8e0f02e602d4676401782c211cc0648e0901f61274098843f026a04846ca8c731aaa02dc01c80af00e2005c36286ed021a00f414d80df01e6009c02b8b271016269200bc039016e10fc03886c50d8e1bb43a487db002e0c6201ec03d09f6384a057c161019238240578e0e819304e40648e110252382c707837501ca11146aa811b019504e607d80c9026236540908d55030204d463980b7093a04a47058e0f07660f5400284471c2604e431b82ff06020bf49478e0d093e2dec83881950e8e13d43b483f107fa385c69183428273382c70783d5016e12740b7841f1c2a15042bf8dcf24821b14364874d0e8e078417b81ff24720e9c2ef859d027105be2e485891a9a3be435383f10b2235d2064c161026a31cc0648e0e82c704c46ca40c982c210fc0948e0b0192365400283c482c3384470784fd1b2a032601b80c88273025470b412981f6014c3f980d705f6201c148404980920512064c16f004e2002040c0811b263652061ce0b05ea3bf470640af86fa04d463940a1893e077a040c4450009016e6c9849f0962077c706403d88aa0d3c7054037806e384401e8ced018a02046ca403d815e382404f80c9013a02846ca88451bf600f463980371c22016c707900522061b143678221044a1d1c3b78dcf0fde416c12c8e16815f027c064809d014236544228dfb007a31cc02d9103044208946e7805505c6150470a40a1806e3844040c4fd1c1d00f601b8e110252383a01bc411006e04e470580c900b6027c04d803d1b2a0574706870909e610fc24f8fdc807b33b463980331c1e06c41a786d50ec62b3c24f80af01361bbc04090710141009680286c70e921b143a6803307aa02d401e90090dde0ff4012816102c616ec00e40378272382c064805b1c1e02bc06180c718e60924704804f05d200dc03880351c2a34a41c98431011214ba174c2e90d890d3e21f8459000a3552174c0c9027203141248e091b2a031c6fd8e0f1c160f5402f805b1c2a0e4c16e80bd05d222b2124c0c71bf6030c6398e0f1c160f5402d80af013e027401c903500e2152c36286cf0e8e1dbc12486090c1a385c30082598b3a0f4c2d68e0c8493383c3a69009087e016c057922b03c3329c70641398192027c70a8455071e1f3c68e40c99c1e027c70984f71c2203247058e15071e0334053836924d61562066c38f08b6114c3f440c99c260784706809b013a027c70784fb1b2a20ec6768079019231cc02c80cd1bf6016c09c8221044a373c12c8e1709be408a09cc09b013a027c70784fb1b2a20ec67680c918e600cc02c80cd1bf613dc70883d700b602bc36686d50dae3e1c364876f02721f3401b83fd0c12098c3df84db20120d3c704854b0a820e4c2ca41e19c1e13ec6ca80cd1bf6026c04e809f107633b40648c7307ae016c17b81e10d9a1b543688f870e8e480426983a483c3383c02d80af013a08841128dcf20b616741d387630e8e1b243b487cd04d20ff20d8c05b163500de6398c69006e373a09cd1a70f99016e707805b1c220e0463981298192032e27e8d94814334a40f08e0c80b7385428f836d1c1e027c02d81b10abe38241a88915018603247068ced1b2a1314368874707a616747f2405b9c2e016c0508e1680b7)))) (q (q (ReplayFast.packedGroup 6 0x288c1078146847f11f424180e51e86285210cca23047e0f2c0f480ff150e0864107848d049311f4072423f929e1304501894f058e3a342dd85b313c2085c50f4219950e2854241820f9f461f7c3cb8a030d7e0acc859901e83d3288c3288a03010e253c0d1801b142a479c26a8021143103fe10c80ff16ca083c01081e916f208fc5c38c531f4508fe165823f15b5090e87b82a883d3083c01089ee81ff009c58f90cb041e03fc5c386a71eb103fe1218a83004e2c7c162820f11b6237c7d187d50fbe1f8476787970e8a00845bc84b9186e3a342ea81e901d20b3c17081990346267c07f87ca848708648658027163e08fc10b8b870ca219dc3eb87d50f0a3b3c1218249058e0ab2124c20f1d1a12e40108b7884872e0c107869300422de44f784a50b3e30da11fc20f046b0ad4667420f8432432c10783cb056a08d450d829301be1afc4cf82c7232a1cfc37d8832841f0b5c1e58b870c92194433b86ad047e1f843ec82350e8a083c66f8dfd15063b844cf423f897213045bc8151133d08d60d182ac8433009c58f420f87960b9c2d982d8840b15f435940ab8b063f8c80c80aa8407070410442018d4e160c76f41ff8cee1f5c0f0c7230f81072618f9122837f0cc426586dd087506ee16589fe83234bf446485570de9061615e800481b30e7408d40cf8afe494a063c2c11de903162ee8ed4812307845344085865a0212044c58d250d02162c08f52809f0d4c4b740478b1248b201fd0170a8900de2db8e8c804300fc01b8089047e05442638021009e4af41d883ad02ae00c402388070c09011e35386ab00de0c4495e83a300223e247bc914f0122027482d829701be011c3f1837a809f00dc263804b229d011e5a982cb161900860238021004621ca023c089047e00dc95e83b102ae0eb401882190566459a01fc03701f6207a01bc0370666022419882e3021500de7248085009e022411f8151098e1a9c2e5803707623a2c102821d05c643dc53f8d211126055c7718f8d018e0c741808603228e248c98180d91446015c50d4037818a06fc04280c5005e0ce4027803706760c3c04481510b96131c0678b89008e34843b2803e808f013c0428089041e0b8c02340cf847e1a9c7c4833b002202240a886ab00de0c447bc87bd0f52033c1d1818504ae01bc2ba85d50bee416c14b80df0b4a0dea067c08902a2172c2638d21007e031c04f86271fca06ec7e585771dc61d42062c04f01122352042c6f5009f08fc2e580cf1a4202240a884c7007e03147c686190c4200dc19d8011061e1aac353804f040a021425a83ff0c86191420a8b8b037606dc2bd81910e9e31dc1888185830a001a0c8c0111006080c4a481910ca219dc88a87d7141e1dcc455842509b228920c8c00714720d14511404f811208fc2e58151098e033c01f809f1a42013c0628f8d02aa18643108011061e1aac35381c909ea224c20a8157043a06ec0db90f3248e115c232866f00de0c44003818506524c6c10181910fa506167c48f790f7a497c3d48f2717e9033e11f8621098e3924100820f02ae30cc0db84c702ae30cc1de83a90ac2033c0aa8184806f392401b83bd075208d40ff8201047e18842638157186605540db8561019e061610c80ac806f131c11f823502ae30cc10281ff04021864310808902a21a9c2e58609096a348401f8643082a364404f8b8b030a066c0db8036830b0e2c9724037830a24ec7528e211d3636ec72883df00ba00da11ac1ff040208fc31080890d561a9c2e58157039200c410e8234839308fc2638089041e172c0a8803f02ae3b8c20a809d0c321a9c017932d05f60c741808597039222c46e14235898e083c0a8803f013e055c7718415006222ec810819b036e43cc0c2866f00de0896509821f85962802100c089072e14bc10041ff811207fc0ab924d1a56080698e829083ff39242e58089047e1a9c35581ff043e055c008830f02a2491c112802f2032118c18e83010fe243dc3f68f8903b6115c6f98e251d4632ec10083bf2172252402b85bd24be0b0a112c1570062087426385cb011207fc10f820f02ae491c8a881511fca00fc2e58d6f1345087e0a88ee31c920244690820f87620eb42ae42058b960ec43828155043a02142fa41ff8dea0224695804785220a5c2b08137008d07861418b0c839319ac33385968363087c799880c806f01ec01b4089811240720c8c0070bca294a044c191098e06c40468157039205543558089042e12a42e58213041e08d411b86b7006202b4313932d19524c0481983210fe2200c24e80110b2e135c5c08565040601bc5118a4b14a628e464c8a2e83bf090c04683868393064426384b50836476c0d8c5cb1a4106462e583a9075a055413c889503a623c2047c4cf0ba6023a0c0c35b0cd611c4322880e816702cc582416f87ee2c920b1c65b09b2100423a864d1a62007419b87e71fb2060c05f878107b2093c94e844a82c3197c1a491f4827319ec3ef879709b21d0461d8c6305a20b4c6f283e519a904c620181fa825323ec63e411b83ca0012088c66920750436159926681cf194c102855081c70d342a68f7b0ea9035635390fc819716044664073a39e1aba022c29103a60734149866901d6011424d8d97240e1c5c29e811d11460e6a022cccf0cd245a406a868d0b2a13c414881cd03a60a4c0758ccf0cd2) (ReplayFast.packedGroup 6 0xd0e119834325ae07545a681c11f461f5c3cf8c4f042e2d521a1c23314ea0cf40038fa30fae43dc1a18c9316750d0e0fd8b4d161207640e886490e8217546de8b4502a2224c4c98c8b1d822d5219ec2b5067719a4121432f8b9e1d9c68540f988fa19ec26c87d50ef61d041278651097203e41258f5d1ece0cf42f741fb950e315c0fd42958d5a18b20fdc33b03f60a5419782c5068645bc4c54343867607ec19782c5255a19ec008829504420d0c5948db702a2423a1a1cd5723dd0cee4b782210a560cde90687eb05c507ee110852b150e07ec90682b120823d8a0fdc673150e0a54110832f058a0cdc0fd86ad067625341af8ed91b6e49b4051898e867719cc14a8a87065e0b1419b81fb12c50cde35f929a83f70cbc16281fb140a36dc199c021141107ee0fd8a87065e19ec3eb879f058a0a542de8221038a11446a08509228e0ccc1af9137131d0cce0148809165e44dc5a241fb802216f433981fb195a3a520fdca87002216f433d87d7065e0b1419981c51db235042848639228e07ec58e9137163107ee3eb80110b7a44fc5988b2b0b8a07ea199c013227e2812197c0110b7a3a3214ac15b00ae16f419782c903823a3414a8010865f0b242de84c1110d0b9e1738fb6865b2b8c1658b26863f46a429c80128603284c0d1895c8533084c0144033857e00ca139c05d247506fe20a8ecc831f150484b40998682460414c40338d521a3c019858f004d00ce04c8273038206fc354803318821a3c013858d031e3d5c1ce90fd0602046c5194301813209cc0e081bf0d5200cc620868f004e16340c78f57073a3e747a08301023628a204cc273038206fc354803318821a3c013858d1f3a1a2c32190fd1eae2bcc1808f6515d100ce01981bf1f3a0c7c139809903823d0418085fb17710c7e04c852b24cd02667a080330d521a3c87e80270b1a2ebc5e68098806706fc354818f21fa3d5c57c839d023600ca18bc4b7086a00420dfc317037e1aa4345864f0c86063c347802704e6163c2c681c11eca2ed45d584d91cf2499c5d94317837e1aa40c790fd1e822e620dfc6a90d1e063c87e8317004e09cc2c7858d03822f4c5e4926717a231540df43179f3a0c0637287730f2612fc23a84d9120e140204cc475097e1aa415f829301be21fa01bc301006e19cc8e78803127602640378847172e0f6c58481d90a6a00ac941819f1d95026635f92d71f46269c0e087d705921e7c29a8c4f07b62e5a01bc099006e0f6c18091cf24962e5a01bc3010132473c01b8534860303ec7a08fb500dd0bfe35f806e85fb2e9425e89ae84933e8c3eb879f1839026612489b5002211cc04c4249849240bc0084249890e092217bc013079609a4684424da4ce01da071c24d01c50bd632588c685e73614740811f1a910ba626087b885cf0b142de8723252e4742170c76700510b663258ec68587167c6f742bb83aa119a15cc5b313750ab61378c28808b0ad4022428d96322ccc1fb8b3314da16ec5028a97050a0a342bf8b2f21ee37fc0f28ac5056a38f2146c6e716690a0e06f842283071a5c26c847521d502f632a86750fbe1e5c3ea8ecf18761d0483984d9030617b42f58da109fd02ae2e48e19017a02aa129c9f30346252a0ddc033142204e40dd40338066295435482bf1e7628dc1418f4104a628b423a829301be108c93381aa850700cc52a828d004d04e60198a55198e04e213ccd33052104e65088139240e28da09cc03314aa04e423a8261145904e635f895b027229040198a550cd20ad4154814785260a440db90f702ae01445c04139834631b2092c7851f7d00ce0198a3709b211f47d187d70fbe1e143cb81251422470c4ad81511f7e2902092c1251f461f5c3b98033146e484406f86e518d504964ff81470272009c4b78a491e0e049209cc13902b628b40198a3709b20b5c3744139806628dc516801113fe11f4430885d0272256a019c0331422009c15e8f41240e28b44b78a491612074437881d9110614741aa831f061a0e8c62183ad148100ce165920713fd0026019800884ef195c43b4103a5ce040a125c655049506f616281bc84b714945c442598a3223420f0c5f9256906fe2d9913282ff12ec0bf41bd8b76419a0cfc1d91271065e2e5819e828f0b2c508412587b62c240e881d90b9e0cc40df8c2b005a0ebc1d68d3c814b14642e88c1f007e203a009c0271406438435f801280c301840a38467037901860a380130efe009c50180a503aa07444f0812500c2065c2c4857f079600441bf85d501d248120cbc1d10026049480c8060814b004c0a3864d0efe2852009c19713ea004c2338146802702940098259024a078212cc14703aa16244f085bb0795078607f85b524ce287a092c2c1028d004e0a382c104b228544a781e1028e22340728013004e280c0a381af09b2331416587091cfe27d4092931284b309840a341e1804e068c50140a5804e280c4a78147014a1a9c0d181e11eb635a20f0c94f0982009c50182c7028e11cc0f080e51a620b2c32589f5047603fa0f0c493028d02960138a03129e068c0138a03129e0b1c0e080a503aa03fc10b8a1f09823ec2052c3cb1406253c16389e1014a078439f423f8c363da210cd1bf0d95051e013814683d30f6c07f4147944608640a383cb03d203fc107c6bf150d051e5118219047e18243568eb70c12)) (q (ReplayFast.packedGroup 6 0x2202118c0790b76075c11782c91512204208bc72300f2483442a81c119720924493921101be483415887eb10f60734118920f0fda149c08b42318ee61b94115cf4111d9075e03c8c5c8253023403c8129119e08c443785bb108209a47d187d70e4608ac0e081c503ad0926046807b10be3e8a118c129119e01ec0b587d71eee429412c416b9f4602320a3cfa320a6411a094c08d02d604a411888c103f6051a118c1c103bf2c24046412982d60704094881b011a232c0ef87d71eee411c0ebcb09118105ae094881b011a19cc03d816b1196075c46081df0fae3ddc0438c3d19ae05920efc08d0cf6120c01b8f431165075e6279055208d05ae046816b11822a1c09486bf103505ae0948325103504a6046807b02d6230458483db03a207640e0886f059213040eb85b71196146c3a788ad1d921f5c3c28707025222f20ebc08d0c9201e46a2416b83ae02340ad80571f461f5c37d80790d2a1a4c69d816a83af02347d187d71eee411c465872310820cf40a3c21710dd02360a3824903ae023443782c9046201ec160884103be1bfc37c87270f063cfc14888b30382410c53e88bd0042233a0efc1d7049202340a3886f059201e40ef80df01f605ac26188b283bf3d1c118414783ae023411882c7028e20e416082cb10d641440d187010e8646546678884828f077c0a382cb1079077e11881df016b070405a41df83ae0994163807906ea089a0a3c23106b219a415a82ab0552051c66441d784920d6440d81d704920d6440d808d1026077c410864d04ea20c4008835084eb0d64408824910360234409823100f208ec6b6882902ca142c3d341df84c208c20ebc2cb102d02360468359049201ec0eb881b104e1c1c1658789102e1ec4118835905760ad44149267208e20ba0ebc08d049201ec0eb82c7117a1c1c3c487b103be096610b88ca83bf08c4124807b208e30f446080cf02c9075e260808d0462092403d807903ae22f4383878d0e063ab20ebc4c1011a08c403d90510df21e0c383834f05760ad448992670fc62462046c2170462092403d84c70952174c04688cb119e16cc85285d90f6a1ec47bb87a10ffa1f142bc88b71a02055c45693010b66174c11882491a0222b404488c1189e184c0e0825d03bd023611884c706b212a40468645083a106c20a840f03ae004412c890909b2196c1bf4259802201ec85285d90f621ff412c82c71afe209212cc07b214a1ea42d987e30f7a193444a8c2311d9023611884c70ba612a403d8157011a18bc31a86590cba059412c82750642412c00888a11a06229213ac157011a197432c816504b2193c31a862f0462131c254807b03ae0dec0088d0304e9023604684d10462131c2e984a907020044190834311290c861908ca887030d6403d837f106224fc0eb82c70fc64cb4496437f80f60dfc3d990a486ff20bc16381a320a21be438187011d9e1e6c3a186a5210a140a13ac23106b220bc450905104ea1c0c60d892686f70d0c761425984620d641638817213a119c02888b083af08c41ac807b106224fc98c82c709821bfc3f187b1125a30f40eb8258811b131c25a83ad098e174c44a808d068630942e9808d07a20cd46df8d78868702342e984c71c6d08c61ac8835098209244698343128e0d6441a80790462222c0de83758e521c04828423186ea0dfc118837a86ff192c326892f264e23f21bdc24911a60d6441a82c720ca09244698359106a0b1c03c816b01be3ed416588a886eb09244698343128e0d6441a82c700f6248425e83751116085c4a185b30c610dd603c81bd06ea1e0c39043438492234c1ac883520a21be43c18021068624821bac07b06a218cc2534351858a01e41a843599e960d6435f88a886b309247a582cb11a50d462dd856c869f0b2c44b434d80f224fc0de88ca86931994616425984b205921a1c07b0e0d0cf603c82c918dd092612482e7067a0d0c48886fd11520af47cd8fa504ae33247f3819500e90d0e12482e700f624847a088fd191e330219ec24905ce1354490424984920b9e20580328493092418588348493092444582e7042e250a173c7c9128e0b9c497807b21160c3c0fa42e7928e219c013807b22d207544d882b102ca25ec45486c31285092612485bb0f92251a124c2c9098201e47a088fd0c9a1a64381872b02d6325c11742318042085c4a385b3128504e609c833d000d04e635f8fa3240e08c409c8b0903821f5c391823323320d0c124896d12ae26e413287c10452274c349802122ba2702124c2310fbe1e5c1a18249069209941738a9e869328d4173c47d1ef909263f08745046608c48cc8d77068508c61ed8fa304621f5c3cf92d7042e07049038bc9189e2f4209ccfa302721f843a287d706861afc9038a9f146a26e41738bc8827308c47d187e10e8a1f5c1a182330d7e46641a6824900420d3c1a48139149a2adc17389d082733e8c32891d3157236d409c434f80421844294852710e50d363eb872322ba1a4c25e896d12ae439c4e442498fae1c8c5538a3d17b2099416281c50b7a08a2118c6bf1f4608c412489c91a862f62124c2311f460d0c10b82490b6a0d344e084b922b90d3632882c718c109265f08d4313a108c67d187dd0d821f5c1a18021042e0d241248a4d17f2274441185b90462315c2364349948a2fbc1568bec868743dc1a1804d000d) (q (ReplayFast.packedGroup 6 0xe8c47f8b2904962caa153cb3505662a1a139cfa30fba17542f89209166108ee77492910a9108c666b8018836b13846ac404f809e40520d8c04f04e502f602780bc82c7013c0b141a9809e316a0d3c04f1f05065e02781a6824f013c35c4121809e1ce208ec04f0ea504460278fd0821f013c3584105809e1b8a04bc04f012d03f60278f8a809b013c7b9401985660a4400c804d21ee19b40268055036a156c47f866d144101366498293052201340878051020a015407d849d100603f417192491f8200842cc410f820a01548b48d190b2d041633482a90cd2041414881cd024e015487b855b009a0a4c02888ff0fda088427685ff193e440c11b8cfe820b041433492ef055104161bf802704760a1402682f705220154334804d03b2074429d88ff09da17fc720405598ae0acc02a81111d02481c40140559c76015415982930566048415340558cda43da026c2b300aa043c22f8127009a06c40938c931dc601540878293023a04d407d8dc70351015696b82310566065c082810f00aa4c447da80df01f6048480186690cda165c1794231832e0acc7f781970566041408782fb04621fc4334829325ae037c090844305e739cc650837905e50bee33687f104633dfc96b419785660a9c38b866d0cd2043c1488443024e14b2087c19705f60eec38b8231032e0bec1dd8115021e1cec02a92da8463065c11882fb07760acc08a906d230108c617d83bb0e2d065e1188307004600bc18187ed005a0c144588369013e06c486b90290cd2009c159853906b2165c8b48e5b032d08c61598230819b03341b14279901e14640ed4231877609e40d8809f06ca0d8c8618231055109e629c837506ba0dec2cb827906cd0dee1dd86a71ada3d6c1b3845d05550dd629c837506f616541b3837f9a66119a1bdc53906bb0d742ac43758a7216642cd8fc106bb159c92443598cd2158c2cc435595f611ec5714351882e0d54646434f83a6438a175c24d05d50d361d78286849b093414843438c96193457441178b0a045a19ec01f00550c9614881b7101d0c860cf81d9005509161228b4886133a145a542ef9236418c5384033893600ca14ac51b122a1d7c1ae90d684eb1994795425983ca030e16080c2841716ec0d192650415092615e80c284730afc10a80c2846311842b5422b84720b8a095cd5b025638ca038ca27198e2cac0088669008a0ad45478c9d00e22e9a105c73f19bd07ce2e580270d5609f47cb41df858a02020ebc2c90101070e1348ed6837b4c3484f87aa83631b7c991417389ba17ac670416b8982067426f850082cb017402c820a828f013c2128407080a3e0a046c651033a137c8f3407b8b6e3c9a03cc86d1611013e046905d02ca042c0d8814702d61e1439186fb009e01ec03c81c10c3606f4162822704ca1c1c0b941bd809e414440941b1828e05ac0b287230df6013c98c906b0361051e0b28147009e0b5c04686730c120a520d8c04f00f222148b681ba82cb05940b5c217028d05963c2814700f605940ef81c102d6410c0d88879098e00840a881911a2d06c603d878520860704391804f00f20b140de822704ca05ca0b5c723009e01e443a82c5044e099442541658e46013c03c816502d621d489a884a82d705943c28723009e01ec03c904302d606f489a817383760084427416b80f61e14821804f10f200840a888850386204a0b2c7850e46013c03d807911da21ec82181bd12260084496414782ca02340a3808d02ca07ec440804f02d619ec3eb86fb20a2053c417416b811a013c16b806f0906315c4794165811a013c16b8165124e3e8c3eb872302d605940468fa30fae1e1403d80210e0e24620b5c34d07b622020b2c08d197a0924046804f05ae01bc0b5816500f605cc4968fa30fae1e147e081b1123a410c75f88f7251224320d8c08d083a106c0f94173811a013c16b806f02d6059403d81b10a1218d431c86770fae1e140eb8dd71fc605cc00885d5094e403c2d285b7119202341ed887883af01ec010891320863afc4769149120506c6046816b02ca01ec2d485d502e6417403d8785004208aa0b9cfe30afa01dc313416b80f630f2094c5b30f31045e3558d5f0d65013e0b581290fae3ddc08b8173009e1f243eb8785011a01ec0eb920d036108ae383891283af1aac0eb82b1242209346c982ee83af023403d81b192de244c821822a809f47ac046804f125905ce3ea8ecf0fae1f6404683db161205cc0d8891d11921d74442808d0c9224fc0148ec1106106c603d8dee82e7023458481d107b6009c35585c90b1602bc0d841178252045c3eb817303ae02344b78231042e249a118c08d07b605ca0ebcf7700f642920b9c7d71eee01ec852808d12de1f5c3918173124e22042dd808d1612216c0e081d682e702344b7817310f61f5c3c2807b04621c1c43c42318faa3b3c046822f8932131c2ea81511fc2144a0b9c7d70e461f6403d80790b7605cc0e081d7045e0b244088def02a2213a0b9c08d12de1f6403d8b091136215413b85d50bba059497e8def1225045e3eb87230252045c110920d038208c208bc1290fae1e7c08b85b91eee411c12c807b00f21fac158920d242207340e087bb0a620594284866d0c8e09d467d81730ded09d6336919d061200c212cc08d009e220208bc7d70e46023408b83db241a0704118824906a6) (ReplayFast.packedGroup 6 0x5ac0b981e303e1013e32886750fc21d143ee871f04ca3edc16782cd0b92182472e820d02ca08ec30e80b71d6a3abc1a0804e81cf2c240ec81d100aa11cc98d90b501da30ba068c061090e02ac0438949006a015432881ed0baa015405580870c4e0b2c12e825319f100d602a806f1ea60c3c28d803500c228342438f5f20be1f5c0528773002a05c45044035815601540378f530a360c3c01a8b211aa21f5c3b9802120be2c740528e95002900d67d187d70f0a0154037851b0b9200d410885d5184e16bc82f8b450746410c052403580aa3e8c3eb8773090e03440b9803481a301bc7a9830f0a36417c052801502e22b2201acb0900aa01bc12b8f530a3617243ac81c1225a079449a828f1f7634b4719812b04ba04ec09e80d10f1e00d42f68196802f07f409085c9020e146c31185d5002e0154312803500c2121c0f784d5066500d602a80351586121c0f781710be500d63288f530856070428d85c90eb208446a8912d03ca33843ea828f01ce3eec7128c811a5a062c16887330c76145428b805f07c200d405c82a501a2069a108cce109aa00845a241fd8242172408386230baa01540f682cb00aa19440558087062a07f456e898114c6121c4fb41fd80aa167467080ab1aa21f843a287df0f2e0b340c5808702e613540fe8a5922b625da0fec3150a5618240f8802112f907c624384c10346449c2838fb719f216fc0608869020907b603082cb090e07bc01091a282431724083851b0c4617547a9875900aa18940558007024202ac0438055043e02ac3c3818981560b2c4c381a31f6e1cf476880211cb1048628d8017015601545938a1315a636740f28c8106ee38b2083c0ab010e01540378007020e1934090899914f6284c5698b5d1d821eac9864121820e1084008864d0156021c02a806f0622001c05587870156048438582cb0f623c9c58a4121815616dc1658b14820f015403780ab18b202941658aee815702ac2c486d8815708d408383a10d4e16242e48d73015604847cc86228243162480c842b0582043e9138806820f16243538858815702ac7974103943a18a207ec301000e079456981a3130d038e07e8b3b0596038a07ec2e71e8204e40038b99090619ec07e8bc9161207440ec867102062f442e1851b026223fc5e04103800e28d45cc84830cf61f5c07e8bc907b62a7c3248ec1250626e41708bd281fb001c07e8b990022120c5438fa30fae1dcc3cf920d2422070406f8c71189e10a45e090cf17a103f662b8a8681c704e457a40c78072003c59985d904210296022807f966a3e8c3ee800f00722ccc1ed8b2d194a0842022c039014a01145024039807229b403f8b2f014a003c59982851a8e02ee15a80190b0e390a01cc0c7165a003c5998a6d0b7601fc59780a5053622bc59a8fa30fae1f743ea879f0e3e1b043bd8019140a351c1b685c7038a20b430a86510bc617842ea8edb1f76083428486390a1e14440ee80bb0072038c0f891830e261c54594810f01fa139c083844e818f029403f8231165d01fe0078b330bba029403f8b350cd2152c87b86ba80ff3e8c3ee86c1001e2ccc03f8a6d0b8e281203fc307001e2ccc05280c7166a040c0c4807e8207029433481dd0d75031e2ee850b0b720a6c7d180e719ca03146be87dd03da1ebc36087150dc23aac1ea80c1024102960528b2f018e2cd456282591409031e063867307b60a9a063c0a5165e003c5998a6d0b76351c06240a5814a2cd40638a871659031e0528b3507b6029459a800f158a195c59980c70cee1f74360806f0a4229b4584828d140a351c0e085c71f7617540ee8218814b28140638b19001e2ccc1fb8011014a2cb42dc82f502062a5c18290d8820702945968211158a19740638b19001e2ccc1fb850d02de17640fe8cb709a2136459583a305422ca2052c0c71632003c59983f7002228142bf8ac50cba040c59885b3164a07f426c8b2b165202940a88285152e0d7c675427385821642081c57f0cca031c2e18f5304e6040c23f906084e7146412b8572818f003c59980c704e62cd415485d50bb217745988b2f0a36095c1a442a984e62cd40638089165228145628d7f0ff61eb470e800f166641342168b3084e728140638b09001e2ccc1398b2f0bba47540ea8a6c84e7335c063cb2d018e09ca153cb2d04e72a1c59a40c7893609cc5978587018d09ce596800f166616e45628a05067e29b410b81bd1661084610b8b30801f008459584d5054e2cd410882730552003c5978d5119c21f5c2ea87850d960e8c38342a9842229b41538b350022003c598915f0b6e338474684d523da0d7a108c2a7166a08440e082a884230d6426c8b2909aa2cac1538b3504220bec007915f16620a9c59a8b2f24f635421acc2a7166a003c670821722bd0aa6154830787b62cb217dcb0916590a9e0078b2f140a08d415342f38f322502154c2a905f60bcc5988a87166a085c182cf4b06bd0bee1798b31001e2cbc285801105da16f410b8a6c85e7003c2fd8b2e8553003c597850b05522cc42da82351af62cd2154c2a9046a2cd2154c52b042e09ca153c259158909ce5968a6d0b7a003c5978c651409003e2b8800f165a08c40078b2d166a15f40378cd70d65003e59a800f054e0a42007ca8700321614139800f1f461f5c3cf866d03f629b40e081d3189e2cc474585211012))))) (q (q (q (ReplayFast.packedGroup 6 0x170c0138a5f03c62ab412b81ed034e02148919163151e0c3c41f8a9a83db279c0c2c1e50309078e16482c714e219cc10a81e3034d06b606783db22d2085c4e18be9058e0afc5a340cf835a07b40f880cf0bae271c1638b4a83e307b40d6869503e20b1c0fe8a431696001c11981bd160907f68b482bb057e2d1450481bd159107c60f681ad0d2a254c4e089c7057606f44be41ed835a1a540d881a70bca078c4b48953138e02ac4e281e984d2214a0f1c2c9058e2ab44f38a71198e08e40f28a5e836306c416482c7155a085453841b192d2271c1628215131d06b62ce86950ca22c241ed81d903a234f453286770fae3ddc79381a71f8200ac03741a7954e0b244e041979f461f5c3cf81c1189e065c4df82c7142e2d0a0cbc6951f461f5c7bb859d07b607447938a651f8204e20b8caa91d522a9a0b4d20d039a1fac19e82b104662e0460940c78536015c16580c7167205c405281691322130c32b8675107e0c3c037915d1e3a2d0a0b8c29b00de042c10e81711bea085c0ed4171853601bc10e82cb00ae031c59c8657168648548ae867508e610f2063c17105960a6c02b806f0cae031c5a685211d1617c461383a3168642ac33b40c785960a6c02b81711aa21f540108ecf168630dc6db848d018d05c614d8057059626440378171042e2e3a0b8c29b0cae123405284c300de3eac10b882a82cb2b2c0a88a610b760b143288e2b1f5504860f28248820f009c00c822481ff2e5c4ca40e58eae0412030c5c317fe448a009c019004e018408380130242059407f80e5022345347a382c1151603dc292832481cb26242608ac30cba041c07284d902220bc41608571042e0a441e58b23038239e2088c0e509b2192c561865d020e19940888171079616e47ec85d50bb20b9459141718c96044408386a70b06080459185b505e505960888107002648c42bf8519007e059406781d104f105960838013022223942bf866504ae4182090cf4b020d0186165812107960184009816502e2041c067826101fe0d0c008870b194a34520b8c107058e25dc067821701fe023c56f416582420f2c52c810704c20b04008805a8243041c2b8801280c3004c08382cb00c20f2c055820101fe16d456f4061820e16e42dd80ff019e2962009c01315ba009c1658b208027009c030801902421eac0098171261a05944bb82c7158505c60098019032e152c0d8810682cb041c0b280ab01fe05c405a8fb082cb065c2a583cb012a06b40f681e902ca069a090c019032e05c40f183cb03da07c4094812083e3078c0cb854b035a02540b2c165182907b60cb854b035a0f2c00c80610d2a07b40098853037a09bc56141e39eee01840cb8107015603fc28581e30d2a3c8c0f6c9a1058e2c8a0f1c107015603fc3258019032e05c42a587990b6a078a0f4c019032e0482030c01903da07a40cb8111020e133c03083c105962c8a0f6c19703d2018456f41e9a1ea041a0f1c0130363096456f41a78b6605c40d2d1530f7901861e580610292023c07f4197842e01860b8854b0222041c03082d7032e02ac1e581a5058a09ac0d886590bba0b2c0098285086e069c2e3864d1812303c14a87c30d0a302c7678c0d0d4a134422080e50916006456a41b1820e065c05583cb00c2069413582c505ae05c42a58095035a004c0d3cce7050a30420d2c0610596006452c419780c205c42a5810701fe004c0ef801904b22962030c02700c203fc5358171020e004c0eb8f4b131101862a581070032018412c8ac282e305c4009829b0a9609640834171820e0064008877f16f90446083869f022212a41e541658582041a088c1650222009c00c8121020e0b0493341658222009c00c85c302432c8c1658ade8223009c00c86090d3e1a6c2d881070bb2044407f8f0305ee214c0908b2105962b72090c69b04e504462ec811123be1f12088c0130bb2009c2d890d51542174c5354107824219440b8816502221a5c34a8027032e05447b48107010e30840e883cb05ee19dc06281a7058a2c740d28b20834f044434a8171020e021c1e58121004e065c17b80c50ca219dc7b481d1184205940a8869715022a140d2d15d103203920cbc21702c905c60888121004e0064178805703d10596090813b804e006403741118276041e0908019020d030612380c1022102f623e80bc8283100c26a8cf5002904ee090802700320f6c5848061038204ec5358ac302820f2c67788dd0fad050609080270276008458e801b1b6e029209dc12100c20f6c00c813b0796021c7d187e10e8a19847db82cb034625da00bc3db0032009c359801682772c240e083db0032194416581ff14b104ae3da919a8243009c00c832c820f2a1c07f40e79f02396c874814081a30c4c2408c78816702cc58a40b7814a11d45a0405583822c22027c7f1079d00d601380190c1208841428a3f19a202441658a931425005e00b869d0156021c02a85c90a5618243288b0904ae070401a80d101ce19d43eb87dd0fc21c8c38f8745009e02dc13282c51f6e0b2c16781a3034a0834076cfbb12ee260403581730362404411340b780aa19440e08661016e00147dd813b05ba366a027c0d100aa194405585c9002e1a7401a80e7161207040378f530a361d6412b80870a5618240278e330cc202de33a87e10e8a1f7c3cb806f0b3a0b2c18a8a6312be) (ReplayFast.packedGroup 6 0x994165897d046a0a144e2833f01762702064c02b058200ac05a8d97005602d40198071005603245648a0904b22d12064c02b016a0324247858f187209fc2768071059625f457881a309b220046e640c980560b0403880c90286434c067414380e20b2c57f40cf80e205b43258085019e050a064c1bb17c60364581407182da00ac05a8085198e08d415a866908ce42740e080df02e209840388011030203244e281a3127a42cc5e240c98192223c51e41819692223c5a2417180560ad46cb80b482db00ac05a804502da0ad43348d97048505b651d8afd022e09645ec4117842a4612015c02b1c9a05b45a5804517be192c52180b5010a045c55685bd038a020438580070e4e08a453e825d17d61aac6b24117805605b45a5804517be02d40b885b90b6a05a45f58be9022e1f1c1244171805639340b68b4b008a2f7c32580850d7a1dd47a08ba902e2323c4714171805602140228bdf1c9a02d40b68b4b0c960af4266870b0f62259c5f4914d1e4e001a0b6c02b148605b45568265008a2f7c2de82d70c96271c0428e4d061105b6015804517be0214726816d0b6a04220b6c2d7059639649038c57178e058c5d44109842e2fa205ac02b016a004c0848481058209840138019002601140428a2717420294325816d004a2e9c00885b907ee23aa084c2c104c2009c00c8013008a04245d080a5135205b43258025195e2e9a0b6ca2715ce09645d14109804e006408481e3131d04260098109058209840138045010a130c0b882cb02da4bac0808dd324ce2d1a0b8c4c3002604241608019008a02141f19267160105b63538383169104260138019008a02f68c28afc81130bbc1224045874200ac04280bd008a02245568a4317d6104c1b08ba90c9a10dc66b80068113011405e80850b1a1254044842d19ae3c8400884ed021205b43268b95182d05b60b680e3146210dc54d416d8f321fe463f857917c104260088ba7178a2f9c5f190c50c9a196c64d4045804e00ac0228109024609845a54109808a0064067c2cb18cd02861658a08808b02f40138013005602140508a7116922d2c17785bb04c2011432690da814302f401580cf0142006c5d440a180320b2c58180a114bd033e00c80bd0c9a0b2c581897d0416297a05ec02b015601ac05ac019004e3962035c58b0b924ccc3a78cd70652406428d902d143a3f3a015c02b0a56015c086802b00ae3e8c3eb8f7700320db40358139019e245c73880bd21ee02d45e140cf8b6a3c9a035c02b00ae332498a402b8c920214015806b137e2f6c15c8fa317ba1f5c37d8ec1154a042406f80cf03e620cc5a1410980d600ac5ed8fa30fae19244df808505722f747608aa50526033c0f98b5a819f01ac0158bdb14763e8c3ea8ecf0fba1ebc5ec90f7261a36e457e8d0f016b19bc157406b805604ec1ed806b016a3e8c3eb8f771e422f9c7938cd717c502d61ed8b090276162c66b8329205a0f2450e8d1302d901ae1ed813b010a18247908e8d19ae32543048f2102e209a494180c517c100ae0358109016a00ac06740b580d6042432880b5018e2c241ed81c105de06b40638cd7030102d603581a7016a499a0d3c65116120f6c0e081a7035b28240ff89e6834f0f6c17781a714e22b242dd80c5046204e20d3c6510cee1f843a28b0903820f6c04281ff232a068c4b441098ca20064013810915fa2b2458483db038207fc52f4109804e031c1ed82ef1612070432482cb131e29c4305801b024501ae0848019004e01ac0638afc80d7009c00c801302560814035814794120b2c4fc406b87b63e8c3f0874500d625f4564915b14bd01ae1658b09038206047d187df0f2e1f7438f87d70ee60f6c4c78a711172387c5a2825f04ce121c0b9816b03ca0824035801b014a069c21281470c7218f40d941a7890e3e8c3ee87af0ca20df41b98f1b032f1a8c2aa41819f760b2c8de412b96920b2c5814109819e0424015cb0903a20764143802b1305042658480af16920d341658f7f1605033e9338ad9018e02d61598afc810b021406782c702122d0c56c8109010a033c1638b431f42042404280cf058e2d0c1648aa5016a472c5ee40b5819e0b240428109154a07340e980b517be28ec7d187d51d9e1a545ed82c71686285c57e81bd17b2009c79884d1199206046874109819e0b1c16480b5010a04245568b4b142e2c1432e812b05260a4493380510426070412b8be9000a220c3e3914d151a236473c8bea8257042405a80cf058e0af45a5410980ae304c1598056819f02d404289bf138e015c0678a17131d033e1628969016a271c04289bf00ae085c4e1819725ad02d60d38665016a033c08489c4819f02d4173898f019e0ad40f140cf810a02d44df82e7131e033c14892670382406c4e140b585ce02141638b430ce6069c0d88217168e06b45a4812b0f4202d462741ad8ae2069e0d382e713820b1c5a241a785ce069c4c781ad03c70b2c4be41ad810a069c4df8235056a119c33481ad1389069e17380cf010a1a5416381e31686069c11a82b508ce19a45a481ad8382223a0d3cac9037a085c5a340cf94120b1c4a94085819e06b4042896912a6270c162898f06a625f40f681b1138e069c0f2823883db02144a981ad12d2033c4e182c5131e009c05789c504d21a540628cd7034d02160d680cf05920b1c5548a7106a6)) (q (ReplayFast.packedGroup 6 0x2f3a070c02102f2085c3e840d1a29a001a067c7c90055032606f889e8187315c5d740bd8966029205dc33d02b102d615e802711060c740fa40a1839a3e82043cd3f12bd01f6651839b0025009603e8071004a3d2c9584025804a2ce410b9327010d0096503807d00e20094958802921ea0322012c07101422cfc11a8ac70582009405d40a180e2085c59e85d904c20b0405282911966070400985fb1b2e038a03ec07100fa2cfc050807d167e01c405a857101c502d650381e50a960a6c0618070814308d4563407d8142357403e8b39140e16e4304864b00e2004435e82d90e161e8438e87c5016a29bc6ac81c524ae081c59e81dd017902d665282171679028603e8b390b72004c05080a500220342050c26100e101f6038826100fa021e03880ab167e2cf42ec82c122d20a146ac80a11c8a03bc04a857f203101f603880ab167e170c216807d058200645038087014a0384326916914de0a146ac84371c8615fc0714087958e281c038825506622394043407d80e202ac0a4815109da3bcc16082851ab23902038cb41016a024c503807d14de01c459c8b0903b2074459e806f25063dfc4b28b3e816b024c503807d14de01c459c851b00e22ce466b874f01c62dfc59f407180e2417203ec65107b62ce47d1807d167a31dc01b924e80fb02d459f85cd07b62ce40498a871aba229c0528527260201f205ac3db167216e45438fa30fae300405a40c9967e29bc6ac81c500e21c6c3eb820703ba03247d18b40819301c43e280bd867e2a8407185d50a4207840748c3480e31e7c0e2845100e2038a043c08701c502ee06c80e2816b01c46be80e280e31e7c6278b3d016a02f43cf8b3f0b7214dc6278b3d017601c41428d590efe029418980130b0e07840a892931de6398205dc5b90c96263493280ba817b1e7c6278b3d168207ec05dc21714dd02d61008b4103f62a1c5378aeb114d028650380a50c9a03844c6828b14dd024e00c80168113031c244408783f2046a03ec131005501b61f7843280c3131c015403995da25e47608a5a802f018400d803900da018409d86730026194433b87d70faa1f7c3b98ecf0f2e01f40438017090e08bc01584d523860b2c4bc407d80c20f6c32886770fae1dcc0368027050a01f40448e43152e30c2044c67300c20f6c09d806d161207647cd802703a2004c2a08599258609e4243809280fb19cc09d8b091f36004c2428089032201f201cc06d00c22c2409d83db004e19cc00986510072121433a87d70ee6005c7cd802703b200e40e8808904f206440808123030d024e0158285093a13b471f81b51cfd022628d86110b323374015401780c204ec5848013090a19cc0438205002e110c961807d9ff200aa036cfa30faa3b3c03083db0276170c28d8027045e00ac0368131007101b6030813b1f461f54767822f00560f6c58486510b86146c339801300da01f40dd8087090e1f7c3cb813109aa470c4a840838262278a03ec1c103fe0b2c4ee406d80c204ec7d187d51d9e08bc0158b090ca20704036860903fe0b2c03083db14b6004c24287d70ee6018458481d103b204ec2e1851b07b619cc25d801522ba0c3c52e854310321662036cfa30fc21d143ee871f0fae1c8c03083db161204ec339828f0382170c28d801300fa021c102801708864b0c0158083058a0b2c7db8265059e083403681a301d9020e7d182cb0262296a03ecb0903820f6c03e82cb14cd01f67d187e10e8a1f5c39182c505963edc1328199044e01f404981a313090186543805580c2009c03780550b3a004c56580c71e862ce407c806982a200aa02ac02700de015403080a51f46085c0798a731596195c5058151052e00ac30d8c5316a21a8c43b4061804e015407982cb00aa01bc10b8165052e186c5854055818e25fc56581a3018e3e8c3f08745159627ec0378fb7042e298201fc02b0a36170c01f842b203206dc449404588be004a015c0451e9600aa022c0b5019e00ac02a8045010601bc3b380bc80ab011402a80b5010601ba02ac08300aa27e405a80a080ab011406480bb0a36020c05a802b00aa2b2467787dd0e3e0f6c5848089050a29c40e081d903a20834103827700d207740f285d5168a1b2c03091bf0026150413c8efd02f5015606480450176020c7d187d70e460b2c10b8a5f00aa1f02064c083016a04aa05dc083019202ea067c08301932a1c02240bb810602f405ac30b0055020e35f802a808b00ac0228beb0106085c11f4083805601145f58029017602d454a8082817700a404280bb0dd63924375891f067102ee014802f005a008c97040b5805240343759117063a0edc6fb809f03ee3da2042c76711ad01160228bdf010a235c0154085808a2f7c01585cf016a25846e88084816b00ac0228bdf066a0c8c3e5408f8a661f2a038d2c70a6d01160228070810b086c0a580ac80e33da40154045808a1a6c015808b0a560b8c015808f021101161fa802a80670c4c009402b816a00ac019802b04c2021406480bb00e200ac05a80cf008a045c00881430c960b2c5388fc70b7a09d40448ed6828727e452f8ac904ca376c0d18d0c822f045c57e40cf80e2011405e80cf017603240a18147168a048c0eb8a70828f050c0678071017603241658a5f15fe48d40eb414380e2051a067c261005502ee064802b008a254c4df898f12d2) (q (ReplayFast.packedGroup 6 0x15c3398039160e2abc7928bab243e031c7d78db7019e2fba01cc0571f46024c6ae836d001a00e4530889912fe2ba45bf80c11b6e2c2c06780d88073005c0068121018d005e095800115b204ac02b801700aa357401c91a50296015c063897f15d22bcc0aa84c308f200ac8ae867a807319cc00b812b0002015c02a8037001a00e402685d500b2031c53091d5161501662e289d7011d01362e292fd1a16241201cc001002e04ac02b80550436087401b85f11abe161440480210c4e03a4044869d1e5a09440be4037842e000200bc00102560432000c04d1e82005c0958000802f005c0008093161236dc194802b2102055c0e7401780b20044000800d0c923e8c3eb87dd0f5e00dc0148039002e11b41e1879903724a8c63d4059809a024c0008cd70465013600085cf0002013425b83db01263e8c3eb864919ae357426784c700d600ac02c8b130f3101666db83c2809b00041ed80930ce60bfc0358ffa806f0f6c000c0931aba00340268001006e016402b801100be2a44746405f8022015c03789cb12d64a0c74689cd00be2e3a037c01100ae19240378fa30fae1e6437e8b8e80df004402b806f1d1a0b242418ab114c219ec6db81bd0fae1f540158aaf1eee3b3c20a866b0c8e14243e48ab31e62176426885a1098e48ca02fc7c9010501660008058806f0004026805f0022015c01b8059222a0cdc5c74059a24a016455e40839b6e00aa02fc0370002013402b806f19c60b5c33a87d70ee6004402f8e8d157a44943e4802b1a1e2efc747405f80ae2a4404182c900be2a72041c0571aae26da017d01d0d5600ba000c0570ce600040418085175a36dc015901d0d5a00be15e834f099a00bc080408580ae315c6ae80548107015c0008059175a315c04140599b6e002a000c059098200047d187d51d9e1f6432880831dca02140158c371bde45742cf8c61058e481c012408580420002041cfa30faa3b3c03780210056450c0f3405980023e8c3ee87af009a003402b805900aa01bc4bf86ab04fa4c346b289c880b300047d187d51d9e1f6402c802100560b0c61b4059809a000402b80591d1a008491b40598ca2015c02c8ce10baa020c62b89aa8107015c8f381e705b6264202cc4d50017008401540019f461f54767865104420034041829b010a48bc7988c29055a137c13882631f461f7438f805705aa1cd439b870f012e017402c80010016072c1044085809a020c33980851b6e00ac0b492d0810b015c06180839f461f54767805700de020c0158c370bb236dc7a08bae810701bc02b805503ea0cac05080b480bf130426c881502be1fda026c6bf061601ba006c0f507b603d400685cf009a00ac0108151098e06ec7d187d51d9e038c4a88483012608bc19480ff085e2562026c00d01ea19cc26a8db7009a121c0098d5d19ae2544515808519ca06ea026cdb709aa12e400680f50cf607bc3eb85d50f0a01341d184a4809b3c7c365802912a1003602685b102b603d47d1800d00263574194806b037627b42dd851b010633a4015400d81ea056c7d187df0f2e1f5476787dd0eb61f5c3c284c100ae121c1f9816b011a005c010829b005613546b38c3723860fe412782d50e6a1cdc3a5809709660164000800d00be0c6c1c2408d890e03d47d187d51d9e013434a81bb13da16ec5cf82e9028501362608e8d02b603d416382c9221620dc08b80931aba335c03591f1046603840dd808d22fa05cc80080c507f60b440264117812603d42418b6d23e2103449240f580ae056433d87d70ee61e1407a81470376046c4aa92bf029200ac5cf8141022d052602b811b02a2255208dc05702b219ec07a814703760b5c3ea8ecf0fba1b043eb811b10a2192493289e9042e06a452340f582b2015c33d87df0f2e282c0a485cb004203d4421802a8293015c50581590cf61f6408d86730c921ab41fa8fff12a9046e0ac867b0b62056402b87d70fbe1dcc3c287970292282c0718a29023606ec010802b09aa05048e1895482371a4c34a811b133503d60ac8057004200ac26a91c312aa053407a87250532392c44e415980ae121c2418117822e004a0a4c147037606ac10b899a828f1f5c3c28057004238a401584b31451050e4f29217005504ee36e89248263024c1ed806a8257335c0494123a5f200aa08dcfa30fae015c324812916c5005e0358016822f3574514410983b22c2207fccd712ad030616387e10e8a1f7c3cb84830346470c1b582df07ae062c060405780ae2a1c4538a871f461f5c3cf805725ae07046278fb501be1afc07f80931aba174c18e9207195200dc3eb87730056330c17e8b9a8203407405a86ac81ff024c02b8a8701f34b5c2ed88a681471ab405140f38c821842077c4cb1c6d03b626a802a80af083c295805705662aac96b40e39aba024a070c3db13d5036602b80c71595034623b801281930a6c06c8006800b03240718b530dfa2c3419e8fa5057a292c7d080f704ae06dc002803103ca0342064c0c901c62d4c7d2932f1f41032610b8bcf01c62d4c5fa80ed01c22fdc2bc87f91e823e943b980c881c3054447380e1179e038c5a98f510d562ec407f8fa5057a0a0a076c0e316a603b418589ce81db2f3c01580e316a63d0415e8bb11f1203fc54687d102fd038e071917f139d038e16b82cb161a056c4ba8fb518ae037c5d8893d240e) (ReplayFast.packedGroup 6 0x143465287fd22823ddc3e2882309aa404c159809682571e0c767852101c204ac1d185af0baa35fa068c0d1003905468a5802882573afc07040538596009201fc1511cf5008e01f801f8046007c84c805315c900fe01f812b01e224c201fc03f0d96018430b415f815602140a4809682b702ac0a5415986da0c620abc36d07f905561b6834a80270dbc009415186ee004a0a6c345002504e6240801280570ec4015412b876a00aa090c3ad00550456256802a81f313a401540f389d600aa078c157005503b620d802a8193105401540bb88ea02ea01ec58b0079028623a80a081834bec2d540bb8d2205fa051c4bf02c5028625f8c8880ff01fc039c2cb012501a604c8078804300446ae80270032048416584c100710056013801300f2048400a800b0142001405184d909f2009424680a507c6057c24b4015804e048400c8141002602ec2d880c1000a01a407c820501fa01cc010801b00563a54052840321361c643b88791002a230c27f837d0405030605d80270b7a085c05a40bb804e01cc00780050c96009c0908013004200ac05c8025091a029420190a921361dc205cc409042e426c09887bc8147009c010802b0242004c05080050b6a1434264807f091a042c03881c1081214c484d879c8143009c00783a10b6e02d2010c0270032025c32e80130042002c0b780a08043009c01080a28143008407c407389a203b426c92f90049003e013806901f200641d081310142006c0078073004203b2039c021231a00aa034c027003201cc30485bb00d202d606181a3010d01ce01383a10c12040400983f7026201cc050c1a301330b2c01c4073804e18543e280792486006c03f406981f207542d98b4f0015019e1cc83710025003604c80128017002c6ae800d0176006405a400b80ce00ac034800b004203a2005c067005600349688067001501a600680bb016a02e40068069025604e414d920702c60282034c06900cf02e4039849f01e6100c326800d0176032403380c081931afc0a64073893e02e400680bb02a2045c06480f111de01cc88b86eb1e220fa467980b5859602d2064c0b9001a02ec06081a3019202d469d8115127a3c5c05041158172030400680bb034605440718d3b127a346c050847311de04541ad85851a5e096c4804151874203a400680bb059602d400c86bf00d5053605a80c9801a0b2c05d400180020322002c0010009052e0008224820f000408340b3800202ca07ec00101f900d60008034829300040c44147800226b205bc001016d050e000835482830004180409180020242003c001000d04ee000931682730004474413180020c42095c0010e2104860008e1a823700040bc411780023de2084c00104f504060008a3e81ff000493f40f98002201207ac001111103ce0008c4c81db00048cf40e980022fca071c0010fa103860008bd681b3000457d40cf80022d7a063c00112b9031600089da818700044b940c18002276205dc00116b902e60008bba816b000458a40a180022f5204bc00115a5024e0008aee811f0004431408d80022a62044c0011581021e0008a7a810b0004534408380022c5a03cc001133101be0008aa280bf000451c4059800227c202bc001142501560008a00809b00044de40398002261a01bc001145d00be00089b2805300045de4017800223e2006cfa1001a01dc18582bd243602ea006c02f001a0adc88d866d046500360008029162a00345298001057a3e9419e8fa1019203dc87788bb082a3f9a006c2bd0002003479f8bba801b00045ea8b15080211d40008029050219e40138fa5057a0cf452980df01ee03247c2823d1ef21d3c5f9400980022b042ec8abe8007103c0154001800600040498009161204240e8834d10e1002600180370072002418582848013002418580028013015c01c80170ce63e8c3ee871f0b2600dc049836d0006056c00683b91ed207041068f4d001233da01cc037047e000a016c02d033e3bea001c0930006000415980391f6a0d3c96b80eb039a260c545823719b500e6000803900060acc049806b24cd00e60498003000203e40018017027200040498d5d00063e8c3ea8ecf0fae0db400b80570c9200e4308822f0762131c0798645096a13446728ab3125227345d7926501823bb44154039807203b467240398056024c6ae800100ae00e428d804c807300ac00080931aba000c02b803907460a1c026cdb7175d00e601580571b6e092c5d780791739000e04980010072000c194834d067a2b92001c03907b6005c001804d14c60b2c53a404d809a00e41ed80170006466458481c10ca2024c02a82cb13262d5c7d185bb0fae357492180a480ab005c56681ff161d000e01c8b090382005c00081d102120f6c28d865101260db40068d510fba1c7c3d7805500b2079410480b9027604c454b805f16fe0b2c12f899709861844015915d18a6138c0cb84e50005017e01c83db00aa024c584800d00b207946a881c10fba1c7c104813101721f5439987af0ca20db41658a7905a20b4c2ee8ce52092155431d83e1054a111c001405980aa003401c83db012601ac02c8b7f04ca2b4202cca6704de295a02ac00d00722c240e083db1f7646dc0268315001a35443f08745002e01545bf89851aee2b4202ac31514ce021c30f8a56809b04c401cc0370126357400880170ca2)))) (q (q (ReplayFast.packedGroup 6 0x1fe30481010c1216cc00585b9000a16ec1978285016a01fc04781af075636941438598811f16ec04386090b7200142d9800b0a361a4c2d8807f000e25ec36d85dd059607440ec802b010a22d4116806e80ff16ec04385b9000a335c03bc01901f101a60ea8b4e809b064c0c68144807f00fc650403b86a6483411982b1242201dc33692f3055500be7d08014803b174c03083cc802b0e840258217002a005c0788213001617340a7803b009a007406f8297046e074c0178030803b001428685b50c9600840488c49004a02dc32d84d908021b9400e8771118a1cc43bd863f033a06842f385e908960a7c0698126809b00ec0788005001616d432580c9009a037c62491b500ae00142da88bb000e43dc64981bd012d013614b81d31176001c2f2808e8077053c03c80f1042646d4018803b25ae026201dc5cd046e00be03081210799005e07d8213002a03c49628552802b005c62b8014802f00540a780210742001410b800b0b6a01346fc85e90c961f9c3cb86990e061ef43c18221017a01a401780170122413c0d182cf007609043794069802a053c1d08005042e002c2da804d09aa4632026c0191aba01a403c80a501760132034c2c7005e12cc3c2879303060136903804c802b095c03483a1000a085c00585b50096053c03f80a9059601e426a80b1014a100c05d8fc9009a1e243d88f27000e377474a8015094502c62468d5d009a1f9400a8c6c815300e4163809680ff0e840028217001616d4325814f004237e403f86a322e101fe204840300a6123403f4091805e312405240698baa085c00583a1000a053c034872f01ae023a034c09b015201a2047c297038229da034c217029e054c39786070baa085c00583a1000a053c01082131bf246d43bb822d0099012e10b804a809b0094163804c8097058c1d080e3000a033c025814f018a192c69d8c48801305c4004405580c200ac1e3402380563a2a004c48d00460024003801f046602c402a800b01d2017402c81bd0109017607a80e90016001c01081e9006e05e4326806880ab002400f823300aa05e402e82c9012200e202ec009003e01540bc823300b90156004801f0466015402c805d8122021202ac48d0012001c00f8233004602c40b580270042023c02a843703ca1934049405580ba16ec32c8021091a10fc01b80c700aa19349218e0303d63f643f38c870f561f140c5829d0f160f5c309826d020a1d5c06d87b70dc210140aa40db8a16001414380cd896600aa047c48d0046002400f80b10b76001c119816b0cb2095c0138021087e033401b808f018e015432692431fb21eac3e2818b05a2036c1368c870aa215541eb851501ca055206dc5bb0c25033621b8269180a11bc60340b1846606ec0418091857a0002034c007001603a407a8d06803f00240038023004204c4080828500d202440dd8089019e077c002851b003e012c10e87ec8123008401180090262040414280690162193404885bb0236021c28d801f043a0b2c3f680848163002424680a505963c5c04940918202001c01081310e161b0449b4069800e002c07480f5012a30440d240098012183c0588069012102c600f821d1031024601182850012146462f860f229a201c14b86f101d2066c8b18019029604cc097800f18a1012e04182cb019d00260118021091a00147c4811b0096002c04881310e1600cc360914b00b2002441180868123012c8a6866b00d2191c2928a8b1f4901a620c80c901b63e82025c023023612347c4914d24ce087415e8101022e008409886631dad00ce0dd8089019e07146d1402380661704011866b229a43942f888090a42191c00c86b3004e317c933821d043620646e181e11516012c0668461052e039c4518102804700cc04880b102be00cc04880230a36123408f886d00d6041c0108069002a029474a909109aa100c84d879080d301a41658149012632142ea840309aa068c5b086ca823f146c01185c125960a5c14882f901d6047c09b875908d20654397415f8066024428d8141010e0b2c042886d25ad050601383211f41024601992670122001400380210282031c04080c2828300cc246926721ee3e24002800702be050415e80870596324c0424141852e037c7d085bd00421f9c0eb87010282059a0afd267043a070477d815f000a16f4003850b00420bb20afc2bd022f021c16588730109024615e8130807b00bc164808c8067002c010848d02f604c401e90e5000a045c00c90af1f6200cc04882cb0149045e08b819b052e00f48a6866b06b634e42928a8a822f002c01e90e5000a05ec098802103823ec206dc1b70fea1cba01ec17b02621234003811702be162c01e92d3033e036c06b905b12664aba0afc00700160064083815f0b6e05a20bec2cb010d057e00c8131022e002c2f281bd02bd045e00580211f12045c0d2417b804e01ac4244049813e06bc024417980b20b240634173800e197c0a68f2882e34afc079416f8202184a0b6c14f05c2022a029c05301b1022e0a7808b0546076c7b4408ba57e022c96c416b8bba001a0b4c08701f30b2c0424073803201ca079c0f30616342a079c14f047d02b607980f9015905960b182bd02ca3e820b1c163052205968b481c1000a085c665800a82c7058c02b82cb056601520b1c6ad1dde018410b800b02c60e8400241638bb2) (ReplayFast.packedGroup 6 0x47a382c10522009c7a581b71516499c07b822b049a190c32086650cfa3bac0058049000d003e08c866701aa04440898595037e3f4a006c09d12661b7c0a2400b800219f431480010cfa199433380a71fca34dc21c40079fca18a2002c431031d000e13080018002006c0038015000212346ae80190116001c0028131001a16f400187e50596050a001c001091a2f2c00184d5000e022c010800b000a192c3cc80530efa4a2a001c0070002132c0018017021637c4171400d810a001c0be400b8116002c00880011aba00340098007001604c401080050c96046c7808007001e046c0028537038220b401a81ba801b003400580118b96000408582e31e9a03ba006c007001604c401080050c96046c019800b0019003e03b8086801b046c003813100420014325810121b1002e0038014801300342a0807c800f3d04000c00f0002002c2ec80250c9a0044003801f00820024014806f0cb613647ec8fa501be1cc2014c007004e05c400f800f0002182402e8047001e000400585d90022088a000c025005205c400f800900be24ec0004029800e4bd40078171003e00243268011008200a4015806f028e0002015c2c9038500a60b88028800300a40038fa501be0d4c008801f008210047c282c9010a001c7d28fa1003e0af4013800102f100a60038fa51f420af41a98027018e00e4000c0010052499a012c007004a002c1a98093003e009c0b8803d006e0234007801100820af47d28fa1000207040148f89038500a62e181c91f3d0096003802702e2007c046800f002218242ce8151008e0172011c06101e200c418e8ff4803f003c3048164801f007c148800f003e001c01391cb005a043c0078007003e1aac175400f800e0af400781710212133400781710212001c01380c5037600ec0418001005201048a683570a46038418e80bb01da0484186401f857a001a007c0110052193400380410fce1de400780e1191e1b92007c0290c9a004402087bd0f0612cc004802f0382174c00880290c9a010438587a303aa00ac0028c4f0015001e007804b0082003c0b88021000e00a40628089019e0b1c32681bb02760b2c34c80830e560162003c007014a05c4010800f0096023402d82cb0566024a003c00f004605c4010864d003e01e406380ff009604c406187a5059610dc0e081c50072001c00280190b86311200fc02302e2003c020805500ae1934010804b003e021c0988101004a10dc003806901be0a5c0e08ed680d319343de87831f7a03440788ed701960714002405580aa01043268c4880ab037c163864d02e20084007804b052e0a4c08081c105661e9407c404799ae0012011c00b0bb2003c0b8802100461934005804b026204a43e2804102dd008e007800b02e20084052804b011a05441658005012608c402e400f802a008c03f8041001e023407c829b0012028c037400f804601fc020800f006e0b2c00480a300bd003e2e5807f0046003c00580110082011c3268f890596024c00c80f300d5011e3de87a91b463c9c0e081c5000e3f8c002400f8022008c03f800f011a011c7c480af00e5011e01b826500821c2c165872700b2024a007c01100fe010432687bd0f06003c0668e8a801f0044020807f000e003c02a804700090156326870b0f461ef43c185cb00aa2512007c0070022010403f864d0f7a1e0c3cc873f0046172c007800500d2015618784b300a901a6008807f010201040348009127501a632687e70ef2465c004805e801f1d9c0578107001e3eda011c07f0b96010404380a50c9a008c00280110fce1ef43c587a900d23864003865900f6002c28d832700a901a6326807f0fce1de418783290272465c004807080470294326807f008205b4004806900420094285850d09b2001c00580b9004501fe0b6813080d30294326804102da002401080250cb6100426c80a30f323b7405b877d053e112a02cc2b32655011e0b6800900de050404380b5059624f469d8084808301640208047004e01fa02cc041000a16f402380690b6a002c2d8807f06a61aac0428d5f00b2001c226818480ff00142de85b50016021c165810d0109011e0238068807700ec02540698082046c00285b5042e002a015c21b00c200aa023d1cb002900ae015812320ee02b2020c0410742002200fc04b003d01062d88041001616dc034807f008e023c00c83a102d1023e194806b0b164222023c5ab099e153c023813f0182461c4ef83e7027a019a03fc14100d3010400585b700fe0224025807f001616dc8f98088808301fc03480e1005216c4020802b0d96175402a830f01410106034807f1d9600a407084010b3a14ac34984d3011e335c003865f0122058422483470082465c3b8878309420e8c143404189a6100404b87930ee61e1437284a100820e9c8ab8158812f140427f80bf02ae1db43b5874b0ec205641e98041210d0246092877c811f01fc03480e109a63b2c014851b0d2616c424e808f061e4a04036859902561e4427f80130121023e07084d3232e1dc4095817280d302bc24e880300d2023a048c4d515ae3a82047c767015e167400c802704ae08140ad80070866023c71081e501fa021406c80b3012e0a24846408f815e009c00c814d00a501fe2dc85b3000a002c03485b9000a16cc00585bb011a01fc0138cd7050e001c1d18cb10055)) (q (ReplayFast.packedGroup 4 0x36c2004c1bb13fa332c032400780021a741498291036e3cd493380051b32035c02880310746057406e8d4f02ee0fac181835110ae199433e8317029e048408c829324ce037c12b8d6b21620024318920323c9000e0008293052206dc028822b000a366406b803104ae43f4345868f0d42046425b80030956001c1c88397025a10e41d181150016135403a400b82320a4c14881b71e6a08849338f4d01be07048588063001218c460c82db159500265768cc115ed001e14880050526035c0db80511e6a08ac3508175009a1cbc08a8022800b0004002800700120b0414882930016010c36f826101d604d404d924d00ce1cbc946862b003a21f2005c0010582001c002803f1ce500267a58000800f00041608001000a223400082910526014400280270032095c003866506d2460404f86df03ee0c7a003d0291b1a3a7406b90de800b000400386850cfe0a441498051092603ac00281b70e75001600080070d0a0a44149867f000a04d402240078002006400382c11e96003c14840078002009c1608f471e9603dc0758291000e02ac0ea879503a2201c2a0853f0a761414006905b00da002c350867d1a9e1b6c04f86df0011002e000869d0d16260c21c400780020b041488f4701ee09840db82e31e9a2a2c003868b031e353c34e9030800f) (q (ReplayFast.packedGroup 2 0x646cb80010676000e000800509360004148829300a206dc06b8005000621342c688911f2a1a3a001c0010526035c14881b700a200c47a6822b00061a74003867d009d001e0008003000e0a4c14881b71e6a499c12680051b32070412b81c71dea046404a8d6b260a00248d48e431d1239d409683df023a) (ReplayFast.packedGroup 0 0x10582000417380010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34188 : (runProg 6 (evenMask 217) (s34188,get4 s34188 0) p34188).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6505 := (m.poolC false [23, 34] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h48 h52 h63 h64 h76 h84 h90 h93 h94 h102 h104 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u85 := (R (R (R (R u93 (R Z1495 u89 89) 93) u94 94) u95 95) u125 125)
  have u77 := (R (R (R (R u93 (R Z1496 u89 89) 93) u94 94) u95 95) u125 125)
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u13 := (R u77 Z599 77)
  have u21 := (R u85 Z1023 85)
  have good : Claims4 f s34188 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3899,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z973,(R Z5100 u84 84),Z973,Z973⟩,⟨(R u57 Z2086 57),(R Z6309 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2874,Z7584,Z2874,Z2874⟩⟩,⟨⟨(R Z269 u38 38),Z4239,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1228,Z5250,Z1228,Z1228⟩,⟨(R u48 Z2253 48),(R Z6816 u52 52),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3114,(R (R Z7764 u28 28) u52 52),Z3114,Z3114⟩⟩,⟨⟨(R u90 Z485 90),Z4598,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u65 Z1695 65),Z5484,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u48 Z2477 48) u64 64),Z7009,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,Z3456⟩,⟨⟨(R u7 Z710 7),Z4961,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1836,Z5693,Z1836,Z1836⟩,⟨Z2695,(R (R Z7285 u52 52) u104 104),Z2695,Z2695⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4083,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,(R Z5135 u84 84),Z1076,Z1076⟩,⟨Z2136,Z6724,Z2136,Z2136⟩,⟨Z2922,Z7614,Z2922,Z2922⟩⟩,⟨⟨(R u71 Z327 71),Z4355,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1355,Z5282,Z1355,Z1355⟩,⟨(R Z2316 u61 61),(R (R Z6846 u28 28) u52 52),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7827,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u76 Z576 76),Z4643,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u102 Z1743 102),Z5593,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u121 Z2544 121),Z7075,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3527⟩,⟨⟨(R u48 Z773 48),Z4998,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R Z1870 u104 104),Z5762,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2740 u61 61),Z7437,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4139 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1118,(R Z5169 u84 84),Z1118,Z1118⟩,⟨Z2194,Z6756,Z2194,Z2194⟩,⟨(R u121 Z2955 121),(R Z7694 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4447,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5310,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6871,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3335⟩,⟨⟨(R u76 Z594 76),Z4714,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1770,Z5623,Z1770,Z1770⟩,⟨Z2602,(R Z7158 u104 104),Z2602,Z2602⟩,Z3616⟩,⟨⟨Z864,Z5031,Z864,Z864⟩,⟨(R u102 Z1960 102),Z5791,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u126 Z2800 126),(R Z7474 u104 104),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4179 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1187,Z5216,Z1187,Z1187⟩,⟨Z2230,Z6789,Z2230,Z2230⟩,⟨(R u57 Z3033 57),(R Z7730 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z447,Z4494,Z447,Z447⟩,⟨Z1649,Z5451,Z1649,Z1649⟩,⟨(R u63 Z2413 63),(R Z6912 u104 104),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3388⟩,⟨⟨Z666,Z4924,Z666,Z666⟩,⟨Z1808,Z5663,Z1808,Z1808⟩,⟨Z2646,(R Z7243 u104 104),Z2646,Z2646⟩,Z3663⟩,⟨⟨Z922,(R Z5061 u84 84),Z922,Z922⟩,⟨(R u7 Z1995 7),Z5828,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 Z2833 63),(R Z7520 u52 52),(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3927,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5119 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u57 Z2095 57),(R Z6493 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2878,(R Z7589 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u102 Z289 102),Z4246,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1232,Z5255,Z1232,Z1232⟩,⟨Z2270,Z6832,Z2270,Z2270⟩,⟨(R Z3119 u122 122),(R (R Z7768 u28 28) u52 52),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z514 u12 12),Z4607,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1703 65),Z5495,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,Z7018,Z2507,Z2507⟩,Z3471⟩,⟨⟨(R u7 Z723 7),Z4979,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1846,Z5698,Z1846,Z1846⟩,⟨Z2703,(R Z7292 u52 52),Z2703,Z2703⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4099,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1098 u21 21),(R Z5151 u84 84),(R Z1098 u21 21),(R Z1098 u21 21)⟩,⟨Z2162,(R Z6729 u52 52),Z2162,Z2162⟩,⟨(R Z2928 u104 104),(R Z7623 u104 104),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u71 Z331 71),Z4363,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1389 u89 89) u95 95),Z5288,(R (R Z1389 u89 89) u95 95),(R (R Z1389 u89 89) u95 95)⟩,⟨(R (R Z2321 u13 13) u61 61),(R Z6858 u104 104),(R (R Z2321 u13 13) u61 61),(R (R Z2321 u13 13) u61 61)⟩,⟨(R u126 Z3303 126),(R Z7833 u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z581 76),Z4681,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u102 Z1750 102),Z5608,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u121 Z2551 121),(R Z7097 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3533⟩,⟨⟨(R u76 Z790 76),Z5013,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u102 Z1899 102),Z5766,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2745 u21 21) u61 61),(R Z7446 u28 28),(R (R Z2745 u21 21) u61 61),(R (R Z2745 u21 21) u61 61)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4150 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1139 7),(R Z5180 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2210,Z6760,Z2210,Z2210⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7707 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z365 71),Z4454,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u62 Z1520 62),Z5435,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2384 126),(R Z6875 u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3353⟩,⟨⟨(R u77 Z626 77),(R Z4904 u84 84),(R u77 Z626 77),(R u77 Z626 77)⟩,⟨Z1782,Z5629,Z1782,Z1782⟩,⟨(R Z2612 u122 122),(R Z7168 u52 52),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3633⟩,⟨⟨(R Z888 u26 26),Z5042,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5802,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u126 Z2809 126),(R Z7484 u52 52),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3829⟩⟩,⟨⟨⟨Z141,Z4193,Z141,Z141⟩,⟨Z1195,Z5220,Z1195,Z1195⟩,⟨Z2237,(R Z6796 u28 28),Z2237,Z2237⟩,⟨(R u121 Z3048 121),(R Z7744 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4554,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R (R Z1653 u94 94) u95 95),Z5467,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨Z2438,Z6952,Z2438,Z2438⟩,Z3415⟩,⟨⟨(R Z676 u13 13),Z4929,(R Z676 u13 13),(R Z676 u13 13)⟩,⟨Z1816,Z5669,Z1816,Z1816⟩,⟨Z2651,(R Z7254 u28 28),Z2651,Z2651⟩,Z3689⟩,⟨⟨Z932,(R Z5067 u84 84),Z932,Z932⟩,⟨(R u71 Z2018 71),Z5833,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 Z2840 63),Z7539,(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4051 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u85 Z1053 85),(R Z5124 u84 84),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R u121 Z2117 121),Z6529,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z7593 u28 28),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R Z294 u69 69),Z4330,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z5271,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R u76 Z2277 76),(R Z6837 u52 52),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u62 Z3190 62),(R Z7801 u52 52),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u76 Z523 76),Z4615,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1720,Z5501,Z1720,Z1720⟩,⟨(R u57 Z2516 57),(R Z7027 u104 104),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3498⟩,⟨⟨(R u71 Z740 71),Z4985,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1854,Z5703,Z1854,Z1854⟩,⟨Z2713,(R Z7406 u104 104),Z2713,Z2713⟩,Z3758⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4111,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1102,(R Z5157 u84 84),Z1102,Z1102⟩,⟨Z2177,Z6741,Z2177,Z2177⟩,⟨(R u57 Z2935 57),Z7627,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4430,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1421 90),Z5299,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u77 Z2336 77),Z6862,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3319,(R (R Z7846 u52 52) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z585 76),Z4694,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u102 Z1755 102),Z5613,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2582 u52 52),(R Z7130 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3550⟩,⟨⟨(R u1 Z814 1),Z5018,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1905 102),Z5777,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2772,(R (R Z7451 u28 28) u52 52),Z2772,Z2772⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4165 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R Z5187 u84 84),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨Z2216,Z6779,Z2216,Z2216⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7714,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4462,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z5440,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨Z2401,(R Z6879 u52 52),Z2401,Z2401⟩,Z3372⟩,⟨⟨(R u93 (R u77 Z635 77) 93),(R Z4911 u84 84),(R u93 (R u77 Z635 77) 93),(R u93 (R u77 Z635 77) 93)⟩,⟨Z1791,Z5640,Z1791,Z1791⟩,⟨(R Z2635 u52 52),Z7208,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3645⟩,⟨⟨(R u90 Z899 90),Z5047,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5807,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u126 Z2816 126),Z7494,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3837⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4206,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1201,Z5239,Z1201,Z1201⟩,⟨Z2241,Z6807,Z2241,Z2241⟩,⟨(R Z3069 u127 127),(R Z7751 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z473,Z4571,Z473,Z473⟩,⟨(R Z1658 u94 94),Z5473,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z6966 u104 104),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3425⟩,⟨⟨(R u77 Z680 77),Z4934,(R u77 Z680 77),(R u77 Z680 77)⟩,⟨Z1820,Z5675,Z1820,Z1820⟩,⟨Z2660,Z7272,Z2660,Z2660⟩,Z3707⟩,⟨⟨Z943,(R Z5071 u84 84),Z943,Z943⟩,⟨(R u71 Z2023 71),Z5855,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2852,Z7549,Z2852,Z2852⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4070,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u93 (R u85 Z1060 85) 93),(R Z5130 u84 84),(R u93 (R u85 Z1060 85) 93),(R u93 (R u85 Z1060 85) 93)⟩,⟨(R u121 Z2125 121),Z6716,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2909,Z7605,Z2909,Z2909⟩⟩,⟨⟨(R u71 Z319 71),Z4345,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5275,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u76 Z2284 76),(R Z6842 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7813 u52 52),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z545,Z4635,Z545,Z545⟩,⟨(R Z1735 u38 38),Z5588,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2535 121),Z7046,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3508⟩,⟨⟨Z758,Z4989,Z758,Z758⟩,⟨(R Z1865 u104 104),Z5756,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2717 u84 84),(R Z7418 u104 104),(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4123 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1109 85),(R Z5163 u84 84),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R Z2186 u122 122),(R Z6746 u52 52),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2945 57),(R Z7632 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4437,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1427,Z5304,Z1427,Z1427⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6866,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3324⟩,⟨⟨(R u76 Z590 76),Z4702,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1762,Z5619,Z1762,Z1762⟩,⟨Z2589,(R Z7153 u104 104),Z2589,Z2589⟩,Z3611⟩,⟨⟨(R u65 Z847 65),Z5024,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1955 102),Z5783,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u62 Z2783 62),(R Z7469 u104 104),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4171 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u85 (R u71 Z1171 71) 85),Z5210,(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨Z2222,Z6785,Z2222,Z2222⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7725 u52 52) u104 104),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z422 65),Z4482,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u31 Z1608 31),Z5446,(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z6883 u52 52),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3382⟩,⟨⟨(R u77 (R Z647 u69 69) 77),(R Z4917 u84 84),(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨Z1796,Z5645,Z1796,Z1796⟩,⟨Z2642,(R Z7222 u104 104),Z2642,Z2642⟩,Z3653⟩,⟨⟨(R u90 Z910 90),Z5052,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1987 7),Z5823,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z2827 63),(R Z7512 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4223,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1212,Z5244,Z1212,Z1212⟩,⟨Z2245,Z6812,Z2245,Z2245⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7760 u28 28) u104 104),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z481 76),Z4581,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u1 Z1675 1),Z5478,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u48 Z2461 48),(R Z6994 u28 28),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3451⟩,⟨⟨Z689,Z4956,Z689,Z689⟩,⟨Z1827,Z5681,Z1827,Z1827⟩,⟨Z2664,(R Z7276 u52 52),Z2664,Z2664⟩,Z3713⟩,⟨⟨(R Z967 u84 84),(R Z5094 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u48 Z2048 48),Z5863,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2863,(R Z7566 u52 52),Z2863,Z2863⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3903 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z976,(R Z5115 u84 84),Z976,Z976⟩,⟨(R u57 Z2089 57),Z6357,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2875 u127 127),Z7585,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R Z270 u38 38),Z4242,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1229 u84 84),Z5252,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u48 Z2254 48),Z6817,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3115,(R Z7765 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u90 Z486 90),Z4599,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u65 Z1698 65),Z5485,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u48 Z2478 48) u64 64),(R Z7011 u104 104),(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,Z3458⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4962,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R Z1839 u52 52),Z5694,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2697,Z7287,Z2697,Z2697⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4086,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1087,(R Z5136 u84 84),Z1087,Z1087⟩,⟨Z2145,(R Z6726 u104 104),Z2145,Z2145⟩,⟨(R Z2925 u104 104),Z7615,(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R u71 Z328 71),Z4358,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u31 Z1358 31),Z5283,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R (R Z2318 u13 13) u61 61),(R Z6847 u28 28),(R (R Z2318 u13 13) u61 61),(R (R Z2318 u13 13) u61 61)⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z7828 u52 52),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R u76 Z578 76),Z4674,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u102 Z1744 102),Z5594,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2547 121),(R Z7077 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3528⟩,⟨⟨(R u48 Z774 48),Z4999,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1871,Z5763,Z1871,Z1871⟩,⟨(R (R Z2741 u21 21) u61 61),(R Z7439 u104 104),(R (R Z2741 u21 21) u61 61),(R (R Z2741 u21 21) u61 61)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4141 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1128 u94 94),(R Z5170 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2196,Z6757,Z2196,Z2196⟩,⟨(R u121 Z2956 121),(R (R Z7695 u28 28) u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4450,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u76 Z1439 76),Z5431,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2367 62),(R Z6872 u52 52),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3337⟩,⟨⟨(R u76 Z596 76),Z4715,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1771,Z5626,Z1771,Z1771⟩,⟨(R Z2607 u122 122),(R Z7163 u104 104),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3618⟩,⟨⟨Z868,Z5032,Z868,Z868⟩,⟨(R u102 Z1968 102),Z5792,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u126 Z2803 126),(R Z7479 u104 104),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4181 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1189,Z5217,Z1189,Z1189⟩,⟨Z2232,Z6790,Z2232,Z2232⟩,⟨(R u57 Z3034 57),(R Z7732 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z458,Z4495,Z458,Z458⟩,⟨Z1650,Z5452,Z1650,Z1650⟩,⟨(R u63 Z2415 63),(R Z6936 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3390⟩,⟨⟨Z667,Z4925,Z667,Z667⟩,⟨Z1813,Z5664,Z1813,Z1813⟩,⟨Z2647,(R Z7250 u28 28),Z2647,Z2647⟩,Z3665⟩,⟨⟨Z924,(R Z5063 u84 84),Z924,Z924⟩,⟨(R u7 Z1996 7),Z5829,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 Z2834 63),(R Z7524 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3939,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5121 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u57 Z2099 57),Z6505,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2881,(R Z7590 u28 28),Z2881,Z2881⟩⟩,⟨⟨(R u102 Z291 102),Z4247,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1233 u84 84),Z5256,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2271,(R Z6834 u104 104),Z2271,Z2271⟩,⟨(R Z3120 u122 122),(R Z7798 u104 104),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z515 u12 12),Z4610,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1704 65),Z5496,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2509 57),Z7019,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3479⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4981,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1847,Z5699,Z1847,Z1847⟩,⟨Z2704,Z7398,Z2704,Z2704⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4102,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1099 u21 21),(R Z5152 u84 84),(R Z1099 u21 21),(R Z1099 u21 21)⟩,⟨Z2164,Z6733,Z2164,Z2164⟩,⟨(R Z2929 u104 104),(R Z7624 u104 104),(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R u71 Z332 71),Z4422,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1390 u89 89) u95 95),Z5289,(R (R Z1390 u89 89) u95 95),(R (R Z1390 u89 89) u95 95)⟩,⟨(R u77 Z2325 77),Z6859,(R u77 Z2325 77),(R u77 Z2325 77)⟩,⟨(R u126 Z3305 126),(R (R Z7835 u52 52) u104 104),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u76 Z582 76),Z4682,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u102 Z1751 102),Z5609,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2560,(R Z7102 u104 104),Z2560,Z2560⟩,Z3534⟩,⟨⟨(R u76 Z796 76),Z5015,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u102 Z1900 102),Z5774,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u85 Z2758 85),(R (R Z7448 u28 28) u104 104),(R u85 Z2758 85),(R u85 Z2758 85)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4151 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5181 u84 84),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2212,Z6761,Z2212,Z2212⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7708,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4455,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5437,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R (R Z6876 u52 52) u104 104),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3355⟩,⟨⟨(R u93 (R u77 Z628 77) 93),(R Z4906 u84 84),(R u93 (R u77 Z628 77) 93),(R u93 (R u77 Z628 77) 93)⟩,⟨Z1787,Z5630,Z1787,Z1787⟩,⟨Z2613,(R Z7192 u28 28),Z2613,Z2613⟩,Z3635⟩,⟨⟨(R Z889 u26 26),Z5043,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5803,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7485,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3830⟩⟩,⟨⟨⟨Z157,Z4195,Z157,Z157⟩,⟨Z1197,Z5235,Z1197,Z1197⟩,⟨Z2238,Z6799,Z2238,Z2238⟩,⟨(R u121 Z3058 121),(R (R Z7746 u28 28) u52 52),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4566,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R (R Z1654 u94 94) u95 95),Z5468,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨Z2440,(R Z6954 u104 104),Z2440,Z2440⟩,Z3417⟩,⟨⟨(R Z677 u13 13),Z4931,(R Z677 u13 13),(R Z677 u13 13)⟩,⟨Z1817,Z5670,Z1817,Z1817⟩,⟨Z2655,(R (R Z7255 u28 28) u52 52),Z2655,Z2655⟩,Z3690⟩,⟨⟨Z935,(R Z5068 u84 84),Z935,Z935⟩,⟨(R u71 Z2019 71),Z5835,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 Z2842 63),Z7546,(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4055,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u93 (R u85 Z1054 85) 93),(R Z5125 u84 84),(R u93 (R u85 Z1054 85) 93),(R u93 (R u85 Z1054 85) 93)⟩,⟨(R u121 Z2119 121),(R Z6553 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7594 u28 28),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4334,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5272,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u76 Z2278 76),Z6838,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u62 Z3191 62),Z7804,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z526 76),Z4627,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1726,Z5503,Z1726,Z1726⟩,⟨(R u57 Z2518 57),(R Z7028 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3500⟩,⟨⟨(R u77 (R u71 Z742 71) 77),Z4986,(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨Z1858,Z5705,Z1858,Z1858⟩,⟨(R Z2714 u84 84),Z7412,(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4114,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1103 85),(R Z5159 u84 84),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z2180,(R Z6743 u104 104),Z2180,Z2180⟩,⟨(R u57 Z2936 57),(R Z7628 u52 52),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4431,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5300,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u77 Z2339 77),Z6863,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3321,(R Z7849 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z586 76),Z4695,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u102 Z1756 102),Z5614,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2584 u52 52),(R (R Z7132 u28 28) u104 104),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3572⟩,⟨⟨(R Z833 u21 21),Z5019,(R Z833 u21 21),(R Z833 u21 21)⟩,⟨Z1909,Z5779,Z1909,Z1909⟩,⟨(R u62 Z2774 62),(R Z7452 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4166 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1161 71),(R Z5188 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2217,Z6780,Z2217,Z2217⟩,⟨(R u57 Z3020 57),Z7715,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4463,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u63 (R u31 Z1572 31) 63),Z5441,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨(R u48 Z2402 48),Z6880,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3373⟩,⟨⟨(R u93 (R u77 Z637 77) 93),(R Z4913 u84 84),(R u93 (R u77 Z637 77) 93),(R u93 (R u77 Z637 77) 93)⟩,⟨Z1792,Z5641,Z1792,Z1792⟩,⟨(R Z2637 u52 52),Z7211,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3647⟩,⟨⟨(R u90 Z907 90),Z5048,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u7 Z1981 7),Z5808,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7496 u104 104),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3854⟩⟩,⟨⟨⟨Z164,Z4214,Z164,Z164⟩,⟨Z1203,Z5241,Z1203,Z1203⟩,⟨Z2242,(R Z6808 u28 28),Z2242,Z2242⟩,⟨Z3071,(R (R Z7752 u28 28) u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4575,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u1 Z1663 1),Z5475,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6985,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3427⟩,⟨⟨(R u77 Z683 77),Z4935,(R u77 Z683 77),(R u77 Z683 77)⟩,⟨Z1822,Z5676,Z1822,Z1822⟩,⟨Z2661,(R Z7273 u104 104),Z2661,Z2661⟩,Z3708⟩,⟨⟨Z958,(R Z5089 u84 84),Z958,Z958⟩,⟨(R u48 Z2035 48),Z5857,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2854,(R Z7550 u52 52),Z2854,Z2854⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4071,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 (R u85 Z1064 85) 93),(R Z5132 u84 84),(R u93 (R u85 Z1064 85) 93),(R u93 (R u85 Z1064 85) 93)⟩,⟨(R u121 Z2126 121),Z6718,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2911,(R Z7607 u104 104),Z2911,Z2911⟩⟩,⟨⟨(R u71 Z320 71),Z4347,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1341,Z5277,Z1341,Z1341⟩,⟨(R u76 Z2288 76),(R (R Z6843 u28 28) u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3201 126),Z7819,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z573 76),Z4638,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1737 u38 38),Z5589,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2538 121),(R Z7048 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3509⟩,⟨⟨Z761,Z4992,Z761,Z761⟩,⟨(R Z1866 u104 104),Z5757,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2718 u84 84),(R Z7421 u52 52),(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4130 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 Z1112 85),(R Z5166 u84 84),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R Z2187 u122 122),Z6749,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2946 57),(R Z7690 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4438,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u76 Z1430 76),Z5305,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u62 Z2354 62),(R Z6867 u52 52),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3326⟩,⟨⟨(R u76 Z591 76),Z4703,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1765,Z5620,Z1765,Z1765⟩,⟨Z2590,Z7154,Z2590,Z2590⟩,Z3613⟩,⟨⟨(R u85 (R u65 Z849 65) 85),Z5025,(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨(R u102 Z1956 102),Z5784,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u62 Z2787 62),Z7470,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3809⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4175 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1174 71),Z5212,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2223,Z6786,Z2223,Z2223⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7727,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z4489,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u31 Z1609 31),Z5448,(R u31 Z1609 31),(R u31 Z1609 31)⟩,⟨(R u48 Z2408 48),(R Z6896 u104 104),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3384⟩,⟨⟨Z652,(R Z4918 u84 84),Z652,Z652⟩,⟨Z1799,Z5647,Z1799,Z1799⟩,⟨Z2643,(R Z7225 u52 52),Z2643,Z2643⟩,Z3656⟩,⟨⟨(R Z913 u84 84),Z5054,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1990 7),Z5824,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2829,Z7515,Z2829,Z2829⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4231,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1217,Z5245,Z1217,Z1217⟩,⟨(R u48 Z2247 48),(R Z6813 u104 104),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z7761 u28 28) u52 52) u104 104),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4582,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u65 Z1689 65),Z5479,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u48 Z2463 48),(R Z6995 u28 28),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3452⟩,⟨⟨Z696,Z4957,Z696,Z696⟩,⟨Z1829,Z5683,Z1829,Z1829⟩,⟨Z2665,(R Z7278 u104 104),Z2665,Z2665⟩,Z3716⟩,⟨⟨(R Z968 u84 84),(R Z5096 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u48 Z2050 48),Z5864,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2864,(R Z7578 u28 28),Z2864,Z2864⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3915,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z982,(R Z5117 u84 84),Z982,Z982⟩,⟨(R u57 Z2091 57),Z6405,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z2876 u127 127),(R Z7586 u52 52),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u102 Z286 102),Z4243,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1230 u84 84),Z5253,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2256,(R Z6829 u28 28),Z2256,Z2256⟩,⟨Z3117,(R (R Z7766 u28 28) u52 52),Z3117,Z3117⟩⟩,⟨⟨Z493,Z4602,Z493,Z493⟩,⟨(R u65 Z1700 65),Z5486,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u48 Z2479 48) u64 64),Z7012,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,Z3469⟩,⟨⟨(R u7 Z714 7),Z4963,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1842 u52 52),Z5695,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2698,(R Z7288 u52 52),Z2698,Z2698⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4087,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1088,(R Z5148 u84 84),Z1088,Z1088⟩,⟨Z2157,Z6727,Z2157,Z2157⟩,⟨Z2926,(R Z7616 u52 52),Z2926,Z2926⟩⟩,⟨⟨(R u71 Z329 71),Z4359,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1365 u28 28),Z5286,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2319 u13 13) u61 61),Z6856,(R (R Z2319 u13 13) u61 61),(R (R Z2319 u13 13) u61 61)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7829,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z579 76),Z4675,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1746,Z5595,Z1746,Z1746⟩,⟨(R u121 Z2548 121),Z7088,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3530⟩,⟨⟨(R u48 Z778 48),Z5000,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R Z1893 u38 38),Z5764,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2743 u21 21) u61 61),(R Z7442 u52 52),(R (R Z2743 u21 21) u61 61),(R (R Z2743 u21 21) u61 61)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4142 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1135 7),(R Z5178 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2198,Z6758,Z2198,Z2198⟩,⟨(R u121 Z2961 121),(R Z7696 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4451,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u62 Z1515 62),Z5433,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2380 126),Z6873,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3351⟩,⟨⟨(R u76 Z597 76),Z4722,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1773,Z5627,Z1773,Z1773⟩,⟨(R Z2608 u122 122),(R (R Z7165 u52 52) u104 104),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3619⟩,⟨⟨Z877,Z5033,Z877,Z877⟩,⟨(R u102 Z1969 102),Z5793,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R (R Z7481 u52 52) u104 104),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4182 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1193,Z5218,Z1193,Z1193⟩,⟨Z2234,(R Z6791 u52 52),Z2234,Z2234⟩,⟨(R u121 Z3046 121),(R Z7741 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4502,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1651,Z5464,Z1651,Z1651⟩,⟨(R u63 Z2417 63),Z6939,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3412⟩,⟨⟨(R Z674 u13 13),Z4927,(R Z674 u13 13),(R Z674 u13 13)⟩,⟨Z1814,Z5666,Z1814,Z1814⟩,⟨Z2648,(R (R Z7252 u28 28) u104 104),Z2648,Z2648⟩,Z3668⟩,⟨⟨Z926,(R Z5064 u84 84),Z926,Z926⟩,⟨(R u7 Z1997 7),Z5830,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 Z2836 63),(R (R Z7526 u28 28) u104 104),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3955,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5122 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 Z2112 121),Z6517,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2888,(R Z7591 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u102 Z292 102),Z4318,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1234 u84 84),Z5268,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u76 Z2272 76),Z6835,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z3121 u122 122),Z7799,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R Z518 u12 12),Z4611,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1706,Z5497,Z1706,Z1706⟩,⟨(R u57 Z2512 57),(R Z7020 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3489⟩,⟨⟨(R u77 (R u71 Z733 71) 77),Z4982,(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨Z1848,Z5700,Z1848,Z1848⟩,⟨Z2706,Z7400,Z2706,Z2706⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4103,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1100 u21 21),(R Z5154 u84 84),(R Z1100 u21 21),(R Z1100 u21 21)⟩,⟨Z2171,(R Z6738 u28 28),Z2171,Z2171⟩,⟨(R Z2930 u104 104),(R (R Z7625 u52 52) u104 104),(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4423,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1391 u89 89),Z5290,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R u77 Z2330 77),Z6860,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨(R (R Z3315 u112 112) u127 127),Z7837,(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩,⟨⟨(R u76 Z583 76),Z4683,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1752,Z5611,Z1752,Z1752⟩,⟨Z2566,(R Z7105 u52 52),Z2566,Z2566⟩,Z3545⟩,⟨⟨(R u76 Z801 76),Z5016,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u102 Z1902 102),Z5775,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u85 Z2761 85),(R Z7449 u28 28),(R u85 Z2761 85),(R u85 Z2761 85)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4154 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1148 7),(R Z5183 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2213,(R Z6762 u52 52),Z2213,Z2213⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7712,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4458,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u63 (R u31 Z1562 31) 63),Z5438,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨(R u126 Z2393 126),(R Z6877 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3357⟩,⟨⟨(R u93 (R u77 Z631 77) 93),(R Z4908 u84 84),(R u93 (R u77 Z631 77) 93),(R u93 (R u77 Z631 77) 93)⟩,⟨Z1788,Z5638,Z1788,Z1788⟩,⟨Z2632,Z7195,Z2632,Z2632⟩,Z3642⟩,⟨⟨(R u90 Z895 90),Z5044,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5804,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u126 Z2813 126),(R Z7486 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3833⟩⟩,⟨⟨⟨Z160,Z4202,Z160,Z160⟩,⟨Z1198,Z5237,Z1198,Z1198⟩,⟨Z2239,Z6802,Z2239,Z2239⟩,⟨(R u121 Z3059 121),(R (R Z7749 u28 28) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4567,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1655 u94 94) u95 95),Z5469,(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z6961 u28 28),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3422⟩,⟨⟨Z678,Z4932,Z678,Z678⟩,⟨Z1818,Z5672,Z1818,Z1818⟩,⟨Z2656,Z7265,Z2656,Z2656⟩,Z3691⟩,⟨⟨Z938,(R Z5069 u84 84),Z938,Z938⟩,⟨(R u71 Z2021 71),Z5853,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 Z2843 63),(R Z7547 u104 104),(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4062,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 Z1056 85),(R Z5128 u84 84),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R u121 Z2121 121),(R Z6565 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2904 u52 52) u64 64),(R (R Z7595 u28 28) u52 52),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4338,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),Z5273,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨Z2282,(R Z6840 u28 28),Z2282,Z2282⟩,⟨(R u62 Z3192 62),(R Z7808 u104 104),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u76 Z529 76),Z4631,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1732,Z5504,Z1732,Z1732⟩,⟨(R u57 Z2521 57),(R (R Z7029 u52 52) u104 104),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3501⟩,⟨⟨(R u77 (R u71 Z746 71) 77),Z4987,(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨Z1859,Z5753,Z1859,Z1859⟩,⟨(R Z2715 u84 84),(R Z7413 u28 28),(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4115,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 Z1105 85),(R Z5160 u84 84),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R Z2183 u122 122),Z6744,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z2939 57),Z7629,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4434,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u90 Z1424 90),Z5301,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2342 u125 125),(R Z6864 u104 104),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3322,(R Z7851 u52 52),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z587 76),Z4698,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u102 Z1757 102),Z5615,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2585,Z7145,Z2585,Z2585⟩,Z3609⟩,⟨⟨(R u65 Z840 65),Z5021,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1914,Z5780,Z1914,Z1914⟩,⟨(R u62 Z2777 62),Z7461,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4167 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1165 71),(R Z5190 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2220,Z6782,Z2220,Z2220⟩,⟨(R u57 Z3021 57),(R Z7718 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4474,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u31 (R Z1574 u29 29) 31),Z5444,(R u31 (R Z1574 u29 29) 31),(R u31 (R Z1574 u29 29) 31)⟩,⟨(R u63 (R u48 Z2404 48) 63),(R Z6881 u52 52),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3375⟩,⟨⟨(R u93 (R u77 Z641 77) 93),(R Z4915 u84 84),(R u93 (R u77 Z641 77) 93),(R u93 (R u77 Z641 77) 93)⟩,⟨Z1793,Z5643,Z1793,Z1793⟩,⟨(R Z2638 u52 52),(R Z7217 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3649⟩,⟨⟨(R u90 Z908 90),Z5049,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u7 Z1984 7),Z5812,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2825,Z7497,Z2825,Z2825⟩,Z3858⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4215,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1205,Z5242,Z1205,Z1205⟩,⟨(R u48 Z2243 48),Z6810,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z7757 u28 28) u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z479 76),Z4578,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u1 Z1666 1),Z5476,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z6987 u104 104),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3428⟩,⟨⟨(R u77 Z685 77),Z4953,(R u77 Z685 77),(R u77 Z685 77)⟩,⟨Z1823,Z5677,Z1823,Z1823⟩,⟨Z2662,Z7274,Z2662,Z2662⟩,Z3710⟩,⟨⟨(R Z964 u84 84),(R Z5090 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u48 Z2038 48),Z5858,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2855,(R Z7557 u104 104),Z2855,Z2855⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4074,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 (R u85 Z1067 85) 93),(R Z5133 u84 84),(R u93 (R u85 Z1067 85) 93),(R u93 (R u85 Z1067 85) 93)⟩,⟨(R u121 Z2128 121),(R Z6721 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2913,Z7612,Z2913,Z2913⟩⟩,⟨⟨(R u71 Z321 71),Z4350,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u31 Z1352 31),Z5279,(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R Z2289 u112 112),(R Z6844 u28 28),(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨(R u126 Z3202 126),(R Z7823 u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z574 76),Z4639,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u102 Z1739 102),Z5590,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u121 Z2541 121),Z7049,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3510⟩,⟨⟨(R u48 Z762 48),Z4993,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R Z1867 u104 104),Z5758,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2719,Z7422,Z2719,Z2719⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4131 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,(R Z5167 u84 84),Z1114,Z1114⟩,⟨(R Z2188 u122 122),Z6751,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z2947 57),(R (R Z7692 u28 28) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4439,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5307,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u62 Z2358 62),(R Z6869 u104 104),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3327⟩,⟨⟨(R u76 Z592 76),Z4710,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1767,Z5621,Z1767,Z1767⟩,⟨Z2596,Z7155,Z2596,Z2596⟩,Z3614⟩,⟨⟨(R u65 Z853 65),Z5027,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1957 102),Z5786,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u62 Z2790 62),Z7471,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3817⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4177 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1182,Z5213,Z1182,Z1182⟩,⟨Z2224,Z6787,Z2224,Z2224⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7728 u52 52),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4490,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u31 Z1614 31),Z5449,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z6907 u28 28),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3385⟩,⟨⟨Z663,(R Z4919 u84 84),Z663,Z663⟩,⟨Z1802,Z5648,Z1802,Z1802⟩,⟨Z2644,(R Z7238 u28 28),Z2644,Z2644⟩,Z3658⟩,⟨⟨Z917,(R Z5058 u84 84),Z917,Z917⟩,⟨(R u7 Z1992 7),Z5825,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 Z2830 63),(R Z7517 u104 104),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3862⟩⟩,⟨⟨⟨Z247,Z4234,Z247,Z247⟩,⟨Z1223,Z5248,Z1223,Z1223⟩,⟨(R u48 Z2248 48),Z6814,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3102,(R (R Z7762 u28 28) u104 104),Z3102,Z3102⟩⟩,⟨⟨(R u90 Z483 90),Z4583,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u65 Z1692 65),Z5482,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u48 Z2472 48),(R (R Z6996 u28 28) u104 104),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3454⟩,⟨⟨(R Z704 u94 94),Z4958,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1831,Z5684,Z1831,Z1831⟩,⟨Z2693,(R Z7283 u104 104),Z2693,Z2693⟩,Z3718⟩,⟨⟨Z969,(R Z5098 u84 84),Z969,Z969⟩,⟨(R Z2053 u38 38),Z5866,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R Z2872 u127 127),Z7581,(R Z2872 u127 127),(R Z2872 u127 127)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3923,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5118 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u57 Z2093 57),Z6445,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2877 u127 127),Z7587,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u102 Z288 102),Z4245,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1231 u84 84),Z5254,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u48 Z2259 48),Z6831,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3118 u122 122),(R Z7767 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z506,Z4603,Z506,Z506⟩,⟨(R u65 Z1701 65),Z5494,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R u48 Z2480 48) u64 64),(R Z7017 u104 104),(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,Z3470⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4964,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R Z1844 u52 52),Z5696,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2700,Z7289,Z2700,Z2700⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4091,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1097 u21 21),(R Z5149 u84 84),(R Z1097 u21 21),(R Z1097 u21 21)⟩,⟨Z2159,Z6728,Z2159,Z2159⟩,⟨(R Z2927 u104 104),(R Z7618 u104 104),(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R u71 Z330 71),Z4362,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1388 u89 89) u95 95),Z5287,(R (R Z1388 u89 89) u95 95),(R (R Z1388 u89 89) u95 95)⟩,⟨(R (R Z2320 u13 13) u61 61),Z6857,(R (R Z2320 u13 13) u61 61),(R (R Z2320 u13 13) u61 61)⟩,⟨(R u126 Z3301 126),(R Z7830 u52 52),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u76 Z580 76),Z4679,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u102 Z1749 102),Z5596,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u121 Z2550 121),(R Z7090 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3531⟩,⟨⟨(R Z779 u12 12),Z5012,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1894 u38 38),Z5765,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2744 u21 21) u61 61),(R Z7445 u28 28),(R (R Z2744 u21 21) u61 61),(R (R Z2744 u21 21) u61 61)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4143 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5179 u84 84),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2207,(R Z6759 u104 104),Z2207,Z2207⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z7705,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4453,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 Z1516 62),Z5434,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6874 u104 104),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3352⟩,⟨⟨(R u76 Z598 76),Z4723,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1779,Z5628,Z1779,Z1779⟩,⟨(R Z2611 u122 122),(R Z7166 u104 104),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3620⟩,⟨⟨Z887,Z5034,Z887,Z887⟩,⟨(R (R u102 Z1971 102) u104 104),Z5794,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u126 Z2807 126),Z7483,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4183 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1194,Z5219,Z1194,Z1194⟩,⟨Z2236,Z6792,Z2236,Z2236⟩,⟨(R u121 Z3047 121),(R (R Z7743 u28 28) u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4506,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1652,Z5465,Z1652,Z1652⟩,⟨(R u63 Z2420 63),(R Z6941 u104 104),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3413⟩,⟨⟨(R Z675 u13 13),Z4928,(R Z675 u13 13),(R Z675 u13 13)⟩,⟨Z1815,Z5668,Z1815,Z1815⟩,⟨Z2649,(R Z7253 u28 28),Z2649,Z2649⟩,Z3670⟩,⟨⟨Z928,(R Z5065 u84 84),Z928,Z928⟩,⟨(R u71 Z2016 71),Z5832,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 Z2839 63),(R (R Z7529 u28 28) u52 52),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3963,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u93 (R u85 Z1051 85) 93),(R Z5123 u84 84),(R u93 (R u85 Z1051 85) 93),(R u93 (R u85 Z1051 85) 93)⟩,⟨(R u121 Z2115 121),(R Z6525 u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2894,(R (R Z7592 u28 28) u104 104),Z2894,Z2894⟩⟩,⟨⟨(R u102 Z293 102),Z4322,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u90 Z1328 90),Z5269,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2276,Z6836,Z2276,Z2276⟩,⟨(R Z3123 u122 122),Z7800,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u76 Z522 76),Z4614,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1712,Z5500,Z1712,Z1712⟩,⟨(R u57 Z2515 57),Z7023,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3491⟩,⟨⟨(R u71 Z736 71),Z4983,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1852,Z5702,Z1852,Z1852⟩,⟨Z2709,Z7404,Z2709,Z2709⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4107,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1101 u21 21),(R Z5155 u84 84),(R Z1101 u21 21),(R Z1101 u21 21)⟩,⟨Z2173,Z6740,Z2173,Z2173⟩,⟨(R u57 Z2933 57),(R Z7626 u104 104),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z334,Z4429,Z334,Z334⟩,⟨(R (R Z1393 u89 89) u95 95),Z5298,(R (R Z1393 u89 89) u95 95),(R (R Z1393 u89 89) u95 95)⟩,⟨(R u77 Z2334 77),(R Z6861 u52 52),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3317,(R (R Z7844 u52 52) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z584 76),Z4687,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1754,Z5612,Z1754,Z1754⟩,⟨(R Z2581 u52 52),(R Z7123 u104 104),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3547⟩,⟨⟨(R Z808 u112 112),Z5017,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u102 Z1903 102),Z5776,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R Z2766 u125 125),(R Z7450 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4159 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5185 u84 84),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2215,Z6763,Z2215,Z2215⟩,⟨Z3018,(R Z7713 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z386 u104 104),Z4459,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u63 (R u31 Z1563 31) 63),Z5439,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6878,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3359⟩,⟨⟨(R u77 Z632 77),(R Z4909 u84 84),(R u77 Z632 77),(R u77 Z632 77)⟩,⟨Z1790,Z5639,Z1790,Z1790⟩,⟨(R Z2634 u52 52),(R Z7197 u104 104),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3644⟩,⟨⟨Z897,Z5045,Z897,Z897⟩,⟨(R u102 Z1975 102),Z5805,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z7491 u28 28),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3835⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4203,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1200,Z5238,Z1200,Z1200⟩,⟨Z2240,(R Z6804 u52 52),Z2240,Z2240⟩,⟨(R u121 Z3060 121),(R Z7750 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u90 Z472 90),Z4570,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1656 u94 94) u95 95),Z5471,(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R Z2449 u112 112),Z6964,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3424⟩,⟨⟨(R u77 Z679 77),Z4933,(R u77 Z679 77),(R u77 Z679 77)⟩,⟨Z1819,Z5674,Z1819,Z1819⟩,⟨Z2659,(R Z7267 u104 104),Z2659,Z2659⟩,Z3696⟩,⟨⟨Z940,(R Z5070 u84 84),Z940,Z940⟩,⟨(R u71 Z2022 71),Z5854,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2848,Z7548,Z2848,Z2848⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4063,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u93 (R u85 Z1058 85) 93),(R Z5129 u84 84),(R u93 (R u85 Z1058 85) 93),(R u93 (R u85 Z1058 85) 93)⟩,⟨(R u121 Z2123 121),(R Z6701 u52 52),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2905,(R Z7596 u28 28),Z2905,Z2905⟩⟩,⟨⟨(R u7 Z317 7),Z4339,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z5274,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R u76 Z2283 76),(R Z6841 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u62 Z3193 62),(R (R Z7810 u52 52) u104 104),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z535,Z4633,Z535,Z535⟩,⟨(R Z1734 u38 38),Z5506,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z2522 57),Z7031,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3505⟩,⟨⟨(R u71 Z749 71),Z4988,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1860,Z5755,Z1860,Z1860⟩,⟨(R Z2716 u84 84),Z7416,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4121 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1108 85),(R Z5162 u84 84),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R Z2185 u122 122),Z6745,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z2940 57),(R Z7630 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4435,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u76 Z1426 76),Z5303,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2348,Z6865,Z2348,Z2348⟩,Z3323⟩,⟨⟨(R u76 Z588 76),Z4699,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1758,Z5617,Z1758,Z1758⟩,⟨(R Z2586 u52 52),(R Z7147 u104 104),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3610⟩,⟨⟨(R u85 (R u65 Z843 65) 85),Z5023,(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨(R Z1923 u69 69),Z5781,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u62 Z2781 62),(R Z7463 u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3806⟩⟩,⟨⟨⟨Z88,(R Z4170 u84 84),Z88,Z88⟩,⟨(R u85 (R u71 Z1167 71) 85),Z5209,(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨Z2221,(R Z6783 u28 28),Z2221,Z2221⟩,⟨(R u57 Z3022 57),(R Z7723 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4478,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1606,Z5445,Z1606,Z1606⟩,⟨(R u48 Z2406 48),Z6882,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3380⟩,⟨⟨(R u93 (R u77 Z644 77) 93),(R Z4916 u84 84),(R u93 (R u77 Z644 77) 93),(R u93 (R u77 Z644 77) 93)⟩,⟨Z1794,Z5644,Z1794,Z1794⟩,⟨Z2640,Z7220,Z2640,Z2640⟩,Z3651⟩,⟨⟨Z909,Z5051,Z909,Z909⟩,⟨(R u7 Z1986 7),Z5814,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2826,(R Z7499 u52 52),Z2826,Z2826⟩,Z3859⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4218,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1207,Z5243,Z1207,Z1207⟩,⟨Z2244,Z6811,Z2244,Z2244⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7759 u28 28) u104 104),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4579,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u1 Z1672 1),Z5477,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u48 Z2459 48),(R Z6990 u52 52),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3430⟩,⟨⟨(R u77 Z687 77),Z4954,(R u77 Z687 77),(R u77 Z687 77)⟩,⟨Z1825,Z5678,Z1825,Z1825⟩,⟨Z2663,Z7275,Z2663,Z2663⟩,Z3712⟩,⟨⟨(R Z966 u84 84),(R Z5092 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u48 Z2047 48),Z5860,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2858,(R (R Z7559 u52 52) u104 104),Z2858,Z2858⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4082,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R Z1072 u69 69) 85),(R Z5134 u84 84),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨Z2131,Z6723,Z2131,Z2131⟩,⟨Z2917,(R Z7613 u104 104),Z2917,Z2917⟩⟩,⟨⟨(R u71 Z322 71),Z4353,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u31 Z1353 31),Z5280,(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨Z2295,(R Z6845 u28 28),Z2295,Z2295⟩,⟨(R u126 Z3207 126),(R (R Z7825 u52 52) u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z575 76),Z4642,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1741,Z5592,Z1741,Z1741⟩,⟨(R u121 Z2542 121),Z7050,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3512⟩,⟨⟨(R u48 Z768 48),Z4996,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R Z1869 u104 104),Z5759,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2722,(R Z7434 u28 28),Z2722,Z2722⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4138 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1115,(R Z5168 u84 84),Z1115,Z1115⟩,⟨Z2189,(R Z6754 u28 28),Z2189,Z2189⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7693 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),Z4446,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u90 Z1433 90),Z5308,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6870,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3328⟩,⟨⟨(R u76 Z593 76),Z4711,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1768,Z5622,Z1768,Z1768⟩,⟨Z2599,(R Z7156 u52 52),Z2599,Z2599⟩,Z3615⟩,⟨⟨(R u85 (R u65 Z856 65) 85),Z5030,(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R u102 Z1959 102),Z5790,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2795 u38 38),(R Z7472 u52 52),(R Z2795 u38 38),(R Z2795 u38 38)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4178 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1183,Z5214,Z1183,Z1183⟩,⟨Z2226,(R Z6788 u104 104),Z2226,Z2226⟩,⟨(R u57 Z3032 57),Z7729,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z440,Z4491,Z440,Z440⟩,⟨(R (R Z1632 u28 28) u64 64),Z5450,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6910,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3386⟩,⟨⟨Z664,Z4922,Z664,Z664⟩,⟨Z1805,Z5650,Z1805,Z1805⟩,⟨Z2645,Z7241,Z2645,Z2645⟩,Z3661⟩,⟨⟨Z919,(R Z5060 u84 84),Z919,Z919⟩,⟨(R u7 Z1993 7),Z5826,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2832,Z7518,Z2832,Z2832⟩,Z3863⟩⟩,⟨⟨⟨Z268,Z4235,Z268,Z268⟩,⟨Z1224,Z5249,Z1224,Z1224⟩,⟨Z2250,Z6815,Z2250,Z2250⟩,⟨Z3105,(R Z7763 u28 28),Z3105,Z3105⟩⟩,⟨⟨Z484,Z4590,Z484,Z484⟩,⟨(R u65 Z1694 65),Z5483,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u48 Z2475 48) u64 64),(R Z6998 u28 28),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3455⟩,⟨⟨Z705,Z4960,Z705,Z705⟩,⟨Z1833,Z5685,Z1833,Z1833⟩,⟨Z2694,(R Z7284 u104 104),Z2694,Z2694⟩,Z3719⟩,⟨⟨Z971,(R Z5099 u84 84),Z971,Z971⟩,⟨Z2083,Z5869,Z2083,Z2083⟩,⟨(R Z2873 u127 127),(R Z7583 u104 104),(R Z2873 u127 127),(R Z2873 u127 127)⟩,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34188 ok34188)
