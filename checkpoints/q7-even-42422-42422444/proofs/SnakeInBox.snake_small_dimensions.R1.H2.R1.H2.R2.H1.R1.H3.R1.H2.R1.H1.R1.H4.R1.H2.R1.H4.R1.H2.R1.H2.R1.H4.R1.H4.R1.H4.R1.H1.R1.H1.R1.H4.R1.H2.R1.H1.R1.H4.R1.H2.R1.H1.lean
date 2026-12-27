import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s36181 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342673) (lf 90117) (lf 90117)) (node (lf 10773348923200854310916) (lf 8043744281021662281772) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14430101699) (lf 9150621011627589025888) (lf 14430101699) (lf 14430101699)) (node (lf 15772475619) (lf 7453250300183650320406) (lf 15772475619) (lf 15772475619))) (node (node (lf 81000834017453136196747268) (lf 3473791) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 6862972516324592599178) (lf 8855464075059188760628) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989323) (lf 8781343808202534502408) (lf 6375989323) (lf 6375989323)) (node (lf 110621361578709332567638062) (lf 8781442900588476366880) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14161240211) (lf 85772107743256) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 131955086458956) (lf 12148170915) (lf 12148170915)) (node (lf 118761551708356) (lf 8781325796003048243212) (lf 118761551708356) (lf 118761551708356)) (node (lf 16577781943) (lf 999900283755282474) (lf 16577781943) (lf 16577781943))) (node (node (lf 981870491076804746) (lf 8412526031313100505116) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 105015911276699) (lf 9372062994310682837068) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558295504352788506) (lf 909815090625380372) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162391) (lf 8191291228506517274698) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597579) (lf 3211615) (lf 1597579) (lf 1597579)) (node (lf 8412526040113556504708) (lf 7896026217641687826484) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973352457) (lf 9372063007504822370404) (lf 5973352457) (lf 5973352457)) (node (lf 61029808365607) (lf 7453367393773962166294) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 253969) (lf 1080958477897957420) (lf 253969) (lf 253969)) (node (lf 95119232770189) (lf 123157516910646) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223439) (lf 7674611221371986198536) (lf 6510223439) (lf 6510223439)) (node (lf 9372026984762366017742) (lf 8781587015776552484896) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 84023517546408279781031942) (lf 9371756720948718764056) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 128657222615126) (lf 1499191) (lf 1499191)) (node (lf 14430134423) (lf 7453232280287582666764) (lf 14430134423) (lf 14430134423)) (node (lf 17114783967) (lf 972878686393663536) (lf 17114783967) (lf 17114783967))) (node (node (lf 10537353356) (lf 131951865233436) (lf 10537353356) (lf 10537353356)) (node (lf 69823216705591) (lf 8855473099850629562452) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701855) (lf 1071950177184858132) (lf 69825498701855) (lf 69825498701855)) (lf 3326241))) (node (node (node (lf 9463472261) (lf 3441003) (lf 9463472261) (lf 9463472261)) (node (lf 12416508069) (lf 136351522422836) (lf 12416508069) (lf 12416508069)) (node (lf 129206375243971) (lf 7674476113383164837896) (lf 129206375243971) (lf 129206375243971)) (node (lf 925797) (lf 7674593216869081333786) (lf 925797) (lf 925797))) (node (node (lf 113261375783050) (lf 1080966174479351866) (lf 113261375783050) (lf 113261375783050)) (node (lf 7449468967) (lf 9372026953419035902006) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322190992) (lf 7453367386077380771848) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 132507124760752) (lf 8781559996377811468324) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 48929945346057) (lf 8265060162915189489688) (lf 48929945346057) (lf 48929945346057)) (node (lf 135802102669479) (lf 139653010145376) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882073) (lf 936849886958714892) (lf 66526426882073) (lf 66526426882073)) (node (lf 139654621692128) (lf 1071961177267748926) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 10625473221738958618640) (lf 8486529180390187106332) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 5570650179) (lf 8634085150467459645526) (lf 5570650179) (lf 5570650179)) (node (lf 1144037465621479630) (lf 909834881834975252) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3211569))) (node (node (node (lf 1138699) (lf 3506547) (lf 1138699) (lf 1138699)) (node (lf 58827026571307) (lf 8265105214304626065460) (lf 58827026571307) (lf 58827026571307)) (node (lf 1495239061920104460) (lf 6124994647185017716744) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 130857656139978) (lf 7969876230037792391194) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 10805715081) (lf 16643981323) (lf 10805715081) (lf 10805715081)) (node (lf 11216124826914795126800) (lf 8412697184591615311930) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430134467) (lf 765688905285664780) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 1071957877524906022) (lf 8121147479) (lf 8121147479))) (node (node (lf 972865490711134344) (lf 8634058094784834912280) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 136901614297269) (lf 8855392030659290234956) (lf 136901614297269) (lf 136901614297269)) (node (lf 136903762043033) (lf 101165136265236) (lf 136903762043033) (lf 136903762043033)) (node (lf 3260681) (lf 7453367415764194721854) (lf 3260681) (lf 3260681))) (node (node (lf 2886000675) (lf 116559775957036) (lf 2886000675) (lf 2886000675)) (node (lf 6778691653) (lf 8855446081551400173658) (lf 6778691653) (lf 6778691653)) (node (lf 15101321377) (lf 7453205264187376533526) (lf 15101321377) (lf 15101321377)) (lf 3277119)))) (node (node (node (node (lf 548871) (lf 3473749) (lf 548871) (lf 548871)) (node (lf 125905692565667) (lf 8855419034664868462636) (lf 125905692565667) (lf 125905692565667)) (node (lf 14362984642) (lf 9371999954911015813216) (lf 14362984642) (lf 14362984642)) (node (lf 15772442787) (lf 7453277321781414592534) (lf 15772442787) (lf 15772442787))) (node (node (lf 95118293082253) (lf 837753102903230488) (lf 95118293082253) (lf 95118293082253)) (node (lf 8633913991695749628042) (lf 8855491096656953032756) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1712335) (lf 7969714090555602108424) (lf 1712335) (lf 1712335)) (node (lf 132507192090831) (lf 972878685319921696) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46732801155093) (lf 8855139800492854706200) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388627) (lf 119860995244116) (lf 12282388627) (lf 12282388627)) (node (lf 52232775720983) (lf 828747003226963980) (lf 52232775720983) (lf 52232775720983)) (node (lf 206716307161176) (lf 7674701312056231444522) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1286173) (lf 9371756723147742019612) (lf 1286173) (lf 1286173)) (node (lf 104466155454618) (lf 9150548947436481200212) (lf 104466155454618) (lf 104466155454618)) (node (lf 120410684874907) (lf 1071944679626637332) (lf 120410684874907) (lf 120410684874907)) (lf 3293463))) (node (node (node (lf 873787397950750852) (lf 3375457) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 10847144907794593103878) (lf 8412553066105004310580) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663051) (lf 9372063008604333998182) (lf 1663051) (lf 1663051)) (node (lf 16577847527) (lf 8191264178321450680342) (lf 16577847527) (lf 16577847527))) (node (node (lf 647179) (lf 954862086377865268) (lf 647179) (lf 647179)) (node (lf 96768634470540) (lf 131953610063926) (lf 96768634470540) (lf 96768634470540)) (node (lf 7583965261) (lf 8781442887394336833544) (lf 7583965261) (lf 7583965261)) (node (lf 9372026984762097385646) (lf 7453250307880231714852) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 118209782145171) (lf 9150422813661565763608) (lf 118209782145171) (lf 118209782145171)) (node (lf 65425170161703) (lf 123159932829786) (lf 65425170161703) (lf 65425170161703)) (node (lf 16577650839) (lf 828755799320117260) (lf 16577650839) (lf 16577650839)) (node (lf 17114587327) (lf 7453367408067613327408) (lf 17114587327) (lf 17114587327))) (node (node (lf 4228128799) (lf 8633995046589074866204) (lf 4228128799) (lf 4228128799)) (node (lf 96114251522628260181950494) (lf 9150639019429028773972) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 105784551419033653416149022) (lf 1071953475719790612) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162407))) (node (node (node (lf 13221601413) (lf 3260783) (lf 13221601413) (lf 13221601413)) (node (lf 12416508041) (lf 8855355988668131672116) (lf 12416508041) (lf 12416508041)) (node (lf 129207314768067) (lf 720650709317615624) (lf 129207314768067) (lf 129207314768067)) (node (lf 1925227) (lf 7453277323980437848090) (lf 1925227) (lf 1925227))) (node (node (lf 3288473613) (lf 14630469639) (lf 3288473613) (lf 3288473613)) (node (lf 12819243183) (lf 117660227125306) (lf 12819243183) (lf 12819243183)) (node (lf 1080987069898653840) (lf 7674755336560062316552) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 679987) (lf 828759099599880230) (lf 679987) (lf 679987))) (node (node (lf 48930482233353) (lf 7896161310237346398232) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015642742935) (lf 136354743648356) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901717) (lf 7453367388276404027404) (lf 8120901717) (lf 8120901717)) (node (lf 3227907) (lf 999906881764573252) (lf 3227907) (lf 3227907))) (node (node (lf 88521223381137) (lf 9150666010240467468316) (lf 88521223381137) (lf 88521223381137)) (node (lf 14161584323) (lf 8855464093750886432854) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018385) (lf 999910174259494932) (lf 53332690018385) (lf 53332690018385)) (lf 3391797))) (node (node (node (lf 614411) (lf 3408249) (lf 614411) (lf 614411)) (node (lf 90068884478223274941366282) (lf 9371909858729212428340) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082829) (lf 7231799291609604079624) (lf 114912724082829) (lf 114912724082829)) (node (lf 1071985919098699946) (lf 7969930273233320935450) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14027071633) (lf 1008918473160097803) (lf 14027071633) (lf 14027071633)) (node (lf 132503030849709) (lf 8855464078357723643962) (lf 132503030849709) (lf 132503030849709)) (node (lf 8043744303020015894674) (lf 882782497342128140) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523800631) (lf 7674755353052736733222) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269787) (lf 8855446045267516456984) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 9150548943038434689100) (lf 12416622745) (lf 12416622745)) (node (lf 136904298930329) (lf 972859988789870612) (lf 136904298930329) (lf 136904298930329)) (node (lf 3244301) (lf 7674755366246876266558) (lf 3244301) (lf 3244301))) (node (node (lf 11476967587) (lf 125355869110316) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311491) (lf 9371972930014716657754) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101206689) (lf 6125057705276382412822) (lf 15101206689) (lf 15101206689)) (lf 3457347)))) (node (node (node (node (lf 548899) (lf 3408215) (lf 548899) (lf 548899)) (node (lf 15369347237) (lf 8855464070661142249516) (lf 15369347237) (lf 15369347237)) (node (lf 126458200178882) (lf 8634112179761805312100) (lf 126458200178882) (lf 126458200178882)) (node (lf 125909316706469) (lf 882806692101259286) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 112710479093893) (lf 10469212171) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055131661) (lf 9372026952319524274228) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 6494001586253917896712) (lf 14966972619) (lf 14966972619)) (node (lf 132507192058031) (lf 7674701306558673305632) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 83418980840616371656237074) (lf 9150359763266782461976) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1482805) (lf 128657088397396) (lf 1482805) (lf 1482805)) (node (lf 14564384979) (lf 6272613637970259607564) (lf 14564384979) (lf 14564384979)) (node (lf 16711884985) (lf 7453367404769078444074) (lf 16711884985) (lf 16711884985))) (node (node (lf 15944730714125) (lf 112160655638556) (lf 15944730714125) (lf 15944730714125)) (node (lf 483381) (lf 8412724220483030745172) (lf 483381) (lf 483381)) (node (lf 120410617757850) (lf 936838887815544852) (lf 120410617757850) (lf 120410617757850)) (lf 3244315))) (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (node (lf 12282290339) (lf 116560312827956) (lf 12282290339) (lf 12282290339)) (node (lf 99739700883462732043010058) (lf 630578715964833800) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108016365720846502) (lf 6272613645666841002010) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 647215) (lf 1053941278180196404) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 9371909859828724056118) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461298487312) (lf 936849886690279432) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7584210993) (lf 936849888569327652) (lf 7584210993) (lf 7584210993))) (node (node (lf 117659959230615) (lf 123155503644696) (lf 117659959230615) (lf 117659959230615)) (node (lf 11437512784544503578646) (lf 131956025983066) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973401685) (lf 7231916387398939181068) (lf 5973401685) (lf 5973401685)) (node (lf 140203773386943) (lf 8781560002974881234992) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6375596059) (lf 8486457122796149047324) (lf 6375596059) (lf 6375596059)) (node (lf 140200551833775) (lf 9372062998708729348180) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025195727) (lf 114361557975060) (lf 123710025195727) (lf 123710025195727)) (lf 3309863))) (node (node (node (lf 188423) (lf 3375473) (lf 188423) (lf 188423)) (node (lf 12416589961) (lf 8265096207105371308084) (lf 12416589961) (lf 12416589961)) (node (lf 8634058123378647646346) (lf 855758700151996424) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1630363545429098570) (lf 909828290133966874) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5435957257) (lf 15033524320) (lf 5435957257) (lf 5435957257)) (node (lf 16040452267) (lf 126456320278586) (lf 16040452267) (lf 16040452267)) (node (lf 5704933443) (lf 7969930263337716285448) (lf 5704933443) (lf 5704933443)) (node (lf 2023603) (lf 7969786164642314584102) (lf 2023603) (lf 2023603))) (node (node (lf 101715094462601) (lf 8855392002071987912728) (lf 101715094462601) (lf 101715094462601)) (node (lf 7010591510958326464662) (lf 136354877866086) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288921) (lf 8781559983183671934988) (lf 6510288921) (lf 6510288921)) (node (lf 3350935) (lf 999910180299456586) (lf 3350935) (lf 3350935))) (node (node (lf 88521156264080) (lf 100067101294636) (lf 88521156264080) (lf 88521156264080)) (node (lf 1859779) (lf 9371981935014948159574) (lf 1859779) (lf 1859779)) (node (lf 1585320401457315920) (lf 1071971067906097172) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359031))) (node (node (node (lf 1663115) (lf 3539321) (lf 1663115) (lf 1663115)) (node (lf 102816082665643) (lf 9150566944242804670516) (lf 102816082665643) (lf 102816082665643)) (node (lf 936861435992506508) (lf 8781325793804024987656) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856929839) (lf 7453223284083444187168) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1543675923) (lf 1008926169741606923) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833297) (lf 9150639005135377612858) (lf 132503030833297) (lf 132503030833297)) (node (lf 48933972254741) (lf 999876089398591500) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114800375) (lf 7969930279830390702118) (lf 17114800375) (lf 17114800375))) (node (node (lf 85232590831888008332066826) (lf 9150611964845915668504) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1116994424628740248) (lf 9150593979034708475980) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1117015867454570648) (lf 765696601867108372) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3211535) (lf 8191291221909447508030) (lf 3211535) (lf 3211535))) (node (node (lf 12013854883) (lf 136350985551916) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311429) (lf 9150666044325327929434) (lf 125907840311429) (lf 125907840311429)) (node (lf 7181475939) (lf 6272640665065582018582) (lf 7181475939) (lf 7181475939)) (lf 3244363)))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (node (lf 99517413499013) (lf 9150638997438796218412) (lf 99517413499013) (lf 99517413499013)) (node (lf 729157) (lf 9150639028225121796196) (lf 729157) (lf 729157)) (node (lf 125909249589412) (lf 999900282413105174) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 7526974222789667537028) (lf 1080949681804935196) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055082509) (lf 112162400469046) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 6494019600652427411464) (lf 16040845519) (lf 16040845519)) (node (lf 140203773485263) (lf 7969903254934091546656) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 47832447000599) (lf 8412526029114077249560) (lf 47832447000599) (lf 47832447000599)) (node (lf 101167217918116) (lf 119861129461846) (lf 101167217918116) (lf 101167217918116)) (node (lf 122610110881943) (lf 6493992581253686394892) (lf 122610110881943) (lf 122610110881943)) (node (lf 1720444884563640414) (lf 8781559999676346351658) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 88521223397517) (lf 123155772080156) (lf 88521223397517) (lf 88521223397517)) (node (lf 434205) (lf 8855464092651374805076) (lf 434205) (lf 434205)) (node (lf 53332690034767) (lf 936839987327189012) (lf 53332690034767) (lf 53332690034767)) (lf 3178785))) (node (node (node (lf 4630618117) (lf 3506533) (lf 4630618117) (lf 4630618117)) (node (lf 15503646887) (lf 125356405981236) (lf 15503646887) (lf 15503646887)) (node (lf 113813212455107) (lf 6272523563778688778248) (lf 113813212455107) (lf 113813212455107)) (node (lf 8121098343) (lf 8191075029336124031002) (lf 8121098343) (lf 8121098343))) (node (node (lf 1695889) (lf 12482723851) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 8855464076158700388406) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556881) (lf 7231979435594699227144) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194321) (lf 7453367401470543560740) (lf 16175194321) (lf 16175194321))) (node (node (lf 13745439023113) (lf 131951596797976) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091751) (lf 126458870415456) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769431) (lf 8781442889593360089100) (lf 66526963769431) (lf 66526963769431)) (node (lf 2089185) (lf 909831590682116158) (lf 2089185) (lf 2089185))) (node (node (lf 1318945) (lf 8412679153700431380508) (lf 1318945) (lf 1318945)) (node (lf 139650796011694) (lf 8855419057754612645974) (lf 139650796011694) (lf 139650796011694)) (node (lf 140202699612375) (lf 882809985133166612) (lf 140202699612375) (lf 140202699612375)) (lf 3244331))) (node (node (node (lf 9731907717) (lf 3359091) (lf 9731907717) (lf 9731907717)) (node (lf 101166211170440) (lf 8855392017465150701620) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535388921869) (lf 1071931485487005704) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411962059) (lf 7453340374375221149722) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 9731940489) (lf 15704342539) (lf 9731940489) (lf 9731940489)) (node (lf 8781505959783715651750) (lf 139650460008506) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698586323) (lf 693631310173995020) (lf 14698586323) (lf 14698586323)) (node (lf 135255098540210) (lf 909828290939273254) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 119307817394313) (lf 8265105198911463276568) (lf 119307817394313) (lf 119307817394313)) (node (lf 9076653869361651826838) (lf 139653681234026) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136903762043093) (lf 738672804676943892) (lf 136903762043093) (lf 136903762043093)) (node (lf 3383707) (lf 1071971072872398928) (lf 3383707) (lf 3383707))) (node (node (lf 123156108083344) (lf 8633895976193365557292) (lf 123156108083344) (lf 123156108083344)) (node (lf 5167947843) (lf 9372026971011221946454) (lf 5167947843) (lf 5167947843)) (node (lf 123710025179345) (lf 7453178242589612261398) (lf 123710025179345) (lf 123710025179345)) (lf 3391803))) (node (node (node (lf 80999653353768227677749252) (lf 3359103) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129205167038635) (lf 8855446060660679245876) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695823) (lf 828747002958528520) (lf 1695823) (lf 1695823)) (node (lf 69826438324327) (lf 7453250305681208459296) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10403111059) (lf 1144037459110920203) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 119860458373196) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522401300) (lf 6272568601973985820684) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 17114783975) (lf 7674638261661448142890) (lf 17114783975) (lf 17114783975))) (node (node (lf 120407060603027) (lf 9150666008041444212760) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576050203) (lf 8855473095452583051340) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 936833390257324052) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 7969930296323065118788) (lf 3326223) (lf 3326223))) (node (node (lf 8338730055520019054755) (lf 8265060173910305767468) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026932878448541828) (lf 9150612004428334268512) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15504023779) (lf 7674593214670058078230) (lf 15504023779) (lf 15504023779)) (lf 3440973))))) (node (node (node (node (node (lf 155653) (lf 3375445) (lf 155653) (lf 155653)) (node (lf 11611185315) (lf 8412679162496524402732) (lf 11611185315) (lf 11611185315)) (node (lf 15503843523) (lf 9371981940512506298464) (lf 15503843523) (lf 15503843523)) (node (lf 15504007363) (lf 7674611229068567592982) (lf 15504007363) (lf 15504007363))) (node (node (lf 86321394720901) (lf 3506559) (lf 86321394720901) (lf 86321394720901)) (node (lf 8633859947400709554314) (lf 9371972909123995729972) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731147) (lf 828750301493461000) (lf 7449731147) (lf 7449731147)) (node (lf 110621361578709332299202606) (lf 882806692772347936) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 945853788618670227) (lf 8264843990133075312664) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12148170899) (lf 136353133035596) (lf 12148170899) (lf 12148170899)) (node (lf 14295908548) (lf 6125012663782550487052) (lf 14295908548) (lf 14295908548)) (node (lf 16577650871) (lf 1071957877793341482) (lf 16577650871) (lf 16577650871))) (node (node (lf 981886983818403978) (lf 8486313007608072929308) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 105015911211163) (lf 8043744303011894837332) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066955) (lf 936836688792256532) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211543) (lf 8191327260602071187536) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335443) (lf 3277151) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 8264961099116549947444) (lf 1368103) (lf 1368103)) (node (lf 663561) (lf 9150639029324633423974) (lf 663561) (lf 663561)) (node (lf 16040911075) (lf 7674728322658879438870) (lf 16040911075) (lf 16040911075))) (node (node (lf 385041) (lf 12080021515) (lf 385041) (lf 385041)) (node (lf 97318390243469) (lf 125356540198966) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583965263) (lf 8781415865796572561416) (lf 7583965263) (lf 7583965263)) (node (lf 9372026984762366017710) (lf 828753601907441700) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 100615582834835) (lf 100065759117336) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638307680295) (lf 131955757547606) (lf 34638307680295) (lf 34638307680295)) (node (lf 16577716439) (lf 7674593209172499939340) (lf 16577716439) (lf 16577716439)) (node (lf 17114783935) (lf 1071957878195994672) (lf 17114783935) (lf 17114783935))) (node (node (lf 10738704524) (lf 136349911810076) (lf 10738704524) (lf 10738704524)) (node (lf 11732412989545260630046) (lf 9150621005030519259220) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 52232909938767) (lf 101166881308692) (lf 52232909938767) (lf 52232909938767)) (lf 3195173))) (node (node (node (lf 11074084997) (lf 3457387) (lf 11074084997) (lf 11074084997)) (node (lf 11208532105) (lf 139650057355316) (lf 11208532105) (lf 11208532105)) (node (lf 129207314784459) (lf 8781280757807751200776) (lf 129207314784459) (lf 129207314784459)) (node (lf 991333) (lf 7453250302382673575962) (lf 991333) (lf 991333))) (node (node (lf 1187857) (lf 13690830859) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 9372062982216054931510) (lf 7449600047) (lf 7449600047)) (node (lf 1080978823360118928) (lf 7674728314962298044424) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 974947) (lf 7969930278730879074340) (lf 974947) (lf 974947))) (node (node (lf 18143619751945) (lf 8412634115505134338072) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802102669463) (lf 126459138850916) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288981) (lf 972878683977744396) (lf 6510288981) (lf 6510288981)) (node (lf 3162371) (lf 909834889216999492) (lf 3162371) (lf 3162371))) (node (node (lf 87046200935750735069642768) (lf 8855464061865049227292) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11880144581317376901187) (lf 8855446079352376918102) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 1144037465621446862) (lf 936856480001851412) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3244337))) (node (node (node (lf 106507) (lf 3539315) (lf 106507) (lf 106507)) (node (lf 58827831877675) (lf 8412679166894570913844) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495237412451287052) (lf 6272568599774962565128) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 130857656139946) (lf 7674755346455666966554) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 11879456905) (lf 16644137080) (lf 11879456905) (lf 11879456905)) (node (lf 11216124826914795126800) (lf 9150566947541339553850) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430134419) (lf 792710503452540940) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 7453340380972290916390) (lf 8121147447) (lf 8121147447))) (node (node (lf 972878685320454294) (lf 9150566928849641881624) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12416639129) (lf 9150539935839179931724) (lf 12416639129) (lf 12416639129)) (node (lf 136904298930389) (lf 882787994900283412) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293449) (lf 7674728344649111994430) (lf 3293449) (lf 3293449))) (node (node (lf 3422871587) (lf 117659287601196) (lf 3422871587) (lf 3422871587)) (node (lf 55531042086981) (lf 9150593986731289870426) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101272273) (lf 7674566193072293806102) (lf 15101272273) (lf 15101272273)) (lf 3309887)))) (node (node (node (node (lf 155659) (lf 3490133) (lf 155659) (lf 155659)) (node (lf 125906229436579) (lf 9150566939844758159404) (lf 125906229436579) (lf 125906229436579)) (node (lf 15436726466) (lf 9150666047623862812768) (lf 15436726466) (lf 15436726466)) (node (lf 8634112179769926238370) (lf 7674638250666331865110) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 112710479126669) (lf 954846693215076376) (lf 112710479126669) (lf 112710479126669)) (node (lf 1417261) (lf 9150639001836842729524) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 828752500516749320) (lf 14966989007) (lf 14966989007)) (node (lf 132507192090799) (lf 999900283084193824) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46732801187861) (lf 9150287705672744402968) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824099) (lf 123159530176596) (lf 12550824099) (lf 12550824099)) (node (lf 12618104422856315822162) (lf 7010456379322219577356) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 16712130777) (lf 7969849217236121141290) (lf 16712130777) (lf 16712130777))) (node (node (lf 18143888236565) (lf 100066027552796) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466155389082) (lf 9371909876321398472788) (lf 104466155389082) (lf 104466155389082)) (node (lf 122060489244874) (lf 765702099425329172) (lf 122060489244874) (lf 122060489244874)) (lf 3326231))) (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (node (lf 10847144912192639614982) (lf 8486340042399976734772) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 50033081294923) (lf 9150666053121420951658) (lf 50033081294923) (lf 50033081294923)) (node (lf 135805726941351) (lf 8781559988681230073878) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385031) (lf 981883684142137396) (lf 385031) (lf 385031)) (node (lf 95119165653132) (lf 136351656640566) (lf 95119165653132) (lf 95119165653132)) (node (lf 62128917192781) (lf 855785093397463048) (lf 62128917192781) (lf 62128917192781)) (node (lf 9372022478413690945710) (lf 828759099465662500) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 100065759912082) (lf 116558433779736) (lf 100065759912082) (lf 100065759912082)) (node (lf 65425170161687) (lf 125358956118106) (lf 65425170161687) (lf 65425170161687)) (node (lf 9076798002144061571222) (lf 7453250294686092181516) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310388959) (lf 7674728336952530599984) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 6375612447) (lf 8855355975473992138780) (lf 6375612447) (lf 6375612447)) (node (lf 105015911309487) (lf 9371999948313946046548) (lf 105015911309487) (lf 105015911309487)) (node (lf 105785658228184424395685918) (lf 104465953177620) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3211559))) (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (node (lf 12416589989) (lf 9150503893848021368884) (lf 12416589989) (lf 12416589989)) (node (lf 8043708269824413548682) (lf 765686706262409224) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076801099) (lf 7674638252865355120666) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 5435957261) (lf 14630469643) (lf 5435957261) (lf 5435957261)) (node (lf 16040468655) (lf 119859250413626) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 7969903241739952013320) (lf 1728595) (lf 1728595)) (node (lf 1666396739890462770) (lf 7231916401692590342182) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 88520954929289) (lf 8265096191712208519192) (lf 88520954929289) (lf 88520954929289)) (node (lf 135802505322663) (lf 139653278580836) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385241) (lf 7674755338759085572108) (lf 5973385241) (lf 5973385241)) (node (lf 3260675) (lf 1071964475802632260) (lf 3260675) (lf 3260675))) (node (node (lf 123705863938201) (lf 98967589650476) (lf 123705863938201) (lf 123705863938201)) (node (lf 15235326147) (lf 9150611998930776129622) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018337) (lf 1071967769371164692) (lf 53332690018337) (lf 53332690018337)) (lf 3424565))) (node (node (node (lf 1155211) (lf 3424633) (lf 1155211) (lf 1155211)) (node (lf 90068884532267570048622602) (lf 8265123228703135580212) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112713566560397) (lf 7453160220494521352200) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 8191291202118238208026) (lf 1957999) (lf 1957999))) (node (node (lf 14027202705) (lf 1144026463994478603) (lf 14027202705) (lf 14027202705)) (node (lf 16174686383) (lf 9150611983537613340730) (lf 16174686383) (lf 16174686383)) (node (lf 1744981) (lf 909804095509004300) (lf 1744981) (lf 1744981)) (node (lf 7986798679) (lf 7969903258232626429990) (lf 7986798679) (lf 7986798679))) (node (node (lf 32437673631771) (lf 9150593950447406153752) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622837) (lf 9371909871923351961676) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867454570708) (lf 999881586956746772) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260685) (lf 7969903271426765963326) (lf 3260685) (lf 3260685))) (node (node (lf 12013838499) (lf 126455380754476) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182403) (lf 8855473103149164445786) (lf 125908377182403) (lf 125908377182403)) (node (lf 1013431976446263456) (lf 6272631657866327261206) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3408201)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056197) (lf 9150611975841031946284) (lf 12148056197) (lf 12148056197)) (node (lf 5973352517) (lf 8855473108646722584676) (lf 5973352517) (lf 5973352517)) (node (lf 15369781444) (lf 909828289865531414) (lf 15369781444) (lf 15369781444))) (node (node (lf 112711552835717) (lf 10470121500) (lf 112711552835717) (lf 112711552835717)) (node (lf 3020251173) (lf 9372062981116543303732) (lf 3020251173) (lf 3020251173)) (node (lf 16040714443) (lf 828753600028393480) (lf 16040714443) (lf 16040714443)) (node (lf 140203773485287) (lf 7969849211738563002400) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1237015) (lf 98966247473176) (lf 1237015) (lf 1237015)) (node (lf 3557072917) (lf 131955623329876) (lf 3557072917) (lf 3557072917)) (node (lf 119311441748119) (lf 828750301761896460) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905708208312) (lf 7674755355251759988778) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1946378253) (lf 116558702215196) (lf 1946378253) (lf 1946378253)) (node (lf 483373) (lf 8634085149367948017748) (lf 483373) (lf 483373)) (node (lf 999919527894007962) (lf 1071946878649925652) (lf 999919527894007962) (lf 999919527894007962)) (lf 3277083))) (node (node (node (lf 4630585349) (lf 3375461) (lf 4630585349) (lf 4630585349)) (node (lf 15503515811) (lf 117659824472116) (lf 15503515811) (lf 15503515811)) (node (lf 99740291179273090748661770) (lf 5534653800828964536328) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584145509) (lf 828750302701420570) (lf 7584145509) (lf 7584145509))) (node (node (lf 81605370723245044590002182) (lf 1080962875944468532) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 8412697182392592056374) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573325) (lf 972878683709308936) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856716849) (lf 972878685588357156) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117659959222418) (lf 125354526933016) (lf 117659959222418) (lf 117659959222418)) (node (lf 105015777091763) (lf 136354072559706) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426882133) (lf 7453277316283856453644) (lf 66526426882133) (lf 66526426882133)) (node (lf 1148553160883421374) (lf 7969930285327948841008) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 4228112407) (lf 8855392004271011168284) (lf 4228112407) (lf 4228112407)) (node (lf 105015844192430) (lf 8265123247394833252438) (lf 105015844192430) (lf 105015844192430)) (node (lf 140202833862871) (lf 118759604551700) (lf 140202833862871) (lf 140202833862871)) (lf 3326247))) (node (node (node (lf 319495) (lf 3408241) (lf 319495) (lf 319495)) (node (lf 828759099600830600) (lf 8412670159695316156468) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8634058124478159274122) (lf 909801896485748744) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1630363545429098538) (lf 936849887898239002) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 3288604689) (lf 15301640203) (lf 3288604689) (lf 3288604689)) (node (lf 12819226791) (lf 128655343566906) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 8191291192222633558024) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 8781442903887011250214) (lf 1859795) (lf 1859795))) (node (node (lf 119307280507017) (lf 9150539907251877609496) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076653869361651925158) (lf 139653412798566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769369) (lf 7969930265536739541004) (lf 66526963769369) (lf 66526963769369)) (node (lf 3449251) (lf 1071967774337515594) (lf 3449251) (lf 3449251))) (node (node (lf 1008894837687255184) (lf 8043600165833586163756) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 14161633475) (lf 8855491115348650704982) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457315872) (lf 6272586621870053474326) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3408183))) (node (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 129204361732267) (lf 9371927873127721943092) (lf 129204361732267) (lf 129204361732267)) (node (lf 114362968260748) (lf 6125012661583527231496) (lf 114362968260748) (lf 114362968260748)) (node (lf 69826572574823) (lf 828753601639006240) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1812111379) (lf 1144034160575987723) (lf 1812111379) (lf 1812111379)) (node (lf 16174686353) (lf 9150666026733141884986) (lf 16174686353) (lf 16174686353)) (node (lf 1531272257522516036) (lf 1071933684510261260) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16712130791) (lf 8781623047872106397734) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590957988797898440714) (lf 9371972893730832941080) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1531963) (lf 9371954907919625748556) (lf 1531963) (lf 1531963)) (node (lf 1117015867454554264) (lf 101165404733460) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3244303) (lf 8191327250706466537534) (lf 3244303) (lf 3244303))) (node (node (lf 15235080355) (lf 139649520484396) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182341) (lf 9372026973210245202010) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778806339) (lf 6494001593950499291158) (lf 6778806339) (lf 6778806339)) (lf 3342667)))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 9150666019036560490540) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973254153) (lf 9371999957110039068772) (lf 5973254153) (lf 5973254153)) (node (lf 15369535652) (lf 1071957876451164182) (lf 15369535652) (lf 15369535652))) (node (node (lf 7527046280383705464964) (lf 11543085067) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288702989) (lf 116560447045686) (lf 3288702989) (lf 3288702989)) (node (lf 1712209) (lf 828755799051681800) (lf 1712209) (lf 1712209)) (node (lf 140203773485231) (lf 8191264183819008819232) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 84022336846697872777953286) (lf 8486313005409049673752) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12349513906) (lf 123159664394326) (lf 12349513906) (lf 12349513906)) (node (lf 16577667287) (lf 7453223273088327909388) (lf 16577667287) (lf 16577667287)) (node (lf 1720444884563640382) (lf 8781650071668893925418) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 87971467575436) (lf 125354795368476) (lf 87971467575436) (lf 87971467575436)) (node (lf 368669) (lf 9150611997831264501844) (lf 368669) (lf 368669)) (node (lf 69825498701915) (lf 792726996127137812) (lf 69825498701915) (lf 69825498701915)) (lf 3211553))) (node (node (node (lf 2483200005) (lf 3342697) (lf 2483200005) (lf 2483200005)) (node (lf 127005875298467) (lf 126455917625396) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410416455883) (lf 6493884492663606050824) (lf 120410416455883) (lf 120410416455883)) (node (lf 925799) (lf 7453223280784909303834) (lf 925799) (lf 925799))) (node (node (lf 1433739) (lf 12483387450) (lf 1433739) (lf 1433739)) (node (lf 4228243499) (lf 9371972910223507357750) (lf 4228243499) (lf 4228243499)) (node (lf 132505178579089) (lf 7453340364479616499720) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194289) (lf 7674755351953225105444) (lf 16175194289) (lf 16175194289))) (node (node (lf 48929945346069) (lf 136349643374616) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015777091735) (lf 128657893703776) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348761) (lf 855785093665898508) (lf 53332287348761) (lf 53332287348761)) (node (lf 2040049) (lf 936853188446388286) (lf 2040049) (lf 2040049))) (node (node (lf 53328528793625) (lf 9150566931048665137180) (lf 53328528793625) (lf 53328528793625)) (node (lf 1144019321196298414) (lf 9150566962934502342742) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 140202699612367) (lf 909831583300042772) (lf 140202699612367) (lf 140202699612367)) (lf 3260715))) (node (node (node (lf 10268778629) (lf 3391859) (lf 10268778629) (lf 10268778629)) (node (lf 101166882275464) (lf 9150539922645040398388) (lf 101166882275464) (lf 101166882275464)) (node (lf 42336231399437) (lf 5682272789415183171592) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411962027) (lf 7674701303260138422298) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10805715085) (lf 15704612970) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 8855355991966666555450) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 720652908340871180) (lf 14295916739) (lf 14295916739)) (node (lf 2023543) (lf 936849888703545382) (lf 2023543) (lf 2023543))) (node (node (lf 119309428072601) (lf 9150548914451132366872) (lf 119309428072601) (lf 119309428072601)) (node (lf 9076653868811560468630) (lf 136355548954736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441764505) (lf 747680004065902612) (lf 119311441764505) (lf 119311441764505)) (node (lf 3178761) (lf 999917876880851032) (lf 3178761) (lf 3178761))) (node (node (lf 1335331) (lf 102266124582956) (lf 1335331) (lf 1335331)) (node (lf 46734412128323) (lf 9372062999808240975958) (lf 46734412128323) (lf 46734412128323)) (node (lf 123710025179297) (lf 7969687076654419230742) (lf 123710025179297) (lf 123710025179297)) (lf 3162431))) (node (node (node (lf 81000833945388945089052676) (lf 3383707) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102816082649251) (lf 9150593965840568942644) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436465227) (lf 7231817306008113594376) (lf 5436465227) (lf 5436465227)) (node (lf 69826438324303) (lf 7010555469509138186272) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013723795) (lf 1080989264223535204) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 123158993305676) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530437) (lf 6493929530858903093260) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114783959) (lf 909828291207708714) (lf 17114783959) (lf 17114783959))) (node (node (lf 120409073885339) (lf 94568469331996) (lf 120409073885339) (lf 120409073885339)) (node (lf 32439015923739) (lf 9150639015030982262860) (lf 32439015923739) (lf 32439015923739)) (node (lf 1558297154224275530) (lf 765699900402040852) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178773) (lf 8191291225207982391364) (lf 3178773) (lf 3178773))) (node (node (lf 1351717) (lf 8855355984270085161004) (lf 1351717) (lf 1351717)) (node (lf 1026937276495052932) (lf 9371972933313251541088) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15772459235) (lf 7969741119849947774998) (lf 15772459235) (lf 15772459235)) (lf 3457357))))) (node (node (node (node (node (lf 286725) (lf 3391829) (lf 286725) (lf 286725)) (node (lf 12148056227) (lf 8265123224305089069100) (lf 12148056227) (lf 12148056227)) (node (lf 15503909059) (lf 8855491120846208843872) (lf 15503909059) (lf 15503909059)) (node (lf 15504007331) (lf 7969759134248457289750) (lf 15504007331) (lf 15504007331))) (node (node (lf 95117487743109) (lf 702645114081869848) (lf 95117487743109) (lf 95117487743109)) (node (lf 8633913991695816810634) (lf 8855473082258443518004) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449862223) (lf 7453205256490795139080) (lf 7449862223) (lf 7449862223)) (node (lf 110621361574202983892762670) (lf 909828290536620064) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 29139004497941) (lf 8412417942723020161048) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550856883) (lf 139651667968076) (lf 12550856883) (lf 12550856883)) (node (lf 14497259716) (lf 6272586616372495335436) (lf 14497259716) (lf 14497259716)) (node (lf 9372063017957162926262) (lf 7231979454286396899370) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 8043618171440365453450) (lf 8855247889082935050268) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816351084699) (lf 8265105231896812109908) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066907) (lf 972865486348091412) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227927) (lf 8781623070961850581072) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 8633895980591412068404) (lf 56628540203047) (lf 56628540203047)) (node (lf 729097) (lf 9150666050922397696102) (lf 729097) (lf 729097)) (node (lf 131407143526567) (lf 7674755344256643710998) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647185) (lf 12080734260) (lf 647185) (lf 647185)) (node (lf 792728653582860428) (lf 126456051843126) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192783) (lf 828759097586614280) (lf 62128917192783) (lf 62128917192783)) (node (lf 8855513644349823500462) (lf 7453232293481722200100) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 118207768879251) (lf 102264782405656) (lf 118207768879251) (lf 118207768879251)) (node (lf 30239992635415) (lf 136353804124246) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967038103) (lf 7969741114352389636108) (lf 14967038103) (lf 14967038103)) (node (lf 17114718431) (lf 7231979457584931782704) (lf 17114718431) (lf 17114718431))) (node (node (lf 2214846491) (lf 139648446742556) (lf 2214846491) (lf 2214846491)) (node (lf 11732696719070832476190) (lf 9371981933915436531796) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 69825364451415) (lf 909823886718533652) (lf 69825364451415) (lf 69825364451415)) (lf 3227941))) (node (node (node (lf 13221568645) (lf 3506539) (lf 13221568645) (lf 13221568645)) (node (lf 12416589991) (lf 7822338320538517733428) (lf 12416589991) (lf 12416589991)) (node (lf 129206509461699) (lf 675614712372822024) (lf 129206509461699) (lf 129206509461699)) (node (lf 991345) (lf 7674611231267590848538) (lf 991345) (lf 991345))) (node (node (lf 1140957193) (lf 14228217940) (lf 1140957193) (lf 1140957193)) (node (lf 11879702699) (lf 112162668904506) (lf 11879702699) (lf 11879702699)) (node (lf 8855446076609906966672) (lf 7969876220142187741192) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 974931) (lf 828755801064947750) (lf 974931) (lf 974931))) (node (node (lf 48930482233365) (lf 8855355973274968883224) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015642841255) (lf 128658162139236) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769429) (lf 7231979437793722482700) (lf 66526963769429) (lf 66526963769429)) (node (lf 3187075) (lf 936856486981271620) (lf 3187075) (lf 3187075))) (node (node (lf 10625756950164884652048) (lf 9150611967044938924060) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1614019) (lf 9150593984532266614870) (lf 1614019) (lf 1614019)) (node (lf 1144036915530088654) (lf 936859778536783892) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3309873))) (node (node (node (lf 221195) (lf 3252619) (lf 221195) (lf 221195)) (node (lf 58827831894059) (lf 8634040095779488186420) (lf 58827831894059) (lf 58827831894059)) (node (lf 1495239061920055308) (lf 6493929528659879837704) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 130857655943338) (lf 7969903251635556663322) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 14026940553) (lf 17046683659) (lf 14026940553) (lf 14026940553)) (node (lf 1369155862660497424) (lf 9150593969139103825978) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14698569923) (lf 101164465160204) (lf 14698569923) (lf 14698569923)) (node (lf 8523800679) (lf 7453367402570055188518) (lf 8523800679) (lf 8523800679))) (node (node (lf 972878684850667656) (lf 9371927857734559154200) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 16711622839) (lf 8412679180088710447180) (lf 16711622839) (lf 16711622839)) (node (lf 123709622493337) (lf 909809593067159572) (lf 123709622493337) (lf 123709622493337)) (node (lf 3178765) (lf 7969876249829001691198) (lf 3178765) (lf 3178765))) (node (node (lf 6644097059) (lf 119858310889516) (lf 6644097059) (lf 6644097059)) (node (lf 55530505150469) (lf 8855464095949909688410) (lf 55530505150469) (lf 55530505150469)) (node (lf 123709622460577) (lf 7969714098252183502870) (lf 123709622460577) (lf 123709622460577)) (lf 3350935)))) (node (node (node (node (lf 286731) (lf 3539285) (lf 286731) (lf 286731)) (node (lf 12148121765) (lf 9150593961442522431532) (lf 12148121765) (lf 12148121765)) (node (lf 15436792002) (lf 9372026976508780085344) (lf 15436792002) (lf 15436792002)) (node (lf 6778560549) (lf 7969786155846221561878) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552868493) (lf 774704907143184412) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131685) (lf 9371999930721760002100) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 7453223270889304653832) (lf 16040730831) (lf 16040730831)) (node (lf 140203907735783) (lf 7231979448788838760480) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 83417800140907063963435012) (lf 9371648634557661675544) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550824083) (lf 125358553464916) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 7453178237092054122508) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130745) (lf 8191210146121038413866) (lf 16712130745) (lf 16712130745))) (node (node (lf 18143888236557) (lf 102265050841116) (lf 18143888236557) (lf 18143888236557)) (node (lf 102816283967642) (lf 8265123246295321624660) (lf 102816283967642) (lf 102816283967642)) (node (lf 122060489244826) (lf 792723697592205332) (lf 122060489244826) (lf 122060489244826)) (lf 3162395))) (node (node (node (lf 872488965) (lf 3440993) (lf 872488965) (lf 872488965)) (node (lf 10847144912193109417990) (lf 9150422829054728552500) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829979623499) (lf 9372063010803357253738) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911015) (lf 7969930271034297679894) (lf 16040911015) (lf 16040911015))) (node (node (lf 385055) (lf 1008905281906409524) (lf 385055) (lf 385055)) (node (lf 96768634421388) (lf 139650191573046) (lf 96768634421388) (lf 96768634421388)) (node (lf 7584096337) (lf 882806691161735176) (lf 7584096337) (lf 7584096337)) (node (lf 1974385) (lf 7453277329477995986980) (lf 1974385) (lf 1974385))) (node (node (lf 117657945956498) (lf 117657945423896) (lf 117657945956498) (lf 117657945956498)) (node (lf 65424633159703) (lf 126458467762266) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 7969759128750899150860) (lf 1777753) (lf 1777753)) (node (lf 140204310388927) (lf 7674755358550294872112) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2080595991) (lf 9150503880653881835548) (lf 2080595991) (lf 2080595991)) (node (lf 140200551866551) (lf 9150666041026793046100) (lf 140200551866551) (lf 140200551866551)) (node (lf 105785658223678075989245982) (lf 107764488110100) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3227943))) (node (node (node (lf 882795696314450053) (lf 3309935) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 11879620745) (lf 7896161325630509187124) (lf 11879620745) (lf 11879620745)) (node (lf 8634004080183119200394) (lf 792708304429285384) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 61030076604459) (lf 7969786158045244817434) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214731785) (lf 15033171975) (lf 2214731785) (lf 2214731785)) (node (lf 11745452199) (lf 123157785346106) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 8191264170624869285896) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 7453277330577507614758) (lf 2023651) (lf 2023651))) (node (node (lf 101715631349911) (lf 8412670144302153367576) (lf 101715631349911) (lf 101715631349911)) (node (lf 135802505322647) (lf 128658296356966) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426865689) (lf 7969903243938975268876) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293443) (lf 936859785516154954) (lf 3293443) (lf 3293443))) (node (node (lf 123705863938193) (lf 8412526040109193527340) (lf 123705863938193) (lf 123705863938193)) (node (lf 1663171) (lf 9371972927815693402198) (lf 1663171) (lf 1663171)) (node (lf 53332689952801) (lf 972891874627551252) (lf 53332689952801) (lf 53332689952801)) (lf 3506485))) (node (node (node (lf 1269899) (lf 3449251) (lf 1269899) (lf 1269899)) (node (lf 90068884532267569981440010) (lf 8634058110177997701172) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724033677) (lf 7674521149379438624776) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856929895) (lf 8781587012478017601562) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7674638256168252833928) (lf 1144030862041055243) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879686289) (lf 8855473085556978401338) (lf 11879686289) (lf 11879686289)) (node (lf 48933972369429) (lf 936825693675880460) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986798647) (lf 8191264187117543702566) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738740763) (lf 9371954879332323426328) (lf 50031738740763) (lf 50031738740763)) (node (lf 136901614280857) (lf 8412724216084984234060) (lf 136901614280857) (lf 136901614280857)) (node (lf 1008925627905638552) (lf 1071939182068416532) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3293453) (lf 8191264200311683235902) (lf 3293453) (lf 3293453))) (node (node (lf 15235063971) (lf 128654404042796) (lf 15235063971) (lf 15235063971)) (node (lf 125908377247941) (lf 9150621008329054142554) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859683) (lf 6493992586751244533782) (lf 1859683) (lf 1859683)) (lf 3162443)))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 1138821) (lf 1138821)) (node (lf 15369412773) (lf 8855473077860397006892) (lf 15369412773) (lf 15369412773)) (node (lf 663621) (lf 9371981942711529554020) (lf 663621) (lf 663621)) (node (lf 15369781412) (lf 936849887629803542) (lf 15369781412) (lf 15369781412))) (node (node (lf 112711552966797) (lf 954848892238331932) (lf 112711552966797) (lf 112711552966797)) (node (lf 24741897609229) (lf 102266795671606) (lf 24741897609229) (lf 24741897609229)) (node (lf 1827023) (lf 7453232278088559411208) (lf 1827023) (lf 1827023)) (node (lf 131407411994831) (lf 8191210140623480274976) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 30238247673875) (lf 7527082313574408159256) (lf 30238247673875) (lf 30238247673875)) (node (lf 1387137825643986964) (lf 136353669906516) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14967054551) (lf 7010483400919983849484) (lf 14967054551) (lf 14967054551)) (node (lf 2089087) (lf 7969903260431649685546) (lf 2089087) (lf 2089087))) (node (node (lf 18143888187405) (lf 117658213859356) (lf 18143888187405) (lf 18143888187405)) (node (lf 483357) (lf 9150593983432754987092) (lf 483357) (lf 483357)) (node (lf 1826911) (lf 101166210138132) (lf 1826911) (lf 1826911)) (lf 3293467))) (node (node (node (lf 1409392645) (lf 3391845) (lf 1409392645) (lf 1409392645)) (node (lf 12282355879) (lf 119858847760436) (lf 12282355879) (lf 12282355879)) (node (lf 99740291233317385855918090) (lf 5682227753418909384712) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121016421) (lf 7010483408616565243930) (lf 8121016421) (lf 8121016421))) (node (node (lf 1187979) (lf 12214951990) (lf 1187979) (lf 1187979)) (node (lf 4228259887) (lf 9150566945342316298294) (lf 4228259887) (lf 4228259887)) (node (lf 132505178595533) (lf 999900281473581064) (lf 132505178595533) (lf 132505178595533)) (node (lf 7583965233) (lf 7231979450987862016036) (lf 7583965233) (lf 7583965233))) (node (node (lf 1253401) (lf 126454038577176) (lf 1253401) (lf 1253401)) (node (lf 101717107957927) (lf 139652607492186) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106603545) (lf 7674638245168773726220) (lf 48934106603545) (lf 48934106603545)) (node (lf 2089209) (lf 8781623053369664536624) (lf 2089209) (lf 2089209))) (node (node (lf 6375596055) (lf 9150539909450900865052) (lf 6375596055) (lf 6375596055)) (node (lf 139650796044470) (lf 8412697199984778100822) (lf 139650796044470) (lf 139650796044470)) (node (lf 140202833862863) (lf 122058139484180) (lf 140202833862863) (lf 140202833862863)) (lf 3162411))) (node (node (node (lf 1122313) (lf 3441009) (lf 1122313) (lf 1122313)) (node (lf 101166882275492) (lf 8486457135990288580660) (lf 101166882275492) (lf 101166882275492)) (node (lf 1679437) (lf 936823494652624904) (lf 1679437) (lf 1679437)) (node (lf 1630363545428901930) (lf 972878684917268506) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 5436088337) (lf 15301959780) (lf 5436088337) (lf 5436088337)) (node (lf 16040452263) (lf 131953878499386) (lf 16040452263) (lf 16040452263)) (node (lf 6107586627) (lf 8781587002582412951560) (lf 6107586627) (lf 6107586627)) (node (lf 1859763) (lf 855785095410728998) (lf 1859763) (lf 1859763))) (node (node (lf 119309428007063) (lf 9371900836136794882072) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076653869361651925142) (lf 131957099724906) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901657) (lf 693636807732150292) (lf 8120901657) (lf 8120901657)) (node (lf 3514795) (lf 972891881070067792) (lf 3514795) (lf 3514795))) (node (node (lf 123156108116120) (lf 8264961094718503436332) (lf 123156108116120) (lf 123156108116120)) (node (lf 15235375299) (lf 9150639020528540401750) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401457250336) (lf 6493947550754970746902) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3424567))) (node (node (node (lf 42334217707533) (lf 3219847) (lf 42334217707533) (lf 42334217707533)) (node (lf 102815948431523) (lf 8412724202890844700724) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713499443340) (lf 6272586614173472079880) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129856897103) (lf 7453232291282698944544) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1812127763) (lf 1053965465221333003) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026328720) (lf 9372062984415078187066) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1531272257522515988) (lf 6051207673089068548108) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130775) (lf 828759099868315690) (lf 16712130775) (lf 16712130775))) (node (node (lf 85232590957989897410068490) (lf 8855473066865280729112) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228341787) (lf 8855464088253328293964) (lf 4228341787) (lf 4228341787)) (node (lf 1794139) (lf 855768595756695572) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 7674755369545411149892) (lf 3260687) (lf 3260687))) (node (node (lf 12013887651) (lf 7896125292435443646508) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276964839618) (lf 9372063002007264231514) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7181492323) (lf 828753600967917590) (lf 7181492323) (lf 7181492323)) (lf 3375437)))) (node (node (node (node (lf 1204363) (lf 3473755) (lf 1204363) (lf 1204363)) (node (lf 125905692565637) (lf 100067638165556) (lf 125905692565637) (lf 125905692565637)) (node (lf 565257) (lf 9150666049822886068324) (lf 565257) (lf 565257)) (node (lf 1892455) (lf 7453340372176197894166) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980976582794) (lf 11543863340) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390292645) (lf 117659958689846) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750412365) (lf 7010528434717234380808) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773452495) (lf 8781559994178788212768) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 84023517438318590189256710) (lf 8855247886883911794712) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148162724) (lf 125358687682646) (lf 12148162724) (lf 12148162724)) (node (lf 14564384919) (lf 6494001588452941152268) (lf 14564384919) (lf 14564384919)) (node (lf 1720444884563509310) (lf 909828291610361904) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10738704538) (lf 126454307012636) (lf 10738704538) (lf 10738704538)) (node (lf 1564735) (lf 9371972926716181774420) (lf 1564735) (lf 1564735)) (node (lf 69825498701911) (lf 855777391849848852) (lf 69825498701911) (lf 69825498701911)) (lf 3244321))) (node (node (node (lf 4630683653) (lf 3359083) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981531652258) (lf 128654940913716) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129206509478091) (lf 828739306377019400) (lf 129206509478091) (lf 129206509478091)) (node (lf 991335) (lf 828753601236353050) (lf 991335) (lf 991335))) (node (node (lf 1695883) (lf 981886982677020730) (lf 1695883) (lf 1695883)) (node (lf 7449468971) (lf 8855473083357955145782) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353681) (lf 7674701293364533772296) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507191877809) (lf 7969903257133114802212) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 18143619768329) (lf 139648178307096) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802505339063) (lf 131956428636256) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120901719) (lf 882806691430170636) (lf 8120901719) (lf 8120901719)) (node (lf 2040033) (lf 972881985465417790) (lf 2040033) (lf 2040033))) (node (node (lf 53328528777241) (lf 8855446047466539712540) (lf 53328528777241) (lf 53328528777241)) (node (lf 1597507) (lf 8412724221582542372950) (lf 1597507) (lf 1597507)) (node (lf 1008928926708973774) (lf 936853181466918932) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3309867))) (node (node (node (lf 10268844169) (lf 3424627) (lf 10268844169) (lf 10268844169)) (node (lf 101166882259080) (lf 9371900851529957670964) (lf 101166882259080) (lf 101166882259080)) (node (lf 44535388872717) (lf 5903633718300100444168) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411765419) (lf 7453367395972985421850) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11879456909) (lf 16107044875) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672337) (lf 9150539925943575281722) (lf 62125695672337) (lf 62125695672337)) (node (lf 14295916691) (lf 738667307118788620) (lf 14295916691) (lf 14295916691)) (node (lf 8523817079) (lf 972878685722574886) (lf 8523817079) (lf 8523817079))) (node (node (lf 119309428007049) (lf 9371909843336049639448) (lf 119309428007049) (lf 119309428007049)) (node (lf 12416639157) (lf 139654083887216) (lf 12416639157) (lf 12416639157)) (node (lf 136904298930391) (lf 765694402843820052) (lf 136904298930391) (lf 136904298930391)) (node (lf 3211529) (lf 1071975470918910040) (lf 3211529) (lf 3211529))) (node (node (lf 2617548835) (lf 8486340038001930223660) (lf 2617548835) (lf 2617548835)) (node (lf 5704884293) (lf 8412724223781565628506) (lf 5704884293) (lf 5704884293)) (node (lf 15101321425) (lf 8781343815899115896854) (lf 15101321425) (lf 15101321425)) (lf 3211583))) (node (node (node (lf 81000834017446539126980612) (lf 3408255) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129205167055019) (lf 9371954894725486215220) (lf 129205167055019) (lf 129205167055019)) (node (lf 6376005711) (lf 7453178234893030866952) (lf 6376005711) (lf 6376005711)) (node (lf 110621361578709332567834670) (lf 7453277327278972731424) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14161207443) (lf 1144039658134208523) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 125358016593996) (lf 12282405043) (lf 12282405043)) (node (lf 118761551708356) (lf 828744804203675660) (lf 118761551708356) (lf 118761551708356)) (node (lf 17114783927) (lf 936849888971980842) (lf 17114783927) (lf 17114783927))) (node (node (lf 120409073868947) (lf 8486276978811053899804) (lf 120409073868947) (lf 120409073868947)) (node (lf 11584834533905444192282) (lf 9150666036628746534988) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1558297154224275482) (lf 101165807435796) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195157) (lf 8191327254005001420868) (lf 3195157) (lf 3195157))) (node (node (lf 55528894341157) (lf 9150503889449974857772) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172895966150788) (lf 8634112177562782056544) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789635) (lf 6494019608349008805910) (lf 15369789635) (lf 15369789635)) (lf 3490125))))) (node (node (node (node (node (lf 548869) (lf 3424597) (lf 548869) (lf 548869)) (node (lf 15369281699) (lf 8412697176895033917484) (lf 15369281699) (lf 15369281699)) (node (lf 15503909071) (lf 9150639026026098540640) (lf 15503909071) (lf 15503909071)) (node (lf 15772442819) (lf 7231916392896497319958) (lf 15772442819) (lf 15772442819))) (node (node (lf 112709673787525) (lf 810731505138958360) (lf 112709673787525) (lf 112709673787525)) (node (lf 8633913990596238000266) (lf 9150620987438333214772) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027448523) (lf 7674566185375712411656) (lf 14027448523) (lf 14027448523)) (node (lf 132507192090855) (lf 936849888300892192) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 46731190542357) (lf 8486204919017992585240) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388643) (lf 117661971955796) (lf 12282388643) (lf 12282388643)) (node (lf 1761367) (lf 6493947545257412608012) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 7453340383171314171946) (lf 2039929) (lf 2039929))) (node (node (lf 981886983751221386) (lf 9150395794262824747036) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 104466155454634) (lf 8634040113371674230868) (lf 104466155454634) (lf 104466155454634)) (node (lf 122610245001371) (lf 999887084514967572) (lf 122610245001371) (lf 122610245001371)) (lf 3277079))) (node (node (node (lf 1597603) (lf 3342687) (lf 1597603) (lf 1597603)) (node (lf 10846928735012479320070) (lf 102266661453876) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1477229061658411016) (lf 9372026979807314968678) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 15504007335) (lf 7969903249436533407766) (lf 15504007335) (lf 15504007335))) (node (node (lf 253963) (lf 918833289358835764) (lf 253963) (lf 253963)) (node (lf 96768634470564) (lf 128655075131446) (lf 96768634470564) (lf 96768634470564)) (node (lf 6510223437) (lf 7453277314084833198088) (lf 6510223437) (lf 6510223437)) (node (lf 9372026984762365821102) (lf 828755800930730020) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 118209782161559) (lf 8855274908481676066840) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638307581975) (lf 139652339056726) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068439) (lf 6494019602851450667020) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114718399) (lf 7453340386469849055280) (lf 17114718399) (lf 17114718399))) (node (node (lf 2214846487) (lf 8265060165114212745244) (lf 2214846487) (lf 2214846487)) (node (lf 11732696719070564040734) (lf 8855491114249139077204) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69825364451407) (lf 936845484885409812) (lf 69825364451407) (lf 69825364451407)) (lf 3309861))) (node (node (node (lf 11074117765) (lf 3162479) (lf 11074117765) (lf 11074117765)) (node (lf 11879637129) (lf 8265060178308352278580) (lf 11879637129) (lf 11879637129)) (node (lf 129207314800843) (lf 693629111150739464) (lf 129207314800843) (lf 129207314800843)) (node (lf 1621361844068073572) (lf 7969759136447480545306) (lf 1621361844068073572) (lf 1621361844068073572))) (node (node (lf 2214731789) (lf 14362435670) (lf 2214731789) (lf 2214731789)) (node (lf 11879702695) (lf 116560715481146) (lf 11879702695) (lf 11879702695)) (node (lf 1080987069898670224) (lf 8191237149027105013768) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 811091) (lf 7453250308979743342630) (lf 811091) (lf 811091))) (node (node (lf 48929945329673) (lf 9150503878454858579992) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015642841239) (lf 131956697071716) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287332377) (lf 7453340366678639755276) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195139) (lf 972885284000301124) (lf 3195139) (lf 3195139))) (node (node (lf 10625756950164884619280) (lf 8855473069064303984668) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13624713411) (lf 8634103164865969160278) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 972888576092618772) (lf 1843297) (lf 1843297)) (lf 3375413))) (node (node (node (lf 352267) (lf 3375481) (lf 352267) (lf 352267)) (node (lf 90067113590792198824411146) (lf 9150548929844295155764) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082885) (lf 828744803935240200) (lf 114912724082885) (lf 114912724082885)) (node (lf 129207784521898) (lf 8191264180520473935898) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 11879587985) (lf 17046790270) (lf 11879587985) (lf 11879587985)) (node (lf 11879702701) (lf 8486529196882861523002) (lf 11879702701) (lf 11879702701)) (node (lf 14698569875) (lf 855760899175251980) (lf 14698569875) (lf 14698569875)) (node (lf 8523800663) (lf 8781532975879558823974) (lf 8523800663) (lf 8523800663))) (node (node (lf 972878685320454280) (lf 8412724187497681911832) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 136901614297241) (lf 8855401037858544992332) (lf 136901614297241) (lf 136901614297241)) (node (lf 136903762026649) (lf 936831191234035732) (lf 136903762026649) (lf 136903762026649)) (node (lf 3195149) (lf 8781532989073698357310) (lf 3195149) (lf 3195149))) (node (node (lf 11208532131) (lf 123156845821996) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289283) (lf 9150612001129799385178) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101272225) (lf 8191075027137100775446) (lf 15101272225) (lf 15101272225)) (lf 3547567)))) (node (node (node (node (lf 286739) (lf 3359063) (lf 286739) (lf 286739)) (node (lf 11611185285) (lf 8486529189186280128556) (lf 11611185285) (lf 11611185285)) (node (lf 15436792014) (lf 9372063005305799114848) (lf 15436792014) (lf 15436792014)) (node (lf 1603336999258325028) (lf 855785094336987158) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 95118293049477) (lf 810733704162213916) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288703019) (lf 9150666023434607001652) (lf 3288703019) (lf 3288703019)) (node (lf 1695947) (lf 8781388844198808289288) (lf 1695947) (lf 1695947)) (node (lf 132507192058063) (lf 7453340377673756033056) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 83418980732527781374738436) (lf 94568200896536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 6863008549520194945170) (lf 126458065109076) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12618104422856315822102) (lf 8781343810401557757964) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 136905775325369) (lf 8781505956480817807402) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214830107) (lf 9150422815860589019164) (lf 2214830107) (lf 2214830107)) (node (lf 855786745484361882) (lf 9371927890719907987540) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122060489179290) (lf 909817289648668692) (lf 122060489179290) (lf 122060489179290)) (lf 3195163))) (node (node (node (lf 1409359877) (lf 3490145) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 112162266251316) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979639883) (lf 9372063014101892137072) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781927) (lf 8191291199919214952470) (lf 16577781927) (lf 16577781927))) (node (node (lf 647199) (lf 1026919680415924276) (lf 647199) (lf 647199)) (node (lf 1433647) (lf 9150548930943806783542) (lf 1433647) (lf 1433647)) (node (lf 6510223377) (lf 909828288926007304) (lf 6510223377) (lf 6510223377)) (node (lf 7584211025) (lf 909828290805055524) (lf 7584211025) (lf 7584211025))) (node (node (lf 963870386017198226) (lf 119856968712216) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11437512784544503578662) (lf 128657491050586) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287348821) (lf 8191120057635816423436) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310257855) (lf 7969903263730184568880) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 4228112411) (lf 8412670146501176623132) (lf 4228112411) (lf 4228112411)) (node (lf 140200551866543) (lf 9372026969911710318676) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025195735) (lf 111063023042580) (lf 123710025195735) (lf 123710025195735)) (lf 3260711))) (node (node (node (lf 73735) (lf 3342703) (lf 73735) (lf 73735)) (node (lf 12416491657) (lf 8043735278220454035508) (lf 12416491657) (lf 12416491657)) (node (lf 8634058124478226456714) (lf 101164196724744) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 58830516477995) (lf 882806692369694746) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 3288473609) (lf 15033171979) (lf 3288473609) (lf 3288473609)) (node (lf 12819226795) (lf 125356808634426) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 8781559980984648679432) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 7674638259462424887334) (lf 2023635) (lf 2023635))) (node (node (lf 119307817394327) (lf 8486457120597125791768) (lf 119307817394327) (lf 119307817394327)) (node (lf 135801968320663) (lf 131956831289446) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120967257) (lf 8191264172823892541452) (lf 8120967257) (lf 8120967257)) (node (lf 3318163) (lf 972888582535184458) (lf 3318163) (lf 3318163))) (node (node (lf 123705863905425) (lf 8486313016404165951532) (lf 123705863905425) (lf 123705863905425)) (node (lf 1728707) (lf 8855473100950141190230) (lf 1728707) (lf 1728707)) (node (lf 53332287299617) (lf 999913472794427412) (lf 53332287299617) (lf 53332287299617)) (lf 3522869))) (node (node (node (lf 1400971) (lf 3506553) (lf 1400971) (lf 1400971)) (node (lf 96218878664867) (lf 8855419039062914973748) (lf 96218878664867) (lf 96218878664867)) (node (lf 114362968260804) (lf 7969669054559328321544) (lf 114362968260804) (lf 114362968260804)) (node (lf 69826572574827) (lf 8781623041275036631066) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1204243) (lf 1144031961552699403) (lf 1204243) (lf 1204243)) (node (lf 16174686381) (lf 9150620990736868098106) (lf 16174686381) (lf 16174686381)) (node (lf 46734814781461) (lf 972854491231715340) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 8781559997477323096102) (lf 7986667575) (lf 7986667575))) (node (node (lf 85231410240267290920763402) (lf 8855464059666025971736) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622809) (lf 8855446073854818779212) (lf 16711622809) (lf 16711622809)) (node (lf 1117012018962530456) (lf 720660604922314772) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3162383) (lf 7969930293024530235454) (lf 3162383) (lf 3162383))) (node (node (lf 11476983971) (lf 131952938975276) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289221) (lf 9371981937213971415130) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913040483) (lf 7453223278585886048278) (lf 6913040483) (lf 6913040483)) (lf 3195211)))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (node (lf 15369281669) (lf 9150620983040286703660) (lf 15369281669) (lf 15369281669)) (node (lf 5436383241) (lf 8855491123045232099428) (lf 5436383241) (lf 5436383241)) (node (lf 125909249589412) (lf 972878684648833046) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 6346382602072256233604) (lf 1026906486276390940) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3020251149) (lf 8633913996089433210934) (lf 3020251149) (lf 3020251149)) (node (lf 1958095) (lf 7674593206973476683784) (lf 1958095) (lf 1958095)) (node (lf 131407411994799) (lf 7674755349754201849888) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 30238650343447) (lf 7896017195049270280216) (lf 30238650343447) (lf 30238650343447)) (node (lf 101716973740197) (lf 139652204838996) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653084887) (lf 7453205258689818394636) (lf 135804653084887) (lf 135804653084887)) (node (lf 69826438225983) (lf 8191264189316566958122) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214830101) (lf 119857237147676) (lf 2214830101) (lf 2214830101)) (node (lf 434221) (lf 9371954912317672259668) (lf 434221) (lf 434221)) (node (lf 53332690034775) (lf 909818389160312852) (lf 53332690034775) (lf 53332690034775)) (lf 3326235))) (node (node (node (lf 2483134469) (lf 3424613) (lf 2483134469) (lf 2483134469)) (node (lf 15503581351) (lf 123157382692916) (lf 15503581351) (lf 15503581351)) (node (lf 99740291233317385788735498) (lf 6124949611188743929864) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 843877) (lf 7453205266386399789082) (lf 843877) (lf 843877))) (node (node (lf 1433745) (lf 12482723847) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 9371927874227233570870) (lf 7449485359) (lf 7449485359)) (node (lf 132506252353741) (lf 1071957875511640072) (lf 132506252353741) (lf 132506252353741)) (node (lf 1657386792661942320) (lf 7453340379872779288612) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 18143619768341) (lf 128653061865496) (lf 18143619768341) (lf 18143619768341)) (node (lf 101717107957911) (lf 125359358771296) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288983) (lf 7969786150348663422988) (lf 6510288983) (lf 6510288983)) (node (lf 2089201) (lf 882809992917844030) (lf 2089201) (lf 2089201))) (node (node (lf 6375858207) (lf 9371900838335818137628) (lf 6375858207) (lf 6375858207)) (node (lf 139650796044462) (lf 8486484176279750525014) (lf 139650796044462) (lf 139650796044462)) (node (lf 122610245099727) (lf 130854232637460) (lf 122610245099727) (lf 122610245099727)) (lf 3195179))) (node (node (node (lf 9739988966106397196292) (lf 3482023) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96768164659336) (lf 8634031088580233429044) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535388921925) (lf 972852292208459784) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630361895557480490) (lf 1071957876719599642) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5436219409) (lf 15436177510) (lf 5436219409) (lf 5436219409)) (node (lf 16040583343) (lf 136351925076026) (lf 16040583343) (lf 16040583343)) (node (lf 14430150867) (lf 675616911396077580) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 882806693175001126) (lf 1728691) (lf 1728691))) (node (node (lf 101715631349897) (lf 8043744270026546003992) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076626847213796245654) (lf 136355146301546) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509781) (lf 720658405899026452) (lf 123709622509781) (lf 123709622509781)) (node (lf 3547567) (lf 999913478834339920) (lf 3547567) (lf 3547567))) (node (node (lf 123156108116112) (lf 8412535047308448284716) (lf 123156108116112) (lf 123156108116112)) (node (lf 1613893) (lf 9150666042126304673878) (lf 1613893) (lf 1613893)) (node (lf 1585320401054597152) (lf 828747003898052630) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3522871))) (node (node (node (lf 42334217674757) (lf 3416479) (lf 42334217674757) (lf 42334217674757)) (node (lf 129204227498147) (lf 8634085131775761973300) (lf 129204227498147) (lf 129204227498147)) (node (lf 114362968211596) (lf 6493947543058389352456) (lf 114362968211596) (lf 114362968211596)) (node (lf 69826572574799) (lf 7010528447911373914144) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5570256915) (lf 1080987063388209163) (lf 5570256915) (lf 5570256915)) (node (lf 1466419) (lf 116561923440716) (lf 1466419) (lf 1466419)) (node (lf 1531270608053633044) (lf 6124994649384040972300) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130743) (lf 7453277332776530870314) (lf 16712130743) (lf 16712130743))) (node (node (lf 102814874558611) (lf 9150638986443679940632) (lf 102814874558611) (lf 102814874558611)) (node (lf 3959775259) (lf 9150611993433217990732) (lf 3959775259) (lf 3959775259)) (node (lf 52232909905947) (lf 909811792090447892) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293455) (lf 7969903274725300846660) (lf 3293455) (lf 3293455))) (node (node (lf 15235113123) (lf 8043699245025388494892) (lf 15235113123) (lf 15235113123)) (node (lf 954875284410613892) (lf 8855464099248444571744) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6913024067) (lf 7453232285785140805654) (lf 6913024067) (lf 6913024067)) (lf 3391821)))) (node (node (node (node (lf 1335435) (lf 3490139) (lf 1335435) (lf 1335435)) (node (lf 125906229436549) (lf 7822239241346715402292) (lf 125906229436549) (lf 125906229436549)) (node (lf 729169) (lf 9372026978707803340900) (lf 729169) (lf 729169)) (node (lf 7449927719) (lf 7674701301061115166742) (lf 7449927719) (lf 7449927719))) (node (node (lf 139275) (lf 1026915282369413164) (lf 139275) (lf 139275)) (node (lf 97318390292621) (lf 119858981978166) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843434573) (lf 7453250292487068925960) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203773452463) (lf 8191291205416773091360) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 84023517546408279848181766) (lf 9150395792063801491480) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12349513892) (lf 126458199326806) (lf 12349513892) (lf 12349513892)) (node (lf 14967038163) (lf 828753600296828940) (lf 14967038163) (lf 14967038163)) (node (lf 1720444884026638398) (lf 936849889374634032) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 87971467575436) (lf 128653330300956) (lf 87971467575436) (lf 87971467575436)) (node (lf 34638576148511) (lf 8634112170965712289876) (lf 34638576148511) (lf 34638576148511)) (node (lf 69825498701903) (lf 909820588183601172) (lf 69825498701903) (lf 69825498701903)) (lf 3277089))) (node (node (node (lf 4630814725) (lf 3391851) (lf 4630814725) (lf 4630814725)) (node (lf 11879637157) (lf 131953475846196) (lf 11879637157) (lf 11879637157)) (node (lf 120410282221763) (lf 7453115184498247565320) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121098341) (lf 7453232287984164061210) (lf 8121098341) (lf 8121098341))) (node (node (lf 1695919) (lf 1026922978950807610) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 9371999931821271629878) (lf 4228243495) (lf 4228243495)) (node (lf 1080987069898670284) (lf 7969849198544423469064) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16174948529) (lf 8191264186018032074788) (lf 16174948529) (lf 16174948529))) (node (node (lf 48930482233367) (lf 7822338305145354944536) (lf 48930482233367) (lf 48930482233367)) (node (lf 101717107859607) (lf 136354475212896) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401625) (lf 909828289194442764) (lf 5973401625) (lf 5973401625)) (node (lf 1974497) (lf 999903583229689918) (lf 1974497) (lf 1974497))) (node (node (lf 53328528744465) (lf 9150593952646429409308) (lf 53328528744465) (lf 53328528744465)) (node (lf 5033730115) (lf 8486511197877514797142) (lf 5033730115) (lf 5033730115)) (node (lf 1144037465621479638) (lf 972881979022753812) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3178801))) (node (node (node (lf 83572548509828) (lf 3473779) (lf 83572548509828) (lf 83572548509828)) (node (lf 1400875) (lf 8043744285419708792884) (lf 1400875) (lf 1400875)) (node (lf 1495239061920104516) (lf 6051207670890045292552) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 129207851638955) (lf 7674728324857902694426) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14026940557) (lf 16107266160) (lf 14026940557) (lf 14026940557)) (node (lf 1369121227842879504) (lf 8412679170193105797178) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698602707) (lf 747674506507747340) (lf 14698602707) (lf 14698602707)) (node (lf 8121147495) (lf 999900283486847014) (lf 8121147495) (lf 8121147495))) (node (node (lf 828750302635278472) (lf 8265123213309972791320) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 101717107974297) (lf 139654620758136) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622509721) (lf 792716001010696212) (lf 123709622509721) (lf 123709622509721)) (node (lf 3227913) (lf 1071978769453793374) (lf 3227913) (lf 3227913))) (node (node (lf 2885984291) (lf 112161729380396) (lf 2885984291) (lf 2885984291)) (node (lf 6778626117) (lf 8486511200076538052698) (lf 6778626117) (lf 6778626117)) (node (lf 123710025113761) (lf 828750302432985110) (lf 123710025113761) (lf 123710025113761)) (lf 3244351))) (node (node (node (lf 81000834017453136398098442) (lf 3441023) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 129205167022243) (lf 8486529193584326639668) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449747535) (lf 7674539163777948139528) (lf 7449747535) (lf 7449747535)) (node (lf 110620845065368920025317422) (lf 7674638256163890004000) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013756563) (lf 1144046255204073483) (lf 12013756563) (lf 12013756563)) (node (lf 12550840499) (lf 128656551526476) (lf 12550840499) (lf 12550840499)) (node (lf 14497259730) (lf 7453160222693544607756) (lf 14497259730) (lf 14497259730)) (node (lf 16577781975) (lf 972878685991010346) (lf 16577781975) (lf 16577781975))) (node (node (lf 837755303000948874) (lf 98966515908636) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 105015911276715) (lf 9372026965513663807564) (lf 105015911276715) (lf 105015911276715)) (node (lf 1558297154224209946) (lf 855771894291628052) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227925) (lf 7969930299621600002122) (lf 3227925) (lf 3227925))) (node (node (lf 10773132750418740527108) (lf 9150539918246993887276) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026937276964839556) (lf 8855473106447699329120) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15369789603) (lf 7010528442413815775254) (lf 15369789603) (lf 15369789603)) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p36181 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x431631982e0a147004c86287b08e8b034c03490a30b9e1d143b7514d81e204dc08d514b804a0ff28a4c025002e0fea8a3c1230205417682e826c9f6301147d8503f81661acc81f5145826a017a8a1c053045145061c9898ca27f038402f513d81ae11f4059513b849e0a9a3bac775016544e60a8805ea14711ec851513782ae017a89ac55f00bd43b602990eca26703ac898c489018144be075912d89160302895c1dd044d44a617580c0a24f04e402b512583120742891c36306a5448614582dea23f001402b5071a0e202ca88ec2b92085446e07591188fdf21d43f7511980de0b14060444f80e2113a88bc2f10181445638b85aca22706344425073816641cc08e445380e2114a888c2c7018144360d780652219443e1939056a21b03d419390a4a21709b4007816ea21300b403e5107a1521ee2882c4bb0181431e027803103be431c13647798ef202ca881c71707514406027813d0239435609e90d4a1ff1dbc059503fa07e0b92822d045045143be87780b290b721dc42d86caa1eb013c87a50fd86f20e8a87dd0a90f8543e61e28408a1ef14bc0e150f58062015a879c13d019a0acc82b50f1809e41b282bc04f210220943d88227001e001482b5081809e1d8c3c49080a0e341c411650ef8eea1f8642587e0a1db03d40d6806706f20c9c0b790db21d741d43c850e9904a1ef2831c06f20c5439e05f84c6a1cb146409650e1835e019487050e383d20aa2870c3a302de1f8c4128794a1bf1dc4059505f86f202cc82f816ea15742ac0e050dda1521da286dc0f50235436626985970af9435e16483b684cf019c13347d990ee1f6286ac04f019a069c0e0811b21a741d43ce50d190961eea867c269219b01e4865c7bd104a1db2864c06b01ba0a8c84a47518ea22002863c7bd00264316412874ca05f133c2a6902e8eab1d5440550c390fa206643b881890d721b443550c18eee02ca85fc8151062220a402c87710093fa63da8fe905bd42f60f09091a122410a85dc6e70b3a1c7243cc87b10f240a285cc48d018142de24c85c0a16b036484350b3867604aa858c15701c2074282ec0b320ba1eda857c8730f6942b643287aca1571e74854c8650ebd426e029909a838b171c0e250a7827a0702852c051016641cc09050a381ae02ca850caed07222a1284fc0e90bca076284ec7b720f60b8284dc02f00ad1d9e43a8766a083410417050998ede1ed4059816d04d9425e06f9095808e025a849c06700a60784841909184d2423e3d5908d90ea1eda838d0710f59422e0299082a113032414c82e0a10f01ac02080968ea302cc3a887788ee71dcc05950858f52420e0f08228a103015c001811aa0ff01e416f907d8ece41ee43a87c0a0f301c483bc48701811f163e280b2a0eb21943c250738f0a41c643287728f8b1dd47f2811a8e9f1d3c3e2506f90e61e02836c057207b02cc81e875aa0d7212c3c94feb9fd60b7a829d0530f5141a60d6811aa0cf21cc3d4506590ea1e3a831c1e905114186059905f8f1e417643a87708e8b1d1482dc7990385060e0368182a0b31e1c42587aea0af046c02b90558f02414e439875aa0a31e6c827c8750ef93e7e7cf886710f62162826c0412097052c02f4fdb80e23f6a824c74f0f61411e43e883f90ee20fa822c7b101661d3c3bb418780da061a821c1e1044d061e07c8186a08302cc81fc7bf207b21cc3b7503b816e0eea81cc0d900bd40de24d846ea06b01b40c347d78a5612547dd47578eae1f5a819c1f103e61b62818c4ad0ba140be27a902d90161c243aac75510dd1d663ac8878a057049c1ab50298dba1c723e4c8770f911d663ac88670e11409e375850aa04b0bf418d5023817e170a810c6dd0e11407e0f68028a03b201c27a501b89ae156427f50198dd21c723e8c87b0fa1405e17f836d86da0c6a80ac5d12027201443b882aa02307240ce500f89ae156c27f500d85fe0c6a42ec85d0d95201e4368806a0170404804c0ff0db1205e40187d590f6205a3a9c7530faa0cc2803c50b200b200c407c87b101d1f2e43687caa0071bbc29d81190a19400616782809fff0b341414ffd87da11ba428c87910f62142264c5d110d621b441644bf897e02e42644ffb8a623fe626684f29fef005c01283f683d707ac0f4838c9feb0e241c6806f03d20b3c1414ff1892a3fc27f9c5250a3e040a7e1c3cd1f853fc628a85bc9fdf01c424783cd08a53fb61708feb8f523fa643987be8fb721cc3ed4fe788161bfc2044fe590961e1a7f1c2ff06313f8605e802883db07ac0f686d89fbf1bfc247840a9fbb123c2044fdb8922114a7e6c0e91f993f66070814b03a13f5e24c80c09fab1b34369852a9fa7122c2de4fd18de61c4a7e7c0e11f9b056402f4fcb8bbe3f2624584c69f8f039c17a4fc585961aa27e1c071091e112a7e0c2150c353efe29586ff1f793ebe03883c71f5d3ef62448fbb878a102a7dcc489098d3ede2ef8fb5891617027d9c48908153ec6072805e9f5f119c243844a9f5b12242044fab843e082c0144fa98dc6154c3844fa783de0a0241ac87710693e9621685809f4718b47c84fa1820206727cfc5f10d953e7638d88671f3721ec43c4f99820206027cbc6e30e113e561cd89ee9f27136c26e80289f2307bc166823c9f1f165c7c6c4d30af53e2e29e854f16353e265928537167d3e1e25484ad16e1) (ReplayFast.packedGroup 6 0x3f4e19381e100ce014c15a8fd31a1a0a448484fd3864e07840338053056a0de47f84e29856a3b1c71f8df71a42019c0d7837901ea0a4413587bd104a1e548b1816e8f0f036402082290f26390c7009145064e19dc3c3884b0f5e0ad477d8053049e44ac7544793856a1e4c6ec832703c2019c02990430f5a21943dc8269051a38ec1278e508f27078403382b506f209b43dc87bd10ca20943d6879506f206bc02982b520864554193917101b244ec8434677835e014c19390da8453010406c8ec71c7e37dc0338379035e08a406b80d31dd239d47e68eeb0f26451433b47939bee03d41bc806701b20ad41368e2903be062475290e1049e455233bc0f500a21ee43de8865104a1e143ca811d02ea141c28485751dda168e2ef8fd2845308a409a82e287b33a94195c24f1db10b8e0209038845337dc07a8051035e3b1c1bc806701b20ad41148189210e38a414587b90f6e1ef44328875104a1e143b887c10fba1e5486d811d016605d419584d30b4615ec40f883111060b8c1d286770e3108a66fb80f500a206bc1bc8067056a05bc3c8879310ca212c3c287bb21b609b48aa81df03a7093c752418f87b2063c7718f271cb23c1c65d8e1d212a074c1148dba8f0301941bbc75b10e61e341bb816e845303d40d680cf03c201941598053005e426c3ad88730e861e0484c8013023a11e41de85072109074e06781e10566074c7478229031636ea842c053217a10443ad861d10e6421285ec057006643e47b044a1a27a17343b788730f32071a114c13d01ea06b4032805302e21e443c7886510ea1d7c3d687710f36015c11480b3038600cc30e84a122c9074e0e99095827236ea710c5e503a9074e07a81ad019e078403282b303a609a43dc88650ebe426c6dd45a7804a102a0e9c0db019e0194035828b051a3adc6dd80472136025c3ad818910e61e340b841c580ca45620c7c3d9038a3b347638c951c7e37dc0338379035e03d42d3817502de074c0c78e7483a706242ba80cf009e019c15a80db1c521ee43db886510ea1e143b887dd1c4202cc776847903a6047428385c50e2a0e92710c7b710ea1dc43dc88650f0a033c02782b51c4204d485e4e2980ce01ac136826b03be0a2c84a8ea49c431ee43db886510ea1e143b8916d0239169e067837900ce0ad43c8879310ca212c3af87bb04da001402791271b2d0ea607a81af019e013c1bc8067056a38840ba816f03120ea477685a7027a39d406d81d28b4f06bc067804f06f20ad486d878110e61d6c0278067210220943de911f04d9074e09a814103a63baa1d4ce29214a04842d3878922ba0ea2714c5a50b4643bc1d44e21809e1e44432878521b604e46cb41c587b201ac02982bf22de0c9c6ec8e0918d6380403281af019e0de40f0826d0f721edc3de886510ea20943af87ad0ee21e6c3e087dd0f2a08a4059861d08f245cc2ba8e211c5245dc6f082e5074a0b7c35686770e2a0a2c1468e2b1bde1aa402380b7012e17040c481c4a2ef033c0d780db22e2074409a909b1ac945c6032818922e205ba710d13d1c4a3ef420e8e20a2eb1794263517380ca05d48b8c0f31ac945be15f916f18fa39246ec80cf0366415c09c8d76a2df0afc029806522de06bc15f8ef71c02327c067908fa0ae1f8e09c8d9e83a7176c0e943d987b21f8c8478ecd1d8e325471f8d21056a019c1bc80cf005a0a4413587bd104a1db403c91638322365a85ec0cf009e0ad4059913d0b463ba408e814103aa1794775508f864e458c6ec47e387b242f41ec908f00ca06bc3f18ecd1d8e32546fb8d21056a0de402780cf01ea00b4148826b0f721edc3de886510ea20943c287dd0eda436c09083a900f204d409e81410b4a062473a8eeb1dda176c0ea47e3835e019402982bf0fc6329c77b8e091a660de40f080f5018a00b413687b90f6e219443a87490f0a1eb43b88013024208bc05983bd0a0e187423c84108fc70afc02980650fc645be1bc81e11fe309b43dc88650f5a410a3f1c2bf035e15d47008c9f21e6033c73c905702823c543f185db1fe11f8e06787e31e2d459e07484c68fc703d415f8053035e01948b383a70fbe1f8c43288250f0a1ddc090916d8b4602ca8b3c2bf0b4e169488643d99dc63c9c72c8f07197638746a38053056601940f080cf035a03d4016829104d2424c3dc87b70f7a18744328875104a1d243b887c10eda004c05982e100fa0f6425191659ec23ef47b4508fa2ce423c85ece3f1c9234347218053057e018c14890bca11f459c03281af22ca06bc03282bf211e3bdc704837903c203d48acc17522af4344136508f857e06bc032915722da033c8ac908f01ea43cc82b8e79026a050478a85db03aa07640c480b902e245ac3c7871510ea1f741d3516d993e0de41c58a94a2d717042e1916989be1642847c2bf00a601947008cff06f2410c148908f04d5459e8b38e3f064e37628b3c065035e458c8b2cecd1d8e37dc69082b506f203d4148817504d643468688792a2c7019415f83271c1231ac7008cff019e0de40f0829122c33fa4136515f81d2130a8aec8250fc5456615f8053035e43f48ac9042a2b70afc0d7837920860ea48acc7ad10ca1f7a8abc58f153d455676c83271c25454e0d990569403167450047f38fca1fca8a8c8730f193fae82182631fd5453e43288750f4a1eb43e082010452)) (q (ReplayFast.packedGroup 6 0x5fa0c2c06d03091ef61e68fdc8f6301147e743778d621ad47778ee906eb0b5c85c418f831e0dd47718f271cb23c1c159806503c20ddc74780d30f62351c148818d04d21ef4412876d00f200b401b903919751ec679383771d1e39643d88cbb12c336ec3dac1a5212d1ec617181511e711df67f88f3886ef3c1c0f08e5900ca3c9c1598dbb06ee351c0648291006a0644867437786ee053479c43779b7639643af8cbb005e3c9c06780f31e0e078403282b300a604ac0988023002e03f407d9121031216441bb80af03623db428c85271ed61b640a3909b0eb61d7443988750f6a42643be826912c20434145828d0bf60c441108eb686ef0ddc0a3851d1ed50dde06780f300ca0ddc84d475f81b641321bac18f0f621d7c1ba8e491d9a3bdc6998065035e0afc1bc81e104da1ef44128795212a3c743b891768f6f05240e14771829a04aa1bac2b506ea1dc471f8d0d1c8638dc031829103c244ea3b8c1af0ee21edc8b88c9e9fd342ac02b47b780ca0ad41bc81e1210609b43db88750f823604675829121dd1dc603282b51d8e325473a8d2106f2033c0c6802d0522410a1bac7711c8634ac3ee8c9f1b3e04c43c681911d8e327c06781af00ca03cc1ba4771856a019c3b88e3f18fa34340f080cf05221eb67f482688ee3019c15a81af06f21dbc0f0826d0f7221943b8812b026a05348b74771856a019c1bc81e104da1edc43a87710f7221943d68053035e009407790bd22f2033c8b0517998a6064461f476f80ce34846cb829101e6064413590d102dd1d7e0c7875f1c923b3477b8065035e0de415f81e104da1ef441287951e3a1dbc8bbce7d1b4a449603280f3031605ba3b7c14d025603bc892475f8f62063c3af8e431d8e327c0d7876f22e339e484b8d9ea2af181c0145097819e050c0c590ab21351dbe3b787dd829a3bea3b7cec70ede44823c6c1470a3a3c523b7c12b1b3e062407781310a3a3c540a380cf035e01941bad09b0eb621cc3c6837502dd1d7e3d8818f22ae1d7c8b880b32106314c6d78155084a371a3afd1710fba02ce63e8e371aee06a406781e100a6019c15a806b0286426c3ad875f10e621943b787b50f3a1f0c0598269038e0704172828b051a12940c48e3b212e398a3eec7dd21070ad403381e106f209b43db88750ee21ee443287ad0e9206bc02980f3217a062c64280cf005e02cc841801308f245ce30e9087877a102a3eec2b500ce07841bc826d0f6e21d43ee87c10ee21ee443287ad035e014c62980cf0166420c17283a508f2187435686750e2a372c35480b7210e04aa8b8c2b5192a38fc73a80cf035e0de46cb91658286062c3c781c0a2af019c15a87b1031e455c0f09165026a05348b788650f7209b41bc8e50a2df1d7c6578daf22db033c84d516583c20ad409580ef224a036c0ec85e918fa108c7315161a10602cc30e84790815449606d91252179455e3d8818f192a38fc8ab9159829a3b628abc379035e036c095813101de365c8a7c02f019e013c03381d1031205bc3c888650ebe015c0a3851d1dd5448606d81d0a10f03bc00b837900ce0ad4035826d217a1edc0c48875012e1f0489047b1831e1ec47248ecd1dee01940d78379057e078413687bd104a1e548438d33212a438473e80c7031a44ac14a8ead049e3c72870c14b0255425603280ef02de06446d25087a1c23c723d8c18f056a425484387b1227a3bec6958d9f006a39e4721818d01a6019483f8299228b093c754513da1c23bea89bc0530f72453c3db5087856a019c0f087b1210e44dc6868e37052244ee13487b710ea1f04877513783c20ad489b8d3f1d0a0324148818d2255449e893818d031633aa89bc1e1226e0a441469139849e346a89bc2b500ce0de413687b710ea1f048778d170192449c895c06706f209b43de88250eda42f40018078a1df0ad487751279a2e06446c05087a10e447e8708e50a10f078403382b506f209b484390bd01e643846d750fd8b323d42843c0d90312421c14590e121f9442e742818b1b5d43f63db88750f820ad474290ef81a60b7a870c04101b244e286dc2690f7a20943b6912500f14336148828d1a3542f603381af06f2455c0b750959d8e38fc3d88e75210b034c1bc82b5210a3b62848c5cd1dd91e3e033879f0f36212c43a87bb0f1e442a842c067049e3a940ef828d22c141ee83d87b68f63052c09580170f61410e866826a8f63052c89f418f831e1ec47718f271cb23c1c70e82b300ca07847e98e8f01a6410c6a38291031a09a43de88250eda01e401b9038a0873ce472c8fd30f0b3a3c07a81ad00ca3fc402080d901a645143c24ff1851a093c75b478583c20acc029826921261ee43db861d10ca21d43c28771023a02cc2838479081d3f4e7e98d471fe240e675b824f1e713fc6159806503c20a4413487bd104a1db4064803700f206446dd4fd39e7238a602080e1226d1ec63d88e491d9a3bdc7048065035e0de415f81e1064e09b43db88750fba43f23d8c2b50f0e38a47e98e431c0234ac03281af01ea0c9c3bb87a99d52093c77d47778192014c0ee8299006e089c3d887a9104a21cc3bb874d0eda1e243df80b3002601f409082e1077a127c2838fad1e253f4e15a806703c23f4c6ec8cff06f209b43dc87b710ca21d43d287ad0f82384c14880c903c2014c1278def006e420c17086330401) (q (ReplayFast.packedGroup 6 0x3b6409a81a502a205746fb8d971dd603d40c581d301a60ac414681df007609a43dc87bb0efe41d43cf810f21ee0472195c067051a077c3d6418f8166063c1954f6b821e14c408e475f86420cec6fb813920850cae69080c905221d7c7528d97032200d403c876921520cac64a8057026a04e40a38ed91bee3bac793c33b0a3a04c2776d05500ad1d7e0648291056200dc0ef82690f7243a43d2876d03fe0e6403c418f8ebe02cc0c78ed89ccf0f2c1e486d8831f0c8419d8df71b2e063c64a80cf027200bc3c9c05720aa410a3afc75f1db11e16772846d1dd11dbe16b872707711d7e3af8c95019e02cc6cb80db01e600bc3c28135029a056c02b8df71dd61d6c0d6876f20de062408e81d70a121784776478581b607440ec81890ede37dc3c0d0b301f60e343bbc73907691dbe01780f3035a04e43c080568ebf02cc6cb818f1db10dde272859084531e943dc418f81b601ac1588157049e3a9414681df00760ddc13487b9211a1e943e0820105c2183406b8ee51f623ba2059c18f045202cc7248ef71e4e078415d837906421d7a1acc1910f0902ce05982290ede0d643bb8efa8efb20bc2e847779cf2390c3bb8793193d1dde6958e791c8606348a282b3019200dc14c8fde8edf063c11483591c8602cc695876f06421ddc3be8c9e8fbb03a426047a9a07a45b23bec77d005a0324159829b1fbd1df60c88d9e8eef1ea406482b3006e077414c82270f561d9c03c81891fb11dbe78383511c020c8403281af01ea1dbc64f80c90566423a3b7c2b3049e1ddc75443598452078415980b3031e0c841ac8d0d052209a43dc90ad20d10d660f082b306b209b413483790522351a059c229031e0c84059876e875304f482140b3875208a40c780b31c86327c3be8e790f27420c6cf477d819e0acc3be87dd0566033c3be80db1e0e06bc03280530642367c079879303ba3aa489081891cce051c78a8f6d1ed63e2a7b6c04701b6033c7b58779100218ec820828b0136076422a85e90b8e12c47894f6b83b2176c2f28f1708fa3c4a733c02f01e63c1c0d7916d0eb61d748a8904f02de39961c8810c92c317a426347939b3e00bc06782b300a6089c3d590490ec6430423c8793028e1d1c78a83bd1cc91e4e8b68d9e8efb3c1c0d78321211e3802059c2290752063c3be80b3197639644b08e8e81670784159832120d21eac846826d06f202ca3bec1e100ce0acc029832101b61df465d8e59019e41a43d59049215a1d8c6dd80f3005e45b43a381350272051c70e8f6b1cce1dcc0d887931ed9399e1de84791ccb1474204477d8642036c0f080670566014c83487ab209242b4846876304da0de463e80cf1aee45b409a81471cca1df43b981b71cce1e4e2ed81d88efb036c0ec85e90bb6398c23e8e66875308a40c783210ede08a40c7832107521df489e47878082017a3bec77d223d1e1607988768efb078415990690f564234136826906f21df21d4c2290752063c3c383511c3a3c1c3c28e58875308a40c7832107521dbe7938e491dee0aec1bc81e10ebf09b41acc7b9215a089a1a8c3510da20d621d4c04101b20ea4783904b0f0d0ea63af82290f263f4c72c42299c7e3b8c7638ecd06f20aec0d7876f1c7e3b8c76382bb06f23b340c783210452325406783a91cea41c46cb43a99c7e0ea46fb91591b2e448471f80f301b60ea46fb80cf009e06bc15d837900ca06240b79065229e437c096847920ff009420442299c7e3b8c7638ecd01b208a48428041209639d2250c0d7094141c60d291649fd7014c7f547ad85621eb2822c2bb22553f7e031907e9f2b014c8224f8b80a641c27c4c067218d21ee7ef852a90ef0aec85e487580a6456a439c2b505c921b6242911490cb0afc88648639f163e22430c1a72299217e0d3910090bb069c879485780c64422427c2b92125015e027805682df01940b7422780a6089a03ec06300f90206031808084d3019c134417180ca05c20bac06502e901e60318078886701a4219422b80a608aa117c053045d08b6029822c82430144090411d80a2047208fc051023d046e028811a886301a4218443580d210d203dc06300f501fe031807e909b12ac22f426d80ce09b221bc069086d09ae033826a82e701940b9484b9f2a2682423c86d10b9204e4368812906f21b441b47f790ee1fda3a4c8650e911e9643287a48eff21943bf483190e643fa3a1c8730e851fb643988468fcf21cc3f647cf8fce1f3a417c831105d207e418881e902b20c440a480b9062202a3fec8310ff90f0e42b83c29087215c42147fb90ae1fea3a6c87b0e9920f643d883c8fcb1f94427483b8fca20ea413c7e5104d20063f28800904b209442647a7904a1e9a411c84b10451e7e425879e8e8f21d43a347a390ea1e8a365c8630d95216643086ca8fd3217c365474d90b21b2a1e1c7e90785004e3a680128e971d2c00947498e92004a3a3c74700251d0e3a180129fd303340278fe8a107013c0d280cf028600bc0c58fe8a0d3014c88e504381ea01448345001834a44927ffc06f1ffd3fc603790009fbb03947dc4fcb81d23f2a225c0710895026e035809a889b01c4226445180e21142144c06f05110a060378280850701bc141428580de0a127d3c06f1f4d0a1e0378286813301ac04c409780d6025a04ec06b01393e660368f98830301b40c0417f80da) (ReplayFast.packedGroup 6 0x78483390af229f089c136832103a54536067916d00ae00b4675503d852200b481e4e71884a108c6a685e51a951eb606787ac9bc31f041bb818f1bc204d47388135019e078402982b100ce05340ad9107052233ac67f80f3005e45b40d691458eb644f6418906f20ce1d0c23c811d21160ef489e510783c20ac442782690c3a1ee485491449bc31f046f050db819e0ac40338291005a436a738c1e1056234fc6d7829122da441c1344de1834207423e0c37701661f047388de11b013a662ba818902e1378609a8139028e37847428f271d3143fe1b990d182de43441364e9d86e605ba738c7c106ee44047388047019e063c0f080530562019c0598d8101e645b4017875b0eba419c857904f044e09a41368321051639941b9818902d6025c41880b701be0eec74b847f08fa3a743988e9a8f830ddc0c780b30f8243fc09a80db1b5e051c7a785e703b144760f68220a1ff04d406d81d90f0243fc09c81470bce389a87fcd650282179c6e34dc9892e3eea3e0d0ff1b921f0402380db03c20ac46d780f322da00bc3ad875d215e413c134826d0516025c0c48e649b931f0402380db03c20ac40a6815b1b921eac824908d0ec609a48b6911d0516371c210809b08da37126e4c0db019e078402982b100ce089c84583210c3a45143ad875d215e413c134826d05160dcc04b83b303120b5c6e480f3005e39926e4d15120de35946e581ad01ea20c408e817108fe121428385751b8a168c6e45145a2da44746e384211f7a37123e0d1011d5e440406d80cf00a60ac4033814d21ee1f046c78def03120a2c079916d035a025c3ad8831003641bc8338479023a422c89ec5070c3a104288ec0cf22da015c0198dc0a203033c158828d209543fe06d81e10562076487f875b20ce42bc113826d06420dcc3bb50ff81b607648b690c71b8a179c2108dc6a1ef078415887c1051a363c079916d005e43363ad875d215e413c68dce6504d91f0606781e10562412c1348d8f0f7242a48b64377831e0ac41bb87c11a36345c64282910192447268dc13521ee035c0648c3f1a963ec46a48d3f03c20ac412790cd1a3609a401f87b90f4a183410050f783c20ac487f813501c243dc880913b8086017a88ac731076d440615890cd1a7e445475750f781c20784158824f216243340c4826921d21db402f802b00f233ac8478d1a8f830ddc09a87c105c632123e0c37721ee035c3e08cc901b604d486350f781b602cc1bb818f0f82314c8478c8d008e43dc145809b220232ba895c2d7018211e424c90c103623332880c45501b604d40ec85e919924404635878186761e02880c5c700a60ac403381ad0276332c2ed8ccd08fa20c43ff86b5096143de06d813503c242740ec86b50bd23322847c1e105620a3401d82690f721e9484747c181b604d43c343778f8203241bb8d17187e032469f8fcd834242c21bbc7c101ae0284061818f06ee321474b90f703c20ac4033828d04d21ee4742907500a61e1c0a88d811bc203cc01d811d0e92141c1de8fac86ef035c061818f01663f346649101008e0ddc145809b08da431c6578cc118a605340ad8c6b1996141484c84f106422c44892c76f0cc90dde0c78fcd01ae332405080c303c20ac442782690c3a1ee483a8377195d44862f481d686ef314c07990c7029a056c6358ccb023a141c2848ccd0916168c1bb8410a20307840298c8d051a213c62982b1191a0a3413487b920ea187406b8cc90142019c079803b195e1d241de9101029a31ac08e850709121042880c0c3218f17a40ec4fcd8082035c061910105160a3416e809b1f9a093c86387869f9b01046c78ebb1f9a11b475e8eb90a0a13c45898b110d721992880c0b3031e0784158884f04d21ee4856822706424404127911f8c3e1dbc7a9510183c20ac413487b920ea213c30e80d70142014c0339101029605640ab8daf1c263d347578f4f01e600ec08e85090e92141c7a883bd09161042880c0410186017a3e0c18f0f82440288ed11521ed44060f082b1220243fe61f829104d243a43b68c3f22f243fc629511583263f7a880d101049e34fc14887ad83c2019c3d6510d85ae442624b80c0a2030784033832b0f5a0a4468d50ff806a01e23e0c18f0f8243fc642509d8562427413450ff9b02426c87bce71049e3a1284dc1e105620a3484d8268a12b067485a47c1831e02cc84a87c1195d43ce16b8727076d1f06629828f0f81432e41887750ffe3f94258853702391f0607981e100a60ac4033884f04d21ee484690e920ea42b43e0822705c20c84865814d02b631ac66581ad023a43042848675199a333c867c73105ae0ee2865c1e1056209a43dc90ad044e0c8484687c105c2036c0ec85e90ede33243598ccea1370784158803b226d425684a8e292136431e14581590082036c04d8f4f218e11b420c8f42a18f107c7a650bd804603ec18d8220a137036c3c35099a0d24164821509785ae030284ac0b3031e07841588269211a1f041708e2901b601ac35a86b11e9a0dd47a9508f862607fa0e9c3730765063e0c78e7503a6423c64a5093a152015a847c3d91b2d42161e283f8a107037c236809aa0e30f141fd504b83be00c481ec269220e015a1ecc1a50316050c0178fe883a7063c73a80d30562074c6908291031a0f647efc03703be3f4e03c8f6da19609a20e9ce7505c6)))) (q (q (ReplayFast.packedGroup 6 0xacc12790b11d5206240ee8299006e0dde03c87690eda1e94856874f040243148a1418f9c7e063c763415d816605741bb8ecd1c923bdc65383d91cfa108c79680df0f5a03340d2806505720784029806b073a213c02b875b0eba454483390af1062413c834908b04da11e417d86ed12c20cc43e980c11b4a206416b80f30316043c798874302e21344242857a92c3019407a8960909f037c01580331e5211b404d828b109e18747de496185720784029914500ad1eb60a18da48f53173c0e143d99c923bdc2518e091b4a04e40178065035a0f6406d841d084a3ca4797846d0bca1e0624484c08b47036c4b043d981b601ac79680d10572014c02b875b21fe20c21bbc15d01660ddc7638c9f07b2367a2ccc5910b890f66721859907b239e22ccc5991e26037c72180f3019e0194159805300d6128c70081ad027245b43ad906f22a220c408e85070f023c642428f170bbe168c74c81d68f0311e484b4599819e390c03282b300a601ac2cc8e79034a050c8b6875b22a220c48008ec108fe11f41b980b71e32445478b4599819e390c03282b300a601ac06d8ec1094638040d681390f51128e06d84a1829a1e040ec43778942037c84d815d094643f425080df0946426c05983770b3204d40a18149027a371c7938d648b333af402381b901be1eb2251cd1b0b31128625080db2136057425190fd0942036c251909b22020dda89ec3c507ed441e01383f8a203108c8804e29a2b21d6a251c1931c6d1286714909b02ba346c87e8e291a3604d484d83770942011c75e44a1834a034c0dc81e100a6440425084a2a2031ed46e24d1b826a426c0f082b102ba064c63e8e37220205340ad8e3b1aee37648838047005e45b4078828b0eb61d7404b90af209e062468d4e29a13605742cc8e2921fb31f46bb81e10562050c87bd16d0eb642bc8654e298b32426c05983771c52005c02390b31d7a050c09e8d6489470ac40338269213a423425190de9d7b440487b818b1b1d38a60dc87ad89421eb22ccd09b03c20ac40ae80b3032631f471b81d903a206246bb8781005e376409c80f1219a45b20aec0b30b3238a47668ef705c60574797804101b201ac75e828b013611b420c8f289d7b43f44274e298b32010406c806b01663af47638e431c5239e40d280d300be04d40ae81511b3e3c54700818b01e6093c75481dd0076434c78b848b01820b5c78c861f05663fb48a1828b0f56026c827846d021e13c478850d38b9614240e190d302393fb6159861f0d623fb48a14ebfa0de1dea75ec5990082036403382b12136014c0f08ebd1c5238dc02f813502a235dc75f8dd901e209a40d387b921d241d408e85071f5a093c1de8e3b0076004a84dc18f1c7d166606c806b016616647668e491dee3cb402982b900ca43fc171813502ae057473e8da51e5e069406a909aa1ff11e423f80c105ae3cc287ec61f221a3cc22ccc0d900d602cc2cc8ec71c863c4c02982b300ca035c76082e3026a055c0ae8e791b3e3c540d2909b8316173c7a9c83120b53b0623c847f01820b5c78c45999d7a38fc73181e10b313afe146824f1c75166606b824f1c761ad42cc4ebd80aa0dda3c3c2d70d5119d602081930372063c0598787026a128433a4e2b89e2043a33ac0d3034a078402982b100ce213c134909d0f721eec84690ad20d61e7c86f8daf044e400433a818b01e60c841b98f53038605c41da873121f90dde0c9818f06ee02ca6f0d0c1209243a48a74ccd88f211fc84b8cce8b330a3484e4377834a07841588de1026a0ddc06c8c53031603cc87f916486ef378409a80d30372078402982b100ce0ddc629818b01e6426c64680471c5606943dc87bb211a41d4835879f21be05c40e184790aea16642e38ccd0b7a141c08e852518d538ae13484a18516456a1bbc13500d6034c0d281e100a60ac4033804102a20574715826904da0a2c1468373012e026c0c4824f1b1e37bc75e80f321320c841da83771d7611b475c803d09e2043c89e877a86ef0a3406980530562019c25083771d7e1cc47604e2b81a6069402982b100ce1ee48469075215a437c84584790c3a45dc079861d01820b5c8b8861f1c5545de6b280f522e30474283840e9b9711e46e2847f212e372a6f0c1a503c20ac46f080b701b2314c0c580f321a20dcc8b2813718d645be19d83b2a2cb02dc84ad095076544ae23e8ccf0e62333284ac321067642646354de1837207841588de1225609a4145828d212a3234023915b833a025a84ac1b9212944ae03580d3034a078402982b100ce1ee484690e9215a437c11383210f0e314c09b814518d6332c0988519225633342428ccea29b14640984de183c20ac46f090cb851e09a26f0c0d3034a078402982b100ce1ee43dd908d215a41ac3cf90df044e422c190878718a6062c0799001038605c41b98599076a3334398861f199d1f061e2841086ef078402982b100ce11fc35990c1219643a422a82690516026a0c9c18f03c20ac41bb80cf0f82378468b8291005a09a4874876d032537863e08377031e0ac40598de1016e03a48ad81352299456e8b2915a8327064c03c516583c20ac48b78d3f052245948578268a2df0784158915922ca33ac09c814719fe3c9c6a651658eca033c148802d10ae01e484e8191095237128b0c057005a34fa8adc2b1229b45643ad914ca2b3) (ReplayFast.packedGroup 6 0x784033805301ea43441b983b3076e0c848218fe50eea11fc895478f85921e3a24ec2b903c2127466687bb98d632bc250cde118a60dcc13687bb20d640042508c84999b32bc66691790fd1333607a81ad05920ae40f08ccd21a20dcc84a4ccd952e06b416487e9031234840358ccd2242332224ece9909393b1e837905a9d333b1c15c82511e5e3a62798c5fb0c253cbe0c68e849d8f0ae41288ec71fb2062474cce99049a3aba763c2b91d363a643f48fcc9d3706446d74de1859245ba24ec49d1e620b2403580c11bc206940d884951d353786164806b018211e4690449d893a41347984d218572078403380531bc1127624e81891e5e1fa616482b903c206b407a90d106e61e3e1d983212131127616490b11c260ae40f08053035a34fc0338ec6852f02cc15c81e100ce014c03f829701c6037407380eb18fa32ec6428c3f1a4233241bc818d0f1e43441368ea50386000c846876521be127403d429780fe0a5c1acc35918f91d7e02988610f124124834435984a2394214bc0b303c201fc3af83590fd23f4c65d829720893f4e15c8e99049a09447574fcd849a37ba3f4c073224d0d660f08f290fd232ec1ac8c528fd30ae474c9039057207841bc887704da03bc3dc90ad1f9a1fa48704f2980e606248bc8f29057207841bc826d0f7242b47ec8fcd84a245548344f2f84a2384a3afc75f016607847978f6b997621dc0798c529e5f01fc128875f0166222679c81e110ee03cc6d7475f80fe02cc3af8889152e3cbc798c2511a7d3cbe69081890572078403380531d8f42d41458269211a3b1c86f4f2984a23ce2763c06b1d8d22263af818901660ae40f0806700a6222465d8c3f06f206bc035826d211a437c763c4790181222605982b903c2019c029807f1d8e351c1bc81af04da1ee4846907521be19dc23c8cff029603041c588889d8f0ae40f090b5051609a43dc90751fb2094479c86771c2538fe0d781ad1c391d7e0c480b300fe1d7c54b9127031238fa690c1af034a3a3a667d0750ced2a5e642818b18a51d7e15c81e100a644840e8807f0596019c54b8d211c7e32ec3af8cce9c7f0b9c85a4a979ed233241bc8fd902ae0d448aa838b152d34860338d471aa21d7e1bc81af08fe4172059ce3f1d8e02cc64a875f1a42458c062802d00ae1d743b3829700f13c9e22a807a9ddf0314771c02d00ad39d605f84c09bef15d40ba4d978bbe075a3afc07f01ba01ac0598c951c7e3b1c3af8e75019a37dc78e8ee305923bbc0178d969ddf03340d2804f00ca015c3b090a90f3e070c06084790ee60af4777837507b242447744f1d9d4a1d6c02b8003000a21da752c379057645448578f27001e09b26fbc18b1b2d1d7e3af8ed885470b2406e82a305ea1cdc788475f9e3a01ac0598c951d8e38fc03f8d9701e600bc3af875b00ae03447748df710ee3b8c74ec2c9226537de0ef824b1d491d7e71f80f31d8e41bc8a88f271dc60b24251875f1bee0ecc0d68e9c9e4f0de40d7816e9e3b062476c807f0166325406e84251dd6056c0e84f11876e3bde1dc830507192a5e3328a96816702cc76c422983be09a411482009d9b038c02f4ec18d521a9c75ec6010ccd39f634480c08167094403fc0b300fe3c72724c04b07ed382630e840a9b4b41fc09647e9864241a23f1c1c300f61ed63b3879a80ff02cc03f8efa8f1b399c1fd437789320dda3b6c34d068e1b6224fc2b30c3e1ac433f43c387861fa21ecc2d71fad064e2fd8666831f1dfc3b4415da0b208b203fc0b31ca20f6409a818f03c20acc0ae829104d243a43b680c900ce014c0598193034a06343f190c10f1a01fc01c8caf1e863ec47a6849f21390f660598e51031e0784159815d052209a4874876d0f761e7c064806700a602cc0c981a5031a070c860878d00fe171c23c8455093a32bc7a680e5098105760598e51016634fc0c9818f016605741ec8cae8f5b0f1428a8675892a10221ecc7b51b5d0dde398878682bb036433a80b3816605741bb8ecd1c923bdc6998e091cfa3af46538da50f5a0f6275ecd331d9a0ae47248e7d031a031c74c824f1d593a6614a8fde9c133bdc7248d331f9a329c6d283d9026a051c09c8f2f1e4e38226e3c77f20ea3daa3c6c02d018a3f4a1ecc19101e600b406281e10572433402b437782ba063c15983d906ee390c68681e11aee034c0ca80350f190dde1bb8dc71a563a640a18d9e9d3300b40c681a51fd1371e15981e11b8e00b43f14dc78f6a33aa427c6110db10dde069884f1a56327c0c6824f06ee00dc7544d1b88ba01ea1bbc2b3049e3aa40ee829906ed2586834885786420eca427c0d30372213c42b8c3f006a314a42bc2b3224e215c89c8035049e363a42bc28d1fbe00ec675484f83c2034c15987e3187e44e40f082b3051a44dc13447e381a606343c6c2911fa50f660c782b302ba0f647218d0d1c6e078414880c904d21ee487490a90eda1e3463e802d00ae215c84e81350952436c0748e628f1b093c8588e3b03123f7a1ecc18f02ba02cc0c98d2b1cf20f6464f884f026a1f8c700833b02621e346cf484f87b2327c01680c900ae1d743b3904f109e380419d814d0ee204c46cf8023002e03bc07e80fb0322043403c831105160a641b88ea90dea088436c8611083a3c42427c02d00ae1d74827876701ea367c3d2c191021a0e5c03c43d98192)) (q (ReplayFast.packedGroup 6 0x13547748ee501be32ee0248098990b056c2108dda952f03a46cb488981a203140678d3490ef03a489647e9806a014406387a510c21eee83787648f4b065403c43a3856a0e8a3c9c6010cc11e3e15a90c122ba0e8a3c2c04101311d7e07c90e08e9316dc35ec4df0b1519de36c81ed005217f411045f783523fa22dac1b3064e046a2d1c2b903c243da284c0cf0572078481e44d58842106c3c244a389be16bc2c544a1878a149433a449d82fe060c080858a87870a340ef909c873f02540cf437b8d7a131a1acc60922ad0c8e31186290db10a5e30e840e8453182c36c41c585920bd20b5c3d1079e1b62059c0670576417a03fc07f016605ac06180a3038a08a464f80cd01a2031473c8f131a56390c14b8ea904963bea14bc06b1d3a077478382971c020c8c77d4297864e19dc82c8226845301fc14b81c582d6028406180b300fe071406680d1018a08a471b8e631a1a35dc0358e9d1cb20ca46ec83231ca10ca619380f120d2416408d422982d6071406280cd018608a468b8d3f1ce210940ec815b1a990c968aa8f38845305ac0e280b300fe08a406880cd064a0d6474b432581a20284051832506b23d32192c06b064a03cc1948359859201ac899432d9cce0fda194c4a3059207846a48e2521320c841d9837304da3e243dc83bd20ea42b408e908b0a0e18742064325859244cc6e2422982d6071406880cd0166078404f80a300a608a47478d811d2e0de4079802f065108a60b581c501a2027c05180c3016601fc19282291b5e03cc017832d1e7108a606180a301a20c941148323829a431a114c0c301460344192809f064603cc017832d1bc208a4024841d1ec108a60618359045217a435f82f5012a122426242298146030c04b8099051611b4114860d1ec10d6605f82eb0b450cb60f0805306f20ca613683c30f710c8e6dd83231ac90c960f08f691b8a0de4079826d10ee1ee40c490750cee38941bd8f4c838b01fc1ac816b016601fc0e283288547135c27e41c583c2028c06181c5054645e43f487ba854709441518d3f018e3a12151c251054606847ec42a39a7e3a6c3f48e12838b027c05080a301860e7c62981c5152e32bc06180a30142027c0e28c8501e6078486883730592128463588570ebd071665782a3191a00ec07984a318d61fa40c481d102b6332c0f0805321321e3c196832506e609b40e287b920ea42b43a4811d211617dc26a8509108e206c2bd439f8186028c1cf825100d60b2474280d522663d321e1d0ad0e92422c1de861d1f650e7e1cf81890fd20b2478882511c26052c39c81d8873f09440f090b5051609a43dc90ad20d2422c190911e865302cc03f816b0186028c19488890166078403f816b0186028c19482511ed50ca61cf910b073e32bc0c48f291fb207841948d3f216a0a2c13487b91e72333c709439f873e094454b439f83120dec1288329997631ac191c327213105ae03f816b073e0c8c77d8d9f1c8603cc01780570eba1d9c82783290f4a34aa194c02f00ae1d748278e4301e6092c754832906260432194c0dd00d600bc02b875b20de03cc1648189199a062c7008e79035a1e4c08e832103a2075c1dc815b1e2a142478b85b501810c8e0b58efb02d602cc1cf807f1c863c1c24e8d2b005a015c3ae904f0ece06bc0298065057e1d6c833824b1d5207746c7914306460ca41e18d9e893b3c1c24e8e429b1f077487a9053044d333606e818906f639e40c58d9e893b037403582bf035e0194029824b1d52077487a875b20ce20c48a184790c3e3c6416580c087b70bf418c439f82d601fc64f829784a23bea0b5c0b300fe0a5c0b5839f07b60b2415c849c873f0f6c666839e9a930a8c75d4ccd85920ae471490f487b70b2415c91590eb643d402b802f07b513461e2851d1f5912768ac875b22c10f6e1258d8e873f0a8c757416b852e02cc03f816b1cb20f6c24e84d1073e1d6a268cee31a19127614b816b00fe02cc1ed8d0d057207846668269052a38ec1258e5087b739641ed839f0eb6015c0178d76873f0ae40f09067215e41a41cf826c87b70f6c71b8e51093a42ac87a824b1c75127606e82b90312432471d904b0516025c024841d1cb90f6e72880dd1cb20ae40f0910f1bb205340ec8d77005e015c3ad9067215e41a413683a10e7224f21bdc14d03a105ae14b80b300fe127408983db035e0ae40f0806700a636ec079802f00ae1d6c3ae9067215e1d0c8279069211609b42fb86ed06f605ac08784d10d961d5c19843db81660a5c15c81e100ce014c1ed8ccd04da0de41bd8d47005a015c3ad875d20ce1d9c827906921161bb46dd83c3a2a20f0a666c2b900ce014c3dc908d215242b486f8057211611e4019802d0c3a3eec6a443db80fe02cc14b83db199a3ce26f7c2cb0d760bd2666c3db1bc20ae4149904a87b70ae40f0806700a60de478e826d03121ee484690c9215242b486f90f500ae422c23c80330c3a3eec75c43c381e606443a1817100f6043c2fb84d507b60f0a24ec2b903c2333470e83791e3a09b40c487b9215243d402b8def005a1272666c2b91c7e415c1938f3901ea33346f0c24b1d6d333615c81e100ce014c018914521e912768648cfe852f02cc03f829706b20ae40f0849d01c6037407380eb187e3214664818d034a33346358caf1bc2314c1b980f321a133360d282c90572) (q (ReplayFast.packedGroup 6 0xed415782d305921c5444486211882310c61b8c3903c2340461f864d090609a434082dd0ee534063318fee988303d40d6811d0f0641940b885751fca1d8403280cf20e630ec019802f19e633a42418faf19d530ee0678056911304743c488250f06413c0288d1d19c634dc6938c3b1a7200bc0f0810f0e8e13c41de8d31188202944448fbd1f9618743568682988304747f2876120e643d423f84831a3234d4699804b08ce0fda61ac507219e075c54b85b307720abc16982c90c4234dc69a84211875188608e8fe50ec218846218c4101ae43f2310c88921fe45b469284211a45168e07b86d702b61b440a6852b220212540ab81350b460b4c66586208b4730d41bf832119fe433c24a81351a0244842d182c90c413406185830d06fe33fc86784950daa01ac66583af0cc6449a61ac3210d95168e6828d0719b230d46878d0321ee168a67fc0ff070240d42dc83b48c430c8486786d50a0e0ee41d980c10b660dcc1bf838100e2075c33481890c421d0e07880f519b118860388e6f1a0a343c8858d0c81ef0c8436b815b0da2053429590cf2202125436a80f70c421d0c6808cfb05920ecc060837f22291d0e36886d702b60534295849502ae0c8466582c9059e3194706874301a2382c6308cf70092106c7034cf7952e06642ef82a70e523f5c234916a98c32a5c0cc8c338e521f4e02386d70da207b403583b5061a31823a1c14d0da21b5c0ad852b092a332c16482d31be6055c6329101005e0b3c6fe82af026a1f4c3a181d701e606646ea47d3829a055c36886d702b614ac24a8ccb059231940178321059e37f41698df3055e04d43bb83811baa1ee6079874380ce078402980570eb6419c3a19173211518866af8cd70592332a07bc3210dae056c368814d0a56440424a8157026a30cc05d82af05a60b3c3dc8d5b19ae357462280cf01ee17840eb40f78642433c6b684950da20bdc36b839d0332355407b802b006200cc6ac8d6303da0f143948029061a0ed207bc0570eba019c0f0805300ae1d6c833908b0c3a1bb431083310fa6216c07b90870e8d1ee6190814d0dae056c368852b22021ee4365c729076913b607f9034878300bc027916d03c21d6c3ae90af20ce413c84586ed06621d5c86580670c9217d47f784ed0c9a377436580f307821d0a276cdd91c4e1b2c07984ed021d1ee60a686d702b61b4429590cf0f7130ce86786d507660dfc88b47b986160c341c0837f06e61b4436b815b029a14ac24a8157026a1b5488b80bb055e0b4c1d78c330f72318c6e98df101e633dc8b681d70b821d6c0c4857522a205ca67bce050bbe108470147b98dae1b442958c61026a44ac3dc4c61892a00a41e68cfe8f731b4436b852b092a1b540238de90f7242a467b916b0bbe37ec630908f18bd33de3318cf69bf745b46fc84211bf537a613690c703c237a2895c6d10dae14ac24a8649224f33dc67fc5e122d533de24a83cd1fde113401485af0122075a619cc331a0233e467b916d03c21d6c857826d0c92193467f8fef224316bc88fc1a103ad445e66580c11a02445667c80710cd233fc885c64d11b5440636b815b0da205342958321016e1ca41dc50ff99c233cc66c8ced00ce0ac40d680f521fb11fc83950f78c9219347f78d0ca0e7014483950eb81e20644737c1ad02de43ac08e4e479cde391c359829105c143a60258028a1b7436c17f8776a1b71cf41b850d18c06433638086d8a19302e405b87310d4d41ee15882df20f6099a863c2b103be0a3413450c58a3a42c607c8132a157145484ec495081d0ffe24783fe9ad735a428a8d6aa1370e0c16783b2a1330e0c7f850958ca60e7412f8386a123207c441881d108619bc32886c30e3141fe2ab83f68e1702540d1436da1221c2c1c886d106da41fa385c6f10dee1b441b690910722290c37a8a33143a16741d090bb10fe204c37a8a330db61b3c38584ff213228c2848c6f115b2424437a8ac90de62b4436d86cf0b3a425438c887f10261c2c27f8ac721331334297850aa12b19cc39d8ad4a1231cf4566507f8e7a28da82fc4cd0a5e13d2826c4cd20994176297905b8b3a42ec2e99053905e220a826c52f217613d4403887ea0970dac18d5045841a0c62821c369063540f626f858ca07319bc38d501d8da6184a7efc2cf07710ffe1e6840a87eb0fd400d83fe9faf037c04d4fd3809211ac7e6c3c707ed3e262cd85d29ed7136427f4f698886128a79cc2ff07193cbe26c85029e53179c0ce4f1d85fe0c7278cc0951e2f05ec0d04f1587da140a789c7f710553c1e38183549d5f3abc32a4efb8da61854309804b07920fda774c20700513b9626b84fe9dc70fb430c4ebb84f20e3232ac66f0ca93ae62fd86609d6f110c2c54eaf907a1fd2754c8050b3a3a6e41585d09d331c0c093855b0a553a3e0bd858c9d0b17fc0144e798b3615fa738c86f0e1139762678e59a03a206a728c2cf076d390e106831c9c7f17fc2fe80289c77126c2e84e378a8a13cc1eb81a308ee06e424d85d69c5313642c54e2585d2445a70ec2150631380613c86629bc317ec30a4ddb84f20e1a6ddc7fb1039367e17f83869b2f01a40318461895611826bbc72f0711359686c8d4d903635264358708897b122c25e80c09a2f17c432b4ccf899e1602666c069090620c2665c06b01b603023dac1c10f6a01e226ac4210836) (ReplayFast.packedGroup 6 0x13f20fac1f503ee1b62632c30b18c71b640fb838c98c3206441585d298bf019c15890c08bb7176c2e14c5b81ea41ca62cd03d08a5314e03484811061312e15f81b70ee5310e2e485aa9883037414f809a987f0e0c0bf4c398dca1c6a61bc0e7018130d67a384171ea91dde24b840e81030b1414e81e9050101fe04081d903a21dbc39c877706e201fc1dc80bb05a60b3c1c68177063a084c1028215005230d439f8c1d983a18f432186451825307660e8b50986b1bfc3018630983b18ec31b8c1c90f321e44334c33899e15f23e9c4df1d1d1ee62ab8ee48d9717c430745a38c420304036838c8a13116422b8ce880ff0bfc03f442f99de050466b442ba18615f21e0c0e901b633b21d7c02d08b201ea16ec579086105be39a83b881ef18b411e40818e7a076203fc3b30eee01d605b81d88013002419090db064200240ec80b707660bfc03a4077835a03d40b74075864202dc1dc80118e6a0dc2004c6d50da21b5c190815702b6053429584952202433c67f862101ee01cc8908d0105ba002463e8c4718ea320401a82bd0c9a00442d182d3059231cc63b81e101920a447b6807c8023125422a8459075e31fa004c13502ae056c0a686d70da214ac8808321219e33fc07b807322421b5424a86211a020b740048507035a03d408e8783211a419461b8075000a00d46258c5918a60af4326801100ee09a203ac1ad01ea04743c1876700e612543108321219e01d41e08c53193e45e4875808106e6098c1d982d300fd0f060d680f5023a1e0c8278321002243ac0c88e64802306b407a811d0f061fbc84680631896316415e864d090610cc8398011019209b4626837305920eca03ac4950c42115403a8c5308b231541d7c5df098101d607a81ad00c643ac0c8837307660abc16982c900ea326464f80c9085641ca03ac11d0f061d9c846806300ea01e483982910856329a03ac0750192329c648842d03c209a2004c4950c4231ac6378c4518e2318c62d803501e6064415e864d0906002463685df1f6e1c541d783c108aa13021e0c07b0102032414a8c650496317a1d7c7690eca1dfc3f6810f0d0a13c430e8fbd18d10026241864d057a032c22c807b0eca42bc3f38433086a00240088ccd02da09b216ec6d50da21b5c0ad814d064214ac86784952202188467f80f700e644846808595026a00b406283af085e0b7428484590782015a284c4211c4d0f063ae8767018a00b403d8191084235aa16ed1010dae056c368814d0a560c8467f80f700e644841d7842f0a1203140168321219e1254310814d02b604d417b839d055e0b4c16482dd1abe37cc3dc8dfc85bb04d41e082dd152d0f066b38e031bf206441e042dd818a00b409a818905ba1316849876885bb0314016849500f20a4416e8e02885f1b5436886d702b6053429590cf092a188467f80732242340409a842f029a1b5c0ad86d10a5633fc64243af81ee031401680730da21b5c0ad814d0a5612548808621064233fc8678135075e13142d182af0592015c3b1874f0842391c72645a38dae056c368814d0a5633fc284c3b90b66447a262c321026a056c36b86d1029a14ac88080f7075e1b5486784950c4233fc03991211a0210be21784c489ab437403c44c5a19e075c54b85b31cc6391473683b90c9a0b4c1648e410a12392a217c07303410ebe283802d018a03d40d68eed02390b76062802d152e177c26081891e4d03de36886d702b605342958495220218841908cff219e055c09a86d50a0e03dc2d18065035a03d408e87830f124234832882505ba332c1578c370aea30d426a8c33075e13140679073090610bc6d08dd1218e31846c944c5892a332c16482af0c42433c6d48d9b1b4e120c3268a970bbe31847db8cf70e2a024434086ad09890ebe09a849519960abc61982c9023a3f943b0878920921e0c827802f0d9645b41d787d31e66106c7954c3381a211ec83943af892a332c1648621026a2a5c6308fb7031233dc1d7810d0032005c188830e8fa730cc02483c5092a332c16482af0c4233dc77c8e0921151b2e017849519960b2416982af026a047483a80510c42433c3e9841b0d96012461c8ed309061dcc0688ecf18c233da61cc11d1fca1d8461d46cb9d961b2c77347d39da23bcc365c0cf090641ca26acc350daa1b4436b815b029a0c842958495220218842d180f7035a03d409a8507023a1e0c8328c370aea055c67f82dd0d961b5486784950c42340466582c905a60abc035813501ea06b408e8fe50ec201941b983af1cde1f4c7db81891872033c8398dcb22da13547754c399d5a3cb406890f489ab45b426a4c3586421b5c0ad86d1029a14ac86784952202188436a85a301ee06b407a81350a0e04743c19065186e15d4680815719fe0b7466582c905a60abc3c48825211a41d461a8ca7193e32540f086cb06e60ebc13387d3051a323261bc17502e20dcc0c4877703ad30d624a8ccb05920b4c15781ad00ca01443108321219e055c61a8c91193232a40f0864d04d20e4c1364c35892a332c16982af0c42433c0ab8c350ee6035c61b8c9719423354326849e986f1ca47db4c35892a18848678483085e11ec66a8ca3218e31846474889807a38aa310c06f059e030216ec1350a0e03d40d6811d0f1220943c19065211a41d40328051219e30d40c4900f1cde05c41b985750766))))) (q (q (q (ReplayFast.packedGroup 6 0x18622c4c58922de46228b9cdab1b6e1c5c6da516f84ea05f421d843f00e245bc01484b9011a45ca8c0c08d005212ec178847700960ab28bbca3722c70e644cc49038212042c4814589a2c646148bb843b22f246042c4518b842218628c2d177087645e42c484c70e7645b48bf5181898e1afc8c5517b8422186a8bbc27502fa162421d843f00e245ec8bb84c6a2f710ec03884bb22dd45de8bb8028909f0f843654589a30245ec03884770b1210fc8c2918f109d418e83182aca31f1b348c6c2110c29462e10882ac909f07d414482c500520ab407f884ea31345b48b05187837a24ca8c2d17b07f5460613a817d08ee10fc038918107e200a28c0c477087610fc8c0518394620e644c9518180e20fec025917122dd45fe51c8643148145f60f782cd051145ee00b817ea2f302dc144802302fd45de075820f055945ce23b804b22e30bb41565163887610fc049808d22c601c48b6916f84e203028b6c399072226328b2c2d10d4d458e8b1817d22c1458e038802904ea45864bf8395144d434e0d590d2816706bc059407981a601e2769c0c71da5312e0298c4a8f6f03343db4c4388fa310a0f2c55b03c90ca60d983289ddb03cc776407d806e01f2363c66f0d8d356e0d88d5a9a37032c68d515b859230da737c0f51cdd1e9601a87a490e7034c439486d836e21b2865c47b2195421e06e90869de700d4779514f81f2364a07bc2d501ed218602888609f4f0b347d35137a26e453c04d5159808e08828abc44f089a13648aac3c70a05453e00c801b050602fc226514b82f6163a8a2c17b2273163436b838ca26f02dc05c8283004e1132896c2d1018144ae1cb889a89df1fe441b880709f213cc18984eea24f05ec87b5121860a0d4a88fc6d706ad445e17f8388813b037c04e50ef851a43ba88ac4990e62170269ac1e11a69442e2dc903ca2070e4448951018e061c0420644d5871a0a747fa402d805a13522c2c1010b0943fe82c811ea1fb054c171478581b21e1287bc4d90b1943ae36c8e6721bb181401450db878a3eb2865c3bf08ae10c2863c38d07753ffe0f78ffe89ab031426a8056a16712442c385c0a12703e4859508f8c0e11043304c3b805e30ea351c1e704791a8635080bf0d45422e13c82a6a10f0a7c82fc049012d14d629a853b0a822e5280ec04500bd01e60ca8078a00b066404c4fcd899e13ca7dbc7590e313db60cb81c29da700d47694f518b0e0602796c1a701a641ca795c32121351ed606387b49e4f130439f84c28f4f1e9c1004f019ebe3d443268f009e2b119c7d78ef99ed60fda03cc29900f139c628588151ce13bce0ca80c700f53bb601a8191021d3bae0878ee78efe1e42769c1950fc5063e01a80c7031d3b4636985029d9f0fb4765d01d0a053af62b985711d5b135c2814e6d864e2172732c75b00ad01f614c807c9cc717e43094e4d8b52209c3c547518ea212c2725c6e10e11391e06782b3106241cc3ad800300ad39160f08f948faf0ae484541e58e061f5a0f1c1e503c61d32720c5f90c2938d615f910e9c63336c0d38cd6831f06540c74e2b81e23bb442f4e2789ae3c52706c6dd0e31382e22186609c0f025423b4e0583ba374a62dc1ad18b5380e39b85c2831f01ec0c7810e9bf7042427c4225a1ea1d6c11288309bf304dc6334df39be604f40a18d609be735f409c8dde9be308bc82c812098db31b409b8c549bd31c743bec77d110537760bd819c9acf04f40a18d669bb313346ea900520053756084905e874706a41d14dd385663e526e5c0ff033936a61448da1860a0e226c9c51d02a604b26bdc1dd0582450a6bacf930a0135c67f0840a9adb125c2054d6b8c0219a26b1c0b9029e07626afc46b078e112a6aec0f3032205c22c2c5852069356e2bc81749ab306dc16191029aab06b407a81209a7301440da90c09a6f0f5436c4d35857208ba64fc0fd0a4204ca529c1b3024126be21d87489303327c33f491990862072482c9191302241408489ae93030414085894c923324644c0810714a534ce26b8d318e061b621afc35f2049349e26f83ff0b151b1e2cd8d270d8e1b1432890470e31349e2cd90911a2913be36384ef0c1d20e63fe88389a4b1854309804b1f99348e2fd82730cc5347623b85e309f93466181831c9a2b166c2bd4d0f812a0aa2685c0172295341e038806f1d79086e035806f04360aaa682c20d063d33fe038806b08e533de14c8d2899ab01c4036858e911b0e4c446485990b2202c2794ccd8df616f2654cd7d1ae60634672488d872a2232653c06b00de0aa2651c211054932863418c9f904a4302639c06f18e6327c0c681911af5327e639806b00de33840c58d10915310b43284895885a15ea447c4cf09e9222e038806d192d2216442888f110e042c445488f820e04144544885910a223c08488949933133429a84f48caf10b432b4c9789b2164264ac06b00de0aaa639c06b00de01b46828e31032a35c2473c3a111cd31c6038806d09be16e42c94871841a0aaa3abc75718e235fc0c88d148ea71d4c43f475798e638d2198c3310eae21c2648c86f1f2d323e2638472991b166c2be4c8580e201b48b44c8180d601b40e5819e98fb01ac036819e98ef01ac03681a098eb211c43f4c739aea06546854c71831606346734c6ba0aa046a634c04901351b0e36186c70a151f5e09384d70fae) (ReplayFast.packedGroup 6 0x27d44f952738b2e471c7c749f59d9649ac939929124064a344fa9224a4c749f493149f587da166c1cb928b0d8e19bc21689fd203612b44fa86e70a6e1df438c52919d960fb41eb8f1324d5425632289fa9e27480c7899224987317d433c909518713c4e2cd839713be10b4253854f08be3c4c2e8528f885a277a946c73b244d28261cb8a08a51727ec21689fb0b3612fc944c4a71f014a1e3808239250b17e431852838b3a2c62940c42d245549fe2ff85f91ae1485e30992170c3549f618686d8a4f70e7492d52798c6249de24b8408a4e749cc93ac4910b8149ce8938ecf08a245561e99154a4e3166c363922b142928263228a08a4df134c2d290910af549b62d28718a4d70e5c4f3526982d216028ebc4d323ad496e37b8305070e0e247ff817724b5499e2b38504a4cb0c141d68388a28b0c141d68386a26f45149089136a4c700a418590eaa4c3206c4099002a4bf142c409881aa3ab19148ea4abf8dba1b8c55f525d840e3e4a8b0c59b22c1496e1ad912106ce04b292cc7010c0a1b6292bc5a50b362f128ffd1ff139d49567ff8386a4a717fc309525181220fbc23b524f871a0e241678282a49b1c2443483971032279c4f28f8f13c5492e25385d084df09bc7f74bbd8b4a2ef2924c6d5070d491e29e8bbca48b17fc1038614a3f7140c1eb86caa3c31bfc36c426f84de1624893920904de162489391fa84df47b42c491f104de4782921c30507560e1a8f0c43b087e01c48f05241981e4814600523f89261b0291ec643147148ee26c92398096140a91bc679240a411c61c5235860a1bdc36c522da45a0a0a919c3b9070d48c6182838e8b1316247f7522ba40a411c915522fa3f648261cc9208a3f747ec4bf522d8bfe1d62915c6790dca1c62914c3971415489e1cb89f0a44b0e5c4f25223948627ce1cb89f2a4430a0c1c3521f81b6025a90ec6f50db124860838920a4370bdc1c64ef783023bdc1c552198b3a1c628ffc39b130547f617c86ed0e993a1630d861507e23a122c4d2190b1247fc90891fd2411205640a86e7099a16742855219a3fe48448fe897ea42310ec90852178daa3fd290ac30524271c041ab521182f645142c686d707124834310520f872e27a2906c08b0341482e38181270a5544a61799128a3e747cc5215209872e25ea41cc4631072183a8ffc58923fe45148fe897f072e45144bd4d3787a634da903c23f0d8148162fa86790ca144de89b8f16a4030e5c4f051ffa3fa162489b920123fd480e1cb89eca4030e5c78b897aa3ff3c5c4bf51fd8b120e648fdc39b139547e61fb8618a3ef011c04c51f585de0a9a8f5c2ef23d547ce33c8a3a8b1316248f651f189ce05f42c651ef80e60ab28f6c3cd091e11328f5c211054d47a61e3918a9def060477b51e7899e13345da51e583020e322c4c0710b1210fc21d913902fa47828f1c0930551478671282a70552024c1018028a3bf119c24384fd09b6136422951dd8df61b628edc487098d46c605b80b9236147667c98502a3af16942bd51d58c86305a8e9cf9309fd473e229848708ed09be1378feea30f461c4cd5193873219144d0517fa32645fa8b0c59d176909be03884d9087e10ec2c69161012a05e48e6826f005145868b084d90b1a473c8b651d18dba35228b0c4d90b1a473c8b0426f83d209bc15680c101ce1c2a8e7c43f00e205f413a84d9005247361f78502a39740d40d051c98046009414480bf08a5471e40c8e9aa38b0e4456651c387222b5a8e0c63f165546fe3208b2aa37b0be418a51bb85de0ab28d9c3ad236546e60bb81a09c6f21a44378805105e38da8dbc0e9033d46d640f88830e3146ce37e8732a35b0f548d641f783ee07a430a51b18512009c22945898b123fba6a6c6dd0a8a353468a51aba35629028d7c0f9030146b61e386128d931b2427a51ab8732268a8d4d1a3147d46868d08a429cbb397468a51a782d20e7442382f707112e9e37286730e312e7e5cf8ba6a34b096c14e8258a3470e644d04db79b6e1acc6d84b9f8ce62e7a8d0c3991349467e337867917fd4676337867917412e0e2cd859d170524360858109121934562678d14a33700a4186919989c61b6240bc4cf199e205c2794bbf8b4a2efa8cbc10b021224028cac04b07f530d661a8cb2a3270e644d18643133546463ea8828a05f041c81751838faa333a2c4d1830b1146162a284f8a30702540d0843b087e05e404a9183230a0ab28c1c071230546161769118a30707a482ec20f00512e9604a81a090f319b45d2465590f21c222c4c5890ca93e7e409850a8eb307a430c46558caa45b48b086558b1a139c36b86d3099640f413a838920ba195439f873d087e01c4014916f0732266c4d1863f1341195613a825f0eb23e7c1cc899f085226641ce89a51342265485d90470ca9460602584769f3f10fc0388735075a460c1cc89a31332267c4ca898b0052151437082f922de1c247cf899a8eb30e7439b873b23060e644d18999134a265436e85450eb242ea82ec58d0dae0e241ce827509ce1b4c81e843f04be10a48c0918520ba1cf451e8a43147e1954337884311021c6c36e86e714cd417621f9185073a460c82e8a42a31f210c440871aa30b01c439a802922de28e4520863f147d46062c6827504e2139c21d843f00e24604060505d946e25fc519904d032e41728b7c3f1043a)) (q (ReplayFast.packedGroup 6 0x295c94a8a50a533082c9408a65060a09ec94c8a37146a4a9440d8a43147a28bc2168d14a54b201c7e683dd145d4a661058a4514ba293c52b8a51085a166c25392991f3d4a069409226a54746cc168922ca54306740d080db01354a762678fa4a45b48b4141929b8032009c1fb528184f64a049328169249a0e5c935920313be27942a2842d07ba205a866c5f921994a0613d924d13e60e5c935920313be27946a6c42d1a9932362678c8c8cef085c30d45898b721f4a13dc58904f619dc8858c651e261cdc53788ad8c260fa445651539e26184c30a83e903d6499a33bc5890e6e29bc13d817b18ca454c1f48677115b22b430a524d84164802908c54b0e4119de37d86d30bf219da8a9c17b18ca162439b8a6f0ba93e0e9138a409eff48045184c65803602441f88c649d2b153c5cb4c8f85f21b8c1974a8780da14622c4c27b04161d042c48a871e2618547fa86d70da23a541f883e9191e11b40d04f138daa17fc9274ee38a9e2c2a74ac4df1bb316447e981a0991f1b64948830d1fc2114c239806b24b92a1e3a0858907e20fa40368177115a3a12532ca6514f6150c52d4a658a9e1524528472192d6150c4a9467782ee4a446b84589a42e082c0bd85890b8242cc245846e8b1305dc036858908ea0244309861b0da61b54366867684f709ec0bd8a8714ca1ca41c4838b0dae0c3403785910e422a4e04881a094cb09ec543817b0b862a341f8843b0b22139c05e83e900521b5c5324a8d891610ec2374a87a422452a53bc4910b8529be0358071016a02f46474a6788a611ca455c06d251d1c3e455870e94bf07dc9334723a4ba0e1a29ac70f0a86153c4a9853517111c3e38785490e45245e2ce8dd88e1f2e1429e8b9484f71c3c13d48b180da007c92748ad840e499a387c3f107d231dc922926684f71c3c105827a910f0afc1938139019e454a391c531178909ee13d85fd0c2509ee632888700d60244368872304f60e1a443cc65110e01ac048929c9157150c2a7853717111c3e2df870f0e81229e096835084f748b413d9266910f1b4c36b84e90c3205dc7fa470f8416162423a806b0122175630985198bfe17f4933420b9d960fac1f9820b1d960fb452f873b097e0fac543845107e614642ea84d7201e156437a929124ce22b445988b1114e221c45584ad0aa210b47bf45d594be1cd476583ed14be1cec25f8a8707e60fac28c85bf14ee29bc53984ad0baa245c7c184fb18ee499c948870f1ead17562b3929f09fe05a426589f5105617540dc81a318d20364928816706ce42c252fcecb07e60fac52f820b85fe31dc18e820b24cd297e7658a8707e60fac52f8a6709ae1bec807924c915b22b49334a679d960fb45438a5f0e6e146474a8a671dc52a1e26c912702f616442488f1294bf146476583f307d60fb452f84d7201e49c45468a87146d2a3672086ff03da499a543ca2f151a2a2c5498a71150e166c9404a8d8c7a28ea536ca8d0b3629b252fcecb07d60fb428c83f3146e4a6c52f8169253e49c492e529fa02231a40d0529da522499a94dc5191d960fb451b8a5f253305a494bd24f14cb07dc1c64a5f94ce29cc51784a7252e297c532842d1f3d299e2a7853714cd49ce21684a724e54a5e51a91c7a1b2165c8e35295885a129c7cf529385fe085418e4e959d2a29ea771d191151629c45478a4b1dc6299a8c8c645147d3e7e2e891910afd245e2a88537122d2a267cf882c94df29cc7f78a4914de2a24937c42d251129ce53c8a730b2e29a253cc59d0b36297a53bca6b14c2291c53b8a7d14f210b49374ee982d23fd274ac64514f127d640c8a3d145e3e9451a451993ea146474a84d9224e05ec2dd8f130b213a564fa87350a320fcc1f589f51dd23a5426b86fb249b4a4493892669d2b49ac774851907da27d439b8e9524994a3e1c4838b00de4972926c571097e0c44431924d06e22d6c58184ab1ea94a36036806f07153ba64fa851907da0fcc1f5900f10c649ac9138c770e6e3ba418283ad24ce07dc1c3528b89ae4772938c0b503b231f2933d25d0052498e0bb924e9d2b49940bb8e94a453155429e89589d2b04b491445cfa4c63dc42e78e94a4c7172c2e48e909d273a4c7b785cd1ee54976185830d005149460e481a301b2058284ac5ff03f1146679785188b7b1c2437186e11539146628189f50e6a489c4fa8519212a1cdc26b85bd24d6493677485390aa624b28e7c19d0342036c0ec50958b7a27d439b84d70a3249ac93385050a5a489c774cee90dc60e5c901924d251e2792774ca9f15322a745548aa71dc712b421692728b7b1b5c3698ee30b7a3fd2632d1cf08e91d6606f84c68b7b01b43698ee31dd211d4048925c8a330c141d686fd070e1464141875903e914661d68305070e48a405f82d1236631942de851909f9319626b90948e4305ec21f872118ca00a2914c305075a1bf492a835aa12b1b5c1c385bd017e48b23acc6d70da60eb43ac83869dd301b428186d31dc6137426d8453090e494477449f593ea13640bd8591224e12442818f1387da28261e3844c93eb27cc4fa8ecf0b7e4a2c1eb929324d6480c7898a09212a48a421686c7072e286a84ac39713f928261f983eb09ae28241cb9095085a1b1c93888a10bf21bfc9314f139e264a32949d01b0b7d4a4618585ff0db14a2e4fa8ead0b7d49f621686c693eb) (q (ReplayFast.packedGroup 6 0x2a4c7d584cb052647ea0dfc6e709a6436440d881f1026220c85d8719073a19bc92d8aa7200624da0ddd22b11922c64597892f11961b9c29d85f10cde1c6443e8883106a20fc4178a930ca2174c2e8829304c206ec0df84a50d96437c3f790ca8f6b13a40b48735151a1cec59a893d164e2d7429d84ad238d13a627491cf202e44da274d1cf0e76404439a8a8d239e4984274873b0f6a0e741c482f724560e5c4e889e313de27944f686e925011ed639a8a8d239e4984274873b0f6928062cd8a008f6b486c901922b0be219bc38f887d10fe20fc549825f071a0bdc1cb89d113c6279437484d3108d13a63da83050dee0d9c27485670e251ed680b8a730e761ed41ce838905ee288451a8a3d143a28fc51992818be2288c2698c748f6b405c539873b0f6a28f2510c6e70dd228823dac5f1146a287451f8a330dd2406433784d310fa20fc42d87b5152549868e7920da02e4832808c3050dee0d9c92d838d1fea0eac7ff901105ea0d5c0ce814b04a5493617f902c92af166c2ce8956a457166c941520d8e6a488a8c7d18f15253e7633c89ea952717c43294a8d8e6a05ec5468a930fa6137c2db8f9d0b212a4e0bd92410dae493c00c92a0951b05ec54686f5190a137c2c8843f18c62a4c92e4c6398c6493a546c17b0e6a082c91586d709b21394927801907f6483454685c2a41b05ec39a922b0dae48341c4838d0b1e10ec310524182f63a3c916ca770b2148ae0bd85911d1e489621d85c2a4370e5c4f74fab9f562c2290bc54718654616667915392321942619cf13186544de105902c992f05ec64b5037885a117a816d20f147140a69128a349ff705ec8e74fab953624ac58384d31f5513a6927838d004613a27d5c59724c243627cfc7d5106535960b5841089d3009c27481f494a314ac24a85c0944b133442c4a0582f6283213dc0b90b85082e105817b1aca09ec39d8a251aca09ec105873502f628145288a570dae16442488f9d889a006c9504d65841631960bd82ff14192d667ce8708950f1b846b24a0d9fea0c72105c20b25261cd413d49d981fa04ba40bc0e903b1175627091dc8a3310a481b4465842a185a10fc4e10db1082e2ea820b08ca0bfc94b8177043e22c428c86130c2a0fa47d546c78b361b742a28d49103621fc646902902d20e7488b420b84161b1c58586c716522cec10585d508ca0bfc363821f116228340b4817715f610b41ee929d102e20742a4870f108627649204a5f82d24a72363c20b0baa119417f821f116228340b481770d8e2c5c5848b1105fe2bdc2cd842d094e48ac7cf870f0a9e27645d146c78d8e2cd43638af90baa119410586c705fe087c506817711620f742538ffb14be2ccc31e8b2c8d8f082c2ea846505fe28340b486c694bf2c644ecc5f90dfe1b6427092168d8f2a1c5ac8b048bab1b1c4ec8c650e7629bc2ea83e914be28dc4ec8c650e7629bc2ea83e914be1b1c1058a3113b2319439d8a6f0baa0fa452f83d70d8e28d439d86c7099e150c27988030faa290c64681691449297e52f82ff071a05dc7d58e8493b3276457d820b13b22bdc4ec8af913b21b1c51789d904160bfc5068169160a2a1e2a1859b191a206c40c8807105640b47e649d98d8e082c22a89d905fe28340b48a87226e2c2c80b8b2907ba454c40b842d1675454e298854b12b144de22a820b0d8e276454382ff141a05a480b918522a6129c90d922d238e10b45c34a8785fe087c1058a0d02ee22c45439137242d48b690d8f9f238e2e0c5c5521b8a6e15444a4521787ee3eac30b513789c244da8fcc2ff116200a25acc3dd2056150c2cd8817085a2d628c2c20b1612454e22a820b0d8e276417f821f141a405c1ee84a70a861cec77d84bf226e15b489e8f78a26f1bd454386d8843f087c18e4ffb8a863aa67548ffa93b328dc51a8a310a862762363c3110d8d40ae1ee84a70a863f7e80a8fcc9e27206c4038fcc8d8f09ec39a86c69d374a844eac049034122b6269859720051b1e13d820b0d8e05ec39d8a2513a91b1e935827b072e27cc90189e5115a277c21686c70e7627ba456c89d18ca22b2648c4ab0d6d29b600c802723f129961b287128bab31942ea48ad8a3222b252bc38d1fbe0e22528c17b04160c145064a478cda300a512d21707e229bc8a94a238cde1ba438c4a1989221132506c38d07120b3c91649f787ba3fea13dc20b08ca09ec4fb4a0582f644dc2c749f782f6275678989d493eb16543e949d59a4a3bec2c849d386c640aa3dac25f2435119613d8465041629944fa89d30f6a292c52d8a711516133c50247b588ca09ec10589f513a629944ea8a35145e133c1ee87b51f9a10b44058c911449276626783dd094e1ed47e6842d100a29b474d49d588ca082c51849d394ca291c5118a7b14a2295c535446593ea09ec0c4924d13aa0e5c2328a0b143227f4404c4cf085a150c3dac3dd094e2022232c3970a8a27644fb89d30dc60f74253870910d221bc3fb8805105e11948c285d10bae00d408481ab0f6927662a2839713be295c26789d9140b0f74253842d101313cc22f87fb101127561cb8a0d13f22754502854914af0f743718a56a05b10542e84a57a05a3f32522c3dd1f991326264870893eb09ec940820b14ca4a64932914502d21cdc9518595148a28dc51a84cf13ea20ac2e88a4f895a28fa522ca45149e) (ReplayFast.packedGroup 6 0x57a951c0b701721aaa876c30900513c0e24584c09caf1aac3604b598dba2d6270dce571e063b847a090ed1c354a6624c916a9f6f1b747db4e4780a6391a0fbc1f725321b02908cad707422aaa5c1c59d1775257e5c1895e9717165c5c54721a4221c842a88b94a53339d41445297876e0d4a94ac1790b2147ce68c831d060200a2578d1f314792bbe578867915dd2ece2798fcd099a2eca941c2d1250307dc144522b8e06138c18486d89d2b1c6c38c83a124552e165c28b3e971b2e342a48e9495cb2b94571859b186549ee04a8472a4d7049c1a85217996600b46a14ee39dc62c542a18b3e9dc715247714b8d9762150c6074b85a4c6485a4afcb850b4a2e324abc95712be16944ac496592ca25762cb895ca4cf1c1436c4a9b958e0e8454d52639666166c59f4b7f894e2dfa92ac6f724a910ae54e842b153d13a636e84e8a4c302e40ec525b89fe056c0d1525586120d4a926c1c9018149061d08f3ea0572b2c562902b158d48ae9158acca44f17ec8c6521796062ccc8158b14a407129c901520f946e28d45178a310b3640aa906c089034547ee273858ca27328741d08a26a09717ec13c8663209605ec89c838b05ae1cc4788504ba3f6412a524c4a71491480e1ee85431ef147ee13c809523f3084415551e9a15e1e628e8c72d0db1412e13c85fb0cce198c24991e908952e265c4854b209525262a4855512912e1e2a4853d170d467e37f863097132e2429f8952a09714c44ad4ac18dba1b8c5604ee98c6a18fc5424c3982f61642597cb2f1f492ee605b83b8955f08c41ab4a87878a103253cc5f10ca1291e12d913b04a928362168b68940b046470b49d785920ee248cc73f037512e632184b89163280c18c46c78bc2067225cc4b903761cfc363472f8c82286a363c64116b513a637386e9155d12e639e81ba88571b9c2d284d308561c62259c4cf09a62e221afc4b909660302105c9191f4906ee1af89d706be082c5a2835f041649341af820b205a13a418e86c709ae140c02588b11dca14b452381bb141a0d7c1058bb91cce3ba436d870910d2219c41f8f9b169630e45a146c786be082c81686c709d306ec506835f04161cbc274902c8e5f082c1af8a0520591b1e3978a0d06be082c18e8ff502d22a1a274cb0d16961b1c59541bb8376082c1af924c8377082c1af920f06be082c51c8a47116213a40dd831b14f20c72543cb2b150e2c72506d04b06bf190c0dd922706be0bfc50651378da6437626d927898cb1bfc36c8c638c064372397d1270e5e16e426c817b0e5e318c3818c6486bf190c1af50c39f26405e1f3850286bf0d7c0dd8b3e8a1b42fc2864ee98dfe43aa6a4c8010f410d7e321835e8cab1b7432a487fa176474443f4c6582f6295a1afc1bb06be489c506c1bb14811cbe0bd838909b2449c920872f18c50d7e506835e9773081410991f8941b190c5064a878a722a1a506cbb903760c747fa816903f6291c506859b040a084c8fc84db0a060f5c1f38b0316ae1b2c21688330faa15fa53cc36914f12ee618d8369063a06ec52388b116be29e6109820514063e4c28184ff1cce1bec2b84a0d83760c747fa817b1665280e102821300510d7e321820b03760d7c5a449d385f21ba4423435f83760d7c7c1484f8e06274a1afc1bb167e3ba4274884f0376280c1af8b5e940f1384868435f83762ccc1af859b140e05a41f08bb8940f0bfc7fa835d1fc5280e1af8ffa909f06ec2748ee915562d5c63282ff1406445c0b48b5f1666323440d8837063a07ec4274a0398ca0bfc1ce8f1d1fea05a45af8b330b363234861901889d3405c27489d784162cda274d137202e082c5868d4909d2082c53c82ff0a8a275c7cb8869103231945038a0d14061bec8cf831c9a9344dc1059017161a35241cb8a389a93082c53c82ff0a8a2a8c3718c651656352440d8f1d1fea05a486c8b1d0df63c748cfc2ff11620814109816b24cd29e61d686fd14f144de80b904b841606ec5a44a0d85fe43640b48a0c8fcf1f9c3b250178c8606ec32090118e6e2d6a801c21306393eae3228b129f3f0adc8204ee983762c5253cc35d14f116f643485bc8a671534299895897732ccc90b893a965f3e7c3654b199b76117a553c6ef14492a363ba88230b5129e61829255224106fe37384d30b4a10ac38e41bb837606fc4e64a478046498a500c091034527369358a36926f467c5238c0c91930be43778846906b28041cb8a788f6b0e5c50a471f9526411c38f41bb841606ec0df902c89d3483c4e641bb8e76190429d873b0376406c80b8735151a19045ae8b310b3624e4589854705fe0f841b58c331dd20c62252c5610dea0d861b78712837f0bfc82541bb8e76082c0dd8b470376082c546873509d205a45a581bf202e45844f487b5165506fe5a59161163a06fc59541bb89d205a439d8a8d0376405c1b084a50a77486c51f44a5a45612944f189e50a7627b2252d22b094a1ed61cb8a33147a14ee37390d90cde46d2252c39714690d8690681bb89d205a439d8a8d0f6a06ec50089e313de06fc4f241bb8f6a13a40b48a8d037509862cd859d177106ee39d836124560e5c0dd8261037e28ca1b0d22b16462cc449c84d321b2206c40f88131106400c85d927b1551098617f922b037606fc590826106c20c6a130c66f24562a74511887d106a206441f8c8d0afa)))) (q (q (ReplayFast.packedGroup 6 0x1b4452887b114e237bc07b825a94e30ed4360823f0c62386c9118f9d072e2bc228bc3b5024a138c9528dcb02c6093436c852d0a2e1b0437f866b2446279c7534a6d876a092c120824f115611b4360866b14da0494271819902b6040c3688a5094db04942718dcb02c21b6429686ff24463bd44f3cfb7139a18f42cd8b2c915711cc0d184b50d720b64926488b9fde20d60e485fb106a0fb4309467787e219da41ac1c90d1217ec3098615259e3f4c233843d106a01c4060924d05e64b5a41ac2eb0d161b02344c1bb039217ec30983f107d220d492283e907e2483c92e802902ee0e340d0808b08d618843448eb8906b01b403780bb1e2222aa0fbd25d005205dc271902a839349140e4821105de47ac30d8615055a01bc36a86cd0bfa17ec02480890e7e0cb474a928303ed174e380823924f110ae06c809a864b186c30a85fd07ed072639f81c90ba649141928c7723a50c960e488351cc60fac97e92f30ba64914192888b25ed0c9697e8835064a19ac73181c909f614b42e985f9254205a481a80ff0db2433436d86ff1f0610ac91189e70e110c9641a8e63039213ec296832525fa4914979828707d617e42e986c109363f5c63b92a1034600a497481b901d21f7484f92c501fe3c0c243900f24b63fdc86686db14da2ad45af4a6d8e1221bc41785d7139920d692281c918ee174c7c98503064a07241f592c88e0b0e4453845d387e619da192c7051c82092c11f820705e6398c63481c907e60fac2fc92fd14da4b8c39f8c770d76467c31892e125ca125436d87011fc2474c714852d2542068c07c81b9064a1c244379223139a20bc41a85d2864b0ed41928ab597062ad479f4705a5fa0bac38292970e7e321294bc61b0c2608fc1259296990b32140e4529f848a0d6a90bc351047e1854765c6d50d9a0d52642c3f307d60bcc90b900f08191c1639f81c91d96321410b82f30e0a485e04d92168e0b07246428217040e0fac308900f0e0a3fde63b929f00523e4c8044c8585d60bcc0e4861b0c2a0fcc63486d30bfe08f46428de586e2017c12c4c8589fe496c0d187b104b129b617582f303924bf42fd86151bca4b3c223888b018107260e492fd14da3bec92986770c2617f46424df9a0ca1d72642c73f1bf24b149608c851fc2170a0e4c73f039118ae31586d89caf133c27b41c9a5fa29b497a8ff7039202e495186c121061f740d141c983923fdc97e8a6d18d24c0497a86150daa1b34196804504ba095c0d18363046a395a536c5fb1a4a29b27fbc1c925fa0bcc9578c6925c63fda97ad3011c813fde9808ff6a42f07640d14ff785d60bcc0c486150daa1b341968015008a3fdc09a836325ea15ac90b52f5824e0edc7834ff7818249840d141c99fee4c0472086150daa1b342ff832d0092011412e825703460dc411e81c9017e0b5497a4ff79fee4c0610b913ca5ff1d240604df99bf2488a7fbd2fd05e631a47fb8efb1c8218542fe91cb07fe4b4c2c552178e1e350c90b8eff052a3aca97ec73f037617ec3098615042e081c97e83eb18ee3a5692e8e94a5fb1cfc0dd85fb0c2a085c97dd13d0c254b5e02e80ec956b4b5c55a4e959f263a5401452f98bfe082430a52978daa1b3494b4e57a4c21f7472b5105896a441292bc30920692e0e92b8b8317c5321664292f7a58a00a297ac4c10d81483e0148177251d40ae09281029e2700b46554df9a41e0e445668acb0b3640aa10fc703043d34567898d149be716bc81e49e59be6320c6fc8c4e93c327847e689e4a5cf0fac96dc4db0a05449e34386629bcb4b3c96d8de503d231ba4f3c86f105e277c4f392e7094e17442ca859b224e27928ccc6ff23314bce2fd8e410d0e4b3c33192f19f4e4b92536d2cf14d9490695981d8a38701b4037838c9deb470c5204ea7a4c62aac9208ad699ef3bd467b8ea6a5df3bfc79082911a853d2e79b8f490e2e3d2a91fd2a30d8135a60388d68a35b46b42288453096a48fa698d0ed1a614bb65188fcd14694bae8b4858f0916170a974d2b31cea0eda973c9db0722272a972d19f0f7947ee0bc91faa5c70b141424d3189be34c2970d19f08114b7e16282cb0cc54abe2fd86bb1a4a3ae268dc04b0c2500e601c8d1a9b0b07a41434bd581f204aa494c9290722247a506cbbb141a2f526b4c3c7005129b65368eb895c72ec49578c0e94db17ec53692aa956b2b8c1d08ab498df02fc1404c5798de361462b813d1ad14b76078811ca5b717ec33186670d1237968d6844a98df322463781431bc9322609b813919114abe6168b8110122fd2545c2cf051129ee1e9844a94e329c453d92af15154b660968356a5af495c7808b56a5ab0b5c35552d3892a102a968c63d15a14b3e2fd8eb90cce07a495552cd887e11ba54fca9f0b362a82965c0bf08154b267d98d6d0d814b1e79e8f5d9eb61c5c7ae52c589ce05e496092c394321642960c58b0b1a11340bc8fe09d2b474c0bb8103033a053c8e743318dba0cc4810442b8e12219c7cd92c11d2a10aa960c39315b14afe953831aa57b1c0487686d8864b2b0c6168b8117ea10b419252bb8332058295cc3c5254d48a62a79228a56f0d5c95ac0fd0db14ace05b83b6a5631c0c8cc52af8b363c02956c6150daa0c62955c6670d160a02954c6150daa0c72953c301060600a2876c30721d9420e02490829f3b3e744f652a5824a) (q (ReplayFast.packedGroup 6 0x1cd49a183b6a3f301ac03791f8994701ac0378ca2a69302d400a805ea68f0a34671534599ba18346745343860a470a9a0c07100de199a99fc0bb016a01ac037825d05560bd245fc8bf0c822302457c8af0c8222ca79cc06f00da3ce299ec027004a0c3a99dc2e305592326269842d1192210432853398592030299bc02902fa4a3a99ac5fb004a09e41868e0103260e34249817d08954cce037807103254cc613c908b265f0aac06e8098a65b0834153532b89261e1a994c0e122753ba67748a7f0c722a02993c0f1036a0472115c1dd04554c962358cbaa64711a406f848709854c860ee82b322854c7e0d58ed2a63b11b465d531b8ece01ea98cc0e705594c5e0f48fbea62b2e6c2a18bf8972315242a78b9083fb247c0fe8970936b26d4084898694db03740d149658d2229b24abc95712ca25b281fc0d7207d4c4e380835aa6231804331530f8c021a4c331530d8a2a1ef2985c3d30b06114a984c1f505054c1e13a838ca20f006488345178a2e00a24f3c49913cd452e221914aa60b12642488792a6071be43498630a603137c53d4de7835a06940d88de6a5fb009c00f80190e450b7e16f90f4a5db166c706450d899a1b9c85d859d0a5e1432215c04108553a6626b8e98a00f3fe42669006912b134c44a51278cde194a719c601224d34269768e331a114bde1ae83daa5e71a1c3c952ed832a3422681c1950316340a975c2bf04592a965a98ad107422a924efc29508b6277a974c2d10511344e244840e9a13344c0c58d089c67064471952e385ae1a9a07ac0f502394b5e0fa8280893b0e0c24e52d18aea060287dc1f51fe10b7e87d82dea59f03ac26152c181fa04ca504c48714114aee00b92baa07f0adc81f507b83be0a3483d432b99c633741958ce0a57700941fc52af804e00941878e669d2704dc67247a981aa1ea22e7c5cf1d254a9607c812ca52f03840ec5283802e017a93fc48f079a1042933cb41127a06f44d2525b878e2862912c2e304a52e76221859092e725cc5ce856517f5488e0258220a42f0dac10a92aca35b1b5430a516b846e030243fc53910fd433610a8e40a0ef1b4c2c6859107aa286263acc750e3940ae248844aa03f1b5c368852a904316a40b8906510413fde30086309fd711242c54fbf809635a27cec5b90d793d7613e827103753d3e03680e920ed3cfe1df803f0e953c4603782cd01813bfe07981a502e11ede2e581ab0f6d3b4607c8f50813b121c234809d0132006c023908b08993b3e07285d91e053a9e2fd86629c373b741938f3c9bdf180470047538dce1d4c85d4dd99bb20d6a6bbc6d10d9e05ec6bb8e8e9bcb0d8c1a84dd9873a19526e5c4cd0a15371e36a86cd06ad3216768861898b7380413c924880f300d403c4af1826e2bc25c9c09508e901f6064807c8f4b031c3d2422580a608925c3c13b1b8d1f1602887c48f1f06a43c7426584ca3faa578c1a725b92b963d7876100ae00148a14ab580ca316a538c043203d29b607490b894a309c41c549e7859630da4f0cb870b5e15242a78b92917b36cc65981391c2d20d62cd90188cef02dc05c86a6816702cc0e4c215255102ce0e480b3012a08448dd40b38e7e072476780b2867b01ac0388474816707240598e630c2617f419e44b580da01c42c8433d87fe12d2059c0b3039219dc92283e9067a17e430886cd0da620d42b9840d259622f4494c12925a614aa45ec371047a37941798254867b02cc19e81c9248a19dc1f4883502f2473a445c12906ad0cf619e80b3239d1a261aa824106b50cf67718689248a222c0e4867701660fa441a810101fe03e400e89e10ae6488c2df833d0ba60dc41da9277258d0cf62df9245050e18549338929117a4acc1db82d305d6291c19e86d8917b279c45e49298cd64a8c89d81d918ae255c7db8928917b1b0445e910493cf092c90b49e1820203e42b98a510e061bfc1b883b51e7a488c9698d6d1eb9222e344861525e60ffc9674835a4e200a2059c1c91d9e072433b92450166184c36986d50bfa20d444580291fc222ae036807122d6335241ac0b3106a22ac0e448bda58e090416c48ab8c2617f47318fef096b3ecc23740b3839219dc92283e901661b4c36a84b5111635a4014806d0b21222e8fd8179020616440929224896b02cc0e483e90cee12d400e927e896b02cc30881c907d23a1425a86cd0da614b4387812514a1048e0918356896b0f5c7c19223204221a440289e1072e4bb2059c1c90d1202cc0358071096a11ca382c3790af222f225ac06d00e24bac035801d23950ca617586910d8102ce0e48677248a0fa401480b309ce05e46ec40b3839219dc92283e9005218543448835050e12d42b5870f0e0a02cc2e9840c816716fc0778189076a222c0d0819d08da0ca40a6814b19663cf477f8f5b1e9e39547aa804f01a212040594329876a04d445581651e7a3bfc70b8db304860ca476e48ab849649dc360488b81f2222c0b28163048609340cc88aa9117092c120824f257622aa382cfd3235a0684126824b01f2059225ac1c90cee49141f480290c2a20d4344888b096a145e87692b0896b00a409284e307ae0a1c1da8a6d0a2e11b425a84bb0d7e1ae40d088ab018217040b482371f7e14b491189e7162a1c1457249e793ce3e741c992d08a2f0a1c53684730a2e022c09284e3050e04d40c481990206) (ReplayFast.packedGroup 6 0x339c0f0832713c12e360d680510d66035c3a885511569278611790591aa919ee67980b708fe12142418ced19e233ac28a8cef262214547f78ee50b5e16e47e4873b171a19ec4f08c070a862ea261fc42118611d1628481c68693069c0d48cd70692339a2c2c0fb2569142609a813d04cf04ac66b41d385620a340e9826686971cc432e8598868b0e0c2c282cf07660d141a5816b0db2189c96940818706125431080c3059e142467180e3010230c466e813d0e8a337c42b8d8e8e8b0bb47d3452399ca090466e45098706161424a86210a1233ac3de85872362148c81a865f201114269aa83830b0a125431080c3059e0144034847b0ef21fcc3a28cef0f5a1454674850908120efc21980270c920a223a2c051070601bc09f8745031230fc8bc909b002e009430092bca6ab01441ff92d3215633ac0128cef187e04fc0c4874483ff141c16080e5091207fc30f935483ff1eac3d7908d0f463f9408f811d064e000c3a18ce519ce01b4127862119ba030467082c903fe338a9aacd7b269f371466e534b801e450a99fc0e301814c2e1b99211831205fa67dccfb24ce4844956c14d19c9279e05280af08f611f423f8ceb19e233cc038927f13ce3604671526782aa339267dc15319f5446e15982b919c6446c6704cfb8296499c67d8ceca4cf049c23d87bd19d5493e05280af0782039c23d847d08fe338c6758cf119e6360493f5211986233bc67d842119d933ee0938cfb02ce0d0c19b816b1f5945a61e68faca1d3399c8745153a1ea015c66e802b03ce00cc0148e6719d1444e672833f19ad443e0078226a2070ad467350c782ae3392853cce304a2339284cc33f19c93fde248930a9fe30ce4672429d86fe1c5405c82cf053a135417a86490d321ab433e8cf29c8b019c7224e6599c2426c66c422d845a3e2c83380011cc928262338a089e0f039474ec16f07b139662c38fee850b1ac430f82b31c3a019c032800d19c233647f6914307060b3c14587b3050a1f94324867e9c3b0acc0298f95218241040ed81e1104a0a2c670867f21323fc4324837f249d37b624786b10c3e0acc3108ce103c21f5c7f687b3051a1f9466e867f0c9247b42338ce9083a30c46e2c24f19c9360624a816f1b0221dc0608ced01c2361e2118c309b0318b466f82b30c3a0b5c168869119ce338403381e10fae3e5485687c31f9633b435a847b05c233ac672828d261a1ef466e8525049e30c46bcccd7085e443a6b7c24119c916ce6b78cdb0ee2053407c813119b206c40d78cf119ce01fc5dc85b3239e07526b7c1a5035633646788d578a4a42c2424c2c308fe102420585070a4a147430e8cf119de1c5c0db86831886208c4244cfb82a2339267ac16f0d5e1ac46768e9d19c507fe0ef828d03fe0e4413347218e42252e2a485550a9e252a563c391158d32a6177932c944f23ec1c98a26994734246544c7d95460e845674c738a36144436c46a38d460972626d21116bd2aee7cb8aba988f2a841d08acc829305040a381491aad2ade06690a6936326c414a828d19f526c667a82911bd925564598954931314a436c4921a1da3c1a486c62d0eed241e269875691f70e5c1c889da91cf440c49248db8a12370a46bc8d71b8a116c67648d788ba115c6754885910a0aaa46acab10b2e2ada460c6871fed22fe48389b10212260a459c90d12422622457c6d50cb6431a455c6d906fe199a44cc4cf1cb215ea446c5c10e0a03020e8cd2507e905be0b78737111905be44c81d102de086e10a8369255905be44c888d02de1c1c059821b245d228626b91e0913305bc32188d4911b2264446489f8472096a44cc8ab23f2228444c91f9113e2282455c64502dd227e79c8397113d225e17e8e1c91274634917488d82de190c32288fa84370bbc65141d184360744449816f1e72191446041d183a2086e44988ab113d07460e8806b00da066c44b821b1119225e44988af1e7222fc4388393112d22be44988ab115d224e0e88c7d115622940e88892913b0d748124893912631cc79c88bb11664ccc10d88db04c62272459cf39117601bc43888b3113a38cc13188da916705bc46a863511ad21c6035806f10e122ae1cc81d100d601b40cd8892913f05bc32288b2910b005400f888483a302d463b81d091330e4c460489782de228431f889e82df05bc471488585de08823abc42d22a615ea382c0bd11550d8605d806f00da4d0c9a7416f802a008400f801d1ae231dc05e802108121bcc0b7856106c105be05e80210812406c05e8021081205bc1b28a6504724d2c28e835082df239c0b7873b003a04ac05a81d7017a131c3828f39242e1cd43ab88990c82225a382c015016a017c035806d110a1c142118ced1af2360c6b391128e0b01ac0368c47189230c46268c55031a1ad444c416f817605bc39d88e7002a02d402f8d6f110a02f4010840901760bd4683928d0e0a22d61258c948e0b22d405a81d7017a02ec038806d0e6a3f44353851522d21c148b992669adf02ec05a836b0e764cfc10682f48e0b01c40368d7f1b0e35bc3828d80916b02d40eb8c7311251d5e05d83b700d601b43ab88b51175363614a82911b19239e39e88e2916b239c45a4d6b80e201bc6b55353848a0a92760cec10cc936ae09c8daaa6a306840eb815ea69f0ee41c54a658dee29929a6c0bb0e6a470c1db534b8176))) (q (ReplayFast.packedGroup 6 0x16ce3008d7a886f196431742f38572337c179843719c211e40e38ce701f2336424a848f092e33c46758cf30362193469042f381a20bca21bc1c719ce10dc672833b0b6510de24780f919b2019405684790572337c029877520d6125c077802319d610dc14483731ab6197221bcceb08f2019405680530ef21fcc3248eb9086e15e432ec49519e110de23c8025002e10dc21a83bf08aa0fe4674462f8b1a114a315cd7b18b22622312c5251af5071e01280fb01fa071c1918d6c838f00740e385a98186034406082f3891233b20e3ccf301f233640d782b919be014c03280ad038e0bcc3ba88230b52141c07c8cd9035e0094292851d19e233bc38b8c431f6633b22d4c02508190bce07d80f9090a120c6788ceb1fe649fa0e3ccf30572337c02980f9004a18742d486ff0df21c0409882f3038e073e23f8fad19d9071e324861d19e633640d78065015a43043ba88250f3e1a1438b8cf1260a04d40d7801d0182170c2e381cf038e336a179c0f919b206bc1ce82b919be03ec056802305e516a630e8cf301f233640d7839d0572337c07e80fb015a008c36c860105e70bcc6708e450a4f03ec07c8025090a11fc6788ced1fe63eb2179c38905110ae684c80fd01f6008c11e80b18c4e18bc36c40ad816202b41798ceb0a4e0ae46794527804a008c07b862d0cb20c2429342b9857202b2179c0ad05e6443418480b1015a009416182bb19e63384316865b0a4f4ac46bd434b803a039489842f3885202c405682af004608f407b8792816302b40588cf305730adc7e440b1892e02b4157801d00460304058828919c20ac4671862d05e61a92058c01d055e03040568025002e008c92e80b1057208f435286ab05e60eb48818ce28573189431540b1815a0abc01181010c5a08f435583ad1b5248c2056c0a3055e03bc0128017003a008c66f82c1057e0acc15c8cf319ce338c67090ff22b6030499f8cdb1862446c1b9925d07063364056828309aa389466e90c90d4a33c419180fd09ce335c229813d19d643d46fc8d5a815b337c15c8ce1057e339c88d8383004a007400b925d21fe0b0467980230cb602b467880b109c6466c293810281631cc41a584e70b8902b666f82b919c20b04679865d19d60afc673911b070633641b982b319c6007487f915b19b642e467680b1015a03bc01285cd0af2356c3cb88270b52141c93b511b99be0abc15f8ce7057233841608cf3004a008c144865b0766394418492b10d2635ea87fccdf0582125c67950b9858233cc246911a98b3124c32c8c589bdb06dc2d9833b19cd340623f848319da33ac0389132874f1c5466d81a70642030c05a8055027a03b4672833919ce34041d387df215209046f64fe9827a069c07780030e8648447f44ecf8c8e336c24b851f0c3a102c41dc3c526ad147e15980d3034e07748a187af2092208c28f8cf108fa34e42e68e4500d23384675865d0f7a3fbc28385750b51147e3d6935683ff0b2c85c408181020f1467481ff082a33b20ffc081078a33a41e6883b08ea3b3a040c49525a6102428a8cef0102337c0b7841f19da03948b540818a3e07fc67684950c8e336c0b78081055e0acc99f8ce281034b4c30e84950812141c2928cd7034e3c1c67380d11c8a2ad4670808119b1147e0ff8ced0c8e336c24a84090a4a335c0d3851f0a0e4b4c30e80b108fe11ec6798ceb064601c47838ce707b21cc416b815d06420eec02c925c9e0f0c9c87f92ea83ff191c66d84950812149466b81a70a0e4b4c30e80e503fe33cc7838ce702de0c9c060811f05a21e2467090491a6907fe3238cdb19ae069c0ff5357882a33a29aac42319d944fe00d805e81a3034406a913ea68f44d4263534583ea0a2295ac6010cba18c26fbc28908a60dcc6fb51b187fe33aa8bcc0d3019e44fe66d864718610b9615b82e4a2233ef4674510d9fe2339a863c48509064026678930d19d53f266e98ce29be318b435442df9862339c15a80cd1ade337416f828d1f4633826f6d0f519b9374e1228ce485cb1ac41724d559aaa43c26c7c41d19d1212687c8ce8893f05bc0608621055e0b4c1648ce119be338c0f088492286033c3d987e50846127c676864d1bda33aa6bdc4970821355601885229a030ad41618ce319e603ac246911098bf11ec1df84328c8f191c4c0c24919c9191e0708cdf0c8e317c67781590f6226047e7913b19c2006c0158cdd268a07846804c5f98be10646744d019ada18743eb87ab0f4633941008251268d191e3238c5fa18e011489f464799d2191c41dc41919dd191e6798c5f19d2337c30f81591a0233749a28d7b082a1ecc676883b0bca191c3838ebc9a0305649944c5f8d62429a0aec15d023d176e28a85da9303125c070806f225921260b7861f221a33ca341ccf30d6611fc06b861d055e02fc283884919ae01440d9822f19be0b343138ce118be209433f86830c9a1c5c6758cf11a0214544c0422f836601441938b8d0ee64294856800f045d2e36005800d1be12126202884893c3019c0f08dd29303101412f867b19e6141c30e8067055e02dc29285af0b0e335c66c8051035a27846718b8d1e06286467686490d66035c4c04b8d8c3a161c66c89e119c606b43a18f6b0aea33bc03382af016e11545c68ced1f921cec39081351e5a047466d878320ca05c40c48a9693c30abc16382c919be) (q (ReplayFast.packedGroup 6 0x336c0688ced19ae028409a909f085d02868bc8ce3058e337c1648ce7059633cc30f80d119da02847838507083a436c67441c7a06a33620b0c1ab18a5057607581fe815b05bc05682cb225d02b666d8c3119c6029423c80c1015a337c0ae81c7074e058425e8df082c3336c61880a5022605820e3cc31027a0b7a0b0c4790b861704316851502c21aa20aeccdb186202b466f8479014a044c398815d0b86445431685150f0e058667781611ed61cec390415d897a18b41bb40ad90ba39b41908080814b0b5416b8cdf1cda339a040d0cf19cd01fe0e38cd700a202b403f8081014a337c3168cf3023a336403281ad02ba43043a78dd305ca338a0aec07f014a337c11b801d0b51047607f8101016102960528c31038e335c012811d036a33c424a84090a2a104208ec025003a005c0e38cd702ba0c9c67380ad00fe1874040811d06420d2c67183b324ba44cc67680d1077201447228ce121363364081806509c63e5486081dd104a337414e8408869701fc1a586230c52125c05680810c3a071c66b815d064e339c08e8321004a005c00e80230766466c204434ba2f202040e38cd702ba0c9c673828519e5047616482cf19c633848bc8e44814b05740e38cd70a3e073c03f8081038e335c3238cdb034e02941a58ced01a218746728251049e338c66e8e05050a01946798cd90c52188c80540a58c3a0b2411b82cf19c6337c670917913c102060528c3102ba071c66b811d0102147e6738327039f260466f4081814a30c423c807f004a007404080c10c420b5c33d81cf19e50206072808119da11f4678411d814a30c43238cdb00fe18740e38cd7002e04d409f8e9300be33bc1288249049e03948638ce319be3374676851f19e5029623c807f02ba0c840e38cd7004a005c00e8023014a10bc09e90c719b633cc07b86290c46337c1938ce705ae03041d9919b249d029605280af08f201fc30e81c719ae02b407780250812141c08e8fe515ca337c3168cf3218e1042293cce70c42338203fc0250816057419081c719ae02b40778025002e008c05f80b908f212542478489047a33c46758ced19be06d403480d1064e339c672852720e604d4206805f00fe30c409e8cda8a4f0094283840c82bb057424a8cf1038e335c23c81b5091233b406880ef015a123c67580690f8a04d405c801700be361a0aec1c719ae02b401280170812102c283861d0b3233b42938c310c8e0d2c0728cdb00be069c11b813502ba337a293c52719c6166467680250812138c283840b038e335c07784110a2a33c40da81211fca16cc312c135027a427c66d45b3a2f218740e38cd7015a2b9466f80b10c5a03fc6798cd9090a2ad22ccc0250812071c66b859919e214546778c3f0c8e020409f8cda8b5b33c428a85a7884233ba2ccc0d1004a102c30e840909c6141c0e38cd7015a03bc0da847d214a01945c68cd919be03fc0584527838e335c07780250a4e0b1c16482c519be339c67084090816141c30e8a5320b234d2293c01d22664cfc6c38cec893f374c66f434d81ce336c09e905685e712542478cf10af233aa15cc327044d071e05680ef004a03e407d80fd19b201940e382f3057233cc16582d705a20b546718ce719c2337c8bc837900a60d343128cf10c5633ac6ad848120c10d3615c865d19e50ae60e382b919c60b141638ce119be0d343d5849f0c3a1f5a24fc1c7017e169a1a6c0f919b2071c15c8ce30592339c1628ce106f20b1c66f81e105e602fc05680ef004a4234832826d02ea1924326857508a633aa15cc2b919be071c05f8025046e102a15cc2f3038e02fc07c8cd900ca009415c8cf1090a0d346188e0922f238149a7434d838e02fc1a68da5086f1474208c42519dd0d36012812508110ae60e380bf004a0ae2179c1c7017e02dc07c8cd9003a02bc0d881a5035e33c466d8ce707b2191c679849f1861071e07c8cd9004a0bcc0e381b119e20ae62928408838f007417980c10822336c1e0834d19e630dc67186b308fe030c0e38ce70572337c07c8cd900ca166470e4411869a33cc29380f919b206942cc841119d60d34679801d05e6030406182b919be014c03280ad01de00940118775218241ac41284371c8a1a1467086491bed166617980251c1110de07c8cd9034a0bcc01287151c120ae466f805301f2336403280ad003a0bcc06080c3218220943ba906b082233ac1a68cf3038e339c07780251f160c841dd837302ea15d4229864919ea19fa208c2f3004a10242088715069a33cc241801d05e6030406182b919be014c07c8cd900ca03ec05685071fe633c40d885790eea208c2d64411869a33cc241801d05e6030406181c719ce0ae466f805301f2336403280fb015a03bc20881291fe60eec6788373036241846ad4411869a33cc2418429003a0bcc06080c3038e339c15c8cdf01f2336407e80ad01de0094208861d0c5e1664678434d838e339c07c80fd01f6009421b8659069a1b6445781290b650d3621b81c719ce0d341dc465d81f603f41914659886e0bcc0e38ce701fa03ec19192d48c5f014c03281b11f161dd4190906b07760dcc6ad4437803a0bcc06080c3038e339c15c8cdf00a603e466c806501fa03ec05680ef004a008c38a872d0e621b6467881b1086e33ac24085790eea430483588232092356c2d683730a0e16cc144896119c1) (ReplayFast.packedGroup 6 0x28406180a91862013c03f8ced078203ac66d8ce307521e3c66c930b156d05b60528cd719ce06cc05080c3015230c471a80a519ae028405c80a9186204f466d83c1038e02a461880a1014a335c217822319ce030c03f85070e062194117835b19b2187418290350a2a349a0b3c5cd0b55029605280a9086e30c2052c07f025a499c03f8133025a33ec09a83210142030c05c80a918620d0467683c101d6336c0b38ce3067e0cec1a1833719be339c6b282b30352187411640a18142029424a832b19e10296052816d19da02a461881c7882e2122052c0a102da33b40548c31014a335c0da85ac814b05b467680a9186214742d340a182da33b40548c310142105c67440a1838e3384037816d19da029405082cd19be0acc0548c3122f2013c1e281e10ee601a4675848f0c42030467382d103fe1a0c3de41ff80d233ac2478fba83c3071c670806f02da33b405081e108161884060840919ce0b4434141e1a15a05b467680a501420b3466f9179092e123c6798ceb0d6601a40f0840d0c3a0d2470e8ce683c302a4618804f014245e405282cd19be0acc2478ceb00d2437c83280bf038e338428381e119ce07fc38a83b91ca20c841b98383044e336400782f302e907fe28380a1059a337c1599179015230c402780a5091e33ac03487790fca209c0b68ced092e33cc35990410516125467880bf038e3384621868119de1924288851b2611078605082cd19be0acc8bc80a91862013c052848f19d601a43bc8827092a33c462987bf02da33b424b8cf30d661c5c4398c430b56339466d8cef0b8e056c93041c782da33b405280a1059a337c15980a9186245e402780671c8a187420b8ce9078a35b481f8cf282db029405082cd19be0acc0548c3122f212240b6816f01820b4467081c71c8a187420e9110838f05b4244816f01820b5c146416d891202a461880a1059a337c8bc81ff051a1884670816d0c3a3ef46748033038e1fc485490ad00ae045c83441c7891205b430e840b077a344c1338ceb19e607fc146862119c21934052843308aa1e040e38cf1035617a466d41c78a4a177c718416d84ce33ac679848903fe0a343108ce10c9a0b3466f81e1014a0284159807f0fae1eac3d9908d0fde1f94136867f06e61ab42618455086a15d40b681c683ff099c67580690912029405082cd19be0acc8bc81ff1c8a0d2429341ff81420b3466f82b322f2099c6758069015230c402780a50c3a3ef468981ff19d233bc019851d20da189466b4349814a02841668cdf056602a46189179009e01fc7ca8f8b000a0c84193906d0692335a146cce7091206cc0db81a919ae33c466d85251f96177c701426787fe187416680a104ce339c0528cdf056602a461891790f7a141c117843719ad099e1e68489014a02a461880a1059a337c8bc862119c23eb41ff861d051a2784674841b19de14749868cd7036a33c2052c0a519da104424f8cf3090646c2052c3c319e202841668cdf056645e40548c3104ce029414e8ce708fe11ec6798ceb00e20f6224fc41119e6120c675907908f202841668cdf056645e40548c3104ce029414e8ce70c4219ec3de4411878633c405082cd19be0acc8bc80a91862099c052829d1d3a339a1e1c0a1059a337c1599179015230c413380a5053a339c23e8485090233b46798ceb05ae41e2052c26719ae11e405080a91862431c67983c319e211f42408ced19d641e41ff80a50d2245d466d43c3a18e33cc1338cd7015e02848bc80a90f5a145467483a719da02b46c08776874f02a420b8c3084cf02a4618807f04ce10dc0964267815230c403f8cfb086e04ca08bc32100fe04d408b8266859b0b341d1c34b19d90b361d182cd19c20b5467980a122f202a461886b11ade33741e186490c9a33ac5048d8e851b0a347198a0887470d2c6768489069f05bc060432b865633921a5c0a91b0d0cae6f681b519ad02860508ce2851b119c26142658a12336a050c49f014205bc30f826519e502861468cf302de02a46e98cdf065644640608ce101420b2403387d719ce42b40548c31083a10946748cef0f5a431c6258cf0869304d4095432b82de02a461880bf22664d52146c16f04cb0b2c88441cf856e1dca054d0a71b8a0994679816f015233b40728489018233740e786b1055e45e43238cdb0c3e07748a18fed215a0a343e18ce110e60b3c673426582de02a467680e5091203048bc82db00fe0b5416882d719be33846738dc519ba0954195907b04ca0c841938cd702a204aa172c2e502fd02a60e7807f0152335c6c98341883e33ba054c64719b6069c15980530d6a45e4054841f19de0d04860874f10e6339c6728285049e33cc7678cdc868311ec23e9008815301a4675806519b2019c67080a90c8e336c0d382b322f21ef41ff85070c3a2e3411783212136339a19ad0ab0b4d0b961b983a285bf0b7c1a4832119c645e403f8ff119ce0d2c1728ce5067e0d0419a8cd722a63fa4635434b99ce33840368cd924620de445d42e585be0d24190917900fe0dcc18283a30fbe4574854908122a60d3c66b42df827a444a14eccd7036635e20ffc41b222103462fd8618814330c48bc8ce3058e337c1658cf30c3e0b1467087d70f5e208c3f082c919ce033466d80a1255a01fc096812b0a0e14941908cf10e2e3564436887506e615d40e340a1819a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42c48d4349929e041452a434580921e321a1c66f15250d060a287a920a2222216ec48105b90cfe02381a0866b02d40eb432b84f24cd482591e485e705ac20642e5981e159c4b642e1a54e1b6216fc59b18c215f2166c6670556124c6af42b99706303a14ec6430c7a304a14bc02705020a1c168908e851b09e4155428587aa1142133c20f2375099626b84db0ba508be3438dee82cb1a2c73e404380860592113c6c509e9089610692f68433086478e41ff95960e544cb41e783ce041c084898483cf26cc0828a5883c3121c234844e83a701c424880c0839f38546d881391961071e2cd8bc282ff165c5ec416d976e16745ef414197c209845f9413d97fe166c613411f860a495a08dc8bd023635840a38c668237050409d8c4e822f1b3c36b8354815f10b4848857e815b10b458c88948153145424a85c2814f1cdc05940a587420bec08c85410661028613c8666812f110c3334081a18600a203fc46f08ea037c04b40338daa1b341a9403184223902015c0d3039d00466eb818d19f9003e491893d07422492006c32710c24164975400788fa032c22c857902e21e5c83587f30ed610c4003807a800b01246b440038d421aa424986668003000466f8dd30006338a000c00121720e8a001c001056a339c1588ce1056e33cc1598cdf1fe23e8a000c0a50142030c0548c310002004400183c113ce11f423f800f19e233cc66f8515053a0202001c001015200ac05080ed000a33ac66d80a519ae30c40068cdf00061d6c83790670f7a0ffc283861d2696217a002c0a519ae02a424184810009000e66d800d19be029466b80a9186204f401580a101da0044061805703c2000c6748fbd21b618742838ae51fca217a006c523014a335c0548c31027a00ac67180110142030c05b90f50eb61d8c857874f00623384877800d19cd00c63b1874f0eb61fb40158ce3002202840618f911f46187467986b105c221cc1458ce717723ffc38a86490cf900ae0088001015e029466b80a1018602dc0548c3101d6039c6808ced19b633cc23e800f027a33c466f90cf1c6a339a008c001015e029466b80a1018602a461883210022337c1a680010642004466f802b08fa33c424d80af014a335c05080c3015230c407689e720ae1454217402b814a335c05080a9186233b41e080eb19b621746714011864202bc0528cd70142030c0548c311ade33740078ced078203ac66d813d21ea07fc84082df0eb61d0c3a7906f023e141c008890d19e50046050800f19da03ac67183c119b61ac4242887319e20d14673400f815230c423e847f19e233cc3168334800b33cc0568cf08003001466f800f014202dc000813519ca0ce41208bb907663c74008400182da0002006c1df03a50006007800519be000405080c3015235546184001814a335c05080c3016e02a4618806700ca029c000800b19c2336402b83830eb641bc42b811a800b02a4618800519ba077405080c3016e003c018875b20ce089c190800d215e00ac67181d319c2450c0528cd70066426c11281ad19b100360028cdd03ba00c43ad9067044e003c05080c3015230c40278117001a20c2018c00519ba02a46188031014a335c05080c300ae04f466d8423078100160528cd7014202a4618807f000a04f466d83c1082e33a40bf9049038e019c0348ce1262e33aa0e3c0a9186202840528cd7027a336c1e0841719d210bc0618d390f5a33c20bfc0a1014a335c0548c31000a04f466d83c1082e33a4025817f01ce338c00780c32286089c30e8117050a20ec6b68cf282ff02a4618841719d2028405a807f03b608b2006c06700ca00346708cd91e56089a002c00f006600140b6c0a1014a335c0d38cdb078206d467880a91862105c67484210f5a33ba002c02b19c6029466b80a1018602e40548c31009e1dcc8368e47215a00142838297228500ce0528cd70142030c0548c3100ce01940538ce119b23cac82b402b801e029466b80a1018602a461880e719b6069c82b83210056019c0328e648057029466b80a101ce336c0d380c3017202a4618804f20da000c019907319d2141c87c400f8142030c0548c31009e029466b8ce7036605fc3b990ad20ea20c43ad816d01720784674802b19be0c9c7c582b90c3a003c52985070f8100ae0b680a519ae339c0d980a91862013c05080c302fe20c43ad81e119d2071c015803119ba079c05080b500fe08b61e28028838f05b40528cd719ce06cc0548c31009e0284061817f00fe41b428481c683c302a4618803303c105fe0b68ce7014a335c03f806700d200040068ce119d605fc66e81e91f7e33a40f0875b20ce0ae46b78cde83c3028406180a9186201fc20b8057078209920bfc0a119ce05b40bf81c799b60d2c1e0417f815230c40328cd900d233ac0058001014a335c0d980a1018601fc09e85f721ea06243ad876102fe3d443ed906f0f3e0dcc678885f0e8a16741d2416d814a335c67381b30142030c0548c3100fe0c840b68cdf038e019c034800b19c233ac0f781e119d23efc66e834b0782336c09e81ff8236415487a41e1814202a461881e119c603ac20b8cec83c3071c0328cd900160c840528cd7036602840548c3100fe0e9c1e08cdb027a046c86a87890312457417241c78642029466b81b30142030c0548c31009e20c43b9879920ea108c0528cd70366) (ReplayFast.packedGroup 6 0x6d471c490b8bea19b43ab4227900a089a484c0a10926380246ac3950722261a45fc60904ee198a45ecdab195522ee13c82a88c571b4c31548b3926e3012457c4e70205225653e85a514c121d65de8bfa90e709bc714486da5a63f52435c4df0a55219680690250769217e0f389090216247242ecd8d0001216e7c286b11e650a4e6148c2f0c663082147ccf7051e0a4c7554857876a497452b4057805e03340a180568b5703ac26345a98b5616a2428c2791d4d212636b84db09ba280c18e483b8da21b54318482388e6417c23748158612451a408c14d03a901f603e907d21111fe624684c68fe7124c225413f827e31123f8c2d7076d1fb64598955136e041452e47e584e619923f0c6d50da61f7e09481028fb7190c59542d3822e0b4c32847c18f8226323ebc20320b91f064d283a113151efe402888e8f5f1ebc4da8107020a296a3d7c9531216042c48f46ef8206318a2b2c5651cfe1ac475045658d6a1abc740445f961e19e458842bb857e0aec76243b398fa2d2a199c6d10dae4d120f8c6d50da21b5c0fa917d25d218c20c2c0ff0309047e2ad840d023e1b5436881f124f1047e2ad87bd24ee1b54330811e85cb1b8c36e8ab0823f0ccc08f855b0ace159409a87bd0812125405f80bd24ee3eb417b86d709d60b947fe91cd24ba43b4144845f16ae2c9429686c307662cfa361c4e90dde2b0a22fc52d08be2afc3848867101e2c84269850b0b2e1694604445f88be193e3218b1c88bf14b437084d30766392c434886710b6203c2f886c30b4a25ca1d9c4d30b2e142c408881910b63e3c325864f1e350b963de8409092a38a405e840d24ee3eb429682e507661f043df8e290a5a1b5c3d78b6b0a06129c21683d71f02117c32187f9179a21ac1f98f9721da23523d7c7d70c8a2d9c3d7864316c91f5e2cd926e8f83103493b8fad0f7e19145e986430f5e2f1a3dfc6e109a6165c73843b38f7e134c2cb83b316f630b492586e715111efe5068bdb16d22e0c94443b38b2e0ecc9398b8087671b9c1d98b0285cb1ef420484951c5214b43df8c07178a0ae41728b710dce0eca3dfc52d0f7e30245e085a50dba134c73847bf881a49dc7d68b1b0a5a0bdc37084d30f7e2dcc2d2850b1022216c2f8864516da1ebc5b747bf8dc214b41d987338b4a2d021d9c4d324be2252199c11f0ab610243de8495081a49dc2b385650da21b5c39b8733066647343c9850307ae0fcc1d987bf17f2190460547bf8c8619145fb43b38a5a0ecc3df86e109a6165c2858645102620b4925864316e91efe321864517910ece59283b3015a1ece615864118310ece5be864116ed02b62cb84a70159047e2ad8409092a49dc36886d707661ccc19991cd023d1ebe36a86d10f5d0ece2ad84090f7a1254714840d24ee3eb42b3856507662f8c71487b30c8a2f823d9c6d50da2190c31887b30d810ece2ad87bd0812125471485671f5a49dc05e83b3081a1efc3e086d70fae3ff48e6925d21da190c5708bb515660e8443f47d79c5214b4810886f105e492c57c47c19c522cca3dfcbf50f7e19145f947bf8daa1b443218be90f5f390490386308767156c20487bd092a38a420692771f5a159c2b286d50da20ecc39983bb0c86191431881410d821ecc3df87af17d11efe3d791608f672f743d7c23f1c810eee5c18bf48767156c3de8fad24ee102405e80bf092a1ecc71485670aca1b5c08f83b30a060fcc3d743b3817e02f492e90ed0775047e2ad87bd0812125471480b9017e1b5c39b850306660fcc08f4333817e02f492e90ed0765047e2b3856507f2012c02280490f7e047c199834726a11efe1d9837f07020aac0d087bf13760e6c50547bf8c8619145f247b39c52159c2ad85650da21b5c7fe91cd24ba43b43d783b30e651ebe3d787b31776190c5da47b38b3a2fa43218bf48f5f2f7432182b88a6314c440a47a98dce486204ec0df01391cc601187308f2f115c62f437b81d60dea2edc4950bb51e3e1458a268f130da468247798c024c0a3b1c14b252d1d860c58efe8e9f037c98e474581e22e1a3a1c309256d1cc600b92c48a8b005c85e413b82763222293c527171114ce2a285328e5b0c1c92c46b3878a4b6a352c4890a451a8e72692dc8d171ef486d84728d0b1984333849722591a0e351825a8d0335747738eec8cfb036c80240f5835a03d233dc025025516d683a90ad221e16d22d3c281052e169c05f92e10815197602483c708d60fe232cc13f21a51946367911e836f06dc38b8ca08af71b3436a82f28a33174428c857a8c9b16746f44647870a478c92e462f8b3637a2315d1ed0b1518960e5819c8bef08d411c86a48bbf1c6c42886b68b67152452245418a8228122d6d2f51cc516ae2d58c250cf230aa2d5c66f0ce6308a2d4cc29185e19b4616437b891a0dea2d3c287050218049654599a5fe111c060457f8d261e4a29ec6670cc20b4435445278a7a2522291c5e50fb90e8e1d189b119f1147e2fc91e08a37039c0ec4509a67a05aa1bccec506f23b52105c42d0416194225ec2fb10b5127e2dc848389be3ada21bc0330c6110d629c8e4a885f0d64333441187c20f7c5b043d587222bca1e1c1a703850f060a287a88753051444443a7820a04244c943a5a28225ea1d1c073136237ac14c8dfc869b05ac204434b8046009c94d8e8507f50d2645f8349020e)) (q (ReplayFast.packedGroup 6 0x169a19bc6431265016621a89c702261a3481088671f361014383866b1f6e4bb42ca87db09be01642b9872d0d21016626f84050e0205bc295886321da0cdc02c4a298b2a14946ec486389be0c8a348c4d706450166348868f02de03048948059113d1cb60b790ed04721c044608e29239a47b2346c239024e0d8c427926b242a20ec3468691076d193e3218a2884cb08e438082648227271c39b873f0225143e39f89c686a7162c13783b684cb0bf41ae8352822708e4132922914c610d4089864e886b190c59b4113a042219c4078f9b0dba21fc3d4859d073a19ac41d93130226143a132ca630c861c1c43189c715b60e741b182390e02048c21a816f166e2c74586859d21760994441882f0e5a492c52a8afc94c7190c5a5454589b22ac2299c99b073627a2285c54f0c86491a21ac9c70e6e2adc299850b156e190c21a89328a17142c1ae8643150629d453190210a6221ba285cab704721c0428582fd06a715141a992b321ae291a285c6430a152ade4e387370c862ada56dc36304721c040b791231076125c34880c12252017444f4ab786c608e455b4abf85de48ba21acb37086a2c72285ca8314ea142c5314ab7966e2c742858b4a956b18fc51f863f2345271e32188ae8a730e644e3450b899a167429c87010a161b540198357073a044c286450b8dba1c04318866b0a1642fc70649278722249a559cad5072228fa458c8b1133510de38082c9059610da091c309024522be3228b468d3f05e4457469d8d3e1a740604ab1a4764472549ca93159d22c61cc8a388a8b3f8c112830502de1c0411c83570a8a05ac4584a93872228e2547c74325b12a2653f89c18732270253ec4e118c91d4e04783f88b5f16bc43546bda07a137c3a986bc909331dc424487b98ee29f23a9c57317aa21ec20283fe823304643a94a7d909213fa34ac6950d2e030253dc695091e1e4a539c1f5050d29ae95d91d894c3135c6324a5b85ce0bb4060445d94b6117422c84571a7911767a1845d1a7d296e6a08f4d08b63d1252cd2af07f129568e6808094a709647668254948b096412a80451d99289e95291ce941b2f548e742658da609923aac2e3034510d66ea87550869282e22b84c88bab181c2ea4a0585fe0da482249e786b238024f0c0950e16381c5c98f4f0341277e21492f2937702545c981a1085249a24dbc7910efe04324dac095055526ce11c877893631cf42b649a99f8615fa217c0df0985021e5ce817d1d6e110c1c1842f0cca0f6425d808708e5264e13c92490141262636b8c3886ef0ddc1c18b9c86ef110c04b86650c020dda24eceb722961b4c2218097093a163a4c3c91d1fd600a24c2c3590db1260610a8de092f71a4c6f74973811222ea4b0c275012a25841e483d308e925869078383034125561f384fc82bb22ec13c815d0cc916162c2812c823f047c18e494f990632d42e68cb0929315d40b8493d841a3c72491c0950559246e70d8e16912b140c36b831a8fd7382c3698eb68f83198c0dd47b384f23aec1c586d5060a1dbc700462589b23e62294c6610cce0b4496b447f859e0cca1a7c4a7095a2b6a08fc6d70a050476948919a800f0d3c3de8fad00b608cc003806b0052092408f811d08fe14a43128159033918967e88d750e1e3d1c20a8f548abf1abc35a8f348a531ef47d6811f084d11fe312842788de1e121a7c00700d608dc02e840701810cb68be82a6831b19045794007846e0174003834e81df47543d9401180da0302003c233046e08e4123805b049218b408f8243017a3f8400381591aea04740ac814b091211e400881591fa21224203870f03961ce41dc928f0832393c0778d3d03221f0479b40ef883e370a008cf47002210546a94011802210547344011882a018c7168f331f0a3b0c42d8051035a032414c8f9e800f08cc02d8fe10472001c64f80fb0161001e08f824700b6092412182331fc203bc244848f0c5a12543138661034604741568fff031a11c41968d09084e004423f891b000d11fe20a8e4e884f3bf47a28eb113be3d32003c007082a3d0a003c459000e3c044d4418d800235cc6d88db51afa36bc6f3818d000d0f6e539889514d50f5623f903e865b350420a8d3c827b123c98087bc823f092409e811f008a0f14543840b0a52148405f80b900be049c819823c827b01141e28243027a0cb408f8a87081602f405f823d201e0d2a08fc32d008a0f1412183d507b602f41198f9301623e4c08f84fe87b70f141ea84090ab60f6a196c247008a0f141218fb100be0b8c05a80b90816102411983db0f5a0cb21edcee507a90cb61e2840b081200a427186270c5a3f9c1ed832d0cc6466c1568fa687b704742c643d59c820fea196c3c50816299c72083f8827b0114491805f008a08c41e282391ae20c2454382471b92138c964840b25a644041eb824300aa482c74c852d0ac2157c19683db020626bc0b483d5027a109c3f58805127a19145d1493d9f9a19145f64427884e19142568c00827b2e845f58a85186604f48d9839115d90f5631d863d151e302c5d68bf11866166c61791b307a9248e1e28045016a02e4876840b081208ec313821e923f018c0348d0c8b07160c2488a7a85cb1b84172451787422b5210fc21f0a2d247627384e500511bbe36986ee8023377c6eb8e1319fa386400881a5000d246e08981a71bce) (q (ReplayFast.packedGroup 6 0x193e17780590e0e0ab480789e88a631a4439b82ef00b2190c16c816f076614c4285864f0406083c7c9850313d6436c360464f8e6e01641d982d90c9e27ae3358b591695193e17786c1054e0ab406f81f109120d3420487810d9e405a298c6430d221cdc17782d90a621c1c02c82d909ae1bfc1d9900f06e22a8c44b86e3268a1c24154886705c61f4412d8223191e0cbc17d864e92cf2fa42cb8bcc8d231a44720821509f713ec34845318a9e1554321850b201e259a16cc2d9006214c24d9c1bb12fb27bc1c98ad48a6314c486682d88a6314c4322921b232214c616c803105b2433416c84fb8e0e1cdc5b042d98c8619145a38737138e13ec38382d90e7e1c3a16cc2d914c613ec321805905ca1c244378b1d0a6227aa348c64312fa1a3227dc4fb0c8a190c39b8b4689f726cc3488a050c86191427d854906322e62502c6911366281450a820d0c8619145088c1e942b190c34889b300b2191450a8ab9041a3e5c43387d11e3a016455c86dd15d20bec1d08b59065e19ac111883b06392856502869113660834508c2ef19520ab417182571e3a45f2502c9b30f121a4218cc20d140a0da465481f1063127d61ee8b7493d30b8c1b8825c8d23298c34886430a922c32348c643115e26cc3218b0d247a2d141cc899b0d2227a44f5c73f166d27a6810886f105e27a457e8d4d249627d459549e9a042025471b84cf1e322caa4d9c6430d1a22bc4bec9e912320e6c4cd4897816e08dc523468d8d1a27a2344ca1107262ba227dc5550a922532264cc630c610ec631e8aec8477184427d405989921bf402c816f047617ec4d987371bc23cc48c69245042a225c18486d901fa0ec434448978bf62dc211dc059112e08ea494c08f064919de05c82f48477132439c823a87630eb45b7423b8476132402c87370762084433b854c876308ec02c83b10af61852493cea703261a642254921808e068a364c5f9078a49e21d8c6c913d601641d888970a99174e12e833904ad0ec626486fd00b205bc58c83b10ba60fcc1f590ed1a6617fc3088e3f02521b2449389290e520d6c4908249048a0a9c5909192925327ac02c83b10ba61b2426483eb1ada46cc1c8864515a9249e264873900b22c644f58676912716e469343b189921ce42e9805913d60c4436483b1112608445b648938e0e15cc02c8893064a0124383857300b22c64264861514520ffc7ce8b6d05560ab417382ed2502076493281a3235d224e1f48ab109c624a21d8c059163227ac1d882110ced0ec609383630d92174c02c8b1913d60c4426486fd02de0ec41f883e91562248409183ad22fa2db44da916c8763016458c84c9024e0d8c37e8615064a3bec765804500920ec41d6815f04ba4d141558fc68d931cdc26446778c7a25f22e9c0590c36184c36a85fd02de1f2426486fd02521a241d6821111f515363228b868993191431e84c911262d3a264c54d00b217e426492e70ba515363228059112e01644498b7b0a9a2e1c2fc8abf0ba5153632280590a9a17ec8c688930cee0e5c31e8a148cef016479885fb16f60f142e9454d9126016433b892716ce15343648b4e96cf224c58949278cee04d45bd889300b217e411c92870062125c5b3830511f519de33b889316e519de5bd889300b205bc2fc8239250e19dc24b80c105962e245b38305124d2e2638082390bf205bc1b1812304aa2afc3e44b878c7a2a125bdc64500b2224c2648b738c7a2d3a364c6df0e1221a440281091bf61b241eb81fb0c3525f61cb8391073227740dd897c96331c0c0b785fb1bc23cc458c918d248a2dc63e48fbf21d20f24182852896df191431e90a096db191431e87b515092dae72087c9a48a085c01446c98e1221a440287c90d920c525b3c70125c616149894b658cee1fe25b0c0b3245d2c860b7825704ba0ce4907917c963317ec9154af98e9e32ec06e923e91270164449889786ba225a494c70312512afe1e2861291271c1c02c823b0166016455f85fd11252afe55f92c889f713ec36c4ae5943209ba570d1f705512b6e6598db302863a2255bc3e90c252ac60b78a838c360fa47424a75a20a11da514c5fd10d916b61ff8fb308e108ee02c816f0e02398c72085f9009627ac11d80590b5a27ac514805894ab02e40eb49eb80b213267318e41009617e40b784c913d64b9c26b92bc8993398c720804b02de0fa4876804b0bf205bc103821e84774b9c93c823b099128a673185f907d2174a4f5c40507ed276e31e8b42918327ac1c98ad08b4f169c4ce4875a252095a02cc63d00b1218e177908a8e5b0e544cd469187222b3a346c393159d01663218059168518ae17782791a1d169e1cc8a3a8a1f21d45ee44c99f264af21d2c275054d0d4e1d2839b072a276a1a2c3ab01810cde59b92ed1655099627f8f9307de1412089c46f068a11ca02cc9c70226016491e868d0e6e099202cc9c702261a3402c83370aa61cfc21a4059938e1cdc188850f00b10b663218b0c80b3298c4e381130d1a1c0411c88c10e0e10d402c919f10761b4c51482d90ae614741ad839d0caa166c3ed8e2906a647b419484671d790b6638082390226271c3468059107628a4203919f0c0a1b4c21a88c102de14ac094912918c61b0424d84c90fb618ac16c84bb0676291a264c6dd0b36132216cc6c10da618ac2c58469097609bc83c82d904ce) (ReplayFast.packedGroup 6 0x25bc4bc4b839eca107465f4aeb989a16a47a0496f8c8a190c4b74677817e19da1a9cd0506a5274657582e31237038c156478f85fe4a9c14b878e90cb38cc30092f30d0e4bc2007c7210ae64034432891b001e2e0a48dc31b0da21b5c80689e515d6093412180b712364b5c97789d0925f24bc2cd893097774aac3304353a01a0d4a5c1c4bf0ae61c844a08f6e8cd3103c63786688f1f1b544b392a682db1e3c31c863f182905060b681408a1f16fc2874af38c0e2dc47f086a892cf1104333468f8cda1a3a3a4d22d0b19143e15c8f5a8777111c3a4416d877605b4319916112cd05b60b68bef0b2e2f421ddc3bb0c66143a1ddc16d18050ae65c182b90776165c5ed4a178726285a50dcaf314352bae89d831e9427284c1c98aea974741c44b448bd917a383a4fac9f517311cbe3978a12831b06345754ba194de0d623a6c4cf0e99047e08f8572971b178c25f465f88d60aa432f91c8971344f44b4c969084a106420f8cc296df180453ed19914fa00a246dc3ff1ada3ae246bc8d711b63702450c60111412ba6994831e957312fc3de848908ea022c263496996de105420e8cd0928b2ba460f896f157202945e44941928a25a425489408cd31ef43344b878f7a1ddc75c497992f219044b84945894e12b44a243eda4520fb22afc0710882157a5bdc7bd0eee15ec33046698eee19a25bacf8716fa2eb49018c0a8007000c33142d185a20a025b9cb711f8a000c3038fe096e3198c332807106b12dbe7bc842319892db6150838c96cf12242d5407f8f1a01fa27dc63b0c8213ea590c49521f12c66120927892d72c6421184151959256e29f864117962f9c2d28c208a7f2f5c5f885a5185d0fb61f685510a6e256a1f6c96b0a7e2f120bfc3ed097d05060bf814093ff098c4ff49c5938a0e545754af387262bca4e4c4a716f909864e4839515e505065e18c0d0b4a05020bfc26102fe050258cccb1083a3d1257cce3f21da34ca576cf2909fd2afe26c8abf078e1642573d0d118c64af2570c923136a0b149a24ad39f3a442c21f8179005127de40289f68f6b1ed47e64a35946a0e644cb488580de01ac44282a89537483c54d8028876300c41d843a5804e0bbc3eb83a4959f00c47bf45198b2e146255fc4d9258643da55ec0b30e812ade5638a3095633f6c13743a7a32e0e9c4954a9b82ee215a4fcce071ad249ea4f6c9ed1439254678e835290bf12b44fc41e790be079c4a84a6385de298a544c2c70479243e1cb890e950b21242814a7f84223212531c2a7055a3e449124a29a30e2cda27ec40d079e13f2285c50b245d1b862fc8a28886f0b1c21b46c38dc21b0a00cc01f0031059e23e8166896f12dc23b4731804a1cc2515c5fd156d247e032891e88ff0dfc23f4a1189b6405a166c2cd0cc5208603593388e8b06c4410434b805e1d1200cc0190695059e0d58166941f4a3499b4a0580d23cfa391d28d0e4527b61cb89d0924b2a541ca898a920324041ca892493bb26641ca8acc939f27b41c98ad2938f05dc50149c1811a45c24ddc405254d0a2615682890555260e4da892305130b9c1444975804a47ca494c3e107be24fa08fc11f07ce0fbc8f948fb95362c5a439d0030f19216e109831e90b30bfc3c682131e39157e1b492be8467157c42d41f9846607e23dac3d713751cb63968ace8f1f307c31a8c268d230684930801089bb04bc26e84fe83f309d40fc468f8cde305231ec48d0d4d15360078f3c84cf023c133432d865a095a29cc26f0b1d05b60b6859b177d13ee27d8a0e8a630c7c10992be8a1706ec242c8fb0f1e272a0dbc485036d07de0fb81c90a1513ee1c98ae6863332a410682ef1f220ab412b825506d20b8a16cc177241e06841c6819d020602242f38d630c4107de0fb82d90e0e190c31e84fb0a9a29fc05386430c7a29fc18c863d23fd13ee31e864505b22d3c16c84fb0c861c1c05389da89f707dc27d82d90a620c6618c83b185de45ec10882ad0e6e2be218cc3ed22f50b9657082a683ef0c6416c86430c8a18f41728c13150a2e8497c8211231a152430d85ed0bfa0f5c02c8abd05f21b8c5d0816f0a72216438484cd099e21a45e78beb100a37ec4ba8391076207dc0478f168a6318f432189c085cb14c4172464f924624a415645318e0e029c285c63d0c860b645a142e586320b641728337a31a0bbc2fe92c8863318f418c82d9066e153448c89830c7a0e6c4e743378c7a191416c84fb0f690c6631e82d906320e441cb89dc863318f416c89cf072628aa172c63d0c862a2216cc2d900620b9216cc31905b2191417292930a750c6616c864512f90b964e382d98e7e1a44018869105b2083416c8f1d0d220b641778ca906320ab48be82e304ad0b6632186910e6e0b6402c85310c9e142c172870910ce3e6c3478a050cd62d2c70683370b2a21ca502c20302de083c7c982ef0d82436c28149e9a20a0fe2347c6430d221cdc02c864f0a160b9438488671f3614c417782d902de0a9c156827113d21a3c93b801b0d7228145088a1581120302508c66b013209ec4398337234128161f3846f259a16fc13749e985de0ab436080df1f5a136c4f489230f0127a63a785028c9f14c434882d90c9e27a4348820f05b2101426b816f24ba0c8a4f4c64f041e135c17780590e0e1014360900f06e227a44f5c3f90a0527a644b816f2209)))) (q (q (ReplayFast.packedGroup 6 0xc045df825720060fea180c36906d6216478e82e18dfe084c2b78ba285a3420c2f481a284af0c0c18086d518ee0b442218410809b09842a0800f06d20dac542804d041a3c7418e83b50dae1b44181825703ee2b84626885b12de212c6dc8cb90cb604e420384230ee2457c711425794f6095c2f4920d0e16130a12bcc7712d215bc2f384050346023c8f9404d84c22a142a0800f06d20dac02681f704ae020c1da8c4d0a65020e0fb800f06d6020a12bc261009a07dc542800f06d20dac12b83b5189a25a44b7884b0a52147437f851101de13ec0c6425798ee2a14007836906d60bfc78e820504262a6c3018668810712e45a4404d84c22a14007836906d631dc31483b5009a020c1028213062e2dbc42588791899020e244842e809b1804542836906d619a44b486d70da20c0418b856f080a0b8402680830f1e095c593883a8f1f18047d380f70cc510be18e8c77085e1e3c7eb915f034510be0268091085d19ee0c6872f12b6098c78645558f720bfc78e820521f202fc148922089f729cc397826309f514ce4b7867b0a962c52130c00f06d6155429989c50c82098233dc5e3170514ce78e820d0a6515562a0800f06d215543dc88790a8215543dc81f71e720bfc78e820504263e4c3554555801e0da433d855510f3191432189448aab003c1b5836903ee15541fa85411ed225bc32286431582270a33dc5551e3a084c838455583ee003c1b5854106d218a41da8b77109619ec36b8301062e15541da800f06d60da45bb8b83080a1bfc0fb8601112a09148cf82cb112e0bd468385e723e6013404988791201225e05a80dd009a0b8244acb83080a1bfc0fb860106d20dac12b80f71ad60b8402686631f4e179c049896f10f3191432189f50cb5212e2b78527170519ee1da81f70c0231cc33d46298c02003c1b4836b1e720bfc78e8669040a084c5b784890f7a0d3431487928d571ef419187928cf72e0c2aac555120119a64b48c730add196e6dc8cb902863a322afc97107c2254a2a6c4ff1dca1b3c89b4541801e0dac3a044fb9bfe04e464e4411882201248e544b581de063439782631b3a39dc09b8dfe89473dbc2118cbe87270e4c4f8421b8c12086a1a9c3df07c22bda19eca5522cd0c7e8ed847484370d6432d806f16e1057e099815e801f003c39f900d001e1cf410d831f0d4207dc1da8aea863f0c6c10d86d5063e083419e83010cd10a567828eb5052a351219ec3530daa4d04298801b0dae003c19e831f041a1046181878f206a4a8210dd00d04360c6a1c9c39315ad0e864be863f0d19086e1da800f0e7a10441a986d706060e8410d87891902072c29881a3033a42c40af81630856157c14b8bc3078a07dc62690350b161764077818d0e5e098c7828499882a3c221d0cbaf06061044097800f0e7a0c7c10a86b30a4e15bc1da854d076a3cf462683b3074218fc2a08aa8882310145d7433d896a2f04251400fa01a003a148c0bf07710a1e270921c801f0d4c148833d001e19ec1439045195207c418c4287867a003c33d83c5004e0a1c0fb83b5112a3f0439d8c4d142613ec24c8405082218dc50b44998e1e15ac7b284991e1519ee30383cd0cc113ee7b38f0f09330f84355441195de2bd219ec00f067a423c1a9802709f6104424c83b50cf63d02355cba913fe2b72344c879233a2e7a24cc353001e0cf484781f7189a485c01384fb0822126227dc20d130512661d98aa50c6626ca208c405067a10441a9446594361904509441197860f1455c846e867b12641e883c508ca225401386ab067a0ed420884fb0d11104625f86410c6e2de42088bff094e3d8a355cd050d5512661e883c506a622545e1800f076a101425f866103ee212c387856b0931212e2018405078a22541e8801b00421bcc7e886310ada08dc3c4831f249a4a8412190c502bd1aae1d9864112f919ee4be89cf0cda2302294cdbd18a2105c6dc4499989a2dd47b7433d841a1e244e88a88801f0d4c5e1800f18ee14c41e2833d09321ae42374499878a2d94237400f86a6003c148cc770a61003e1a98bc3004e0f141e88895001e14a439d802725d232a40fb8c4d004e4ba41e783c50036125c1da80b310b63d847828499080a4a8c355878101360b2c7b18d451e4a116414889fc8a534bcc5dd820d0f12298a007c02701ee0d4c24b800f0a521a848b286a71fa20b2c44b825b265a2eaa294c3d11786125c29e83c5112a0f3c1e88bc3080a18a47e8856d0f1214a2007c3c5112a0f3c5e183b5001e07dc3508c4d080a126624c8b98801f003c3c48bc307a20f3c18d86d10a51003e01380f70036003c1068a52801f0f1444a802701ee006c24b857314a6212c215867b15d2003a5e1c07117830f34298433d867a2e4c2988607177f0a5c4b344998b1612642e14af3816e02e4354465b8d420d6432d80bb15e52ebe0b78530975710ac0ac81a2964f0b2c17a43a1964e2a741d08ac897232e4498a4879975e21e45d549db8c86276a425cb89259e096a299c84b0c8214ca5decbad0cde2ec25cdd32f054d2e662b5870f0b7e0ae47b94b778766190c626485b97322ddc5cd455f90b6157c300831f040a0b42544c25d15120962168c66705a219825bbc3dd07c22dda5ccc3df07c22d8a4e1cbe5173240bc4e14293909618fc299416d82da0a4a2b2c56516b525e60de8b3e92df) (q (ReplayFast.packedGroup 6 0x3c2424395a4ba474c7c982d900510e4e02283f686fb129c4d542cd84f20b321b5d33100920a321b4c00f23110d760da86a2866302248db43179cce0832180c963085a251a14ec3ff1ada1992114c43d0181089693f8d7b0cc908565818b57085a2cca106c1ed045107fe19f92a0825f1a6c34c80c0823f47b47ce4119897e3d5208ac42d107103be36a86ee814b110c5ce858f0da61c94705404d9e6207da007c89d009a1cd410a804d0df2003c17f8f39201a3c7410680a51fea03bc0bb816b140503be077800f801e085408a82fd03fe0d74503811911c614c208ac31702320c040ff804d022a1ce42dc86bd03fe013408a87390b7231c410a8f6b1c520894106811f080e0a748ab411583fe08941068d19025e31dc8e5808f041a045410a41ff83fe003e1b58735001d0c5e08c8789072507fe0ff8119060334141c941ff825e0c040ff8330860304bc1ae8369042a04640ff837d05ee0c5c1808535162a2c0c1128031053a2d245ab83e30be22aac5538b2486fb390c112429d842a0d7402686f90d26341c98889a90f264ad4223844905390d4e024828881df24f40774331844a08343c48292865f34dc23a4215842a403410a832f001f2274007432f842a341439a8224863b090c1a8431b895a12a44d343198da6181c4f542c1924e0f1c0c9421586ba013439b836b042a08349548c1c842b0d74026836b05820854181c73718390c061b4836b0ae221ea17dcd6718d90b861f18b2e85a3441c733860a825f046409742c19e3a0b02077c11901dd0b061b5822582320e4a109c6630cca181c22541198232341408c822503ee0134109857f10e208343bc8a7b079a0a7614e824505590a76349931123e6021478842939382025449182e70d22068a131c4450d321982109c119044a013439b870704263072130cde103ed046608c8213930207da0f1c85d1b1507260b286628233078c0e48118840b31c456941198232078e17e81e3063507fe1ae87390099078e1ae804d0e6e0d7408cc1f70742013439c804d0e6e04620e4c73700990466806804d1e3a029414e82930c7e0bfc8218f1d1ff63ce40268b2b166e2a8c4998fa910ce203c4568b1d0baa098a052c2410ef10136007836b0392029410a8de103ee0e4c052804d219a0c62052c04d0e7e02940e4804d001e0dac0fb83931952097c1778ca7041a2d5c1b4893b189a2d245558b5f15ae2cfc37482fb072a463c08c89a30cf22c941338b51022b26ec18e40a5801e07241b58b77001e0dac0ff8b3f03fe013413082ef041a32a412f8273194e003c0e48369055a01cc59b8b41159a2a8446788cd12622774052892301122c6c57d859916520454296887b1295045617d86dd0caa2d64810833110d2219c08a87d90fee1f441be832f0aee15e416084bd03c6118c2f785f322860f9485141ff809a0984177820d195209cc653800f06d607241b481ff12760ab45558b5f15ae0bec1ca811913462c944918089160616645999263040a14b42a3887b162908165558835110620bc92541ff8a9e003c1b481c904c20134177820d055a07fc039820516962c1456c8aad072a3e5c4d288690fee084c31a846313be2d4a109c3d707c62a1458b4205809a0984177820d055a32a41398ca70392195443f8213124a2a741028a9e8427003c1b481c904c201341778ca7195209cc10682ad0caa21fc168902110de20bc43387d110d21f642cd85a10b3e165436e8b5906d607fc12f8649076a1ab4109818901120b8417d833106fa0cbc08a82c102e21e54412861f0cfd0b8656485991595084e0ea872d05c20e5417d899706fa05a487b821285c3263445c88b7037a39ec1ea85d685a32404496892f040b02242cc41ff812a240449285531f2e219c7cd82050caa2d6441a85950cd61fac0ff4295988e2d02130c00f06d607241c9804d039221940e4868d0c6a2302109c57307ea0d4c7b241c983920984007836b04262d2431b8b5084c7271c8e742618426276a12bc93b12f2268a109c93d04ae0134109891884af24f4109800f06d607dc0774213801e013434392f30c024b941208f1c809b0724026420595b20e544d2418d97aa295a097cad7072a268a077c9a3073627c2026c00f06d6013460e4083817e08f2026c541001e0da41b5804d05c609441278249010604bc0fb8f1d0346068418e83b5189a07343af86d10daa0c0c0f8903500be0a9400d804524f216bc2f180ef031a1cbc1318499052904be17181a3063a31dc0e686951075020e0078369009a094412782e3055a2542026c541001e09840268083041a31dc78e831d0dae1b4436a812f15c20fd43dc81f12572006c047935324f104be041820d04c2150463b804d14f604bc1fa87b921f104be52d8922810701342a08261001e0da41b5808310f61ee412b81f705a20ed4626812f040a084c18b90851b0a31dc04081310d3e1eb433d80ee825f0c7468c81f1025e179c25a896e85a3095c041804d0aaa150212bc00f06d6095c1b480830a821ee443c846484af098404185410f72212417f86aa810701341308541001e0da41b582d101060c74170887281071504130804d04ae003c1b5808303ee31341da82d107ea31dc1b483012572179c50043018602149c251430186061b4420283fb13aa01245ea85af2395095e02683f50a820984007860105a2) (ReplayFast.packedGroup 6 0x40aa351c76b072e1e9216ec3bf08b60b743f3807a82071b4c36a810283c71d5c0f1469b8aea16fa1b5c02921da2aba166c0f30af21d12068c5610605025e2fd904b04f20344166809706d51a5e2fc86f316310cd619a864786de191a346d26108110cd6367873d24c2135c36b834c843b31dc19a4209843a0824014461f8d9a1b5494f8eca8c071b640f680ff1f7d16d64ce81bd167116ae4d081bd16790d4e02583528b4f4d0c30f4571995e32d42bc8c788abf1cec05345459f6625a20f4c1e9001e0882287c5f11f4a082c40e87fb0d5e40da08ec4d707d60fcc08e43ed810e17ec428827922de128c391925d05ae3aec27d8f9923a10f6e35f85aa86071bd43894149892a4b4c7f39284827f0e04276413b98ae052409f813b028a317209fc149027e3122118c273055508ae28d81a283fb49848b34185816e39d20a0cd83190e04e46f1411b881e103405c913e823336dc6d1411780b2045c08d86fd0b4e167c0a0861d0e6e1cd42b883ed23121a340ff81191e8e30d42af848922ce2b6a08cccb31dba04640fe8095244606120fecdb3005e062422a83211a8608ac7599223232a1c2c1e3926122ce11ca0a0c11b0e6a0c0a08dc11b03fa0502115c22b018a4c6c3d541ff85c621720fecfd107da143c7b58db30d461eba0c2c2531d6607f428d8ada8283046c53283ed0fd6143a08dc1170ae215b408d86970e4a1a6c35e8503148a1e542da802506124aec90992a50282096c52382e31f6202e4533414189aa435a08dc1170ae21af42bd840f246a02fc1db86c2822f016408b8737022e061417781410e7615c41f682ef1e42143c7b58db302361eba0c2c1170e763e0a08bc117030a08e442584bf0fd90616123814184864cea08bc239183a08c442f884b14ca045c171885d0ada307437b81410a061b5c179414183aa0b8c60e86f7008a4aec1fc805f1ad2399c13d8e29060a06140a08ca310b1045e11c8c1d14ca15b49178a65047208d41188603144e15143c781ff022e0f6c0dd485f84721cd460e485da52e068a0a0c1411d15216651486371339212e11c8c1d14ca212c2b643db8da60e0c001411b9b66289c1ed8e17023606b40d381b31caa3a2479e817b2481212e11c8a110819212642f89fa9077123435441198cb604621edc5bf1eb6255c1ed810912be2e3c5c58b9683fb07f448846ab8d9e1aaa08dce1719660c8408d8db3187603c463547ed950e25aa1a4c1e70fda19cc1a44825a03a140a410ce5121ae0aa23fcc27521291fde97c8029043a2a0a3f8c59b202a223a2d7c7f11f110b4e16985ae8fe3404c44746ef8e061bba271c30909c51fae84e927f081a0f3c2c547e5808e487a3efc59d0fa11f662bd8a870c251f462e89053174d1d0e37b8e631c8217e411c8743078a1f223cac6f70ab2167c35e878fa446140a2a2c6f70ab215142cf822122b20e821f8c3e907e243b23c4c67318351de696f8b7285bf133c16f475f9c0e49ec1eb84291a290c7e18f84be8eaf000442e82991b351cbe93891888e5b0c1417788bb1d7609e40448701039110be1828ddb0c9a3aec1d58701085e0bb44b9472584723f441a892550a3a04b2380c60702ee0d643eb808f05191bbe184888a8d1b1c042cf82390ae21a348e946dd83320aa2361d255114d1a6e11c869b254a1d2435ec6f70d571b4c36b8a8e8d47289c34dc239242a484c1a886998fe220ea34bc6f71fa208e43008631151e1b5c24b90f90a0615b2348d1cd1d291a3600b84ff0dae4b62345c8d5145a0e644c74687860a376a33fc7bd0d1611d233dc60710d919a65c083e31761169e37e85a68ccb2bcc593465b9f0e2724605464d860a0eb46ed401f803e00a2323c5671fa118fe2b38a648c5308e4909461f860a2b9a302c6950cc5180e12c825d046a0bd47e38a6c8be71afc239437784ee0dda271c4e30fbd16e613a92fc8b6b1acc3eb45af876e045a2d3c3ad2241168636b821e8b3f008c183823125b115fe17788ba8aef02448c0453582ee0e32299c4410051029605285350da614ca052c17b01490dde8fd83768a8318042a0457382ee06722b7c43d091a11ba2aacaf30ff1035e5ea852a819f035c0678cb08aa7423c331827f0051150634a82288a6b110c61c42298cc619847ae82288a67110c705914b02f64a62002d1072576001227bc4f7241d12f65ea812b061a0e2206ec27901ba12f4251830d0fad037613c908b051a128c049872305220372298d22f0cd619cc6f785a68a530e644c5446584f2128c62d8ddb07161aec232416588861c1426f89af1d6e14a4239808d111a05943f245298d721f9488244fb84f248ca27bc27f0e45130e3828087888602844c986d3010d12f613c8def0d2e48ca1d2c00f04c20e9445844b98b4a241a25ac3e309ed0e9600781f7245e462431a85a7045e2ad2193c94307ba253200fc01f074907e630281f8857f0c9c15f42638c0e098a254c5070d85128e30389668617136c4aa42d980460b62161c00f223906de16181b683f30c2c0fc449d80de25821bbccd5130d021e043837709391266373864c857f0afc2da446580da191a06ec0dd1041118e2f88756888f4cc41b5801700363cbc22286d503023aea222c0a11212112a217c2791c021a540014411801e142a163c259058e3f1a1f2c0bf076d0f561f983eb15f10e8600b91ca8737))) (q (ReplayFast.packedGroup 6 0x1cc07a8e73032a00d40718edf069638f42c38faf1dae13c41bc8df501e2063c22a8fc286f3068c768434b81ea39cc6ca819501c63b7407981a505ba1dfc1d4834b1dae1e6c7d7906512910b763ce837881eb03d40c0cc931dba106c080c0df1dad03d676e8d9501b202d41e683c11dae13c40c08fad1f6612dc16e85071bea040471e8eed1d7e03d2080cfef0c0201c47a781010c0a09f481a41819b2a038c0c481911c7a3f641e6848f0f7a3f9c0808f5110d60602080c3cd091e3f9c1ff87bd00e2008c00b810101fe14ac5b78e5887830f340388d950782011407187bd07fe3b940c890711c7a2dac2fc802301fe29f216ec14b1dba02d43de83ff00be14840228fd10a023b5c390841305b900d66ca80351dba036405a80c7035606542e587e301c6115425744b79b2a3b7405a84af08ce3b5c2788455079a123c7f383ff0f7a01cc06c84c51dbe21ac25b84c70b8e17a498f8e72896f3b7c6ca8edd1dae13c477284b70e76398c3908b910c862e5420d85cb1926052c73944c58aea365406c85250b0e37d471e81ad0d0112be2478f2688b3123c05a87bd024a1e0c3b384591ce60334063853f1926347c26080412269116635284691a3e031464983af82b2427a0e8cedd1db2324c0e884211db5074676e8c9303a2119c1d741d19dba324c0e883af88363b5a0e8cfaf14123dac0e885fb07e90e4e0a980c2827b0f1c77c8fc281c704f40718edc827b3b6c0658d95006a036409e8c9307263b6426283ae8727037c1c9413d87261ec473980b5203a054c6fa81a71db6365406c87ad027a3b7c3de85cd1db2116476943939db6105476b432388263b5a09ec0cb1b2a00d406c85150a3a3b7c6fa812501e21e0c3b3904f007201ec0878ed708aa13ac022913c824b365406c85070a3a4c9c6fa4005824a02d4235804919760f1c06c907f1fa600142ad8559014e4c8c19141259dca3f4a06fc0df261a1a8c76e8c930782038e20f8eda81bf1ef428383ff078e01c46ca80d9016a3b7c06f8e3d0f421a4c22a846708d6011476d8d1f00be00d40c880cb201e01ec1fd876916d641d409280e281bf0f1c2478fe707fe1ef405a87b71f8647b409e85750c02180c06f8edb098239043dc83f481bf141c6ca80d9016a126c23e80df1bea0d7425785cd002239cc68f81991975037e28e80df1dca0e4a3dbc7bd0a0e0ffc24783c700e2119c2358edb1a3e032c23e80111bea147406f80f91dca01145b583fa8023018c6ca80d9016a03c40da9073055e0042349cc930d461ef42838d95005e036471e87a108aa119c2358edb01be347c0658df503221a4c03d47a18f7a40f47e146a38f7a02d49868edd08423b6c7d784670b0e37cc781410d9b2a03c40ca803501b22bc43c18fe5209e1a8c0864671890e02d4793434b9b2a062c07980d91dba0d2c4448c9307823b5a29fcd9508aa11a47798d1e86f302d483c84871b2a1e44800853f1d92446416483788a7f069406c853e85970364165853f1d910f061e380451e290d2e6ca81a507823b6c1a587b708363b7c2508ed6869706946ca80f31bea19c4649834b08361e4476b81710aea3eba338c1b90a5a058c6fa8d9501e603647d88ed711121dec83780f50a0e45a229fc0d3038111ee05a848d0c4107c62bc8d5c82933b6c05a81f1078a11ec02283fb07ee2a1c3de927700623ae40a4873f19fe1ce47708823248a1cf40fb8edf0fce1abc29f447b9db6115e2118c92884f115422c83f70092347a0f8c7ed0bce1fb476b8edb1ce607c420b8c9283e31ef42138df5229e054c0f844279dae3b6c76c845708f601a406a85c71b2a036405a8051034e3b4c68f806b084e06241e18f530f361e8415787ef100203043cb84b1092e19c477047f782a636923f6ced71db6104c76e47a5a61a3b7a06fcedb1926108406f47519dc20adc76446938f7603d2311c4550f010c8e4a08eda81c703d46fa40d9816a04d406c8e7303b2036473980e305bb17a476d40e381b239cc09a80b503b203647398d9501c6324c0a385e71db9038e20a8ed7026a02d480e40df8a3a3b7206cc0d901be37d206cc0e30fda324c8a780d91db9038e3f68c93026a02d46ca814501c63b720f8c0b501c74a0c8728edf1b2a02d480e8ed7007a38f40c582e31a3e031c16e8ed90a3a1ef206fc1371b2903660a28d94816b037c76d80b50187107c76e40b581be3b6c05c80b5084610546498ed701c603640708045078a43e43d68ec91a3e39cc20585070a3a144476f86b50b9a06ac6fa805101860ad415b82b11daa3b84762862306460dfc95e81f08187037c76d847d00c6030c3a88a8d08aa11642ba8fc31db107c615a82b11daa3b1481d869303e10a6e0ca8ec715e1037e06f80e51a3e324c3fb8eef01d239cc06f8d1f01d63b246ca875d0ece0a6c3d247f781ca03a47398c930fdb050c6ca47eb82f61eca3f3c91d252a00a23d7c21104c1029605281ba8c33275430c47a98c62125c8b24377855a0a9c04783768f2b28ac3e48a828b5716ac49c45b58b6a24d23c7cd83084631223bec00f23550a26913877d012a084464a92f905121fda3bec3e90bfa462a144d1b905111dae10c82ff02ee46e45b689748eaf022498c920c8e8b09c415442d58dce19bc93640038d420b547c880028ddb1bb43728ac28e4b16743be87a88d87058c7d846bd8b0e) (q (ReplayFast.packedGroup 6 0x31c22d8ef302e61da43b2859720ea0584578804f1bea324c24481250fed00d605584eb027a028c0028ed902023b5c1df8d95007a037c24081ab00d2036405a8489006a141c28e81251bea1e0c7f2805101e21fbc3ba874b1e5a03347648c9302c601041759346821f02ac275813d000a3b640808ed7077e037c0028ed90902365406c80b5006a141c28e81251bea1e0c1ae87ef0b8e188c21840358912178c01a84c6815736540808ed7007a037c0028ed901b2059c71e80f3031615e4055810e82e7116c7694167827a178c05a8fb90202037c002817302ce3cbc28186d309ae1cdc35c873b0cc207dc15c4173814636540808ed7007a001476c80df090206ac03480d9192603348784167891201b409e80a30202001476c80df090201a46ca80d9016a130423a90fd1bea44a439d80f11d9215ac2838f2c827b3b74080813c821b122479340ab9dce1d82051c1011dae02640868ec9055e365405180f31c7a01b489940a3821a3b241268ea30156028c0808ed701be06ac0028ed91b2a036405a81671d8a0aec15e81df1daa3b84502837506f61e7c036806b0b8e340c0e14167821a3b24157806f2265058e02081db000a3b641268ea303be3b1414f8c41050611543248432821b0ad415882b71daa3b1423d8ee08203059c6fa8d9502c62bc483a879d020203640b980a30786171c05a810d1a3e11b484184bf09820bbc246875082e7037c0b38df502c6365407880051db212040d581b900d203648398f2d018e03347648d1f192611b484186c305de2e320b3c16702e3324c21284d11db9059e08080051db2037c2408d951f62054c76e85cb02c6059c1668e3c82cf3ec4022806d01f212241e290db1fce00a4807852114e200620b1c50721b504066ca8189032a1d3c68f40df8202037c0a4cedd027b106476b41019dbe04f406f81b90292324c0808fb08293037c2128edc827b037c76e8edb03c23b7c76d80df01ea347c0dc8edd08260b8c76b81018942058a06fc0df1dbd03d66ca819501c5037e05a809d0a2a1eb424a8409079e037c281814881bf145424a80df0e6a170a06fc515092a10241e787ad0a0615aa04ec515092a176426384090d6600d639d856a800b00143d280351ce606ac04e8d1f1b2a06540718487018e001406c80b50f7a141c28e81251bea1e0c14d87670b8e14fc260409d813a11a476d80351ce6040476f85cd08fa035422a80df1dae001405a87bd0a0e03d409287ff0f16105c258882719261ab40b3804105c61c5489a85610e8104069868004813b001498680351ce619c476d80d51b2a036476f81ab0b9a3db43cc80f50f7900d600280351a3e027424384690a45027676d80df1dae001420b8c9302b2027207ac00520de14540928ede813b00d41718d1e806b1ef400285151dbe00d406584591db500d604e800502b21ef428e8df50a2a3b7c24785071b2a00d40c481911c4238f476d847d0021027606f8ed701331074649403581c61ef46ca80df1dae00f400286a50a2a115476f807b0f760492002c0351a3e060402080051dae11ac09e4005813206241e6848f01ea38f40028edf0362365407980351a3e3b7406c88890ef645440b88575089611a42098eda813300d468f818100823b7405a809908d211ac1918eda800b00d468f800508d23b6c0c78edc800b00d468f8edd000a3b5c04e842b020102760028ed7006a347c76e809d0082040620d8c92813b001476b8583013a12446ca80f51c7a03cc01a8d1f1dba036405a8099031222243bd915102e639cc080844f0e6241dc2ba8171035a06bc20d8df51daa324c3b690e082e7365476e80f51c7a03cc06c88890efe06941a082dd1db5040632481890b06124471e8071016a06740e985e104e63b147528ed507b21ca43318b7104261d243f083b4800b160c24880f5006a347c03880b5000a31a402483c724b632ec27f819d07fa074c2f08d23025e170a04ec0f5006a347c76e8d95016a05cc04e84f1020105ce07a80351a3e365405a803d02033b5c2358c690f66496a04ec3731b2a03d471e80f3006a347c06c80b503a239cc04e87910efe04040878ed703124c92080c0b503a604046ca80f51c7a03cc01a8d1f1dba0364444818902e6324c20b8a971db505ce0388041216a1e14138843f24ba0e3204ec0b503a604042ba83731b2a03d471e80f3006a347c76e817502e606b40d781891bea3b54164809d1fb23b6c0f0c4211925040605a81d302023fba0e8c0f303163bac80041018c92365476e80351a3e12446af8ed709e200f4806837301ea38f4079807101b202d4157827d1d8a0744087877b215e3a94080826b1daa076c0ef828b07b23a8c753915883a300d468f80b50312074404c801b205507466ca80f51c7a062c73980351a3e0624038844103a21b5492e92df0082011c12941d184fa0e3c75d82c90fca42d412941018c920abc1b9827d04da3b1207ac0f51db63b742098100831f11ac19140f5806a347c214846901ea06240c740f5816a00d468f8469085241e407a818f8f0a074207ac18f016a00d468f80f51dbe11a42438071085206648fd8e7303560f3422681d10c920abc020842b00520a2c13981db117e3b1413491e90595063e01a8d1f08d23f0a07ac46900e2161c35e81e1004a006c3039035013638042ee812f216d00d676e8d9501b2) (ReplayFast.packedGroup 6 0x9c0774127916a329a077c60904ee09b206ac02924ba4c1a046c08d024e03540fc81750e06135c18b8502811b049c10781f91a661c0c09384d703da43440f281f5047204a41ad86ef02ce007406a901b02ea1ee428180ef043602340be81790e823e7432e824b055105e639b8821076e11b4194408d803a3fbc0c1914524861d048828473011a101c1a24167825200740bc81f909ae474c0b3869f010107d60f281f914c233fc65386bf0f7229ba0f2c4d703f2434406a89ea82f307e40f284d70162213a093cead192a05e40fc81750e06135c09382a7055a01240fa90eb0472086a093c4d709fe3254134817901aa197402481f90e06135c86890eb07f2138c04a851503f234cc7148627024e060a134c4d709fe32540bc81f902ea0aac38182c5268a08e4093c7030a3a049a116c7530a05086e381812909c600f41ad417982f2284426b81f901aa406c0ba87031a66182c0fa821b054d05e606a81f902ea1c0c26b8d3305a2140a093c40706b60bb41a240d58422325406a812907aa3ab206ac1f91a66049c1088c950bfe406c0ba86e10aae389c1308a7f07e60f5413484e3045a00f42e98b9b23d6146c0bc84bf0cb60a1406a82fb127503563c78de3190e3a5c09c80d4845b1c0c0fc8d330bfe049c10886e114fe32541ea84e307e609a41308e270aae17f480d81750c3e0d6c156832d0cfa3a543a783b104ae32ec05c85f70ac9049e093855b0dc108767ce80d51e9907e6756830903f201ac10e8307045906564f2819483f33b940fc81a30ab20c1417e80590d150876183830502ea0d4a0fcc175060a0c1c0fc83531d5907e63dc81f9043a43b20fcd00f03aa0c140ba8a11239e19f40ec851b016e07e2139c24f0639094e038853282eb094c107817484db198c3f9866682eb094c0078175060a08c41d2901b0d1508c600a808f074248ec3ab82310b31094e0ba8309060e094c64a802904d70f14756426985c6246c02f425382ea1b541838309060a094c1b484d70a0606846b482a10ccd094e0ba8307061201b4359802882eb34cc450860702ea09e414e417584a63b942ac81750f7234cc30385fb0c12003c26b85030096058c0b280810306138c01488851741020626b85030f720254938870b0102427c28d865f08e5094e772855902ea1ee469986070bf61c0c26b8c9504a626142718ead07f209a40b282930305059624f81650e8109a632688630e81094e7728d331142135c281855900920ab42fd821b85de30720bacd33024e156c0ba4213854e48ba106c3f10c22087a0fcc333055107c68e28a3683c316e40dd41db98ee141402291d283a313a42548bda839302dc87341c387f6012415641b18ee203ec8cc41af950e25a2041c40d081e009c04141ad84961b02055c17b015506ae49b8bfc834b05dc25183590e461dbc3314197801e0dc20cac00f11cd06461b2800f0ab2045a0c7c5fb170e0a1c46d418b827238b20c3c4ad0fbd029626c8c971d1e05ec05283c714321ecc74d40a59e320292071c0e315c9060600e876a82eb180433d4173a6820722049c6df012505c610181f882cf007416c41638bf60c620b0c6010435052e2fd93330142412c7df83ed266905262fa88a88133201440c8098827b0d943a1412585d21d12087d33d0ba904362f281fc82030e9c4bf40f98cde1c9207ac12f13cd03b608289be81c7021c55840df9f6244ec30d40d98c36184c2fe87c881ab0c044bb40c7801e2d82061cd1b0c29024e37286eb17b5021e00780870e7e02949174087801e021c39b873f0e0a02d4261873b012a07dc8d5408785de021c21f80710fae0ab4153809304ea00a2043cf190886021c7fb843f0876161c0388023002e0c34507838d0c423894138808d09760ab453a87370e7e215c06185c31a621c0c09480ed0c22083412782432429030e39b80170046283c42b873f102a0752043ccd5010e47c466a858b09ca02d4049801e816b11cc2f987452209021e043800f04dd02ae4c4838c81471a546f7409d8422025a04dc53b0c861ebc5404099899e1ed2020c0270036088201ac08f0551004636f86ec800b001476b803501310016002850721b6010476d4005806a324c0028ed91b2a02d40208edb0912436c04d8df50146347c06284251dba027476f8481036a049400887831c7a41940f840a388da043204dc03502e1010622b803580823b6c0618041006a39cc0028d9501b202d40ac87b105c6347c22e8471001e038c48a81890322042c71e893f0c4a2092020c0351ce60ebc01a8e730292436c7de80451f621bfc0a58ee520e21b84318924502de29f480f89651f9500f61c18a8a806b037c0d580351db6173406c80d501ea347c01e8ed7016a010422a8cbb0312070c3ce90750092026c03585950372001476c8d95078a109c1fc8e29033a028c6fa8af10a0e00c454340a3830e03e492e839504121fe2020c03501ea347c76d804100a2013c6fa8c9307260b8a020c0df006a3b6c2e680d5000a3b6424081ab00d2365406c8041032e3d4a020c03501ea347c01e8ed700d6037c76d85cd01aa001476c84810356036405a82af22123b8415b82bd1d923b1402090870d5a06242588d4903850106157803501ea347c05a82bd1d8a0a7c17a403d806a105476d4035827a028c0808ed701be06ac0028ed91b2a036408780351a3e))))) (q (q (q (ReplayFast.packedGroup 6 0x26c356804d1dd20abc321804d166e0a7c15786430556013436d870910d2206440286fb056a0ac47e642b5855e190c026839907221bec15a8bb515be35dc4dc42b5855e190c02686db053e1c2443482ab13ee2bf2026c2af0db61be414f809b0e1221a440286fb009a133431c8b1e81370abc37d809b056a133439b8b228137003c39b809a856b0a7c157864305560ad437e86fb0b7a201427a810b0e6e2cc44d083911aee2b5215ac6db099e0ad426786fb0db61c244348805103213cc59b82b195fa2c742cb8a0b1f1d0aae1578643053e1bec36d82b10556133c15b870910d221bc4028819105e13cc1eb8b37099e0aea15bc29f055e0ac415584cf0db60ad63848869100a013627983d700990aae0fb82ab0e6e2cc2158c2af03ee0aac321829f0df61b6c158870910d221bc4028819105e0ad48f384f307ae0adc15dc51916390ade3ed82ae856b1b6c37c829f055e1c24434880503ee0aac37d82b507ae3f347fc8639176d0ad602682ae85630abc0fb82ab053e1bec36d870910d220145d983d7086a003c366918b13990abe15786f120210abe37886f90c762d42155c6cd0d9e382c3958eb68543242452d429f8df61bc438740ed81da28da14dc5f925f5070e8ca81c28527399c197428780620cda141c08701c609bc69b8439199a49d20c9c5fb04f234940c9427785062c3c13b863b16250a1613b8faa850709dc58982830c822c32141c00f159d09de39b828304ee0a141088b0c84ef1cfc5858b1704ee1674583859b1612165439d8b15118a07dc1d283770776389213bc73b0e7e3b8c39d800f14622c5413b8b170caa3edc1ce866b08be316c5634285850a1cec58a428584ee18d45874283801e3dfa13bc00f146209dc5888ab7045e480213bc6490e7607dc58a41b7890a0a248c4400b801606da015c00b005509b600587c484d3002c3a34253801620c2125c00b0ee5004e005801284630d3c5664205895a29220aec51716b9039e0f0920e815f144c4ec409f81ce4462034c15517a9019e0338f230d6a3d62033c6af0d623c7a032cfb301ca44fa031c0990ebe20ac71d4061887a15bc330400b801607dc00580610c86234a030c24b00c222441c888b9209644aa005c24b0732002c44840618732092a005c8e10e7a002a01ec1091615002e005889b001e0e5c451400b84a608c410280650e6a1cec01e9275040a06840328735040a062404f800b00c6019c03083831a1e34bc4eb82691a52146c84987111a2233e432c8d2c80c316e40bb82050462019439a873b007a018405b8f5d136a3efc087406182ee081411880650e6a1cec01e806113f215dc1468fee80c31cd439d803d08ce278201ec28900c201a4031806708e634ac48f815d04ea09c401e863d1a8e35447da8d4f0e2e23fc32088fc80cb0814031806904da019c6958279046201942ca873b0e6a1704057848b1186352c25588dc80cb09b40348063040a353c0338d2b04ea09e448f803d0e6a351c118873b00ca239438b84971aa109b61188fc284d71cd4148426980c6019c1b38d2880cb018c03480671a5645942e08d511a9e1c5c03288fe8463081478b8252840b1cd4102422d9d760c3407a42058e760254102823080cb019403488f911e623ac1168d9720361fd48c188ec840b233c46e8095040a094e45c83910497003c45142058fd60814461423180d2018c46782310fea237423088c28463232c3ea806500d239e447240af80ca23a447a88f711f202bc478416182c20282116c06500d2018c47f88f311de11846dd90d8843b022404780950fd605dc13c908b014603bc0b08778840b236410288e48437041c489420580d2018c0338eaf08c107e60fa865d1f7e0a320fac279224a264a0b3cac9072205960078a32814b0294797409188de11dc0488252817701bc03880bb017a3b020a0c045023f003c8bf4045808a403c3dc91ce821f025418f8e0681030bec0a0404589ae140c3dc900f011a2f54036810f04d6011408f808107f208b491c822b055902063dc900f09ae0254348822b0251011604681f72036403c3dc8081189a047c02280950e1608ac03a90631a1d047e80d87b901022af2022c08d01020ed480d900f032e135c281818905160fe411680451a7622f4789410fa036135c28187b901021d04059810f078a135c28183f9045a08c491c828c821f406c3dc900f09ae13fc0b280950e1608ac84f88bb09da11cc45083fe8103023439c811f02ce043c0fa900f010208ac1188095053e058c987889304d902060fa900f0e72473c26b8503010207d48078739023e49c40468167021e1bec007823102c6296494580ff061e082413b82a6810307d48078739023e49c40468167021e1cd437d84d702ca248c8e6809503da474c01481a101fe02048ee41f582ce0da2087c00f021d059e08f827912f6059c0f2c4a30539059e08f816703071cdc39a897b209630720b3c11f12f61cd422388930e6e059c1958c1c82cf1bec26b81ed023e1b5418680a11f7e140a08fc73503ee1bec26b877d02ce047c2c491cd15c207b410241678efa1cdc8078739011a135c0cb816724c207f40c1865b1fde087428184ff141a1ec40e74183812a11cc70383e708a5059e3be87370e72059c0bcc70b097d059e3be8737201e1ce4046870b0cb63fbc0cb82151e9904a687182ac81df) (ReplayFast.packedGroup 6 0x21c0ab8091073a0b641438353063204541a5807302d205ec09f80b280e70b6403982cd042a48da039c5f1015610a40cf923700e60b2419b8838822b021c007831902ae04548f680aa822b021c0fd82d9050e0d4c059811502d204fe19982ed099e0b8208ac00f0632055c048838d022a023c0cd4129861a14d208ac0b305b2003c14383530be2221439f81fb010e055c1ce82f7060a497417782a900e6045420280b305720c8c0e88c74822b17c416483370229021e007808702ae1cfc0488319073e343c09f86bf0251055e007831902ae02cc0078383012206140cf41578e7e09e40ab815b001e0c642ba871501360c720adc3830122056a0abc0910706055c0adc39f01b5055e0078157070602440ad8319030b09e41c182cf0e7e1cdc0448539092a22320adc19f0631055e007831904f2003c39f873701360ca2048c2ef0122055c39f87372481055e39f80db02ae0aa41c191cf012302441b1818482af06141d5873f075a024406d800f194e0224665814b011e02540ec809b02ae056c2448b88830b024406d873f0e6e0ee414882d7059e343c15387dd0359024604880e9801e0d02048c09101b7003c18c409181d2024416b86c0812303a439f809103b6076406d873711760aa41bf800f050e026c094818483b7329c9268737052209fc39f80e9194e403439b8287249a0a4418281290122026c0c2c32d07ea3d142118cac8123329c074873f252e4034926873705220c1404881298c560a0c93d40918e7e1cdc94b900d050e05640748091065a0fd47a2841f1e8d024604d809103b503a639f80e903ae329c09491050f0104a61678d0f030902b618c809b850e0114442809b012a0d0404385bf04de2e4c2f9812902c9026e1a08045050e0d4c176830f00b20b641ef80ad016613640bd809a845b00c41a5404d809a08b21a9c04d169103b602680ec869f013449d41d1809a074212bc04d04ad0d2e0268b508683013477a4337809a19a2199c04d162908560268214865f013432d432d809a216a15cc04d05710cae02685a8865301345714323809a12ca18fc04d24c50c760268b84863701347c14319809a46aa18bc04d17890c3e0268b3e860301345ad42fd809a292a17dc04d16d10bb60268b0285d701345be42e9809a26b216ec04d14810b660268b5685a3013455542cd809a2d7a165c04d185d0b260268b80858b01345ed42c3809a2ec2160c04d17590af652880c085770e0c7284229a3f602ca110c22104510ade26c80b2856b0c1436c42b18e5a10ba157c48301650aae79780b2821f043c491426588ea11dc24391df0bc60f6a087c9b504ea09940b28e070bc603ac35f810e82cb0f9c0b241e5845e09e40f2429f8b1602ca131c7d3016508b65d48b63045a118a011c02314d5059e6ee80b281431c0405040f581ea0a320b2c3ef072904767a48f430af2393a081c1031c7d03be1d38912818731ec2bc8cc080b3016439d80c304c62c72061c16701de2c8c02c88c7018618ec58f40c38bf2390473180c3023a44f2077c0ef13c60e5c0b240ef84c62c7414480ee850b025413c828d117610bc251820f05ce497427d4059801e28cc5928643072e0a1458e404d80b20132142c7af13c5098e3218641164a1cec59140ef932a003c1cc8a32814b1b4c2d040919ed603ba026c0a5009a0844048800f0c8a14ea130c67f09121d62118c12f073207de18d837d1379031e097839104610296130804c812301343d7804d0e0e1cdc063404d8c8601340078091014a2c74022902c814b2a8c3718263166e153c007870910ce203c4348819012201340fb82850166029454942858a9e165c2698f8f204e19142148b4325e62d1a131c73f115d026691c82c2809b003c383804d03ee2c348bf902d152615243f58263016621a404c88050b662bf2131d021157502ce059873b16620a14131800f006240a2131d1bf04c62cc2142c63b165909fe0a588ba84c71cec059c0b3166a1cdc13f40b384fe098c38a828501662caa142c643166509fe5988b332382003c59987af205109f61828345070e09f40604263801e28d211dc68704f211141d580251ded03de5858903146d009e31680f7004e102a116cbbd1751088611086790cda307a114cc110d1e304a110c789182d07ae2a380638b36018a08ec5f90de60fac08e925d0d2e08ec7e841a59082060e26789d2829702240478687060a0d1475d890902ee0d62097c205146d047e3de86850c0215ea04bc09702963cc204dcabf0a0501360fb8707009a047c026800f0136462204ec24f0c29026e026800f013a48ba048c707023d01360fb804d1bc2026a026c1a503ee04bc39c8737050a060c00781eb067e08840ce804d004a098c1f49167012101360d28285025e07ac02c87390e6e060c007833f044207dc2fd8a6f0e0e0134907925d23361c9c36c856b258208a492891ce834b0a140c1822d025e026c10b92a0825f04bc04d821704c104be142817700da01640fb804d06b209fc2a9812f0116069213fc22d03ee01b4142817702f6013404d87c91e62399c1c282c08137190c1428183013508b614286430306003c130902c834b05dc03681a504fe0e1414980288307060c0fb40f580d60224047822d02ee03d2142c39b0f5e190c0078a928137003c81640138f4e004a026c739055e0a1415786f9001e)) (q (ReplayFast.packedGroup 6 0x2541af816508ed008e00f815b0046376c1c382d904e20784044c0e306a617c400f815b02d200441b0873f066605cc105918505da10a41af927a8047007c0ad81e10022007c1c2815b02d20d8439f80231036022416c80a10852333c13b408990aa206c7d282ed1a1e0b6c18081730b0202b435b402381c60bfc16e830506a6022416c85f1004502263e5801101c60bfc16e82f7003e1cfc1a9804503f60c541998301021218cc1a7834b03964834051404586c208741464023859a274c168401f80221cfc0718353003e008c1c58da10712097c13c82f7061a0b642f88ba50126210404487b9008a0672044c1d1108e01362698058808b072c09582f70bce178480f832303a2211a011c011008a008c2f0839e804700440228089003e0d8401186d7071a295c13a80a5092a0892011c011008a022407183530f660b642f8873f0b2a0e7400f8361013600940c081290046215c16e825f102a024c1a788411086201c440804d0d8a133c38e82c2809b013408484b505d902261b0808f067e067404481cd14ae12541a2409b80221cfc07180450f6616541ce801f06c20d4c06a809b0522089420280ab05b1026e16c83050b4e0e341a5832b04be1c7c31982ca81130c141bf89d705490116008808915da2e94071832d0022038c00f873f06a6026c182838d1d76097c16c85f10126210441b88070d96011472b8276813700440ce81cb039a007c1b080e314ae0a440cb86d506fe425c33181f507ea0472049c6530cae0b3a044c6d71d760e3412f86d30d9e0e7400f80110e7e0d840718a570112026c05a84e10792136c049832d023a0ce43d4409385b20d4c1a5832b0126463c0b640b5803e1b5c75d801106c2022404d8a5701c60e3413a86d30342023c10f80d51f26342c7d085e703960cb42938f771efa15e4730409b87a60792044c6d7071a09c404a849d06be275423b401f834200441b0808f0112026c0ba82bd06c2023c04d8089003d026e11480b302ae035200fc01105d21ecc0ba862103050046092809b0022056c3a0801f016a0e220c1c15b071a02d636b91ed0325026e008815b04f20e2c00f87408023004405a809b04f20e2c00f83008137049400882cd01c60d4c16c8183003e445c04d822d222e0b741c5825f1b4217c468b82d1034a09da0c1c301016b1ab43a0404583f60c4c78e82dc80231d040b480b505da007c16680e306a60c3c00882d90be2011440d881d1086195c12f8d9f070e0b7404d83050666060c16840118b36007c117899318b61a1c1a584290cd600448da8e78808b10b473c91d7253a0c5c0228b0a829304fc0a480b284330b241618337047500d601a89e6824b02d43a040e3824a2af401880e282e70c0433782cc81c7038c092828720960b6414480ab86960cac17685f5059a12e405580590f7209da071c125050e056c07186c70e8105260b1888c824b1ce41438289209604940b991f9042208648a291b304be05241a587570d39052633582d90bea194c180830f108a0bb40a487fd085a0b6c8f784608433412c007828705b20b7410c8124845b10b4176421985120bb439c8031069617d4180830f05a219b440488c904ee011402c420984f63d320b9cc7722f605cc11682870b2a412c16c82090602242c0f0c4cf066505ce39c904b07e60fac39481e11d2904960ad80e302e61ca4946838b04e2030404481a081c7056c0718229016601c436983d30249052610c8149107e214c1808c91061d0866336830084130a24176412581aa082430c40e382b606b205ac0950e6e1cec00f812506c211940f080b50302086488289f8816b1cec00f846503c21cdc1b08095024a02d4141826f01c60c34859801b13f221dc1cf40b58e6e0d8404a80b485d30254065c15b034102be05780b28193032c0648da685c324a419342d7827e0a7a082c2fd020a0ba2167c2eb0cde0b2215cce15026e3a1a13dcf570af2394a04cc0992036436a0bfca290c8216aa04cc27b013205fc1a982678c820c0204cc0db0132099c043409982de003c7de8099046e0ae41e392f301360c6a15cc55f13d102667de80990d9e1b4c26b90dc813305bc2af8489078a436c7f38045201e3ec404c8874856314dc39242a997720a44263427f801e28ea13dc7b921b5098e26983df0a1d08ee267850e844b15d42e242158aea17020fac575089d07962ba845083b715d481a40b38b1a02ca0d6c58f0165064e2c880b2830b164c059417d888602ca0bdc449016505d62d880b282e716ec05941638b6e02ca0adc17b0165055e27280b28297139c059413f89be02ca051cd07014504569a182b0804f125c01340df8a624622056c49b085249ea055c5f50dca052421684cf108246148d3923681371cdc39f809a812f16542cd82628123039406f4087801e0c6a039c5090815007e39b8073003e1cfc00780ac803f01cc00f814102ea4be404b401f82ae38cc00f88bb05e205cc3038224803f1cfc0ab80730e6e07940488305071a4d0c0a58447010e011c13d80ab1c5205f4224801e815701cc39b81e501224d0c0a58447008e058c11d409180e61cdc0f28291177215fc04387eb03ea45542254087a3ee111a039c15723ea1cdc007808702ae1cfc1ce807303260b34719834b06a617bc0fd86e505da09dc1f1860f063220cc3f58f9b063e1c72039c1fb001e) (q (ReplayFast.packedGroup 6 0x465201dc01108f23c7c01d826b1e7500ee009800b000a0acc0298087005a00f401d825304961d6c15f8e1502a6053c6588db100ae3a1a01dc087005a06cc0d48e15029e3a1a009c087005a033c06981591d0d002e0088007005a021c2b082431962013c009861d047208fc78f80cf0e6a10744868f451eb2019c87c8b2105223d5c0058f3a8027004412185610136020a003c0110e76001c1118259002201e4043802d02a638546d880f11d6200ec0ac8e8700b601740628f4d000e07740298567014e1874720800d20e23cec7a281c50c1a0efc1458012814f00440b7802d00ba030c04385610ace1ddc2bd8a871eb2185c7a2811f00f501e6003822304a9001e002802d014e01e411b816f00ba001c20180c08157004401680870ad215840c9869b041101e600880a7048e3c7c043802d02b23a1c0a98e151b623ac42b080ab064221843c190750ece1e7403c8d41150e031478f8087005a056474380d302a638540d3803d08de1e140c481c0818b004401680870ac21ef2055c011005a021c2b08082814f0044658802d010e15842b3809b083a020c7a28e4107ea41c4024867e810f00447e88f55010e2a1c20c8f44810f0044252802c80f708841f08688805b004403d802d19620b8c39e885c805b00b42128f5480f700440168fd1005a3d54007803d122601b40af892b1b62150c481402d814e00b403681d4805b00b47a280a7010e00f40b7841d19620b8c7e7801701b211dc170402d814e021c6d887b1196200bc00887b11962062401e87350bb60f140168d411fa6066409e402d80220314777802d0eba0a2c3b3807b08aa392439d82c704b9029e008873d014e36c40078087007a03ba053c7551d0e32c40668db1005e021c2b68507007a14747158e14810f00442b1806101561cd404380a6815700442b1806105561cd4043c03d010e02aa01ec03d025a073a09ec209035904b6008812d00c21cf409e8f550287152c2a88b0a827b1474096c011027a3a1c01e8cb1026a04b46d88025028e3d540a185630d19050e0088135136104f601e8cb1028636c201ec173007a0ae46d8403d802205d400781731d0e04d46d8813d00c2157401e82e3037a068c080413d802204f409a89b102e904f60088135254a05d40b98e870ac64d2417181310322066c39d813d0b5618ec2da417582e63a1c7aa81451b6105ce008873d026a4a5a0b6c4ad16fd029e0308b21014d057e0308a8709f9055e29b859d147e12b408882b10ba203e451d866b105628f43c9881908523e340be414186ca0042074c1e701d104ae39d8010824b10a472e408d8b2a166c046411d8dca1b9c58f40ad815a1a6c0ad83890dae064a00cc01924a504562cd813e822312b43e841058b2a166c1ff829e807b00f451b40c38e6a0042044c1050186044420e808918fd04467ba85791cbd030e2118415018504160828423082a331a082ccd3083a3dea07ac15b071103b694680f504f20a3462d908b07161aec10e40e983aa16ac6be40e3801e2d3c31b80dba35214ec5a3821122f64634144864f07960fdc024822a81ab004437986c91cc5021e043895d12d9021e2d2808681a30cf40af40878b362562036c73d00230044043404d80da0132053c7bd014d004600880e8816b1dfc08840ada046074a055c69b1ead029e15b829e814b10a416b40a387c613bc42640a18b2a166c157409b86ce034431f816f0136028c65887bd082a32b41e280a1150d028e0b7836701a218fc20e84231e8a0f1420687bd014302842398049027a41c2050ce491c820fd204dc73b0e7a0d9c0688261097d026609f851e810b02ec0428279070e0c3462d899309260e2c05192d11f8a05f4172408584f20e1c186838b13260214968817b24b9004600880da8127063407d812a811b056c0594061a03602340308140811b003c0464061a01e0182038cc55084a3732030d01b00c2065c80d834f0f72389c038832f097e36c404981cf1962051c28e8f548127406c3dc809301c2407475e82a281270b8c80d834f0f72389c038832f097e36c40308e87026e38545ea819b012501c626b85032036389c3dc80611dca156c04c80a7069e065c0ea8257012635f400780708127065c0ea82571d0d023680d831a811333242bc8cd280e3041425380ec80c3406c0468086809b01c40c9404582d2471c0ad403586b200a44c283c900c1008e0358a14803f025413a928d073e24841c28293241d0046071835300221cdc1334011803e05dc01182bb00220b6408a836113ae1dbc01a4011803e004401182bb073a056c0b480e306a601144eb8d0f011201343dc81d105da10b404982630589024e3379039208e29e2026c5f100990226008873f0601011600f80230702004415d817702b61cfc1b083ab008a1ee4381809b01260b042678088813702544da82930fad024e00880450f72038c1a985f1003e056c0b4804d843219bc176842d230a0cca022c05900460e7400f815b02d206fc1664023803e056c00880230f72013400880230f72007c0bb815b02d20d8439f80e306a6024c1c392fd0dae0bdc18281d10136028416c804503f248e48ec40a18be2211c40d8fa505d9026e04a81651a39024e00887b9003e056c0b483610e7e038c1a9825f04f20b642f8809b01262114421881f11023e9417d82c905aa0baa04dc27504e2) (ReplayFast.packedGroup 6 0x32e0618b4b0c662d72064c4cd000614b400785ef07c218cc7fc8a3f23fa200a045c0eb05e9011600780c90c82241200fc003001e018405480e8801b003c070800d0c8222c2006c12b00da003407084ad000e007c0658a6f001e022c036800d01c212b400f800f008a19045494045800604ac0658007174a030c296800f02b6011407980cd015229340318a6881e704ac06740e18256007c0078a3e8197003c25f8205000d007e006807d018604ac0368003001e03848d48ab30a762aa40b882f9003e12fc58084a7000d007e5ae8aa90dd22d1c46f852d050a02545aa85f1003e11dc93d83d702ca10a413b8d150195007e04a852d03920aa400f83e100c628940ad805906620522070c00d018604ac03680030a5a003c2568007097e29bc32088b1205a2a4c5a58285168a03e402c80a9019f07f4385408b890a142c53d854122ce022a00fc277006e043c0b2826503fa007c687400d825601b400640c983aa05fc6be40b5822a0412056c0ad168102be1d38101043609da056c1ab0ce622ca001c0cf0006001c0578d128007033c0014077969e12b459c4003815e2a1c064849b000602bc06180771d12103c84e849705223d6c2f592c70b9a2d0203bc0c90936000c05780c30826103c84e82910bd601da04fc3dd094e2c2a03bc497092a3d247a585c91681010e5b881ba80832ee40ec400380da000c93080cf015e103a001c077000602d2009c7bd213a0a7a001c0c300da032403b86d10006010436780cf027202bc095838923860e1c7c88275234a038494b805b03ae483c27f80ad0332056c1e2867f00b2004c079812d1ef901061da8bb9052218844eb8a570dba075a001c0770d9a032403680c3000601041da8bb9052218843e081d6808304f403b86d10192033c09c80af02560e6c1c383891f2242c402082550cee027a020c04303d1000e03b86cd0192033c09c80af0256030c0078665000609540208d7a827b01b40578075019204ac7e392970d0504e605780cf0fb1041e89c8a42818f031c083408b8116068a096c5970e6500661038018820f0ed40838f791ec623ec2a18294820f0ed40838f6f083632f2083c8fb07c20eca079c27707c20f7457e409b8a8e09da008c09b002103be0c7801081cf0cd400840d38d2e0042067c3030021033632380108193299400840c5a69a0042060d235002102d61b68010815f3f4400840ab8ad20042054c5610021029e2ae8010813b1c3400840878dee0042040c6f5002101f6379801080ef1c4c008403b8e22004201bc567002100be0e38bd880030044003836f0076369c0178249049e36646c882b303ba0b8c00080c9053200dc7f693211ba2187431d83ff1b92235c03e4037806e0a643d590ad0f461f0c10086412111015e8cd81b68077001c128802f8022001c3888070805b0dbc008400b8022001c1b28009801e00ec016800904ee015c005882b100a00bc00885c7000e01dc51c80a912261c440038e2d1b9a1b8409c809d19a101de008913907c213e47e6836f1226041c4bf806982b6473a005c01100ae1bd401d800f005a002413b802f2272175c2e881b90b2a166c09f81670a56158400540578076003c13b802f144201642ce85d1105a204c6e5402f8022001c2a38056801300440168009001e00ec0038dbd1c3e015c2e38135027204dc65e92971d2100b6004800f0076171c003802d029a1d8c0988913097a44e46de8cbd028e14747b7402d80ee0624004800f0076171c016802f227201a409a84bc805f1c540038dbd1d223dc40408f6f028a244c0a88cbd005e355c72d8087092a0852043c0f3136e1d82040c155229900b600385950b36059c89c802d0b9d01de008803b0b8e001c408836f0017003c518803b010e244a004c011000e002438a833b076a0dbc0494009802200ec0078009014e002c0038365002205a41ce85c70e2a0ed41488a1f02b61ba42cd8215106a06fc6f4887d149a14b440c86f50a56132c2be400b8022001c1b785c70e2a244c03b92612482002c0ad407792261c5415d8007010201dc171824f04a20a944e581e3026e0e8a03bc0110a8e05a438a80070bae20ac40c8c8d02b601da053c00f0076171c51880a9014d002600480a980220dbc0034009801e0024518803b0b8e029e48981d5010f25fc0de81071b05002601d85c70012473a03bc3650769002e2e387150b3608546e78e2f026e04e474f929719a500260088189073a003c01d85c70e2a001c09a8367076a0a441b980090b3608546e78e2f1cd603c47378077093214bc05a87908013004438a8367076a171c0ce8a570dae002c0048a1c80d301a400840798fe209da034c00700af0dbc489405382b60e2a027c4f701cd00f67b78f331de2373466888871c5900ee007806d146d00b6008836506de01a48a680ae802714dc006cb3d0c822cda005c0b314ee064a003c011001a0c840058005005a021c2b48561007a1ef47a680071e3e0acc009803b1962054c0ac8e151b623a1c39a80f10152069c13684811ead00ee008800d005a015404d400d8022002c002802d010e1584003803b009e054c0ac8e151b623a1c39a80530c3a1bcc0068f3b076a1ef41a686d7070202aa029c011010e00b4003803b0ac2103a027c0070016096a003c0110016001c01680870ac2159c1268cb1083a3d1454383c501aa)))) (q (q (ReplayFast.packedGroup 6 0x8e444f843700060d4490a83b68007003400282390026001c12c889f0006005486b876d068e180426a851d25490056006808700060d44019851d0b09004e00680030d56144c3284007800a000c00381ff02a6003411c86291bca485434c400782563f740958007001e46a2003c007001e12b48bb40058006003c0098061015204ac002801505c644ec994824d01ca2bcc00381a3003e12b407b8118802b04ac00a8003002602a4030800f189e005c00a800d189e04ac00180130152141c190851d0a2a0ffc6338cb5195e014407881b50242120483a801b16ce04340e4883b194a320c0158cb6803700540068013000600140549271010e14440f6801b195a0c842838c4f0a3a319c0788515196a06d409087830ece1fbc1ff8caf031204ac0038797219600e43248571187a1a840cc8044803701841e2804b1c9208348ca4017803e03dc1a484ad196e15540034005800a004c09580030a2a14740548061001a0f446e381f308163ecc6b680bd01724984003801b05c6017c80e85ad002e036442e860b013e0a7200dc00300260f447d98007001a147420580a924c202f46b68dc703e61b5428a812b002a018465b804501de10546569149001e00a402481a30692313a002c0030026144400a800d2456030463983070042006c0028c8a8043004c09580030a2a14740548061001a02f405f80b90912100424b926107ca0d4401082e3048e0ab4140828f203a16b406c80828043005465a894f196e32ac38b8b40800b000c0098511001a03041ff85150a3a04ac00a850706423eec20583bd003632b46338cb5189e00fc02881b501e204843c1826903ba077c0028c9b0a7a45f200dc0030026102c00d800f01523eec1ff851502560184171805f00ca11c457992b3000e2504066812f22e600660848276802b04ac00680870006004c00a8fb302d60c14054851d00aa04340ca40158846001a009c00d002a004c02a80108027000c855800d002a004c00880150006054c017800d010e04ac3508037001e37840108235048e20ec354800709260064182908b022602d200cc003002a0034043812b02a600bc01082350d52124c0ac800f21e60b4c1aa829f0612076c00c4021801a021c0108254805f0034043812b0d4209cc12187872656371c32888ab07c9004e006808700060054009802f02a609cc1218dc70ca20ad41f2840e805f003400880148027003400a8013002200340438003002a054c12380219b8e19441a882b521ad00660ce9188802704ac00c8cb71ebe3f7420683cf0026019c096802e803301dc00c812b0006005401b8a87195a2dec03d4019801a021c0378035004201ac00a800302a60064006808722fa0d5c23f8350806b01bc153806b002a0174001815900b6054c21590b5006a0054001815900b6003c2428573008500d6006808700fe07bc7d38fff060a15cc01a827c80ff00340438dc70ca20d4415a90fa80df005402e800302b2016c0a98077025600dc044828b051e01fc00380a700de017402d800302a60034043808a80ff04ac25f81a300fd022600a807701120ab404840a78346027e007812f019a07dc13b8ca302160aec8b9409180de0174001815900b6054c0068087025600dc04181a300fe022e0458fa7052e048c1b5408b801a021c0018037060a1e341aa835708e20eac2d1843d1ffd01fe00680870256072483c808b060a01fa045c00d010e0b4c96b4089802a000c0ac81a30111020e1fa84bf0106001c04f88488113003c152922e810700341908e111b5a34f43f48e8280ef00340438003002a00dc0078011235a09540a9805b02b208d430a8355064a03145418103076e0aec2b98212808b253c0568cb680430c14179401d89563f7a00ac7d9001a021c007859f022e005400e80211ae10036095800d00061474006808b001a000c03b90b1029e067404180d5015600dc02280b7011204ca041c00d0266003404180fb01fa02c203bc13100190116006800300ee0034001815317aa0184053876305c6066c00f80450122001c2568ca313310116006800302a60112049c093076902263de802501fa452433a8089030902de00180a91f5a0094068408b881a009409940198032103a03bc1530261006605c811e801b003403680190a0e01dc3de808b01aa243475c8211082101de03b800c816b2eac118408b801a390403bc0190a0e1f6200cc00d00b2006472080b48033003402c8003015204ac0368211003201dc00381c90122022c3414077803204ac03680770c760034108812b00af003c29d4019801a085c02c808100c20064036812b001e17e402b80610535015e5158a6f00ad02d600680610032000c054861b148a2a2411e80b720390036001800d016a02a409580c9163e18ec59140c980da032c09580e1001a000c05a80a9023a000c29680c901c601dc5a183e11d51038e2ce818701c62d1a064cb39166e032455040e387c2401a070c0e104ed02d6095806d001a02d459c8b370c662cf205ac0e100da032c075812b001a02d407180030a5a04443208b4281e728e43198a3e81d701b4070856d0005038609580e1000600dc00680eb126a18cc49c40eb800600dc49980e1801a01b40708061000600dc930840e81d301b440b40e1800600dc030800d02362792066cb41097e05b400340cb801a04ac06580c316a5) (q (ReplayFast.packedGroup 5 0x3d74011400780260c4406d400380da00dc18881350072000c904853b090a01a40098277095a1fc2001c01304ee00e448b8059072200dc7cd86e906420c4409a800323122acc397802903d6001c3f84029827e0044014859502c62e9c38c8a5b15a219ac00681790465007600880288007004c13b8039122e01641cb8399006e3e6c18882f90186000c019809700260d847cd86e904ee406438c839d0cd60074016802f169e0034202804f011e00ec44c864b0e990076009827714462e9c5a6800d006210145a2804f011e00ec0f5801d15fd00ee0ad819e806720f47cd91a9133e19bc51185950b3602949028a79133a00c4458400380260e6437482770622489c00191a91336037c38c871b01420e744c889930852028a001c00304f204a4019820f0fae0584092817a80670c84019403980260e4401b8f9b0dd209dc18880c3167a23448b189cd159a00e459d9227050a2cdc57d83e30c6637ec59c880d1bde1f3c33591bd0e3607ec1ce80ec8073004c1c88acd062227348b1883d1f361ba413b9039073a00e40fd8211237a2cdc3e683431016097c44780528073273441e87d50072097c89383430bda185459b4039802609dc4da80530716297c57d40378026152c13b4033a116275c07640298102035c059401d87c60072009c013005200442a6815e8057004409d4013800a00cc01580610022005426e8013025604ec01ac9330c8224e2019c061002201b409581af097e0c2c7de8544802701b4095801100c2003400a81fd002606ba015c0611c824b9c015402d801e00b4339812b147d00b631b802c805f0e745aa89ef18b60572016c3970cf219cc016812b168d00b60958b55244e27ba001c127000500ae0698002805309240014027813a000a012c245000500861278002803f007c20a841d1979007e7b184231971006e4878912801b0034008c03b00050036001802d001a0044002806d01d2006c0ea926100ea007c3ab81d8803f000c018800f00fa01b4938812b0186093c120820f0406007c54d8025079a13240b086a6803f0fd4063401b806201b40ea80951c0e49ec1e3822b038500460068010802f05a416f815a802b00b40014011800601b40958011005a07f2008c003005a0044009c06d252d0046001800500da04ac01681d5001e0044009801502863344506818b00e10056001802d1271004e001812b00da001401680751f8e004c0a182770a8624c2009c003018601b4020926100ea04ac6688233083a1a9c7bc860121f2009c0d8803c802301b400884ad13990046095853a801b039c27f400789562b12002c1410007030c036800d000e00440038005001a) (ReplayFast.packedGroup 4 0x8c036800d00420fd400f4021826a008499d401f897e007a006c003001e030c002801d076a041c0368029001604d404a8027034600349308072805328dc09a81d51afe00960de897e804701b401282db000a003c00180c3003a041c51b802300fa1804318866b147e290c50e86e9095a177a011c00f000628ec001800b001e489c079401d8016030c05d8005003a0b9c27d86d505410076036800b2116008445d804704f2030c05d8005003a008c09487d7079a0582011c8bb04f202ec002808517720a4417280dd0f0d007609a8c5b01260104015400b80ae002c00786412059002e00780130006030c02b8277114a290c2a5806d146e12b40058079097e1e540ab8059000e18ec51d40078296026473180ff08ce064a001c06d000e000c00e8023000a2aa4009800504ee151c1c88529152a00a4016839d01ea1b548c68641154500b60098277209a016409f808d095a40c46f48227105500a600982770a8e07ac3f884ab1531008e0018311000a27b200ec003000a2a82001c003000f04d403680c316ba2d04256831113e6468400080cf097d000e009827700061f1c40188290a96004c13b8c9900b201b48de81fb073204d41888321111e37ec09f83e1000e013400e859502c640c4011401d827e0072011c1f11332273452d82a7055a))) (q (ReplayFast.packedGroup 3 0x4c0a18a3700160c8400080c302de09dc51f8a43000612b431d86410dd201640048a3b147218bc25f80070f29002e0028a1c8007143409b905a800301b40078003147e030c001800f001a28f451b801100160074012813503aa46843378d89095a2d94000401d801e28dc00280210a8e041c51e8135003a01a42d7801f152100860098276803f04d4002800f020e01a451e801d146e12b40098a370bae01e441587bf14b900760098a370372026c51f8a4302ce004c13b8a3724fa018c5174011800a030c0088003001e28dc1548a4f000100460098011028636fa006c0130006030c00780050016489c00e83b5020e) (q (ReplayFast.packedGroup 2 0x18ec49a40058002003c00d4003806a00060078013000600640004003947e004c003806d146e030c00180050042151c0838135000202bc2568a43002e00240fe819c800f004c0368a370186000c00280210a8e04d400080af020e06e40b38a43146e166c51f84ad02223f7c13f83d707c2398c51c400380da) (ReplayFast.packedGroup 0 0x9580150006000449c80050062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36181 : (runProg 6 (evenMask 217) (s36181,get4 s36181 0) p36181).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h52 h64 h74 h79 h84 h96 h99 h100 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u35 := (R u99 Z1765 99)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s36181 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3696,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z887 u20 20),Z5277,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u99 Z1802 99),Z5845,(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R u121 Z2544 121),Z7232,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z272,Z3884,Z272,Z272⟩,⟨Z1070,Z5405,Z1070,Z1070⟩,⟨(R u7 Z1992 7),Z6778,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2849,Z7443,Z2849,Z2849⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4738 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),(R (R Z5605 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2186 u74 74) u122 122),Z6916,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u121 Z3059 121),(R Z7649 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z647 u79 79),Z4946,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1485,Z5752,Z1485,Z1485⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7076 u74 74),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3422,Z7834,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3752,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z915,Z5318,Z915,Z915⟩,⟨(R u36 Z1836 36),Z5862,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2626,Z7266,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z304 7),Z4244,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1108,(R (R Z5436 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u36 Z2035 36),Z6824,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2872,Z7482,Z2872,Z2872⟩⟩,⟨⟨Z519,Z4798,Z519,Z519⟩,⟨Z1341,(R (R Z5621 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u99 Z2230 99),Z6965,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u128 Z3243 128),(R Z7693 u28 28),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R (R Z4988 u32 32) u96 96),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1566,Z5780,Z1566,Z1566⟩,⟨Z2411,(R Z7117 u74 74),Z2411,Z2411⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3805,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z998 84),(R (R Z5350 u32 32) u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1903,Z6726,Z1903,Z1903⟩,⟨(R u52 (R u36 Z2678 36) 52),Z7327,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),Z4412,(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u7 Z1148 7),Z5507,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2078 u100 100),Z6857,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R Z2927 u116 116) u118 118),Z7556,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z555,Z4852,Z555,Z555⟩,⟨Z1376,(R (R Z5637 u32 32) u96 96),Z1376,Z1376⟩,⟨Z2252,(R Z6996 u28 28),Z2252,Z2252⟩,⟨(R u128 (R Z3315 u96 96) 128),(R Z7740 u28 28),(R u128 (R Z3315 u96 96) 128),(R u128 (R Z3315 u96 96) 128)⟩⟩,⟨⟨(R Z779 u32 32),Z5042,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u1 Z1677 1),Z5798,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2451 u79 79),(R Z7146 u74 74),(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3546⟩⟩,⟨⟨⟨Z194,Z3840,Z194,Z194⟩,⟨Z1027,Z5383,Z1027,Z1027⟩,⟨(R (R Z1948 u46 46) u54 54),Z6751,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7373,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4463 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1205 u20 20),Z5560,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2123 121),(R Z6889 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3021 57),(R Z7596 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z594 u74 74),Z4879,(R Z594 u74 74),(R Z594 u74 74)⟩,⟨Z1424,Z5714,Z1424,Z1424⟩,⟨Z2278,(R (R Z7043 u28 28) u74 74),Z2278,Z2278⟩,⟨Z3355,Z7770,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5237 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1726 36),Z5820,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u128 Z2490 128),Z7196,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3712,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z897,Z5289,Z897,Z897⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u100 100),Z5849,(R (R u99 (R Z1813 u67 67) 99) u100 100),(R (R u99 (R Z1813 u67 67) 99) u100 100)⟩,⟨(R u121 Z2551 121),Z7242,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z287,Z3996,Z287,Z287⟩,⟨Z1075,Z5412,Z1075,Z1075⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6789,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨Z2854,(R Z7449 u28 28),Z2854,Z2854⟩⟩,⟨⟨Z456,Z4748,Z456,Z456⟩,⟨(R u121 Z1277 121),(R (R Z5609 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2196,(R Z6922 u28 28),Z2196,Z2196⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7655,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z652,Z4951,Z652,Z652⟩,⟨(R (R Z1496 u94 94) u125 125),Z5759,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2339,(R Z7081 u74 74),Z2339,Z2339⟩,Z3428⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3758,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z940 u20 20),Z5334,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1871,Z5868,Z1871,Z1871⟩,⟨(R u99 Z2656 99),Z7280,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u7 Z310 7),Z4276,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5440 u32 32) u96 96),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u36 Z2042 36),Z6838,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2876,Z7506,Z2876,Z2876⟩⟩,⟨⟨Z535,Z4824,Z535,Z535⟩,⟨Z1359,(R (R Z5625 u32 32) u96 96),Z1359,Z1359⟩,⟨(R u99 Z2235 99),(R Z6972 u28 28),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u128 Z3247 128),Z7706,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u7 Z713 7),Z5008,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1579,Z5784,Z1579,Z1579⟩,⟨Z2423,(R Z7127 u74 74),Z2423,Z2423⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3822,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1004 84),Z5370,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1914,(R Z6733 u74 74),Z1914,Z1914⟩,⟨Z2719,Z7347,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4437 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),(R (R Z5512 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2082 u100 100),Z6869,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z2947 57),(R Z7578 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z564,Z4859,Z564,Z564⟩,⟨Z1384,(R (R Z5641 u32 32) u96 96),Z1384,Z1384⟩,⟨(R u36 Z2256 36),Z7010,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3321,(R Z7745 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z795,Z5054,Z795,Z795⟩,⟨(R u65 Z1694 65),Z5804,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2459,(R Z7160 u74 74),Z2459,Z2459⟩,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3859,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,Z5389,Z1046,Z1046⟩,⟨Z1954,Z6756,Z1954,Z1954⟩,⟨(R Z2771 u125 125),Z7388,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z369 71),Z4527,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1212,Z5574,Z1212,Z1212⟩,⟨Z2131,(R Z6893 u74 74),Z2131,Z2131⟩,⟨(R u57 Z3031 57),Z7618,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z599,Z4886,Z599,Z599⟩,⟨(R u84 Z1434 84),Z5723,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2287,(R Z7049 u74 74),Z2287,Z2287⟩,⟨Z3375,Z7782,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5241 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1744,Z5827,Z1744,Z1744⟩,⟨(R u128 Z2500 128),Z7202,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3627⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3718,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z903 84),Z5300,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5853,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2596,(R Z7249 u28 28),Z2596,Z2596⟩⟩,⟨⟨Z291,(R (R Z4071 u32 32) u96 96),Z291,Z291⟩,⟨Z1079,Z5416,Z1079,Z1079⟩,⟨(R u71 Z2018 71),Z6807,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2858,Z7456,Z2858,Z2858⟩⟩,⟨⟨Z463,Z4782,Z463,Z463⟩,⟨Z1288,(R (R Z5613 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u99 Z2217 99),Z6934,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u128 Z3116 128),Z7661,(R u128 Z3116 128),(R u128 Z3116 128)⟩⟩,⟨⟨Z657,(R (R Z4980 u32 32) u96 96),Z657,Z657⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5768,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7090 u74 74),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z945 84),(R (R Z5342 u32 32) u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1893,(R Z6713 u74 74),Z1893,Z1893⟩,⟨(R Z2661 u116 116),Z7295,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4300,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),Z5480,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2054,(R Z6843 u28 28),Z2054,Z2054⟩,⟨(R u52 Z2885 52),(R Z7526 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R (R Z4831 u32 32) u96 96),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R Z1364 u28 28),(R (R Z5629 u32 32) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u36 Z2244 36),Z6984,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3257,Z7722,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z720 7),Z5016,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1597,Z5788,Z1597,Z1597⟩,⟨Z2429,(R (R Z7132 u28 28) u74 74),Z2429,Z2429⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3826,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1013 84),Z5375,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1922,(R Z6739 u74 74),Z1922,Z1922⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7356 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4444 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),(R (R Z5516 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2091 57),Z6874,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2957 121),Z7584,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z580,Z4865,Z580,Z580⟩,⟨Z1388,(R (R Z5645 u32 32) u96 96),Z1388,Z1388⟩,⟨(R u36 Z2260 36),Z7026,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3328,(R Z7756 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R (R Z5209 u32 32) u96 96),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5810,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7166 u74 74),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3864,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1051,Z5395,Z1051,Z1051⟩,⟨(R Z1973 u118 118),Z6763,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2829,Z7405,Z2829,Z2829⟩⟩,⟨⟨(R u1 Z389 1),Z4623,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1224,Z5582,Z1224,Z1224⟩,⟨Z2151,(R Z6898 u74 74),Z2151,Z2151⟩,⟨(R u121 Z3045 121),Z7623,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z621,Z4892,Z621,Z621⟩,⟨(R Z1443 u96 96),Z5736,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2293 u100 100),(R Z7056 u74 74),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3384,Z7788,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5245 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1757,Z5835,Z1757,Z1757⟩,⟨(R u57 Z2512 57),Z7215,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,Z5308,Z907,Z907⟩,⟨(R u52 (R u36 Z1832 36) 52),Z5858,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7254 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z295,Z4112,Z295,Z295⟩,⟨Z1088,(R (R Z5432 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u71 Z2023 71),Z6818,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2865,Z7475,Z2865,Z2865⟩⟩,⟨⟨Z503,Z4793,Z503,Z503⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z5617 u32 32) u96 96),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2222,Z6948,Z2222,Z2222⟩,⟨(R (R Z3232 u61 61) u64 64),Z7677,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z680,(R (R Z4984 u32 32) u96 96),Z680,Z680⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5776,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2403,(R Z7102 u74 74),Z2403,Z2403⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3782,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z952 84),(R (R Z5346 u32 32) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1898,Z6719,Z1898,Z1898⟩,⟨(R u52 Z2671 52),Z7304,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4371 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),Z5496,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2071,Z6848,Z2071,Z2071⟩,⟨(R u128 Z2912 128),Z7540,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨Z548,(R (R Z4835 u32 32) u96 96),Z548,Z548⟩,⟨Z1372,(R (R Z5633 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2248,Z6991,Z2248,Z2248⟩,⟨(R u128 (R u126 Z3293 126) 128),(R Z7735 u28 28),(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨Z758,Z5023,Z758,Z758⟩,⟨(R (R Z1604 u79 79) u96 96),Z5793,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2439,(R Z7137 u74 74),Z2439,Z2439⟩,Z3521⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3833,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5379,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1928,(R Z6747 u74 74),Z1928,Z1928⟩,⟨Z2757,Z7364,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4455 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1177,(R (R Z5520 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u121 Z2115 121),(R Z6885 u74 74),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7591 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z590,Z4869,Z590,Z590⟩,⟨Z1392,(R (R Z5649 u32 32) u96 96),Z1392,Z1392⟩,⟨Z2271,(R Z7039 u74 74),Z2271,Z2271⟩,⟨Z3341,(R Z7762 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5218,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u36 Z1713 36),Z5815,(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨Z2485,Z7182,Z2485,Z2485⟩,Z3591⟩⟩,⟨⟨⟨Z268,Z3880,Z268,Z268⟩,⟨Z1058,Z5400,Z1058,Z1058⟩,⟨Z1977,(R Z6769 u28 28),Z1977,Z1977⟩,⟨Z2836,Z7428,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z424 65),Z4671,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R (R Z5600 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6905,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3055 121),Z7638,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z632,Z4901,Z632,Z632⟩,⟨Z1461,Z5744,Z1461,Z1461⟩,⟨Z2310,(R Z7063 u74 74),Z2310,Z2310⟩,⟨Z3390,Z7808,Z3390,Z3390⟩⟩,⟨⟨Z859,Z5261,Z859,Z859⟩,⟨(R Z1761 u100 100),Z5841,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2535 121),Z7222,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3707,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z891 84),Z5279,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u99 Z1803 99),Z5846,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u121 Z2547 121),Z7233,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z284,Z3885,Z284,Z284⟩,⟨Z1072,Z5407,Z1072,Z1072⟩,⟨(R u7 Z1993 7),(R Z6783 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2850,(R Z7445 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R Z436 u74 74),Z4744,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u121 Z1271 121),(R (R Z5606 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2187 u74 74) u110 110) u122 122),Z6919,(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R (R Z2187 u74 74) u110 110) u122 122)⟩,⟨(R u121 Z3060 121),(R Z7651 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z649 u79 79),Z4947,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1487,Z5753,Z1487,Z1487⟩,⟨Z2332,(R Z7077 u74 74),Z2332,Z2332⟩,⟨Z3424,Z7843,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3754,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,Z5320,Z917,Z917⟩,⟨(R u52 (R u36 Z1837 36) 52),Z5864,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R u99 Z2651 99),Z7267,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4263 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1114,(R (R Z5437 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u36 Z2036 36),Z6828,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2873,(R Z7491 u28 28),Z2873,Z2873⟩⟩,⟨⟨Z522,(R (R Z4800 u32 32) u96 96),Z522,Z522⟩,⟨Z1352,(R (R Z5622 u32 32) u96 96),Z1352,Z1352⟩,⟨(R u99 Z2232 99),Z6966,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u128 Z3244 128),(R Z7696 u28 28),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R (R Z4989 u32 32) u96 96),(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R Z1574 u32 32),Z5781,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2412,(R (R Z7118 u28 28) u74 74),Z2412,Z2412⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3806,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z999 84),(R (R Z5351 u32 32) u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1905,Z6730,Z1905,Z1905⟩,⟨(R u52 (R u36 Z2680 36) 52),Z7337,(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩⟩,⟨⟨Z334,(R (R Z4427 u32 32) u96 96),Z334,Z334⟩,⟨(R u7 Z1149 7),Z5508,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2079 u100 100),Z6858,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z2939 57),Z7557,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z557,Z4853,Z557,Z557⟩,⟨Z1377,(R (R Z5638 u32 32) u96 96),Z1377,Z1377⟩,⟨(R u36 Z2253 36),(R Z6997 u28 28),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3317,(R Z7742 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z780,Z5044,Z780,Z780⟩,⟨(R Z1680 u35 35),Z5799,(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨(R Z2452 u79 79),(R Z7147 u74 74),(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3841,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,Z5384,Z1032,Z1032⟩,⟨(R (R Z1949 u46 46) u54 54),Z6752,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7383,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4464 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1206 u32 32),Z5564,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2125 121),(R Z6890 u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3022 57),Z7599,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z595 u74 74),Z4881,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R u84 Z1428 84),Z5715,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2280,(R Z7045 u74 74),Z2280,Z2280⟩,⟨Z3357,Z7771,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5238 u32 32) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1729,Z5821,Z1729,Z1729⟩,⟨(R u128 Z2497 128),Z7197,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3713,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z899,Z5290,Z899,Z899⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),Z5850,(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,⟨Z2556,Z7243,Z2556,Z2556⟩⟩,⟨⟨Z288,Z4012,Z288,Z288⟩,⟨Z1076,Z5413,Z1076,Z1076⟩,⟨(R u71 Z2012 71),(R Z6796 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2855,(R Z7450 u28 28),Z2855,Z2855⟩⟩,⟨⟨Z459,Z4749,Z459,Z459⟩,⟨(R u121 Z1279 121),(R (R Z5610 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2210 u35 35),Z6923,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u128 Z3103 128),Z7656,(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩,⟨⟨Z653,(R (R Z4953 u32 32) u96 96),Z653,Z653⟩,⟨(R (R Z1497 u94 94) u125 125),Z5760,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7083 u74 74),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3430⟩⟩,⟨⟨⟨Z35,Z3759,Z35,Z35⟩,⟨(R Z941 u20 20),Z5335,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1873,Z5869,Z1873,Z1873⟩,⟨Z2657,Z7282,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z312 7),Z4284,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5441 u32 32) u96 96),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2044,(R Z6839 u28 28),Z2044,Z2044⟩,⟨Z2877,(R Z7512 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R (R Z4828 u32 32) u96 96),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1360,(R (R Z5626 u32 32) u96 96),Z1360,Z1360⟩,⟨Z2238,Z6976,Z2238,Z2238⟩,⟨Z3254,Z7707,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z714 7),Z5009,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1590,Z5785,Z1590,Z1590⟩,⟨Z2426,(R (R Z7128 u28 28) u74 74),Z2426,Z2426⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1007 84),Z5371,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1919,(R Z6736 u74 74),Z1919,Z1919⟩,⟨Z2731,Z7348,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4439 u32 32) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),(R (R Z5513 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,Z6870,Z2083,Z2083⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7580,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z577,Z4861,Z577,Z577⟩,⟨Z1385,(R (R Z5642 u32 32) u96 96),Z1385,Z1385⟩,⟨(R u36 Z2257 36),Z7022,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3323,(R Z7747 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z797,(R (R Z5195 u32 32) u96 96),Z797,Z797⟩,⟨(R u65 Z1695 65),Z5805,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2461,(R Z7162 u74 74),Z2461,Z2461⟩,Z3566⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3860,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1047,Z5390,Z1047,Z1047⟩,⟨Z1957,Z6758,Z1957,Z1957⟩,⟨Z2825,Z7389,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z370 71),Z4551,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1215 84),Z5575,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2136,(R Z6895 u74 74),Z2136,Z2136⟩,⟨(R u57 Z3032 57),Z7619,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z602,Z4887,Z602,Z602⟩,⟨(R u84 Z1435 84),Z5724,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2289 u100 100),(R Z7050 u74 74),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3376,Z7783,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5242 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1746,Z5829,Z1746,Z1746⟩,⟨(R Z2502 u110 110),Z7203,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z904 84),Z5301,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u36 Z1829 36),Z5854,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7251 u28 28),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z292,(R (R Z4072 u32 32) u96 96),Z292,Z292⟩,⟨(R u30 Z1081 30),Z5417,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u71 Z2019 71),(R Z6808 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2862,Z7457,Z2862,Z2862⟩⟩,⟨⟨Z493,(R (R Z4786 u32 32) u96 96),Z493,Z493⟩,⟨(R u30 Z1305 30),(R (R Z5614 u32 32) u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2219,(R Z6936 u28 28),Z2219,Z2219⟩,⟨(R (R Z3121 u116 116) u122 122),Z7673,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u30 Z660 30),(R (R Z4981 u32 32) u96 96),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5770,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R Z2347 u125 125),(R Z7094 u74 74),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3775,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z947 84),(R (R Z5343 u32 32) u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1894,Z6714,Z1894,Z1894⟩,⟨(R u52 Z2667 52),(R Z7297 u28 28),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u7 Z317 7),Z4304,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),Z5482,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2058,(R Z6844 u28 28),Z2058,Z2058⟩,⟨Z2888,(R Z7527 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z4832 u32 32) u96 96),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1368,(R (R Z5630 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2245,Z6986,Z2245,Z2245⟩,⟨(R Z3263 u125 125),Z7723,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z722 7),Z5018,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5789,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2433,(R (R Z7133 u28 28) u74 74),Z2433,Z2433⟩,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3827,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1017 84),Z5376,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1923,(R Z6742 u74 74),Z1923,Z1923⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7357 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4447 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),(R (R Z5517 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),Z6875,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2961 121),Z7587,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z581,Z4866,Z581,Z581⟩,⟨Z1389,(R (R Z5646 u32 32) u96 96),Z1389,Z1389⟩,⟨Z2261,Z7027,Z2261,Z2261⟩,⟨Z3333,(R Z7758 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z806 u79 79),Z5214,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u65 Z1703 65),Z5811,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7176,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3574⟩⟩,⟨⟨⟨Z247,Z3866,Z247,Z247⟩,⟨Z1053,Z5396,Z1053,Z1053⟩,⟨(R (R Z1974 u110 110) u118 118),Z6766,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2830,(R Z7413 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u1 Z392 1),Z4647,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1227 84),Z5584,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6900 u74 74),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3046 121),Z7629,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z624,Z4893,Z624,Z624⟩,⟨Z1447,Z5737,Z1447,Z1447⟩,⟨(R Z2294 u100 100),(R (R Z7058 u28 28) u74 74),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3385,Z7791,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5246 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1758,Z5836,Z1758,Z1758⟩,⟨(R u57 Z2515 57),Z7216,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z908,Z5310,Z908,Z908⟩,⟨(R u36 Z1833 36),Z5859,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z7256 u28 28),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z296,(R (R Z4203 u32 32) u96 96),Z296,Z296⟩,⟨(R u30 Z1090 30),(R (R Z5433 u32 32) u96 96),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2030,(R Z6819 u28 28),Z2030,Z2030⟩,⟨Z2866,Z7476,Z2866,Z2866⟩⟩,⟨⟨Z514,Z4794,Z514,Z514⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R Z5618 u32 32) u96 96),(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨(R u99 Z2223 99),Z6953,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7686,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R (R Z4985 u32 32) u96 96),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5777,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2404,(R Z7107 u74 74),Z2404,Z2404⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3800,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z958,(R (R Z5347 u32 32) u96 96),Z958,Z958⟩,⟨Z1899,Z6720,Z1899,Z1899⟩,⟨(R u52 (R u36 Z2672 36) 52),Z7314,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4372 u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),Z5498,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2072,Z6850,Z2072,Z2072⟩,⟨(R u128 Z2913 128),Z7552,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨Z550,(R (R Z4836 u32 32) u96 96),Z550,Z550⟩,⟨Z1373,(R (R Z5634 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2249,(R Z6992 u28 28),Z2249,Z2249⟩,⟨(R u128 (R u126 Z3301 126) 128),(R Z7736 u28 28),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨Z765,Z5034,Z765,Z765⟩,⟨(R Z1605 u79 79),Z5794,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2441,(R Z7139 u74 74),Z2441,Z2441⟩,Z3522⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3835,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5380,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1931,Z6748,Z1931,Z1931⟩,⟨Z2758,Z7365,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4456 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,Z5539,Z1182,Z1182⟩,⟨(R u121 Z2117 121),(R Z6886 u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3018,(R Z7592 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z591,Z4874,Z591,Z591⟩,⟨Z1393,(R (R Z5650 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2272,(R Z7040 u74 74),Z2272,Z2272⟩,⟨Z3351,(R Z7763 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z811,(R (R Z5222 u32 32) u96 96),Z811,Z811⟩,⟨Z1717,Z5816,Z1717,Z1717⟩,⟨Z2487,Z7184,Z2487,Z2487⟩,Z3606⟩⟩,⟨⟨⟨Z269,Z3881,Z269,Z269⟩,⟨Z1060,Z5401,Z1060,Z1060⟩,⟨(R u7 Z1981 7),Z6771,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2839,Z7435,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z427 65),Z4684,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R (R Z5601 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2164,Z6906,Z2164,Z2164⟩,⟨(R u121 Z3056 121),(R Z7646 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z635,(R (R Z4924 u32 32) u96 96),Z635,Z635⟩,⟨Z1464,Z5748,Z1464,Z1464⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7070 u74 74),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3412,Z7809,Z3412,Z3412⟩⟩,⟨⟨Z864,Z5265,Z864,Z864⟩,⟨(R Z1762 u100 100),Z5842,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2538 121),Z7223,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3708,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z892 84),Z5285,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u99 Z1805 99),Z5847,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u121 Z2548 121),Z7234,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z285,Z3976,Z285,Z285⟩,⟨Z1073,Z5409,Z1073,Z1073⟩,⟨(R u7 Z1997 7),Z6787,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2851,(R Z7447 u28 28),Z2851,Z2851⟩⟩,⟨⟨Z452,Z4745,Z452,Z452⟩,⟨(R u121 Z1274 121),(R (R Z5607 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2188 u74 74) u110 110) u122 122),Z6920,(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R (R Z2188 u74 74) u110 110) u122 122)⟩,⟨Z3069,Z7652,Z3069,Z3069⟩⟩,⟨⟨Z650,Z4949,Z650,Z650⟩,⟨Z1490,Z5754,Z1490,Z1490⟩,⟨Z2334,(R Z7078 u74 74),Z2334,Z2334⟩,⟨Z3425,Z7845,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,Z5323,Z935,Z935⟩,⟨(R u52 (R u36 Z1838 36) 52),Z5866,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨Z2652,Z7278,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4264 u32 32) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1123 u94 94),(R (R Z5438 u32 32) u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2038,(R Z6829 u28 28),Z2038,Z2038⟩,⟨Z2874,Z7495,Z2874,Z2874⟩⟩,⟨⟨Z523,(R (R Z4813 u32 32) u96 96),Z523,Z523⟩,⟨Z1355,(R (R Z5623 u32 32) u96 96),Z1355,Z1355⟩,⟨(R u99 Z2233 99),Z6967,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u128 Z3245 128),Z7697,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4990 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1577 u32 32),Z5782,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2413,(R Z7122 u74 74),Z2413,Z2413⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3808,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1001 84),Z5363,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1909,(R Z6731 u74 74),Z1909,Z1909⟩,⟨(R u52 (R u36 Z2683 36) 52),Z7338,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4432 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),(R (R Z5510 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2080,Z6859,Z2080,Z2080⟩,⟨(R u57 Z2940 57),(R Z7568 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z559,Z4856,Z559,Z559⟩,⟨Z1378,(R (R Z5639 u32 32) u96 96),Z1378,Z1378⟩,⟨Z2254,Z7001,Z2254,Z2254⟩,⟨Z3318,(R Z7743 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z782 u32 32),Z5045,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5800,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R Z2453 u79 79),(R Z7158 u74 74),(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3854,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1038,Z5386,Z1038,Z1038⟩,⟨(R (R Z1950 u46 46) u54 54),Z6753,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7384,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4467 u32 32) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5570,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u121 Z2126 121),(R (R Z6891 u28 28) u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3029 57),Z7606,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z596 u74 74),Z4882,(R Z596 u74 74),(R Z596 u74 74)⟩,⟨(R u84 Z1429 84),Z5719,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2281,(R Z7047 u74 74),Z2281,Z2281⟩,⟨Z3372,Z7772,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5239 u32 32) u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1731,Z5825,Z1731,Z1731⟩,⟨Z2498,Z7198,Z2498,Z2498⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3715,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z901 84),Z5296,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u100 100),Z5851,(R (R u99 (R Z1815 u67 67) 99) u100 100),(R (R u99 (R Z1815 u67 67) 99) u100 100)⟩,⟨(R u52 Z2576 52),Z7244,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z289,Z4056,Z289,Z289⟩,⟨Z1077,Z5414,Z1077,Z1077⟩,⟨(R u71 Z2013 71),Z6800,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2856,Z7453,Z2856,Z2856⟩⟩,⟨⟨Z461,Z4750,Z461,Z461⟩,⟨(R u121 Z1280 121),(R (R Z5611 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2212,Z6926,Z2212,Z2212⟩,⟨(R u128 Z3104 128),Z7657,(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨Z654,(R (R Z4966 u32 32) u96 96),Z654,Z654⟩,⟨(R (R Z1498 u94 94) u125 125),Z5761,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7084 u74 74),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z942 u20 20),Z5338,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1879,Z5871,Z1879,Z1879⟩,⟨(R u99 Z2658 99),Z7283,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u7 Z314 7),Z4288,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5442 u32 32) u96 96),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u36 Z2047 36),(R Z6840 u28 28),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2878,Z7516,Z2878,Z2878⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R Z4829 u32 32) u96 96),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1361,(R (R Z5627 u32 32) u96 96),Z1361,Z1361⟩,⟨Z2242,Z6978,Z2242,Z2242⟩,⟨Z3255,Z7718,Z3255,Z3255⟩⟩,⟨⟨(R u7 Z716 7),Z5010,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1592,Z5786,Z1592,Z1592⟩,⟨Z2427,(R (R Z7129 u28 28) u74 74),Z2427,Z2427⟩,Z3501⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3824,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u84 Z1008 84),Z5373,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1920,(R Z6737 u74 74),Z1920,Z1920⟩,⟨Z2735,Z7349,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4441 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),(R (R Z5514 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),Z6871,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2955 121),Z7582,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z578,Z4862,Z578,Z578⟩,⟨Z1386,(R (R Z5643 u32 32) u96 96),Z1386,Z1386⟩,⟨Z2258,Z7023,Z2258,Z2258⟩,⟨Z3325,(R Z7754 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z799,Z5202,Z799,Z799⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5806,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2463,(R Z7163 u74 74),Z2463,Z2463⟩,Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3861,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1049,Z5393,Z1049,Z1049⟩,⟨Z1963,Z6759,Z1963,Z1963⟩,⟨Z2826,Z7391,Z2826,Z2826⟩⟩,⟨⟨Z386,Z4587,Z386,Z386⟩,⟨(R u84 Z1220 84),Z5578,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2140,(R Z6896 u74 74),Z2140,Z2140⟩,⟨(R u57 Z3033 57),Z7620,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z615,Z4888,Z615,Z615⟩,⟨Z1436,Z5732,Z1436,Z1436⟩,⟨(R Z2290 u100 100),(R Z7052 u74 74),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3378,Z7784,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5243 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1755,Z5830,Z1755,Z1755⟩,⟨Z2507,Z7204,Z2507,Z2507⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z905 84),Z5304,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u52 (R u36 Z1830 36) 52),Z5856,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7252 u28 28),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z293,Z4084,Z293,Z293⟩,⟨Z1082,(R (R Z5418 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6812,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z2863,Z7458,Z2863,Z2863⟩⟩,⟨⟨Z496,Z4788,Z496,Z496⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5615 u32 32) u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u99 Z2220 99),Z6937,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3211,Z7674,Z3211,Z3211⟩⟩,⟨⟨Z663,(R (R Z4982 u32 32) u96 96),Z663,Z663⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5772,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2401,(R (R Z7097 u28 28) u74 74),Z2401,Z2401⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3776,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z948 84),(R (R Z5344 u32 32) u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1895,Z6715,Z1895,Z1895⟩,⟨(R u52 Z2668 52),Z7298,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4320 u32 32) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),Z5486,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2059,(R Z6845 u28 28),Z2059,Z2059⟩,⟨(R u52 Z2897 52),Z7531,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z546,(R (R Z4833 u32 32) u96 96),Z546,Z546⟩,⟨Z1369,(R (R Z5631 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2246,Z6987,Z2246,Z2246⟩,⟨(R u128 (R u126 Z3291 126) 128),Z7729,(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨(R u7 Z723 7),Z5019,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5790,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2435,(R (R Z7134 u28 28) u74 74),Z2435,Z2435⟩,Z3517⟩⟩,⟨⟨⟨Z141,Z3828,Z141,Z141⟩,⟨(R (R u84 Z1018 84) u116 116),Z5377,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1924,(R Z6743 u74 74),Z1924,Z1924⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7358 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4448 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),(R (R Z5518 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2100 57),Z6877,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2962 121),(R Z7588 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z582,Z4867,Z582,Z582⟩,⟨Z1390,(R (R Z5647 u32 32) u96 96),Z1390,Z1390⟩,⟨(R u36 Z2262 36),(R Z7037 u74 74),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3337,(R Z7759 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z5215,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R u65 Z1704 65),Z5812,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7177,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3575⟩⟩,⟨⟨⟨Z263,Z3868,Z263,Z263⟩,⟨Z1054,Z5397,Z1054,Z1054⟩,⟨(R (R Z1975 u110 110) u118 118),Z6767,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2831,Z7417,Z2831,Z2831⟩⟩,⟨⟨(R u1 Z398 1),Z4659,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1232 u96 96),Z5586,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6903,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3047 121),(R Z7633 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z625,Z4895,Z625,Z625⟩,⟨(R u30 Z1450 30),Z5740,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2295,(R Z7059 u74 74),Z2295,Z2295⟩,⟨Z3386,Z7803,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z854 65),Z5259,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1759 u100 100),Z5837,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u57 Z2518 57),(R Z7217 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3738,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z909,(R (R Z5314 u32 32) u96 96),Z909,Z909⟩,⟨(R u52 (R u36 Z1834 36) 52),Z5860,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨Z2613,Z7259,Z2613,Z2613⟩⟩,⟨⟨Z297,(R (R Z4204 u32 32) u96 96),Z297,Z297⟩,⟨Z1103,(R (R Z5434 u32 32) u96 96),Z1103,Z1103⟩,⟨Z2032,Z6820,Z2032,Z2032⟩,⟨Z2868,Z7478,Z2868,Z2868⟩⟩,⟨⟨Z515,Z4796,Z515,Z515⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R Z5619 u32 32) u96 96),(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨(R u99 Z2224 99),Z6960,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7691 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R (R Z4986 u32 32) u96 96),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨Z1553,Z5778,Z1553,Z1553⟩,⟨Z2407,(R Z7109 u74 74),Z2407,Z2407⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3801,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z969 u67 67),(R (R Z5348 u32 32) u96 96),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1900,(R Z6721 u28 28),Z1900,Z1900⟩,⟨(R u52 (R u36 Z2674 36) 52),(R Z7322 u28 28),(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩⟩,⟨⟨(R u71 Z326 71),Z4392,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),Z5500,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2076,Z6851,Z2076,Z2076⟩,⟨Z2914,Z7553,Z2914,Z2914⟩⟩,⟨⟨Z551,(R (R Z4837 u32 32) u96 96),Z551,Z551⟩,⟨Z1374,(R (R Z5635 u32 32) u96 96),Z1374,Z1374⟩,⟨(R u36 Z2250 36),(R Z6993 u28 28),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u128 (R u126 Z3302 126) 128),(R Z7737 u28 28),(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨Z771,Z5039,Z771,Z771⟩,⟨Z1659,Z5796,Z1659,Z1659⟩,⟨(R Z2449 u79 79),(R Z7140 u74 74),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3524⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3837,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5381,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1937,Z6749,Z1937,Z1937⟩,⟨Z2761,Z7371,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4459 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1198,Z5549,Z1198,Z1198⟩,⟨(R u121 Z2119 121),(R Z6887 u74 74),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3019 57),(R Z7593 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z592,Z4875,Z592,Z592⟩,⟨(R u84 Z1422 84),(R (R Z5651 u32 32) u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2274,(R Z7041 u74 74),Z2274,Z2274⟩,⟨Z3352,(R Z7765 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z814 1),Z5230,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1723 36),Z5817,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u128 Z2488 128),Z7187,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3608⟩⟩,⟨⟨⟨Z270,Z3882,Z270,Z270⟩,⟨Z1064,Z5402,Z1064,Z1064⟩,⟨(R u7 Z1986 7),Z6773,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2847,Z7438,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z428 65),Z4691,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1265 121),(R (R Z5602 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z6907 u28 28),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u121 Z3057 121),(R Z7647 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z644,Z4932,Z644,Z644⟩,⟨(R Z1473 u61 61),Z5750,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7072 u28 28) u74 74),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3413,Z7812,Z3413,Z3413⟩⟩,⟨⟨Z882,Z5266,Z882,Z882⟩,⟨Z1763,Z5843,Z1763,Z1763⟩,⟨(R u121 Z2541 121),Z7227,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3710,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z894 84),Z5286,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u99 Z1808 99),Z5848,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u121 Z2550 121),Z7240,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z286,Z3988,Z286,Z286⟩,⟨Z1074,Z5410,Z1074,Z1074⟩,⟨(R u71 Z2007 71),Z6788,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2852,(R Z7448 u28 28),Z2852,Z2852⟩⟩,⟨⟨Z453,Z4746,Z453,Z453⟩,⟨(R u121 Z1276 121),(R (R Z5608 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2189,Z6921,Z2189,Z2189⟩,⟨Z3071,Z7654,Z3071,Z3071⟩⟩,⟨⟨(R Z651 u79 79),Z4950,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5757,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2336,(R Z7079 u74 74),Z2336,Z2336⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3757,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u20 20),(R (R Z5327 u32 32) u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u36 (R Z1840 u35 35) 36),Z5867,(R u36 (R Z1840 u35 35) 36),(R u36 (R Z1840 u35 35) 36)⟩,⟨(R u99 Z2655 99),Z7279,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u7 Z308 7),Z4272,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5439 u32 32) u96 96),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u36 Z2041 36),Z6833,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2875,(R Z7502 u28 28),Z2875,Z2875⟩⟩,⟨⟨Z529,Z4823,Z529,Z529⟩,⟨Z1358,(R (R Z5624 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2234,Z6971,Z2234,Z2234⟩,⟨(R u128 Z3246 128),Z7699,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u7 Z710 7),Z5005,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1578 u32 32),Z5783,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2415,(R Z7123 u74 74),Z2415,Z2415⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1002 84),Z5366,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1911,(R Z6732 u74 74),Z1911,Z1911⟩,⟨(R u52 (R Z2688 u20 20) 52),Z7339,(R u52 (R Z2688 u20 20) 52),(R u52 (R Z2688 u20 20) 52)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4436 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),(R (R Z5511 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2081 u100 100),Z6860,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z2945 57),Z7572,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z561,Z4857,Z561,Z561⟩,⟨Z1379,(R (R Z5640 u32 32) u96 96),Z1379,Z1379⟩,⟨Z2255,Z7003,Z2255,Z2255⟩,⟨Z3319,(R Z7744 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z783 u32 32),Z5048,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1692 65),Z5803,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,(R Z7159 u74 74),Z2454,Z2454⟩,Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3858,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,Z5388,Z1044,Z1044⟩,⟨Z1951,(R Z6754 u28 28),Z1951,Z1951⟩,⟨(R (R Z2770 u118 118) u125 125),Z7385,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4468 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1209 84),Z5572,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2128 121),(R Z6892 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3030 57),Z7611,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z598 u74 74),Z4883,(R Z598 u74 74),(R Z598 u74 74)⟩,⟨Z1430,Z5722,Z1430,Z1430⟩,⟨Z2284,(R Z7048 u74 74),Z2284,Z2284⟩,⟨Z3373,Z7775,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5240 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1743,Z5826,Z1743,Z1743⟩,⟨(R u128 Z2499 128),Z7199,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3716,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z902 84),Z5298,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u100 100),Z5852,(R (R u99 (R Z1816 u67 67) 99) u100 100),(R (R u99 (R Z1816 u67 67) 99) u100 100)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7248 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z290,Z4060,Z290,Z290⟩,⟨(R u30 Z1078 30),Z5415,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6805,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z2857,Z7455,Z2857,Z2857⟩⟩,⟨⟨Z462,(R (R Z4771 u32 32) u96 96),Z462,Z462⟩,⟨Z1282,(R (R Z5612 u32 32) u96 96),Z1282,Z1282⟩,⟨(R Z2214 u35 35),Z6931,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3107,Z7659,Z3107,Z3107⟩⟩,⟨⟨(R u30 Z655 30),Z4977,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R Z1499 u125 125),Z5767,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7089 u74 74),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z943,(R (R Z5341 u32 32) u96 96),Z943,Z943⟩,⟨Z1885,Z5872,Z1885,Z1885⟩,⟨(R u99 Z2659 99),Z7284,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u7 Z315 7),Z4292,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1129,Z5479,Z1129,Z1129⟩,⟨(R u36 Z2048 36),(R Z6842 u28 28),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u52 Z2884 52),(R Z7525 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R Z543 u67 67),(R (R Z4830 u32 32) u96 96),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R Z1363 u28 28),(R (R Z5628 u32 32) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2243,Z6979,Z2243,Z2243⟩,⟨Z3256,Z7719,Z3256,Z3256⟩⟩,⟨⟨(R u7 Z719 7),Z5015,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1594,Z5787,Z1594,Z1594⟩,⟨Z2428,(R (R Z7131 u28 28) u74 74),Z2428,Z2428⟩,Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3825,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1010 84),Z5374,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1921,(R (R Z6738 u28 28) u74 74),Z1921,Z1921⟩,⟨Z2738,(R Z7354 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4443 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),(R (R Z5515 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),Z6873,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),Z7583,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z579,Z4863,Z579,Z579⟩,⟨Z1387,(R (R Z5644 u32 32) u96 96),Z1387,Z1387⟩,⟨(R u36 Z2259 36),Z7024,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3326,(R Z7755 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z802,Z5203,Z802,Z802⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5808,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2472,(R Z7164 u74 74),Z2472,Z2472⟩,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3863,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1050,Z5394,Z1050,Z1050⟩,⟨(R (R Z1971 u110 110) u118 118),Z6760,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2827,Z7394,Z2827,Z2827⟩⟩,⟨⟨Z387,Z4619,Z387,Z387⟩,⟨(R u84 Z1221 84),Z5579,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2145,(R Z6897 u74 74),Z2145,Z2145⟩,⟨(R u57 Z3034 57),Z7622,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z620,Z4891,Z620,Z620⟩,⟨(R u84 Z1440 84),Z5735,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2292 u100 100),(R Z7053 u74 74),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3382,Z7787,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5244 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1756,Z5831,Z1756,Z1756⟩,⟨(R u57 Z2509 57),Z7209,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z906 84),Z5305,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u36 Z1831 36),Z5857,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7253 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨Z294,Z4100,Z294,Z294⟩,⟨(R u30 Z1084 30),Z5427,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6813,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z2864,Z7474,Z2864,Z2864⟩⟩,⟨⟨Z499,Z4790,Z499,Z499⟩,⟨Z1316,(R (R Z5616 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2221,Z6940,Z2221,Z2221⟩,⟨Z3231,Z7675,Z3231,Z3231⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z4983 u32 32) u96 96),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5773,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2402,(R Z7101 u74 74),Z2402,Z2402⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3778,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z950 84),(R (R Z5345 u32 32) u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1897,Z6718,Z1897,Z1897⟩,⟨(R u52 (R u36 Z2669 36) 52),Z7301,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4369 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),Z5487,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2070,(R Z6847 u28 28),Z2070,Z2070⟩,⟨(R (R Z2902 u54 54) u64 64),Z7533,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z547,(R (R Z4834 u32 32) u96 96),Z547,Z547⟩,⟨Z1370,(R (R Z5632 u32 32) u96 96),Z1370,Z1370⟩,⟨(R u36 Z2247 36),Z6988,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u128 (R u126 Z3292 126) 128),(R Z7733 u28 28),(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨(R u7 Z725 7),Z5020,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5791,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2438,(R (R Z7136 u28 28) u74 74),Z2438,Z2438⟩,Z3519⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3830,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5378,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1925,(R Z6744 u74 74),Z1925,Z1925⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7361 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4452 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1175 71),(R (R Z5519 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2112 121),(R Z6884 u74 74),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2963 121),(R Z7589 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z589,Z4868,Z589,Z589⟩,⟨Z1391,(R (R Z5648 u32 32) u96 96),Z1391,Z1391⟩,⟨Z2269,(R Z7038 u74 74),Z2269,Z2269⟩,⟨Z3339,(R Z7760 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z5216,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1712,Z5814,Z1712,Z1712⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7178 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3579⟩⟩,⟨⟨⟨Z266,Z3875,Z266,Z266⟩,⟨Z1056,Z5399,Z1056,Z1056⟩,⟨(R (R Z1976 u110 110) u118 118),Z6768,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2833,Z7425,Z2833,Z2833⟩⟩,⟨⟨(R u1 Z405 1),Z4663,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1235,(R (R Z5598 u32 32) u96 96),Z1235,Z1235⟩,⟨(R (R Z2161 u46 46) u58 58),Z6904,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3048 121),Z7637,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z631,Z4899,Z631,Z631⟩,⟨(R u30 Z1455 30),Z5741,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2308,(R Z7062 u74 74),Z2308,Z2308⟩,⟨Z3388,Z7804,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z856 65),Z5260,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1760 u100 100),Z5840,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2521 57),Z7221,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3739,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z910,Z5317,Z910,Z910⟩,⟨(R u52 (R u36 Z1835 36) 52),Z5861,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨(R u52 Z2620 52),Z7260,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u7 Z302 7),Z4232,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1105,(R (R Z5435 u32 32) u96 96),Z1105,Z1105⟩,⟨Z2033,Z6823,Z2033,Z2033⟩,⟨Z2869,Z7480,Z2869,Z2869⟩⟩,⟨⟨Z518,Z4797,Z518,Z518⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R Z5620 u32 32) u96 96),(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨(R u99 Z2226 99),(R Z6961 u28 28),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7692 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4987 u32 32) u96 96),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1565,Z5779,Z1565,Z1565⟩,⟨Z2409,(R Z7112 u74 74),Z2409,Z2409⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3803,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z997 84),(R (R Z5349 u32 32) u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1902,Z6725,Z1902,Z1902⟩,⟨(R u52 Z2677 52),Z7326,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u71 Z332 71),Z4400,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),Z5505,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2077 u100 100),Z6852,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u128 Z2924 128),Z7554,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨Z553,Z4849,Z553,Z553⟩,⟨Z1375,(R (R Z5636 u32 32) u96 96),Z1375,Z1375⟩,⟨(R u36 Z2251 36),(R Z6995 u28 28),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u128 (R u126 Z3304 126) 128),(R Z7738 u28 28),(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨Z776,Z5040,Z776,Z776⟩,⟨(R u1 Z1666 1),Z5797,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2450 u79 79),(R Z7141 u74 74),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3545⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3839,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨Z1023,Z5382,Z1023,Z1023⟩,⟨(R (R Z1945 u46 46) u54 54),Z6750,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2764,Z7372,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4460 u32 32) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5553,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u121 Z2121 121),(R Z6888 u74 74),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3020 57),(R Z7594 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z593 u74 74),Z4876,(R Z593 u74 74),(R Z593 u74 74)⟩,⟨Z1423,(R (R Z5652 u32 32) u96 96),Z1423,Z1423⟩,⟨Z2275,(R Z7042 u74 74),Z2275,Z2275⟩,⟨Z3353,(R Z7767 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5236 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1724 36),Z5818,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2489,(R Z7192 u28 28),Z2489,Z2489⟩,Z3609⟩⟩,⟨⟨⟨Z271,Z3883,Z271,Z271⟩,⟨Z1067,Z5403,Z1067,Z1067⟩,⟨(R u7 Z1987 7),Z6774,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2848,Z7439,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z430 65),Z4727,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),(R (R Z5604 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),Z6911,(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,⟨(R u121 Z3058 121),(R Z7648 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z646 u79 79),(R (R Z4939 u32 32) u96 96),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1484,Z5751,Z1484,Z1484⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7073 u74 74),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3415,Z7833,Z3415,Z3415⟩⟩,⟨⟨(R Z885 u20 20),Z5275,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1764 u100 100),Z5844,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2542 121),Z7229,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36181 ok36181)
