import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s33881 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506485) (lf 57349) (lf 57349)) (node (lf 53328528793625) (lf 8855392002071987912728) (lf 53328528793625) (lf 53328528793625)) (node (lf 12027736550504384708614) (lf 9150611997831264501844) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15504007331) (lf 7305658333195195957270) (lf 15504007331) (lf 15504007331))) (node (node (lf 1253513) (lf 3309929) (lf 1253513) (lf 1253513)) (node (lf 12349390984) (lf 1026922976333217820) (lf 12349390984) (lf 12349390984)) (node (lf 1695823) (lf 134702523645972) (lf 1695823) (lf 1695823)) (node (lf 15906676909) (lf 1071965575314260038) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403111059) (lf 125353386082332) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 9371900847131911159852) (lf 12550824099) (lf 12550824099)) (node (lf 119311307530389) (lf 134703731900490) (lf 119311307530389) (lf 119311307530389)) (lf 8523800679)) (node (node (lf 88520954929289) (lf 1117010364392734806) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819325087) (lf 1144037459110920244) (lf 12819325087) (lf 12819325087)) (node (lf 121510733373595) (lf 7674512144379207122956) (lf 121510733373595) (lf 121510733373595)) (lf 3547567))) (node (node (node (lf 1597573) (lf 3342661) (lf 1597573) (lf 1597573)) (node (lf 2617548835) (lf 8486529178191163850776) (lf 2617548835) (lf 2617548835)) (node (lf 14564335813) (lf 9150666042126304673878) (lf 14564335813) (lf 14564335813)) (node (lf 61029942616135) (lf 101165405372442) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112159850864772) (lf 3424633) (lf 112159850864772) (lf 112159850864772)) (node (lf 26941055131685) (lf 1117009263874179100) (lf 26941055131685) (lf 26941055131685)) (node (lf 1958095) (lf 1103496267982045206) (lf 1958095) (lf 1958095)) (lf 17114718439)) (node (node (lf 117108257235077) (lf 102258474123275) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107859607) (lf 954863182198259764) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577667287) (lf 1103512763877933126) (lf 16577667287) (lf 16577667287)) (lf 9372063017957162926262)) (node (node (lf 6789122479188201341064) (lf 954846689523630104) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12752191648) (lf 8486529194683838267446) (lf 12752191648) (lf 12752191648)) (node (lf 15101288607) (lf 765688909446594572) (lf 15101288607) (lf 15101288607)) (lf 3260687))) (node (node (node (lf 4630683653) (lf 3260753) (lf 4630683653) (lf 4630683653)) (node (lf 55528894341157) (lf 1008900880973791260) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893214411) (lf 1103458883646619656) (lf 13893214411) (lf 13893214411)) (node (lf 1071983720075411622) (lf 972867686445547556) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1302663) (lf 119855827861515) (lf 1302663) (lf 1302663)) (node (lf 1062944631225090188) (lf 1035951066443415580) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027432081) (lf 1103486373316771876) (lf 14027432081) (lf 14027432081)) (lf 1153054011731837136)) (node (node (lf 84023517546408279781031942) (lf 139647037456436) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416639129) (lf 963882476215304244) (lf 12416639129) (lf 12416639129)) (node (lf 53332287348761) (lf 7969660047360073564168) (lf 53332287348761) (lf 53332287348761)) (lf 1941725)) (node (node (lf 119857371898002) (lf 819738698689445912) (lf 119857371898002) (lf 119857371898002)) (node (lf 14161633475) (lf 9371900854828492554298) (lf 14161633475) (lf 14161633475)) (node (lf 1144037465285836958) (lf 7969687075554907602964) (lf 1144037465285836958) (lf 1144037465285836958)) (lf 3522841))) (node (node (node (lf 319495) (lf 3440987) (lf 319495) (lf 319495)) (node (lf 88859811120685952352403462) (lf 136347495333916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082829) (lf 1103463281961631756) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040878251) (lf 972878685991010346) (lf 16040878251) (lf 16040878251))) (node (node (lf 5436219409) (lf 94567060045852) (lf 5436219409) (lf 5436219409)) (node (lf 12819226791) (lf 918828887084269612) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 134701583302698) (lf 14295916739) (lf 14295916739)) (lf 2007219)) (node (node (lf 13745439023113) (lf 1026922976333217803) (lf 13745439023113) (lf 13745439023113)) (node (lf 102816283967642) (lf 981902372551442484) (lf 102816283967642) (lf 102816283967642)) (node (lf 136903762043033) (lf 972852292208689160) (lf 136903762043033) (lf 136903762043033)) (lf 17249018081)) (node (node (lf 2214846487) (lf 8412553050711841521688) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289283) (lf 8855473095452583051340) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709890961569) (lf 936849887495585812) (lf 123709890961569) (lf 123709890961569)) (lf 3260711)))) (node (node (node (node (lf 548869) (lf 3424567) (lf 548869) (lf 548869)) (node (lf 87046200935750735069642768) (lf 8265105198911463276568) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14430036163) (lf 9371981933915436531796) (lf 14430036163) (lf 14430036163)) (node (lf 57731139018789) (lf 909828289865531414) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 614411) (lf 3309935) (lf 614411) (lf 614411)) (node (lf 10994466657705893576714) (lf 1144016568389681180) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5302214727) (lf 1103492969312894996) (lf 5302214727) (lf 5302214727)) (node (lf 69826572574799) (lf 114361558171728) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14161240211) (lf 131950455947292) (lf 14161240211) (lf 14161240211)) (node (lf 3557072917) (lf 9371909854331165917228) (lf 3557072917) (lf 3557072917)) (node (lf 121510330671253) (lf 134706147819630) (lf 121510330671253) (lf 121510330671253)) (lf 7986798647)) (node (node (lf 119307280507017) (lf 1080987063388209163) (lf 119307280507017) (lf 119307280507017)) (node (lf 17114325175) (lf 1144039658134208564) (lf 17114325175) (lf 17114325175)) (node (lf 120410684874907) (lf 6272586616372495335436) (lf 120410684874907) (lf 120410684874907)) (lf 3227913))) (node (node (node (lf 1335443) (lf 3260743) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 8855473066865280729112) (lf 11476967587) (lf 11476967587)) (node (lf 118761216065732) (lf 8855473106447699329120) (lf 118761216065732) (lf 118761216065732)) (node (lf 61029808136231) (lf 7674593220167616217120) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 253969) (lf 3539321) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 1026938369496236060) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502292496) (lf 134700510019610) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 17114718383)) (node (node (lf 954846693886673028) (lf 117653515960331) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015642841239) (lf 1116992771199516724) (lf 105015642841239) (lf 105015642841239)) (node (lf 14430134423) (lf 1103500669920936016) (lf 14430134423) (lf 14430134423)) (lf 206716307161176)) (node (node (lf 7969822190145161560200) (lf 1026904284635299864) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 17181376672) (lf 9371981917422762115126) (lf 17181376672) (lf 17181376672)) (node (lf 17114603727) (lf 909828289194442764) (lf 17114603727) (lf 17114603727)) (lf 3195157))) (node (node (node (lf 11074084997) (lf 3391829) (lf 11074084997) (lf 11074084997)) (node (lf 11611185315) (lf 1116987273641295900) (lf 11611185315) (lf 11611185315)) (node (lf 13893198019) (lf 1103473177297993736) (lf 13893198019) (lf 13893198019)) (node (lf 62129454243941) (lf 882806693175001126) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695919) (lf 83571943833624) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 1035953265466703900) (lf 3288719399) (lf 3288719399)) (node (lf 15101206673) (lf 1103496268921569316) (lf 15101206673) (lf 15101206673)) (lf 140753663541456)) (node (node (lf 118208171548823) (lf 954863185621057590) (lf 118208171548823) (lf 118208171548823)) (node (lf 1515673) (lf 1035940071326974004) (lf 1515673) (lf 1515673)) (node (lf 66526426865689) (lf 675614714117668872) (lf 66526426865689) (lf 66526426865689)) (lf 1720444884563640382)) (node (node (lf 18143888236565) (lf 963853888912785432) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042021443) (lf 9150611983537613340730) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332287299617) (lf 738671705970737172) (lf 53332287299617) (lf 53332287299617)) (lf 3277083))) (node (node (node (lf 1368199) (lf 3490145) (lf 1368199) (lf 1368199)) (node (lf 12282355879) (lf 954863182198259740) (lf 12282355879) (lf 12282355879)) (node (lf 121509793849485) (lf 134702523580428) (lf 121509793849485) (lf 121509793849485)) (node (lf 130857723248810) (lf 118759604551728) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 10805715081) (lf 3489890315) (lf 10805715081) (lf 10805715081)) (node (lf 11216124826914795126800) (lf 1008900880973856812) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430134419) (lf 134701583761450) (lf 14430134419) (lf 14430134419)) (lf 1859795)) (node (node (lf 48929945346057) (lf 963886874261880843) (lf 48929945346057) (lf 48929945346057)) (node (lf 483357) (lf 1080981565829988404) (lf 483357) (lf 483357)) (node (lf 16711885013) (lf 5534689831825006821388) (lf 16711885013) (lf 16711885013)) (lf 2105569)) (node (node (lf 4228112407) (lf 7896125281440327368728) (lf 4228112407) (lf 4228112407)) (node (lf 15369609413) (lf 8265105231896812109908) (lf 15369609413) (lf 15369609413)) (node (lf 9445746396616225063072) (lf 7969849205141493235732) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3195179)))) (node (node (node (node (lf 548875) (lf 3244351) (lf 548875) (lf 548875)) (node (lf 10805829785) (lf 9150548914451132366872) (lf 10805829785) (lf 10805829785)) (node (lf 15503909063) (lf 8855446079352376918102) (lf 15503909063) (lf 15503909063)) (node (lf 125909316706469) (lf 1071957876451164182) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 81000833945388945089052676) (lf 3457393) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745468587) (lf 1117004865827602460) (lf 11745468587) (lf 11745468587)) (node (lf 14027448519) (lf 1103512760522489876) (lf 14027448519) (lf 14027448519)) (node (lf 17114734831) (lf 130854232637544) (lf 17114734831) (lf 17114734831))) (node (node (lf 46731190542357) (lf 94561490010123) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638307581975) (lf 9371972904725949218860) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002017000365523092) (lf 134702925938750) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16712130775)) (node (node (lf 119307817394325) (lf 1144039658134208523) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015911309471) (lf 1117024657037197364) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832853197) (lf 693631315408535564) (lf 14832853197) (lf 14832853197)) (lf 3178765))) (node (node (node (lf 1089541) (lf 3195211) (lf 1089541) (lf 1089541)) (node (lf 12013854883) (lf 9372062965723380514840) (lf 12013854883) (lf 12013854883)) (node (lf 118761216065672) (lf 8855473108646722584676) (lf 118761216065672) (lf 118761216065672)) (node (lf 131407143526567) (lf 828753601907441700) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 385055) (lf 3359103) (lf 385055) (lf 385055)) (node (lf 3020201997) (lf 1144031961552699420) (lf 3020201997) (lf 3020201997)) (node (lf 14027448525) (lf 1103490771094913056) (lf 14027448525) (lf 14027448525)) (lf 62129856913489)) (node (node (lf 47830836387863) (lf 125353386082356) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968320663) (lf 963872580610506804) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577650839) (lf 1103512765085892696) (lf 16577650839) (lf 16577650839)) (lf 9445854497302812229816)) (node (node (lf 85231410240267290920763402) (lf 1143997876691763224) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 8855355991966666555450) (lf 5033746499) (lf 5033746499)) (node (lf 14698602655) (lf 7453376395475658784780) (lf 14698602655) (lf 14698602655)) (lf 3211543))) (node (node (node (lf 13221601413) (lf 3408215) (lf 13221601413) (lf 13221601413)) (node (lf 15369347237) (lf 112155286732828) (lf 15369347237) (lf 15369347237)) (node (lf 1679437) (lf 1103486371437723656) (lf 1679437) (lf 1679437)) (node (lf 1621357445551800420) (lf 972878685722574886) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 2214731789) (lf 1008889885857349643) (lf 2214731789) (lf 2214731789)) (node (lf 4228243499) (lf 1080990361923141660) (lf 4228243499) (lf 4228243499)) (node (lf 5839167571) (lf 134701314867238) (lf 5839167571) (lf 5839167571)) (lf 974899)) (node (node (lf 118209782145171) (lf 1008906378532012043) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638576050203) (lf 963886874261880884) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691900407449987498008) (lf 675614717875765256) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 17114783935)) (node (node (lf 1946378261) (lf 1035911484024455192) (lf 1946378261) (lf 1946378261)) (node (lf 11953940565911115702338) (lf 9150539935839179931724) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1585320401054597152) (lf 7969741118750436147220) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3244321))) (node (node (node (lf 9739988966106397196292) (lf 3391845) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416508069) (lf 1035927976698888220) (lf 12416508069) (lf 12416508069)) (node (lf 114912724033677) (lf 1103500665357533196) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974509) (lf 118754235842608) (lf 1974509) (lf 1974509))) (node (node (lf 1204243) (lf 112155286536203) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 1116987273641361452) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 134703462531120) (lf 1744981) (lf 1744981)) (lf 2040053)) (node (node (lf 48930482233353) (lf 1080980466318344203) (lf 48930482233353) (lf 48930482233353)) (node (lf 1564735) (lf 1035947767908483124) (lf 1564735) (lf 1564735)) (node (lf 16711884953) (lf 6124985642184786214924) (lf 16711884953) (lf 16711884953)) (lf 3227907)) (node (node (lf 1319071) (lf 8855355973274968883224) (lf 1319071) (lf 1319071)) (node (lf 15369543813) (lf 9150548947436481200212) (lf 15369543813) (lf 15369543813)) (node (lf 6778806307) (lf 972858890352525332) (lf 6778806307) (lf 6778806307)) (lf 3211569)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813465) (lf 8486511163792654336024) (lf 15100813465) (lf 15100813465)) (node (lf 13356277897) (lf 9150611998930776129622) (lf 13356277897) (lf 13356277897)) (node (lf 1099004218327990436) (lf 828755800259641370) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 112709673787525) (lf 3424627) (lf 112709673787525) (lf 112709673787525)) (node (lf 12550791339) (lf 1008922871206674460) (lf 12550791339) (lf 12550791339)) (node (lf 1695947) (lf 134700241125398) (lf 1695947) (lf 1695947)) (lf 132507192058063)) (node (node (lf 83417800140907063963435012) (lf 1026915279751708683) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101717107957927) (lf 9150666019036560490540) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104419557713788950) (lf 1103512763743715396) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 17114783927)) (node (node (lf 101715631349897) (lf 83566373601304) (lf 101715631349897) (lf 101715631349897)) (node (lf 9371806279240076607646) (lf 8412679167994082541622) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1008927827197329612) (lf 828753600296828940) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3326221))) (node (node (node (lf 4630585349) (lf 3490125) (lf 4630585349) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 918828887084204060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 9372063007504822370404) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407143297191) (lf 90166933192740) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187975) (lf 3473791) (lf 1187975) (lf 1187975)) (node (lf 130303739076749) (lf 1080983764853276700) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174948559) (lf 1103512761327796256) (lf 16174948559) (lf 16174948559)) (lf 1657386792662138960)) (node (node (lf 84022336846697872777953286) (lf 131950455947316) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076626847213796245654) (lf 1035930175722176564) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 5534689829625983565832) (lf 53332287348821) (lf 53332287348821)) (lf 2105581)) (node (node (lf 120407194820755) (lf 8264916047727113371672) (lf 120407194820755) (lf 120407194820755)) (node (lf 15235326147) (lf 8412670162993851039802) (lf 15235326147) (lf 15235326147)) (node (lf 17114521759) (lf 5903633724897170210836) (lf 17114521759) (lf 17114521759)) (lf 3326231))) (node (node (node (lf 7231862348606289805445) (lf 3227993) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368103) (lf 123151745187868) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 1103496267042521096) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960203) (lf 972870983906361386) (lf 16040960203) (lf 16040960203))) (node (node (lf 3288473609) (lf 1080947482513244184) (lf 3288473609) (lf 3288473609)) (node (lf 7449600047) (lf 1144046255204073500) (lf 7449600047) (lf 7449600047)) (node (lf 5839151171) (lf 1103496269055787046) (lf 5839151171) (lf 5839151171)) (lf 1666396739890462770)) (node (node (lf 7896026205551489900678) (lf 1080963973643681803) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 102816351084699) (lf 1035944469373550644) (lf 102816351084699) (lf 102816351084699)) (node (lf 119311441764505) (lf 720650714149552136) (lf 119311441764505) (lf 119311441764505)) (lf 17249067249)) (node (node (lf 1946329101) (lf 7527091320773662916632) (lf 1946329101) (lf 1946329101)) (node (lf 11953940565911115702276) (lf 9150593979034708475980) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 17248821465) (lf 101165002260500) (lf 17248821465) (lf 17248821465)) (lf 3227941))) (node (node (node (lf 10268778629) (lf 3424615) (lf 10268778629) (lf 10268778629)) (node (lf 101166211170440) (lf 954865381221548060) (lf 101166211170440) (lf 101166211170440)) (node (lf 8707854109071898132676) (lf 1103472078591655956) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177957) (lf 909834889216999492) (lf 16175177957) (lf 16175177957))) (node (node (lf 10134659219) (lf 117653515763723) (lf 10134659219) (lf 10134659219)) (node (lf 3691405331) (lf 9150422824656682041388) (lf 3691405331) (lf 3691405331)) (node (lf 1531272257522516036) (lf 16442523696) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 8523817079)) (node (node (lf 88520954929301) (lf 1026938371845161046) (lf 88520954929301) (lf 88520954929301)) (node (lf 11732412989545260630046) (lf 1026943867054456884) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 190221619183642) (lf 7010429357724455305228) (lf 190221619183642) (lf 190221619183642)) (lf 3350935)) (node (node (lf 12819095703) (lf 8043735262827291246616) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172895966150788) (lf 9150593983432754987092) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789635) (lf 7969714098252183502870) (lf 15369789635) (lf 15369789635)) (lf 3326257))))) (node (node (node (node (node (lf 90117) (lf 3522869) (lf 90117) (lf 90117)) (node (lf 53328528777241) (lf 9150539907251877609496) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027736550504854511622) (lf 9371972926716181774420) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1859779) (lf 828755799991205910) (lf 1859779) (lf 1859779))) (node (node (lf 106507) (lf 3342697) (lf 106507) (lf 106507)) (node (lf 12349374600) (lf 1035930175722176540) (lf 12349374600) (lf 12349374600)) (node (lf 5436465227) (lf 1103486372243030036) (lf 5436465227) (lf 5436465227)) (node (lf 15906480301) (lf 936859785516154954) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013723795) (lf 125351036682251) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 8412679162496524402732) (lf 12550824083) (lf 12550824083)) (node (lf 117112149942421) (lf 134704134553680) (lf 117112149942421) (lf 117112149942421)) (lf 8523800663)) (node (node (lf 101715631349911) (lf 1008926169741606923) (lf 101715631349911) (lf 101715631349911)) (node (lf 17114325179) (lf 1035953265466703924) (lf 17114325179) (lf 17114325179)) (node (lf 14698569931) (lf 7969660049559096819724) (lf 14698569931) (lf 14698569931)) (lf 3383707))) (node (node (node (lf 1204359) (lf 3162439) (lf 1204359) (lf 1204359)) (node (lf 2885984291) (lf 8855464059666025971736) (lf 2885984291) (lf 2885984291)) (node (lf 14027366537) (lf 8855464099248444571744) (lf 14027366537) (lf 14027366537)) (node (lf 61029942616103) (lf 1071957876719599642) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 918828891648401540) (lf 3449251) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288703019) (lf 1144030862041055260) (lf 3288703019) (lf 3288703019)) (node (lf 1712209) (lf 1103500666028621846) (lf 1712209) (lf 1712209)) (lf 16040911055)) (node (node (lf 83572884127876) (lf 116557292929076) (lf 83572884127876) (lf 83572884127876)) (node (lf 135802102669479) (lf 963870381587218484) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384919) (lf 1103496271471706186) (lf 14564384919) (lf 14564384919)) (lf 2039929)) (node (node (lf 7969714099905612644488) (lf 963853888912588824) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 17181425848) (lf 8855464076158700388406) (lf 17181425848) (lf 17181425848)) (node (lf 15101255887) (lf 972854491231944716) (lf 15101255887) (lf 15101255887)) (lf 3293455))) (node (node (node (lf 4630814725) (lf 3293521) (lf 4630814725) (lf 4630814725)) (node (lf 10773132750418740527108) (lf 1026915279751708700) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 120410282221763) (lf 1103463281693196296) (lf 120410282221763) (lf 120410282221763)) (node (lf 1108012517094375590) (lf 828755801064947750) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695879) (lf 83571943637016) (lf 1695879) (lf 1695879)) (node (lf 129753983254668) (lf 1080987063388209180) (lf 129753983254668) (lf 129753983254668)) (node (lf 132506252353741) (lf 1103489671851704356) (lf 132506252353741) (lf 132506252353741)) (lf 140753663541484)) (node (node (lf 100615582834835) (lf 139646432870411) (lf 100615582834835) (lf 100615582834835)) (node (lf 16711622839) (lf 981896874993221684) (lf 16711622839) (lf 16711622839)) (node (lf 66526426882073) (lf 666607518621007880) (lf 66526426882073) (lf 66526426882073)) (lf 140753864851676)) (node (node (lf 119859250970779) (lf 837753097467363352) (lf 119859250970779) (lf 119859250970779)) (node (lf 15235375299) (lf 8265105217603160948794) (lf 15235375299) (lf 15235375299)) (node (lf 1144037465017401502) (lf 828750302298767380) (lf 1144037465017401502) (lf 1144037465017401502)) (lf 3162395))) (node (node (node (lf 581639) (lf 3318163) (lf 581639) (lf 581639)) (node (lf 11745419427) (lf 139646432870428) (lf 11745419427) (lf 11745419427)) (node (lf 121509793849541) (lf 1103472078054785036) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040681643) (lf 101166479114282) (lf 16040681643) (lf 16040681643))) (node (node (lf 9731940489) (lf 94560953008139) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 954857684640104492) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 1103486373719425066) (lf 14295916691) (lf 14295916691)) (lf 2023651)) (node (node (lf 48929945346069) (lf 1116994971229945914) (lf 48929945346069) (lf 48929945346069)) (node (lf 855786745484361882) (lf 1008923970718318644) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101272277) (lf 972878683709308936) (lf 15101272277) (lf 15101272277)) (lf 2105593)) (node (node (lf 4228128799) (lf 8486340027006813945880) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311491) (lf 9150621000632472748108) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709890896033) (lf 972878684514615316) (lf 123709890896033) (lf 123709890896033)) (lf 3309863)))) (node (node (node (node (lf 155655) (lf 3522871) (lf 155655) (lf 155655)) (node (lf 10625756950164884652048) (lf 8412679151501408124952) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15503777987) (lf 9150666041026793046100) (lf 15503777987) (lf 15503777987)) (node (lf 1603338648727339076) (lf 936849887629803542) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1155085) (lf 3342703) (lf 1155085) (lf 1155085)) (node (lf 10994520702001000833034) (lf 1026932871938015260) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 7449731147) (lf 1103496267847827476) (lf 7449731147) (lf 7449731147)) (node (lf 13503521126143398363182) (lf 1071971072872398928) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 7748434236364146507923) (lf 131948911755275) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387137825643986964) (lf 9150593961442522431532) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9003002018649834406084) (lf 1103489673596534846) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7986667575)) (node (node (lf 119309428007063) (lf 1117015861950873696) (lf 119309428007063) (lf 119309428007063)) (node (lf 17114325167) (lf 1080990361923141684) (lf 17114325167) (lf 17114325167)) (node (lf 990912328639266970) (lf 693631311650439180) (lf 990912328639266970) (lf 990912328639266970)) (lf 3260681))) (node (node (node (lf 1597587) (lf 3293511) (lf 1597587) (lf 1597587)) (node (lf 12013838499) (lf 9150620972045170425880) (lf 12013838499) (lf 12013838499)) (node (lf 972891882010476680) (lf 9371981940512506298464) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 108203214782563847118798918) (lf 972878685319921696) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 385041) (lf 3187075) (lf 385041) (lf 385041)) (node (lf 3288703013) (lf 1035945568885194780) (lf 3288703013) (lf 3288703013)) (node (lf 12396716465226540220432) (lf 1103472079396962336) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 140203773452463)) (node (node (lf 116558232961156) (lf 119855827861556) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015642742935) (lf 1144014369366392884) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 134704133898320) (lf 118211661586583) (lf 118211661586583)) (lf 206716307046488)) (node (node (lf 1269787) (lf 1035911484024258584) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 9150666024534118629430) (lf 1597507) (lf 1597507)) (node (lf 17114603679) (lf 936849886958714892) (lf 17114603679) (lf 17114603679)) (lf 3227925))) (node (node (node (lf 13221568645) (lf 3424597) (lf 13221568645) (lf 13221568645)) (node (lf 15369281699) (lf 1144008871808172060) (lf 15369281699) (lf 15369281699)) (node (lf 14698537163) (lf 1103475376321282056) (lf 14698537163) (lf 14698537163)) (node (lf 66527500755045) (lf 891813892429758502) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 927837191354318982) (lf 819738704125280280) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228259887) (lf 1080989262411497500) (lf 4228259887) (lf 4228259887)) (node (lf 16174948497) (lf 1103500666968145956) (lf 16174948497) (lf 16174948497)) (lf 140753663525072)) (node (node (lf 118209782161559) (lf 954863182198259723) (lf 118209782161559) (lf 118209782161559)) (node (lf 2039993) (lf 1080976068271767604) (lf 2039993) (lf 2039993)) (node (lf 66526963769369) (lf 828744803935240200) (lf 66526963769369) (lf 66526963769369)) (lf 210015244697662)) (node (node (lf 18143888236557) (lf 981868287690702872) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 9371972912422530613306) (lf 55531042086981) (lf 55531042086981)) (node (lf 193520556769360) (lf 828752501322055700) (lf 193520556769360) (lf 193520556769360)) (lf 3440925))) (node (node (node (lf 1630343) (lf 3514795) (lf 1630343) (lf 1630343)) (node (lf 15503581351) (lf 963870381587218460) (lf 15503581351) (lf 15503581351)) (node (lf 130305886871693) (lf 1103490769752735756) (lf 130305886871693) (lf 130305886871693)) (node (lf 130857723052202) (lf 12348882992) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 14026940553) (lf 100059182235659) (lf 14026940553) (lf 14026940553)) (node (lf 11216124826914795126800) (lf 1026915279751774252) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569923) (lf 1103512761998884906) (lf 14698569923) (lf 14698569923)) (lf 1859763)) (node (node (lf 18143619751945) (lf 1008922873824018516) (lf 18143619751945) (lf 18143619751945)) (node (lf 434221) (lf 1117010363385823284) (lf 434221) (lf 434221)) (node (lf 14564368537) (lf 5682263784414951669772) (lf 14564368537) (lf 14564368537)) (lf 3162371)) (node (node (lf 10805829787) (lf 8265060162915189489688) (lf 10805829787) (lf 10805829787)) (node (lf 13758931077) (lf 8412679184486756958292) (lf 13758931077) (lf 13758931077)) (node (lf 1859683) (lf 7969885233938512265236) (lf 1859683) (lf 1859683)) (lf 3244331)))) (node (node (node (node (lf 286739) (lf 3309887) (lf 286739) (lf 286739)) (node (lf 15100813471) (lf 9371909843336049639448) (lf 15100813471) (lf 15100813471)) (node (lf 8486466157489704943750) (lf 9150593984532266614870) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130307497435301) (lf 972859989864153110) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 81000834017446539126980612) (lf 3482023) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102815948431523) (lf 1144026463994478620) (lf 102815948431523) (lf 102815948431523)) (node (lf 1712335) (lf 1103469879702585366) (lf 1712335) (lf 1712335)) (node (lf 16175194319) (lf 972891875701358672) (lf 16175194319) (lf 16175194319))) (node (node (lf 46732801155093) (lf 819749699241558060) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512784544503578662) (lf 8855473077860397006892) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9003002018649834291348) (lf 1103490773510832196) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16712130743)) (node (node (lf 101715094446217) (lf 1117019160485757030) (lf 101715094446217) (lf 101715094446217)) (node (lf 140200551866551) (lf 1144046255204073524) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101305045) (lf 8781343810401557757964) (lf 15101305045) (lf 15101305045)) (lf 3195149))) (node (node (node (lf 872488965) (lf 3244363) (lf 872488965) (lf 872488965)) (node (lf 15235080355) (lf 94561490010140) (lf 15235080355) (lf 15235080355)) (node (lf 118761216049288) (lf 9371981942711529554020) (lf 118761216049288) (lf 118761216049288)) (node (lf 127008828350631) (lf 7969759141945038684196) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647199) (lf 3383707) (lf 647199) (lf 647199)) (node (lf 95119232770189) (lf 1008926169741606940) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573325) (lf 1103496268653133856) (lf 123709085573325) (lf 123709085573325)) (lf 62129856913457)) (node (node (lf 47832447000599) (lf 125351036878859) (lf 47832447000599) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 981886979388424244) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 134706147213416) (lf 135804116066455) (lf 135804116066455)) (lf 1121531563521802424)) (node (node (lf 85232590831888008332066826) (lf 774702702281457688) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13356277955) (lf 9150503897146556252218) (lf 13356277955) (lf 13356277955)) (node (lf 17114554575) (lf 909804097522712588) (lf 17114554575) (lf 17114554575)) (lf 3227927))) (node (node (node (lf 11074183301) (lf 3424599) (lf 11074183301) (lf 11074183301)) (node (lf 15369281669) (lf 116553870114844) (lf 15369281669) (lf 15369281669)) (node (lf 44535388921925) (lf 1103489669972656136) (lf 44535388921925) (lf 44535388921925)) (node (lf 1621361843598311524) (lf 101166210678822) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 3288473613) (lf 1026904286984699928) (lf 3288473613) (lf 3288473613)) (node (lf 7449468971) (lf 1117019159478976540) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 134702523793446) (lf 6107603027) (lf 6107603027)) (lf 811091)) (node (node (lf 6715326495144419672198) (lf 1026920779659116598) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11584834533905444192282) (lf 981901273039798324) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123709622509781) (lf 7969687068957837836296) (lf 123709622509781) (lf 123709622509781)) (lf 17114718399)) (node (node (lf 1946378253) (lf 1080947480969248792) (lf 1946378253) (lf 1946378253)) (node (lf 11953868503918561476612) (lf 8855401037858544992332) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15101305041) (lf 8781397857995132813332) (lf 15101305041) (lf 15101305041)) (lf 3277089))) (node (node (node (lf 1188959098322862084) (lf 3424613) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11208532105) (lf 1116992771199516700) (lf 11208532105) (lf 11208532105)) (node (lf 121510062301325) (lf 134699570495500) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941733) (lf 1071975465952673840) (lf 1941733) (lf 1941733))) (node (node (lf 1543675923) (lf 116557292929052) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 1144008871808237612) (lf 3959857203) (lf 3959857203)) (node (lf 48933972369429) (lf 134703730999344) (lf 48933972369429) (lf 48933972369429)) (lf 2007269)) (node (node (lf 10330573015638421454868) (lf 1117009264881107028) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 69823216705591) (lf 1080983764853276724) (lf 69823216705591) (lf 69823216705591)) (node (lf 9150593986187843240088) (lf 6272559594774731063308) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3252619)) (node (node (lf 10671579287) (lf 9150503878454858579992) (lf 10671579287) (lf 10671579287)) (node (lf 125908377247941) (lf 8412724220483030745172) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913024035) (lf 8781623037976501747732) (lf 6913024035) (lf 6913024035)) (lf 3244337)))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (node (lf 15100813457) (lf 8855446045267516456984) (lf 15100813457) (lf 15100813457)) (node (lf 14564335815) (lf 8855473100950141190230) (lf 14564335815) (lf 14564335815)) (node (lf 9003074083391570215076) (lf 101165404913690) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112711552868493) (lf 3252619) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550758563) (lf 1026937269984591900) (lf 12550758563) (lf 12550758563)) (node (lf 16040714443) (lf 134702523662358) (lf 16040714443) (lf 16040714443)) (lf 132507192058031)) (node (node (lf 83418980732527781374738436) (lf 1144008871808172043) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107957911) (lf 9372026947921477763116) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511405016791359471638) (lf 1103496271203270726) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 16577781975)) (node (node (lf 119307817394313) (lf 819738698689249304) (lf 119307817394313) (lf 119307817394313)) (node (lf 12819308705) (lf 8855401025763917086774) (lf 12819308705) (lf 12819308705)) (node (lf 15101288663) (lf 7453232280287582666764) (lf 15101288663) (lf 15101288663)) (lf 3162383))) (node (node (node (lf 1409392645) (lf 3178833) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 954857684640038940) (lf 1351717) (lf 1351717)) (node (lf 12175202411205714526218) (lf 9372026979807314968678) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 135805189808295) (lf 972878685588357156) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302673) (lf 3506559) (lf 1302673) (lf 1302673)) (node (lf 95119165653132) (lf 1117012562409111580) (lf 95119165653132) (lf 95119165653132)) (node (lf 132506252353743) (lf 1103475378200330276) (lf 132506252353743) (lf 132506252353743)) (lf 1657386792259289136)) (node (node (lf 84023517438318590189256710) (lf 131948911951883) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651826838) (lf 1080966172666970164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882133) (lf 666607514862911496) (lf 66526426882133) (lf 66526426882133)) (lf 2105565)) (node (node (lf 120409073901723) (lf 8412490000317058220056) (lf 120409073901723) (lf 120409073901723)) (node (lf 13624729795) (lf 8486457139288823463994) (lf 13624729795) (lf 13624729795)) (node (lf 1144037465285902542) (lf 675621311187435540) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 3375385))) (node (node (node (lf 1105927) (lf 3277145) (lf 1105927) (lf 1105927)) (node (lf 10846928735012479320070) (lf 125351036878876) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1495239061920104460) (lf 1103500665089097736) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906660555) (lf 93465468076074) (lf 15906660555) (lf 15906660555))) (node (node (lf 5435957257) (lf 1080947480969019403) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 1144050653250650140) (lf 11745452199) (lf 11745452199)) (node (lf 5839151123) (lf 1103500667102363686) (lf 5839151123) (lf 5839151123)) (lf 2023669)) (node (node (lf 7896026205551422750854) (lf 1116992772206690358) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 104466155454634) (lf 1080980466318344244) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101272279) (lf 7969732104954111623176) (lf 15101272279) (lf 15101272279)) (lf 17249067233)) (node (node (lf 10477894764999764770828) (lf 8412535036313332006936) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13758931139) (lf 8486529206778466173004) (lf 13758931139) (lf 13758931139)) (node (lf 15101272225) (lf 972858889278455828) (lf 15101272225) (lf 15101272225)) (lf 3162407))) (node (node (node (lf 1122437) (lf 3457383) (lf 1122437) (lf 1122437)) (node (lf 12349391012) (lf 963872580610506780) (lf 12349391012) (lf 12349391012)) (node (lf 8707854109071898132620) (lf 1103473178103300116) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177933) (lf 936856486981271620) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403094675) (lf 119852807454731) (lf 10403094675) (lf 10403094675)) (node (lf 12550856883) (lf 7896161321232462676012) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257522515988) (lf 134706147213360) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 8121147495)) (node (node (lf 84122774184073) (lf 1026938369496236043) (lf 84122774184073) (lf 84122774184073)) (node (lf 11732696719070564040734) (lf 1035951066443415604) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1558295504352788506) (lf 7231790286609372577804) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3449251)) (node (node (lf 1302679) (lf 8265096191712208519192) (lf 1302679) (lf 1302679)) (node (lf 1630279) (lf 9371954912317672259668) (lf 1630279) (lf 1630279)) (node (lf 15369789603) (lf 720658410730946582) (lf 15369789603) (lf 15369789603)) (lf 3375413))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 155653) (lf 155653)) (node (lf 53328528744465) (lf 9371900836136794882072) (lf 53328528744465) (lf 53328528744465)) (node (lf 98531217821735768159698950) (lf 8855473099850629562452) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859747) (lf 101165136478230) (lf 1859747) (lf 1859747))) (node (node (lf 221195) (lf 3162479) (lf 221195) (lf 221195)) (node (lf 32438613270563) (lf 1080966172666970140) (lf 32438613270563) (lf 32438613270563)) (node (lf 5436465223) (lf 1103489670777962516) (lf 5436465223) (lf 5436465223)) (node (lf 1957999) (lf 111063023288394) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 126452897726492) (lf 14161207443) (lf 14161207443)) (node (lf 837769598262853778) (lf 8486466138791496826924) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510599237781) (lf 134704671424600) (lf 121510599237781) (lf 121510599237781)) (lf 8523800631)) (node (node (lf 119307817394327) (lf 1026940568519524363) (lf 119307817394327) (lf 119307817394327)) (node (lf 12819292335) (lf 1080989262411497524) (lf 12819292335) (lf 12819292335)) (node (lf 14698569883) (lf 666609717644263436) (lf 14698569883) (lf 14698569883)) (lf 3178761))) (node (node (node (lf 1335431) (lf 3211591) (lf 1335431) (lf 1335431)) (node (lf 2886000675) (lf 9150611964845915668504) (lf 2886000675) (lf 2886000675)) (node (lf 14564237449) (lf 9150612004428334268512) (lf 14564237449) (lf 14564237449)) (node (lf 57731273252903) (lf 828753601639006240) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112161729937549) (lf 3473785) (lf 112161729937549) (lf 112161729937549)) (node (lf 26941055131661) (lf 981902372551442460) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 134700241584150) (lf 62128917192781) (lf 62128917192781)) (lf 16040911023)) (node (node (lf 954846693886673028) (lf 116553870114827) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135802102669463) (lf 1008906378532012084) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441649815) (lf 1103500669518282826) (lf 119311441649815) (lf 119311441649815)) (lf 1693419988264484952)) (node (node (lf 7969822186296669536392) (lf 981868287690506264) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 140750240546976) (lf 9371972910223507357750) (lf 140750240546976) (lf 140750240546976)) (node (lf 17114603735) (lf 76972793659404) (lf 17114603735) (lf 17114603735)) (lf 3326223))) (node (node (node (lf 9463472261) (lf 3342673) (lf 9463472261) (lf 9463472261)) (node (lf 10773348923200854310916) (lf 1035922479140667420) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13758980291) (lf 1103464381204840456) (lf 13758980291) (lf 13758980291)) (node (lf 1108016365720617126) (lf 101166210220070) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1433759) (lf 83564762955787) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 1117015860944044060) (lf 1433647) (lf 1433647)) (node (lf 132505178579089) (lf 1103490771363348516) (lf 132505178579089) (lf 132505178579089)) (lf 132507124990160)) (node (node (lf 118207768879251) (lf 837769590141796363) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416639129) (lf 1008918473160097844) (lf 12416639129) (lf 12416639129)) (node (lf 66526963769429) (lf 5682272789415183171592) (lf 66526963769429) (lf 66526963769429)) (lf 2089087)) (node (node (lf 119859250946194) (lf 918817891967991832) (lf 119859250946194) (lf 119859250946194)) (node (lf 8338874188302428700867) (lf 8486466146488078221370) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1144034166482518174) (lf 7969714097152671875092) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3195163))) (node (node (node (lf 1122439) (lf 3408225) (lf 1122439) (lf 1122439)) (node (lf 12282290339) (lf 837769590141796380) (lf 12282290339) (lf 12282290339)) (node (lf 130305886871749) (lf 1103475376589717516) (lf 130305886871749) (lf 130305886871749)) (node (lf 15235375275) (lf 1071957877793341482) (lf 15235375275) (lf 15235375275))) (node (node (lf 10805715085) (lf 3489890311) (lf 10805715085) (lf 10805715085)) (node (lf 16040583343) (lf 963864884029063212) (lf 16040583343) (lf 16040583343)) (node (lf 14698602707) (lf 1103496269324222506) (lf 14698602707) (lf 14698602707)) (lf 2023635)) (node (node (lf 18143619768329) (lf 1144016568389681163) (lf 18143619768329) (lf 18143619768329)) (node (lf 483381) (lf 1026938369496236084) (lf 483381) (lf 483381)) (node (lf 136904298930389) (lf 891787499989942280) (lf 136904298930389) (lf 136904298930389)) (lf 17248952545)) (node (node (lf 2080595991) (lf 9150422813661565763608) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182403) (lf 9150666036628746534988) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709622460577) (lf 101165002719252) (lf 123709622460577) (lf 123709622460577)) (lf 3326247)))) (node (node (node (node (lf 155659) (lf 3391803) (lf 155659) (lf 155659)) (node (lf 10625756950164884619280) (lf 8486466127796380549144) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14430101703) (lf 9372062998708729348180) (lf 14430101703) (lf 14430101703)) (node (lf 1603338648727339044) (lf 972878684648833046) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 42334217805837) (lf 3375473) (lf 42334217805837) (lf 42334217805837)) (node (lf 10994520702000933650442) (lf 1035940071326973980) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449731143) (lf 1103500665894404116) (lf 7449731143) (lf 7449731143)) (node (lf 110621361578709332299202606) (lf 118759604682840) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1220629) (lf 136348502523932) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 9371954890327439704108) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 1103490773108179006) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114800375)) (node (node (lf 88520954912905) (lf 1117015860944044043) (lf 88520954912905) (lf 88520954912905)) (node (lf 17114325151) (lf 1117019159478976564) (lf 17114325151) (lf 17114325151)) (node (lf 15101305051) (lf 828747003226963980) (lf 15101305051) (lf 15101305051)) (lf 3293449))) (node (node (node (lf 1597603) (lf 3342663) (lf 1597603) (lf 1597603)) (node (lf 15235063971) (lf 9371981900930087698456) (lf 15235063971) (lf 15235063971)) (node (lf 114362498449544) (lf 9150666047623862812768) (lf 114362498449544) (lf 114362498449544)) (node (lf 108203214782563847118798886) (lf 101165808025632) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (node (lf 26941055082509) (lf 1080981565829988380) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716473473078771728) (lf 134702523744288) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 9372026984762097385646)) (node (node (lf 116558434312324) (lf 119852807651339) (lf 116558434312324) (lf 116558434312324)) (node (lf 135802505322663) (lf 918836583665713204) (lf 135802505322663) (lf 135802505322663)) (node (lf 16577650887) (lf 1103512764549021776) (lf 16577650887) (lf 16577650887)) (lf 1153058410315284696)) (node (node (lf 50031738724379) (lf 1080947480969052184) (lf 50031738724379) (lf 50031738724379)) (node (lf 4765294659) (lf 9372026953419035902006) (lf 4765294659) (lf 4765294659)) (node (lf 14698602703) (lf 972878683977744396) (lf 14698602703) (lf 14698602703)) (lf 3277077))) (node (node (node (lf 10000375941) (lf 3490133) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565667) (lf 100059182432284) (lf 125905692565667) (lf 125905692565667)) (node (lf 14698504387) (lf 134699301601288) (lf 14698504387) (lf 14698504387)) (node (lf 66528037642343) (lf 909828290939273254) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1187857) (lf 954846692946640920) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 1117018059967332380) (lf 7449485359) (lf 7449485359)) (node (lf 132506252353681) (lf 134701181108260) (lf 132506252353681) (lf 132506252353681)) (lf 974947)) (node (node (lf 100615985488019) (lf 963870384875814966) (lf 100615985488019) (lf 100615985488019)) (node (lf 16711622809) (lf 1117004865827602484) (lf 16711622809) (lf 16711622809)) (node (lf 12691792317210438565912) (lf 7674521149379438624776) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 17114783983)) (node (node (lf 2214830107) (lf 1008889885857579032) (lf 2214830107) (lf 2214830107)) (node (lf 55530505150469) (lf 9150666026733141884986) (lf 55530505150469) (lf 55530505150469)) (node (lf 193520556769312) (lf 828753600833699860) (lf 193520556769312) (lf 193520556769312)) (lf 3178785))) (node (node (node (lf 1122313) (lf 3539297) (lf 1122313) (lf 1122313)) (node (lf 15503646887) (lf 1008906378532012060) (lf 15503646887) (lf 15503646887)) (node (lf 121510062301381) (lf 1103492968776024076) (lf 121510062301381) (lf 121510062301381)) (node (lf 129757540335786) (lf 130854232637488) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 14027071633) (lf 102258473926663) (lf 14027071633) (lf 14027071633)) (node (lf 1369155862660497424) (lf 1035922479140732972) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14698569875) (lf 16443179056) (lf 14698569875) (lf 14698569875)) (lf 1728691)) (node (node (lf 48930482233365) (lf 1026937269984591883) (lf 48930482233365) (lf 48930482233365)) (node (lf 434205) (lf 1144031961552699444) (lf 434205) (lf 434205)) (node (lf 16711950553) (lf 5903624713299868942348) (lf 16711950553) (lf 16711950553)) (lf 3187075)) (node (node (lf 10805829783) (lf 8412634115505134338072) (lf 10805829783) (lf 10805829783)) (node (lf 15369674949) (lf 8486466160781729382484) (lf 15369674949) (lf 15369674949)) (node (lf 6913040483) (lf 7674755343157132083220) (lf 6913040483) (lf 6913040483)) (lf 3309867)))) (node (node (node (node (lf 548883) (lf 3350935) (lf 548883) (lf 548883)) (node (lf 10805780625) (lf 8412697165899917639704) (lf 10805780625) (lf 10805780625)) (node (lf 14027382981) (lf 8486529212276024311894) (lf 14027382981) (lf 14027382981)) (node (lf 1099008066820260036) (lf 828750302701420570) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 81000834017453136398098442) (lf 3359091) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11611234467) (lf 963886874261880860) (lf 11611234467) (lf 11611234467)) (node (lf 16040730831) (lf 1103472078725873686) (lf 16040730831) (lf 16040730831)) (node (lf 16175194287) (lf 8781623070961850581072) (lf 16175194287) (lf 16175194287))) (node (node (lf 46732801187861) (lf 837764092583575563) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503578646) (lf 9150620983040286703660) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1761367) (lf 1103500669115629636) (lf 1761367) (lf 1761367)) (lf 17114783975)) (node (node (lf 119307280490633) (lf 1117024657037197319) (lf 119307280490633) (lf 119307280490633)) (node (lf 140200551866543) (lf 1144050653250650164) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101305037) (lf 7969732107153134878732) (lf 15101305037) (lf 15101305037)) (lf 3244301))) (node (node (node (lf 1409359877) (lf 3342667) (lf 1409359877) (lf 1409359877)) (node (lf 12013887651) (lf 819749693805658140) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 9150666049822886068324) (lf 1663051) (lf 1663051)) (node (lf 135805726941383) (lf 765702103586127908) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647215) (lf 3408255) (lf 647215) (lf 647215)) (node (lf 130303739125925) (lf 1026940568519524380) (lf 130303739125925) (lf 130303739125925)) (node (lf 132505178595533) (lf 1103500666699710496) (lf 132505178595533) (lf 132505178595533)) (lf 62129856716849)) (node (node (lf 47832446984211) (lf 126452897726516) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653869361651925158) (lf 1008908577555300404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076770979996205891734) (lf 5460866824533992112136) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1153058410180837560)) (node (node (lf 85232590957989897410068490) (lf 7822194189957278826520) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624713411) (lf 7896161328929044070458) (lf 13624713411) (lf 13624713411)) (node (lf 17114554527) (lf 972854492306014220) (lf 17114554527) (lf 17114554527)) (lf 3277079))) (node (node (node (lf 13221666949) (lf 3490135) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565637) (lf 117653515960348) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921869) (lf 1103490769484300296) (lf 44535388921869) (lf 44535388921869)) (node (lf 1621361844068098150) (lf 1071957877524906022) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 5435957261) (lf 1026904284635267083) (lf 5435957261) (lf 5435957261)) (node (lf 4228243495) (lf 1144040757645852700) (lf 4228243495) (lf 4228243495)) (node (lf 5704933395) (lf 1103486373450989606) (lf 5704933395) (lf 5704933395)) (lf 811059)) (node (node (lf 7895918115861830975622) (lf 1026920777309929483) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015911276699) (lf 1008922871206674484) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564384981) (lf 828750301493461000) (lf 14564384981) (lf 14564384981)) (lf 1153061708850118846)) (node (node (lf 18143888187405) (lf 1116976278525083672) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953940561512599404548) (lf 9371909871923351961676) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15101304993) (lf 765693303735009300) (lf 15101304993) (lf 15101304993)) (lf 3326241))) (node (node (node (lf 1188963496369373188) (lf 3457381) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12416508041) (lf 1144014369366392860) (lf 12416508041) (lf 12416508041)) (node (lf 121509793800333) (lf 1103464382010146836) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941709) (lf 891817192172601406) (lf 1941709) (lf 1941709))) (node (node (lf 1812111379) (lf 116553869918219) (lf 1812111379) (lf 1812111379)) (node (lf 3557187619) (lf 7822257251347178405932) (lf 3557187619) (lf 3557187619)) (node (lf 46734814781461) (lf 134704133701680) (lf 46734814781461) (lf 46734814781461)) (lf 2007253)) (node (node (lf 10330573011789929414664) (lf 1008923973335646294) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823216672815) (lf 1117012562409111604) (lf 69823216672815) (lf 69823216672815)) (node (lf 1794139) (lf 666609713886167052) (lf 1794139) (lf 1794139)) (lf 3260675)) (node (node (lf 12819095707) (lf 9371864807339775852568) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289221) (lf 8486511196778003169364) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504023779) (lf 7969687076654419230742) (lf 15504023779) (lf 15504023779)) (lf 3260721)))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (node (lf 1008894837821472912) (lf 9150593950447406153752) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14027382921) (lf 9150621006130030886998) (lf 14027382921) (lf 14027382921)) (node (lf 1099008066820014244) (lf 909828290133966874) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 112711552835717) (lf 3375481) (lf 112711552835717) (lf 112711552835717)) (node (lf 837765199746654370) (lf 1035944469373550620) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1695943) (lf 1103489670912180246) (lf 1695943) (lf 1695943)) (lf 140203907735759)) (node (node (lf 83418980840616371454885892) (lf 100064618266676) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105015777091751) (lf 837769590141796404) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104419557713690646) (lf 1103500669249847366) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 16577781943)) (node (node (lf 119309428072601) (lf 837753097467166744) (lf 119309428072601) (lf 119309428072601)) (node (lf 17248542905) (lf 9371909859828724056118) (lf 17248542905) (lf 17248542905)) (node (lf 15101288655) (lf 828755799320117260) (lf 15101288655) (lf 15101288655)) (lf 3211535))) (node (node (node (lf 2483134469) (lf 3211601) (lf 2483134469) (lf 2483134469)) (node (lf 55528357404707) (lf 963864884028997660) (lf 55528357404707) (lf 55528357404707)) (node (lf 12175256455500754599946) (lf 9372063008604333998182) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1108016365720846534) (lf 101166076461092) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1433745) (lf 9060122635) (lf 1433745) (lf 1433745)) (node (lf 129753983303844) (lf 1144034160575987740) (lf 129753983303844) (lf 129753983303844)) (node (lf 15101206733) (lf 134701180649508) (lf 15101206733) (lf 15101206733)) (lf 132507192107217)) (node (node (lf 84023517546404981246148614) (lf 136348502523956) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653868811560468630) (lf 1116994970222805044) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603545) (lf 828743704423596040) (lf 48934106603545) (lf 48934106603545)) (lf 2007277)) (node (node (lf 120409073868947) (lf 9150359763266782461976) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161600707) (lf 8855392020763685584954) (lf 14161600707) (lf 14161600707)) (node (lf 1008926177661403294) (lf 828744804740546580) (lf 1008926177661403294) (lf 1008926177661403294)) (lf 3408153))) (node (node (node (lf 73735) (lf 3342681) (lf 73735) (lf 73735)) (node (lf 10847144907794593103878) (lf 126450682724380) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082885) (lf 134699302060040) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906660523) (lf 909828291207708714) (lf 15906660523) (lf 15906660523))) (node (node (lf 3288604689) (lf 1116976279532273688) (lf 3288604689) (lf 3288604689)) (node (lf 12819226795) (lf 819749693805723692) (lf 12819226795) (lf 12819226795)) (node (lf 14430150867) (lf 134701315325990) (lf 14430150867) (lf 14430150867)) (lf 2007267)) (node (node (lf 1253401) (lf 1144014369366392843) (lf 1253401) (lf 1253401)) (node (lf 104466155454618) (lf 1117009263874179124) (lf 104466155454618) (lf 104466155454618)) (node (lf 16711885015) (lf 828753600028393480) (lf 16711885015) (lf 16711885015)) (lf 2105599)) (node (node (lf 1302559) (lf 7822257240352062128152) (lf 1302559) (lf 1302559)) (node (lf 14295802051) (lf 8855464088253328293964) (lf 14295802051) (lf 14295802051)) (node (lf 15101206689) (lf 81370840170516) (lf 15101206689) (lf 15101206689)) (lf 3211559))) (node (node (node (lf 10268844169) (lf 3178857) (lf 10268844169) (lf 10268844169)) (node (lf 11141415048) (lf 981886979388424220) (lf 11141415048) (lf 11141415048)) (node (lf 8707854107422429315212) (lf 1103475377126588436) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177901) (lf 107764488405060) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013707411) (lf 123154362794012) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 8265096202707324796972) (lf 12282388643) (lf 12282388643)) (node (lf 1531270608053633044) (lf 134703329247300) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 8121147479)) (node (node (lf 101715094462613) (lf 1035945571099918422) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819325111) (lf 1080987063388209204) (lf 12819325111) (lf 12819325111)) (node (lf 14832853195) (lf 7305577262904345001996) (lf 14832853195) (lf 14832853195)) (lf 3482023)) (node (node (lf 1564831) (lf 8412670144302153367576) (lf 1564831) (lf 1564831)) (node (lf 12027664488512300269574) (lf 8486529211176512684116) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1892579) (lf 7969732112650693017622) (lf 1892579) (lf 1892579)) (lf 3391797))))) (node (node (node (node (node (lf 286725) (lf 3408183) (lf 286725) (lf 286725)) (node (lf 10625473221738958618640) (lf 8043744270026546003992) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 13893165251) (lf 9150621005030519259220) (lf 13893165251) (lf 13893165251)) (node (lf 1876069) (lf 972859988790083606) (lf 1876069) (lf 1876069))) (node (node (lf 352267) (lf 3285391) (lf 352267) (lf 352267)) (node (lf 90067113590792198824411146) (lf 1116994970222805020) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 1103490770289606676) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574823) (lf 972891881070067792) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12013756563) (lf 126450682527755) (lf 12013756563) (lf 12013756563)) (node (lf 3557187621) (lf 9150548925446248644652) (lf 3557187621) (lf 3557187621)) (node (lf 119311307415701) (lf 16443179112) (lf 119311307415701) (lf 119311307415701)) (lf 7986798679)) (node (node (lf 101715094462601) (lf 1026943867054456843) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819292319) (lf 1117018059967332404) (lf 12819292319) (lf 12819292319)) (node (lf 14698504347) (lf 8781316788803793485836) (lf 14698504347) (lf 14698504347)) (lf 3211529))) (node (node (node (lf 1597575) (lf 3227975) (lf 1597575) (lf 1597575)) (node (lf 11208532131) (lf 9371972893730832941080) (lf 11208532131) (lf 11208532131)) (node (lf 14564335753) (lf 9371972933313251541088) (lf 14564335753) (lf 14564335753)) (node (lf 61029808365639) (lf 7305658338692754096160) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 112161729912964) (lf 3506553) (lf 112161729912964) (lf 112161729912964)) (node (lf 3020251173) (lf 1008923970718318620) (lf 3020251173) (lf 3020251173)) (node (lf 53331750395921) (lf 1103512760656707606) (lf 53331750395921) (lf 53331750395921)) (lf 17114718415)) (node (node (lf 116558434312338) (lf 117656804573236) (lf 116558434312338) (lf 116558434312338)) (node (lf 105015642841255) (lf 1026920777309929524) (lf 105015642841255) (lf 105015642841255)) (node (lf 14430134471) (lf 134703731245130) (lf 14430134471) (lf 14430134471)) (lf 206716307161192)) (node (node (lf 7969822190145161576584) (lf 1008889885857382424) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17181425824) (lf 8855473083357955145782) (lf 17181425824) (lf 17181425824)) (node (lf 15101255839) (lf 882806691430170636) (lf 15101255839) (lf 15101255839)) (lf 3178773))) (node (node (node (lf 10000343173) (lf 3375445) (lf 10000343173) (lf 10000343173)) (node (lf 10773348927598900822020) (lf 1080958476085461020) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14698520779) (lf 1103472077786349576) (lf 14698520779) (lf 14698520779)) (node (lf 9076870067985174806694) (lf 855785095410728998) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695903) (lf 774702707851493400) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 1144037459110920220) (lf 3288719403) (lf 3288719403)) (node (lf 16175079633) (lf 1103492970386636836) (lf 16175079633) (lf 16175079633)) (lf 1153054011731837136)) (node (node (lf 100615985504407) (lf 918834388602028086) (lf 100615985504407) (lf 100615985504407)) (node (lf 16711622839) (lf 1026932871938015284) (lf 16711622839) (lf 16711622839)) (node (lf 53332287332377) (lf 6051207670890045292552) (lf 53332287332377) (lf 53332287332377)) (lf 210015244697710)) (node (node (lf 981886983952621714) (lf 954846689523826712) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1613893) (lf 8412724206189379584058) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 6272631656766815633428) (lf 1843297) (lf 1843297)) (lf 3244315))) (node (node (node (lf 1237127) (lf 3440993) (lf 1237127) (lf 1237127)) (node (lf 15503515811) (lf 918834384642424860) (lf 15503515811) (lf 15503515811)) (node (lf 112713566560397) (lf 134699570036748) (lf 112713566560397) (lf 112713566560397)) (node (lf 130857723248842) (lf 114361557975088) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 14026940557) (lf 9060122652) (lf 14026940557) (lf 14026940557)) (node (lf 1369121227842879504) (lf 981879282806980652) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430134467) (lf 1103500667370799146) (lf 14430134467) (lf 14430134467)) (lf 2023603)) (node (node (lf 48930482233367) (lf 963886877550231636) (lf 48930482233367) (lf 48930482233367)) (node (lf 483373) (lf 1035945568885194804) (lf 483373) (lf 483373)) (node (lf 123709622493337) (lf 972852293282758664) (lf 123709622493337) (lf 123709622493337)) (lf 2105585)) (node (node (lf 4228112411) (lf 9371783742546483036184) (lf 4228112411) (lf 4228112411)) (node (lf 14295867589) (lf 8043744303011894837332) (lf 14295867589) (lf 14295867589)) (node (lf 141302345375905) (lf 1071957876316946452) (lf 141302345375905) (lf 141302345375905)) (lf 3162411)))) (node (node (node (node (lf 286731) (lf 3211583) (lf 286731) (lf 286731)) (node (lf 10625756950164750401552) (lf 8855401009271242670104) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 15503843527) (lf 8412724221582542372950) (lf 15503843527) (lf 15503843527)) (node (lf 1603338648727093284) (lf 101165136936982) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 80999653353768227677749252) (lf 3441009) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102816082665643) (lf 1080976068271767580) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448523) (lf 134700107366420) (lf 14027448523) (lf 14027448523)) (node (lf 16175194343) (lf 1071975470918910040) (lf 16175194343) (lf 16175194343))) (node (node (lf 29139004497941) (lf 136347495137291) (lf 29139004497941) (lf 29139004497941)) (node (lf 30239992635415) (lf 9150611975841031946284) (lf 30239992635415) (lf 30239992635415)) (node (lf 9002984002601856041108) (lf 1103500668712976446) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16712130791)) (node (node (lf 101715631349909) (lf 1080989262411497483) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015911309487) (lf 1144040757645852724) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832853205) (lf 7453178237092054122508) (lf 14832853205) (lf 14832853205)) (lf 3326217))) (node (node (node (lf 873787397950718084) (lf 3162443) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11476983971) (lf 9150666008041444212760) (lf 11476983971) (lf 11476983971)) (node (lf 118760544960648) (lf 9372063005305799114848) (lf 118760544960648) (lf 118760544960648)) (node (lf 131407143526599) (lf 972865487422292000) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647179) (lf 3416479) (lf 647179) (lf 647179)) (node (lf 3288702989) (lf 1117010363385823260) (lf 3288702989) (lf 3288702989)) (node (lf 12396716473473078755344) (lf 1103489671583268896) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 1974385)) (node (node (lf 1237015) (lf 123154362794036) (lf 1237015) (lf 1237015)) (node (lf 135802505322647) (lf 954865381221548084) (lf 135802505322647) (lf 135802505322647)) (node (lf 14430036119) (lf 134704670769240) (lf 14430036119) (lf 14430036119)) (lf 1153058410315284664)) (node (node (lf 50031738740763) (lf 1116976278524887064) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033730115) (lf 7822338323837052616762) (lf 5033730115) (lf 5033730115)) (node (lf 17114554583) (lf 101164465848332) (lf 17114554583) (lf 17114554583)) (lf 3162391))) (node (node (node (lf 11074117765) (lf 3359063) (lf 11074117765) (lf 11074117765)) (node (lf 11611185285) (lf 102258474123292) (lf 11611185285) (lf 11611185285)) (node (lf 981897982156300482) (lf 134702523547656) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 66528037642341) (lf 936849888703545382) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1140957193) (lf 954846689523597323) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 1144039658134208540) (lf 3154468903) (lf 3154468903)) (node (lf 8855446076609906966672) (lf 1103512761596231716) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 974931)) (node (node (lf 118208171532435) (lf 963870381587218443) (lf 118208171532435) (lf 118208171532435)) (node (lf 1531963) (lf 1144026463994478644) (lf 1531963) (lf 1531963)) (node (lf 12691900403601495457816) (lf 7969669054559328321544) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 140204310388927)) (node (node (lf 15944730714125) (lf 1026904284635496472) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042021381) (lf 8855392030659290234956) (lf 55531042021381) (lf 55531042021381)) (node (lf 1585320401054597152) (lf 7305658332095684329492) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3211553))) (node (node (node (lf 9739988966106397196292) (lf 3375461) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486322024707295297670) (lf 1026920777309929500) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306155323589) (lf 1103496267310956556) (lf 130306155323589) (lf 130306155323589)) (node (lf 130857051963562) (lf 972891874627551280) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 936836693155217544) (lf 102258473926667) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1369155862660481040) (lf 1080958476085526572) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 8043744303020015894674) (lf 134703328297008) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1108019663920054450)) (node (node (lf 48929945329673) (lf 1035944471588290644) (lf 48929945329673) (lf 48929945329673)) (node (lf 368669) (lf 1026940568519524404) (lf 368669) (lf 368669)) (node (lf 15101272217) (lf 6051198665889813790732) (lf 15101272217) (lf 15101272217)) (lf 3195139)) (node (node (lf 12819112095) (lf 8486421091800106762264) (lf 12819112095) (lf 12819112095)) (node (lf 14295801989) (lf 8855401042256591503444) (lf 14295801989) (lf 14295801989)) (node (lf 6778806339) (lf 7969930269934786052116) (lf 6778806339) (lf 6778806339)) (lf 3178801)))) (node (node (node (node (lf 548899) (lf 3547567) (lf 548899) (lf 548899)) (node (lf 123705863905425) (lf 8412724187497681911832) (lf 123705863905425) (lf 123705863905425)) (node (lf 14564253893) (lf 8855464093750886432854) (lf 14564253893) (lf 14564253893)) (node (lf 1099008066820260004) (lf 828753601236353050) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 95117487743109) (lf 3391859) (lf 95117487743109) (lf 95117487743109)) (node (lf 12550774955) (lf 981901273039798300) (lf 12550774955) (lf 12550774955)) (node (lf 13893198023) (lf 1103473178237517846) (lf 13893198023) (lf 13893198023)) (node (lf 140203907735783) (lf 1071975465952804952) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46732801122309) (lf 963864884028997643) (lf 46732801122309) (lf 46732801122309)) (node (lf 11437512780695877238806) (lf 9371981911925203976236) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48934106488855) (lf 134703328591940) (lf 48934106488855) (lf 48934106488855)) (lf 17114783959)) (node (node (lf 119309428007061) (lf 774702701744455704) (lf 119309428007061) (lf 119309428007061)) (node (lf 140200551866527) (lf 9150539923744552026166) (lf 140200551866527) (lf 140200551866527)) (node (lf 14832804045) (lf 738667311682322444) (lf 14832804045) (lf 14832804045)) (lf 3260685))) (node (node (node (lf 2483101701) (lf 3391821) (lf 2483101701) (lf 2483101701)) (node (lf 15235113123) (lf 837764092583575580) (lf 15235113123) (lf 15235113123)) (node (lf 50033081294923) (lf 9372026978707803340900) (lf 50033081294923) (lf 50033081294923)) (node (lf 135805726941351) (lf 972867685371478052) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81605370723245044590002182) (lf 3441023) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130303739125901) (lf 1035947767908483100) (lf 130303739125901) (lf 130303739125901)) (node (lf 15101206735) (lf 134700912672800) (lf 15101206735) (lf 15101206735)) (lf 62129454063665)) (node (node (lf 47832447049751) (lf 126450682724363) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925142) (lf 1026922976333217844) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 630578721601978376) (lf 1777753) (lf 1777753)) (lf 2105589)) (node (node (lf 102815008776339) (lf 7895981166252251250712) (lf 102815008776339) (lf 102815008776339)) (node (lf 14161584323) (lf 8265096210403906191418) (lf 14161584323) (lf 14161584323)) (node (lf 17114521807) (lf 5682272796012252938260) (lf 17114521807) (lf 17114521807)) (lf 3293463))) (node (node (node (lf 13221798021) (lf 3178841) (lf 13221798021) (lf 13221798021)) (node (lf 1026915284114751620) (lf 119852807651356) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 1103492968507588616) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040960227) (lf 7969885243834116915238) (lf 16040960227) (lf 16040960227))) (node (node (lf 2214731785) (lf 1035911486239457304) (lf 2214731785) (lf 2214731785)) (node (lf 7449468967) (lf 1117024657037197340) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 1103490771497566246) (lf 6107619411) (lf 6107619411)) (lf 679987)) (node (node (lf 7896026202252887867526) (lf 1080963975187660854) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015911211163) (lf 1026937269984591924) (lf 105015911211163) (lf 105015911211163)) (node (lf 136903762043093) (lf 7969714090555602108424) (lf 136903762043093) (lf 136903762043093)) (lf 17249067257)) (node (node (lf 2214830093) (lf 1143997876691959832) (lf 2214830093) (lf 2214830093)) (node (lf 11953940565910645915652) (lf 8412724216084984234060) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15101272273) (lf 828755799856988180) (lf 15101272273) (lf 15101272273)) (lf 3195173))) (node (node (node (lf 1188963496839159814) (lf 3506533) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12416491657) (lf 918836583665713180) (lf 12416491657) (lf 12416491657)) (node (lf 130305886822541) (lf 1103469879568367636) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941677) (lf 1071961177267748926) (lf 1941677) (lf 1941677))) (node (node (lf 1812127763) (lf 117656804573212) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 8264979109117012951084) (lf 3959873587) (lf 3959873587)) (node (lf 48933972254741) (lf 134704670638128) (lf 48933972254741) (lf 48933972254741)) (lf 2023543)) (node (node (lf 10330573015638421438472) (lf 1008923970718318603) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 69823216672799) (lf 1144034160575987764) (lf 69823216672799) (lf 69823216672799)) (node (lf 190221619183690) (lf 828743704692031500) (lf 190221619183690) (lf 190221619183690)) (lf 3318163)) (node (node (lf 1302683) (lf 7896161310237346398232) (lf 1302683) (lf 1302683)) (node (lf 125907840311429) (lf 8855446078252865290324) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876195) (lf 828750302432985110) (lf 1876195) (lf 1876195)) (lf 3309873)))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 9371954879332323426328) (lf 1335331) (lf 1335331)) (node (lf 14564253833) (lf 9371981935014948159574) (lf 14564253833) (lf 14564253833)) (node (lf 1892455) (lf 936849887898239002) (lf 1892455) (lf 1892455))) (node (node (lf 94567664820356) (lf 3408249) (lf 94567664820356) (lf 94567664820356)) (node (lf 1417261) (lf 1080980466318344220) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 1103490770423824406) (lf 16040714439) (lf 16040714439)) (lf 140203907735727)) (node (node (lf 117108257235091) (lf 100059182432267) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015777091735) (lf 918834384642424884) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564384967) (lf 134703462809670) (lf 14564384967) (lf 14564384967)) (lf 16577650871)) (node (node (lf 119309428007049) (lf 918817891967795224) (lf 119309428007049) (lf 119309428007049)) (node (lf 17248542881) (lf 8412724203990356328502) (lf 17248542881) (lf 17248542881)) (node (lf 17114603739) (lf 7969759128750899150860) (lf 17114603739) (lf 17114603739)) (lf 3244303))) (node (node (node (lf 4630618117) (lf 3244369) (lf 4630618117) (lf 4630618117)) (node (lf 55528894275619) (lf 981879282806915100) (lf 55528894275619) (lf 55528894275619)) (node (lf 120410416455883) (lf 9372063014101892137072) (lf 120410416455883) (lf 120410416455883)) (node (lf 1108016365720846502) (lf 1071957877390688292) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695889) (lf 116557292929035) (lf 1695889) (lf 1695889)) (node (lf 129753983303820) (lf 1026943867054456860) (lf 129753983303820) (lf 129753983303820)) (node (lf 16174948557) (lf 134702523777060) (lf 16174948557) (lf 16174948557)) (lf 141303419363537)) (node (node (lf 84023517546408279848181766) (lf 136347495333899) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1515703) (lf 1144016568389681204) (lf 1515703) (lf 1515703)) (node (lf 66526963769431) (lf 7305577260705321746440) (lf 66526963769431) (lf 66526963769431)) (lf 2007261)) (node (node (lf 102265185853586) (lf 9371720692151699734552) (lf 102265185853586) (lf 102265185853586)) (node (lf 15235342531) (lf 9150539925943575281722) (lf 15235342531) (lf 15235342531)) (node (lf 1144037465285902494) (lf 7969669061156398088212) (lf 1144037465285902494) (lf 1144037465285902494)) (lf 3490073))) (node (node (node (lf 188423) (lf 3391835) (lf 188423) (lf 188423)) (node (lf 10847144912193109417990) (lf 131948911951900) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 130306155323595) (lf 1103512759717183496) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040878283) (lf 936849888971980842) (lf 16040878283) (lf 16040878283))) (node (node (lf 5436088337) (lf 1143997877296545816) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 837764092583641132) (lf 16040452267) (lf 16040452267)) (node (lf 14698586323) (lf 1103512761730449446) (lf 14698586323) (lf 14698586323)) (lf 2007251)) (node (node (lf 18143619768341) (lf 954865381221548043) (lf 18143619768341) (lf 18143619768341)) (node (lf 104466155389082) (lf 1144030862041055284) (lf 104466155389082) (lf 104466155389082)) (node (lf 14564384921) (lf 7305658325498614562824) (lf 14564384921) (lf 14564384921)) (lf 17249018097)) (node (node (lf 2214846491) (lf 7896044216647034552344) (lf 2214846491) (lf 2214846491)) (node (lf 15369543875) (lf 9150611993433217990732) (lf 15369543875) (lf 15369543875)) (node (lf 17248821409) (lf 909828289731313684) (lf 17248821409) (lf 17248821409)) (lf 3227943))) (node (node (node (lf 1187977) (lf 3228009) (lf 1187977) (lf 1187977)) (node (lf 101166211170440) (lf 1008908577555300380) (lf 101166211170440) (lf 101166211170440)) (node (lf 8707854109071898083468) (lf 134700106907668) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676941) (lf 108864000032838) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161191059) (lf 123151744991243) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 9150539918246993887276) (lf 12282388627) (lf 12282388627)) (node (lf 1531272257522401300) (lf 134703463465030) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 8121147447)) (node (node (lf 119307280507029) (lf 1080981567373705302) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819325103) (lf 1117015860944044084) (lf 12819325103) (lf 12819325103)) (node (lf 14832853147) (lf 7453151215494289850380) (lf 14832853147) (lf 14832853147)) (lf 3514795)) (node (node (lf 1318945) (lf 8486457120597125791768) (lf 1318945) (lf 1318945)) (node (lf 12027736546106338197510) (lf 8855464092651374805076) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15504007363) (lf 828753600967917590) (lf 15504007363) (lf 15504007363)) (lf 3473717))))))
set_option maxRecDepth 524288 in
private def p33881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ad41764fc99f92083280ac3b108793dde7bb80b6a0270b3c7a35011904a20c645688308f37017405b879b11561e1403980071e913de602880a0904f02dc7bc813a8f3f02dc3cd879f1156226c3c2882700e200241fe4fe9816e1e6c3cf88ab11361e144138fe907f9403e1958398a01b01dc7d0cfa104193b0676083a6a013079c0429008a0170c443f1500981ee401e1888f9aa00b130406550038066024a800c0d909121dca7c3c48300ba3e1a7ffc05d07fd3ff605b879b115620ec2554ffb80ba002403847a58f4a02da7f6c05d1fd93fe6028809e9fef01740b2813a9fc702ec7f14ff59f3e20fa3b9c05d0ee53fce0ff83a69fe31e6c05b47898f12226c7f7c7f305d93d067a082ec9fdb02dc3cd88ab0f0a01ca7a4cf4904b93fae77482ec9fd300240394897915e225c36c4fdb80ba3f6a7f3c35106f13f967cf87f29fc711c40504fe182ca3f7e06b8fdd80ba01da7edc03700dd3f660b280d705921f8a7ebc05d1ee13d6e02e803900e11f8e02e8f8310c61f8c12d8013000e3d6a7c1c05d0f1a1edc7c14f779eee097a7eac7b30f8d3d8600c80b71ec21dba3f6c8630fd93f4e03381fb0a46055240ec89b103920b640a882c8f3b1e7405b4f6386a202dc7b181b09d8b02dc2568ec50f353f4601a805d01ae072403887a902313f3e7d082069f9b0174067808f00e23f2e7cf8794850f021c143480d915e20327e4c7b30fa13f1e42288150f313cd626985491e691dfe3bf884c9f8b3bfc2e64fc38df21c9a7e0c8b510bf22bc42f48a1914622823d1c7a3016d215642a886b1175212645788489f7f0cfc19b4fbd867e0cd27ddc33f07453ee6381874a9f6f07d41cc4fb58c963ada7d9c0e511213ec623880a2916322cc4588f2c8f531ea445687869f5f03b47d6c49501953eae25085c09ee7038c7b94fa980ce07e418f81529f4f02dc7b087e88fcf22ac3f34fa58bae14d27d1c89b0fbd3e863e88f9f91361e227cec165040d3e6e02f80b71ef205027b5c0c707311db614487e70eda3daa7ccc7e91efa0ba27cbc6b305d91e4e456879290df3a944374f518c1a1b647a8886e9f13021c03082251f120a243ee8f95915a1fa27bbcf770fbd3e4e0308f889ee7011404f47db948a29741208ac88ef320b405b87790f491dde3ed87e30eda1ddc3c2882b1ee53e4624980ca9f1f1e7c05b4773816e1e6c3cf876d0ee61e144138f739ee601ca7c6c89b104d3e2e3f1886310553e26112825c9f0f0ec41ff4f85870a032a7c1c06f000a04e2175c2eb016d3e0604782e71eff1e4c7bec8ad0fe13dee24780ca9eeb3dd405b47b391361eca7bcc7b31eef226c3cf4f758f423b8409c42eb8f460bac3fbc7770fed3dce00483fe8f5f22ac3d74f7180de3cfe05b8f3f0f091f2644387c89edf0a7c1734f579eae1f6a7b6c1e502713dae3f782e69ed30b8419c4f6791561f6a7b2c33f07511f1645687c4904722ac4114f638f8a3d86456879c9ebf1f341044f5d81f2054a3dac7b5110e1f827adc13900de3d663d78f5791561e127aac7cf1ea722b43d44f51916622527a7c0dd1e853d363bb87e29e97037c1034f498fc602dc3bb87a29e8f089412d4f458202071a7a1c2e7016e3d063f78f3f91561e6a448c04d013d1df63be88909e7b1be43a48ea79d4e1c9279dc49d0b893aae37c8eaa90171bd41f385970a151e063c0880a9e7308c411986ee9e6f1bc42b4872c9e6b13ec799c84d0e521dfe3bf88a68f071e0c4584f3184061732797c07d042a069a796c6f90e953cae44f87fd915e1ff23c1c783113a1ca2794c7130de21d8c1a187309e4f1be43944f25845a00ba791c84b09f53c86382874a900b22cc4024f1f909222bc4324f1d89ae15e278dc08108613c6609983149e2f1c442ae87631e21226644c86d89097228c4254f158212041c3774f1381da0ea23dfc77f0f7d3c46378872c8ef71dec40483149e1f1b6443088a311313c36423884f9166213a785c70b0a823c2609985189e0f0b7414e4f058cea16442238478911b1d1c35c88b111662232781c7251e03172c77fc8a11146219a77ec6f30c2a1d042854efb89a213e277cc22b04520d825f1c49d17c53bde1c1835c9deb14bc293810a9de31cec2c98ef09de71cec2ca8ef1843a07bc1d14eef81fa048a761c3bb1d852f8e28f8ed697c305e45efc0f902452f6e5ed8bdd97ba19243278be297bb2f943258be097b72f7c5ee864d17b51cd63b087349ddb001c00082c904ba3bae1748ee98fb622ac3f74ee78eba1d0a772c0bf018e0872771c8291dc3221c3da4edf83e23b5c38b85c0845b08ac11686ee9dbb12840654edb8b2a11ea76cc4931daf07c42de4ed58ec61cd2769c70f0e653b4607481ed03020872767c59508fd3b362b687349d971bc439a4ec98de21c343984ec78952208c762c8ab10753b0e24b844e8bcf179c2f187429d7f07c410e87690baa1d0a2dfc3b51d7d16ee2df80c70b753b060f885dd0926170275fc45d1d7b123c2274ebb8dfe152c3944eb9845e0a7275bc7270c1a3ad644f8871915e21c2759c5950e853ac637686e503e607d419b4eaf8c723a6a756c4b70992032a755c7271d531d24753c89d1d4b22cc4584ea38dfa150c3944ea182120702608cea117ee14ec6084ea18a7e15145f74e9f8dfe1ca274ec4e109c600ba74dc22f05b609ba74cc4d70aed) (ReplayFast.packedGroup 6 0x8c0e050f383e604040df50f18b0a3a82877c6b10c421a2a851c08f21460822876c1e300dd43ae0aa90e9868a056a873c1e9062204e2872c15302b6148c0d450e381f643860f581bea1bf035401f845901254276339909c848f0a841118f98823b1eac3ec8771048e0472824c6052091437601580fd01fe104c1dfc62f0c6a1bba1dec3bf077a1bba7b1c08705a23d8a7d3c08705a20d447d350db8b2a11e286cc62500ea435e7ab825ca1ab134c2bb50d39eae096a868c49d0825433e03381f9019543360198459219701c4864cfcb0121431e3c78845095905f60be8122a18b07ec0a950c38cea19b27afc7af1ebd43062fb8614a17f19c4348866aa06b019c81a50bd819e42ee0198070a1730b4c7c750b78eba1d5285ac5970e8542ce1a882d10f861f9c8598013051942ce1a881e7036142c67cf8074a15f0e040654edd83fa3b72856c55509ba202a855c5c9095142a61d683fca14f1a4c06550a581f2056a827c1f900ce413a851c7930f9d428612e801707fd42562509094a13f0b2431186b30d153b761728edca13b17dc33642478792091a84dc7ab0f294266338866ca12f00e403750958ea6420a849c1df00dd424622c80909b6336c43128db2a11f1e14039508d82320dac047508b8b92082200cc13b1dc2006215cc2b90e8511ce073847301411e263c48072a1130b1c35b90878f123f72775c2c90c461acc775825ca10b21ac7af508385ca1ab2840c739075141fe0148256a0fb13dc08d507b8d6e0bb283cc66d0bee181412b50778766104a7bec2c7010e3df283ac61f082541ce1ce8742a0e308b412b506f80e63d5c809506d806e01ca804c0d9201141ae7a6878d1fb941a63128f8b1f25419e3129065875a0ffa831c6770579418607c8152a0bf17b475b505d898e1b2a811c2e52045416e25f86ca9f330b1c7cc8288a0b319d43a14f6d8f5e3db282bcf9f00e141563c28fdc9f63039c7d850379f3e3f72816c16500dd1db604382a104461db280ac0ed04394036121836d011d0ee61dc83b70ddd402635a848709553b263ab8ec8a007036416380370542088c1448fd90fd53b2e3af8eca873f0e7c3a1500190d2172a7ffc0d3007a0ab47c04ff782ca3db27f8c36502310cee0ae8fdc86670ccc373833a9f173e2c1ff4fd99f3e01ca03bc05d00ed3f4602e900c8edb0b1c3b64f8181063e027e6c08320593d260308f489eef01847bb4f8981c24082766c08920011dde03187769167036c25448af85960bb2456c089202922ae16a9008914703d47e8489b81063f3244cc1e11fed22560f08fd8912712147ff488b8106400a444c2cf1f11221e3788ecc80e70174039407580ba01d2038c05d00e106c604281b084b7018412d40938106024a144c087051106ce04281b2836b02140da440180c610021ffc06307fd023e041808e8877022421d43fd80c60ff2202c0630809100e031840284c30184130425f80c2097a0a0c05f028104ee02f813a827b017c09e413f80be04fa09cc05f027110e604484388123020c048409581060252146c087051910f6044843c8517021c145472d8de21cb2442c183206d220e451889890f3228c43c48539146214a404c8a3101121ce4518872906f22bc41b477191361dc243fc89b10fd216644d88588fb3226c3ec47ab91361eaa435c8ab1fe11dae455876a905f22ac4424817915620ba401c81710051f0640b87c090d321ac434484d90d6213241cc86b107121ee449887a90eb224c43a46d991661b6240ac8151115220640a888290bb205442e4845902a2112410c8151041218e431888890b7218c440481b910e216a3e9c8870fa51dbe456876e8faf22b440d4775915a1f5a36cc8950db100663ba80188ee31dc400c476f8ede00623b5c76b003101be06b805d00dd414e1a881e705a20de2809c06120253db607b805f1ed9412e0ef904a9fc701447f14f378e1e3cda828c75f1e212f8e2ed8be28e6b1bc439a4ed38de23b4a777c0531ddd3b563788ed48c2f1bcc30b4eaf80d23aba137c06904dd143637a850c82a7019c0a9415980ce05620adc06702b5055e033815682ab019c0aa46158de6185230ec6f30c39186637986188c371bcc30d45138dea144a287c6f50a1d142e37a850a8a231bd4288472f8de21cba399c6f10e651cc637887309d3701a474d504f85ca3eb2826c67f0e853f3e03381ed0306054a037cfcf00dd3d760f6806702f23d72825c08501ea07240d8500d8b924032824c603005d411e34182bc8e5b1574388872ca08b0b2c06e82e69efb0a943b647e99efa1fa2407c08503ce0d4416a82250622203c14650438d0611e276cc5dd1db101de06c80769fcf07c42ed821c901f1fa4456880f1fcd104e0358412a08317042e184e50b153d1e33b82be9027218c40947df85aa01840f38fe70fbe3d1a81fc73b07451f7e3ef889b102120d640a8834a07b12fc23c47c391561f0a81dc08301a60ab401e808ea07300ac1fc503780d207b41908152a06b07b40655033805a0fe2818c1490a6940be20885349f4f3e9c1464f418d6e12b205bc0b70d6a3d02816c2ad01a63d0a618c60918610976030825c8f431e8405b502b907612a2814c0e5013d409e2b785e8a04b12440655023893e032a3d6c8870f59408635a84aaa03f021c7cd501d90461e1280dc0e701494066073809ea02f)) (q (ReplayFast.packedGroup 6 0x23da943c2251e913e4e1678f92a50b22c47e152838eea1fc24b1c16703c20832470c36d11c124be1b2896291fb23f41b6892ea5031b6444e527f90523e347708f8f001a04ea93ec5f50c2d49ee16a900aa4f324f4322c36d1219190632286e30c81426e0ea909aa4ef1be43a35275888e199a939c2212481493638a924ca4e33f14395526f876210e28e6c1e523993fc67f8904aa4db163c3a1526b914e07fc43485cca137024484d811aa217005c003910aa4d319e430a5267807201c4932c3d524c71f5c3c352618f0a208c1fe510fa21e024292fc6811dcd49763898343241943ee1d690faa4b73f9417452558186030403580670b86496c2e0475780d6019c26e85348e630d2c398470d8e1a1d5c7884731a4aa030c060806b00ce1cc43ab85c30b821c4492dc4e50a691cc606180c10e62477438685c2a4b3358c0b38d4aa4af057c6a54dc39b8605940b58dbc9b87370c0b08df68f6b09843da8140a4ab494406180c10aba170a929d001117549463869218a49f006c012867f0d06095a926c06b00d21a5c32248e787060e9a461c8e71185173e43485cea49701ac03492498bea190a923c06900ce0e241994f0d89a249147868f0aa48b044c8bd4ffb8f1620a47fd83fca487198c332863c86f3078c1bc524185923d223bbc77704b948fe37486ed047114960f985250312055291ec22124770b5c12e4fd99fb220fa91cc48308a610e41e99237903a20ca807c2e1201d48d62339233876a113a918c0f5039e06ca917c7190ea916162c281c6a45b0e6c1ad417982f20552915c5871d851b2602a83f90a0e10c2362c6c50e721b22295c1050a56056a5cdc1e9028125fe2d286fb0dfa1bfc37b875b1736306c1c485ab0eaa1aac2d4897f0196086c19f83a491e723cc91589a902262a6a915c10f022a27f2479c9cf14b604445ab48c39186233408a88c891cf48ac473811311e548ae088810f124548a603380caa44f227c438860aa44b1bec392522389ba488638f86eea43f1b541854f2b8c9e487c43a860d0d9a1b543938f2b0615487e3ff88a506161b44393521d83de466a90dc6f90e4948661a5920ca42f111c23e52158bea1852909c3df07e200ba81cc01d2071484602880a690e721cc447520f8e1e48363b1872ea4171ff418550d7a1ae01ca904c0810505481e7318daf054a39aa902c84f0a31480e08891e8a4031d8c386872ea3ff02040d351fd909a13e28fdc6790e8547e63428748a3ef02042af8411085d47d64548728a3e7158c28551f18e3640ba8f7c5930aa6451a8f6c54723d7134c27d4f198e163c628f4c4d10a7a13ea8f3c033221b12248864781862a1e0439351e38dfe478a3bdc77b116d47963c08314a3c70c5439487818f0222a28f0c84d114e3a7a8efc03300e23f2c44551dd8e221cc2441c883116d158638885610e65476e7ac8138846f08d411b86eea3b3021c16387a2a3af170c05d84cea3ab12241d88405202210f28e9c5db0b85474603082210ed5473e24583b10c5210128e6c0f7104d472e0fa8357037d47263808748a38f07bc06551c583e2032a8e1c229053947066d7803b1bc922c6458889ca37f134c2bc51bd8c9e3ad63078eb50e4d46ee74d827ca3731df445251b7913e212427d51b58762122487cd0f907f946ce6c181691ad13f067e08578a36319bc33a844ea35f03b40728d80a35b1c4478851ab85420a1a8d4c033234f115404851a580a604a28d1c63904dd46863e487970121467e7fa84aaa33b171c254507d808241f28cdc2dd0195466633a8668a32f036403851958f1601c23d4c4f70f5201c28c9c0f301ee35aa3d4c7a90235431e86380708edf1dbc3c35191806a01c2413c05f104d463e02b802ea31b17fc38e86eea3171a0c04d82be8fd30b1c17387e9050d4626163822305420a228c3c48d0c420ffa7bfcf7f05d146160f9810102b5460e1ab8f06a3030df417d835aa2ff08641d4517d8bda18328bdc4d10a7213ea7a8c5ed1ea145e63b183a8a2ef0d2c76a51758b26445a8b9c5930a1545c607d81be824f04b400e8126a2df142c3748614a2db137c405516b89be142a8b4c7630e85459e3388742a2cb039c26751638cf21b2a8b0c0e70145457e2c784df0a1945768958f04a2b72124438860b0da613e28acc4d1109213e28abc4df0a21455638f8336a2a71d9c361515187da453e26e850ea29b0d240d4514b810206a28a4c765098e17a28a3c4dd0a19451638f814b066d450e14b8360a28317dc3334f019e021ca289fceff0e513bf61f68efca27b1d9c360513b810210ca89cc085011215ec791c4d31e46218289bc767075144d63eb883ca267227c39451318ece1d0a897c86510ce212445084fb0d9e1ca2896c5fb0bf200ba895c4a30b9544a634f80caa24f0d241d451258dba19a2891c2970cd144862fb8616926f0a5c1ad4907920e0db449b511f8112020c22dc4a508b5447678e88612237228439451198926133406551178ed21d0a1a9c2f706e60d4a2bdc4d30af53ede16e83571f6d4456030882b1f1a3d347c7800f04b9444e07280caa22316442c5510f8f262092886c3b122170ffc884d01d00e5441e0f590f0a20b07c40768f9086f30b2c1bc51038072440606c8072a1ff17f433350fd85961e8c4098378a1f700e41ff90f9a03a01c287bc045014143d62d4859f0196) (ReplayFast.packedGroup 6 0x152c502431385e21bfc18953eb8c52490221fc493087e11e29f4c4990b854f9e9ee835a97531be437f86fb17514f9626b8f0a96471bfc37e8b22a7c74f8c4e6854316c54f8e2a5853f13914f869ee835ca7bf02fc2de53dd86020c0c01753db84a618629ecc2df0ea94f5e39c8754a7ab0d6c33086ee9eab046c7aa820887271bb43728393066d4f4e37983010bf61bba9e8c56922ed4b6626e92d8a79f13742ab850aa79b1a1c32686b8a68319fc9a04ea78a7e3a9a9e5cf730859214e4298860a7931a1436146018e3a180437753c791424db29c8d39115d94f161b78a62a7871bd433d859722614f0617d9222a77f3dcc23f53bd8dd60d6a9ddcfc50e514ee61b58a38a76f17ec1258616a76b163c26f93b380ae4ec60298510a66f4cdc79653758cf24dd29d7c7670d954eb61c0835a86c70bec1b151fda3fa21da521c36d14854eae431882aa753044c27d53a786d628fa899c2f1112e44ca9d2c3cb22b54e8e12c8642a5bb09b496e53a18a6e10c29cfc11113ad4e7636d86dd0c794e6e26386c4a7332b8c1b78a52a72f216c4155379a6f221da9cac57122ed4e4e1b78a4ca7230dbc52e538f86de296a7dac5ed0df63ed29c6c71d06714df62fa871d26f916262c486ee8e271d7c389472f86fe032a389c713068e1cba9b6c6fb26d94e2e1b68b5ea713128c34286c6a70f013c05353858a76151460746c1898e1b029c1c36b1475290e1b58a42a7030bec1be835ca5bb1c7496e537f809e02829bec26d0c854dee15e82bf0d96093c26580a0a6f3213427f5377850643dc161537587860ed430a5373891e126c3635371a42618529b7c36d15354db63258726a6d7309429c8c18a6d30f2c77d53678e3618f29b2c25105794d8e29d8aa6a6c30d6c0fa81c0a6bb4d749afc36d06ca23ba9aec8e906d224829add11507fd4d6638b86eea6af0d9454353559d3228529a9c0810245446e37c911aa6a30cfc199534f81f6048a9a6c02b004204a29a5c365177d4d26178830aa68f044c79a534586d2295a323c7150c8d4d0e3269333263b4c7445b52258c9a48929a0c3e924293cf6343864d1e794cfe19b933d83e604040e0533b8dae13ea99cc89f0e554cde1b881ab06b94cd61b68aca9e473c8c86a53338e021a1c3a3533186da2b3a997cde70d6a3782996c115022626c2995c02f06064ca627486eea64f456c44f532581c23ff2991c1111e693cce79984fea643151427f50a5a14a069a8b4c6f122d13bfe77f872aa63f22c439443f787ee095430d531d91423f0a8e4c68723914c6e0f580caa6330db454c531784a2187298ac2510c2d4c4e44f8724a6230944161530f88361902986cb3b06d2297a985c0fb02554c2629f89f6a60f0d944ce530586920e8a981d30106da0d9453f5301966a0da452c52ffa5f64bf61b2836d14f14bee5298369165d4be60ff92f786e20e9a595c6f90dfe2caa97ac5450a8e2752851c0d1214543960fd90e49ec7079c7b14fa783ce3e9a7e8c0db1fa13e060698f80a44f192c913528b8e024a2a7fdc0db1ff548e61d79238a02f038480b51d78926475a877c48d21dd43d60fb90f4a1bb127c86e4f89890e3e22955c67725554a6e07a929aa52300f494852178b22485a911c6f52445424606a9090a3a707c48e952f38eca417282dc67b20b5433606a90cca5e3037445752ef891610f2456c4891159228e0b588a2a3e7164c8f952b389064aca957c1f7255d4bb60fb87eca53b00ec94e417983da05e2807c1f9201d14960808524a45f19248be51a385c6468a445c0cf1115221e3b08886a2831d7491745858ce645022b0c1f70b090d361a68560a1e307dc8784473809a11ca75cc2db1d714bae0278256a5d318a43bb52e789420b7c06552e5894a172a971d2d706da0dac33b88e2923319dc3398918a5c3158c2f452df8c9a1c9a96ec2fb06694b6e3818746a5b3155428552d78cee244496ac36f11d148663879218a45f0e24917479f8f3e000c00890f8a5a71c5c85b52d18bee19cc30b51b1a36219a2967c16524f54b3606c8776a5971bb419c52c9875a1002852c159214a06a2963c2a120891dde8858776a58b12840fe87530b814b0e1b6836f15e14b062c9850ca57f1c1c37e8703187927c651189f10796280244dc03311353cee2938f3a8b0b04242c252bd8b9212b287bc0e321ed4aee02380f902f6049295cca3914860f2c51d52b783ee45c295ac601005d3a9e37c8ea70e8d4ace1d7845308714ac61b08398a55f12642c385c0a32f00d48cb52ad844e09ba955c29705793f567ea81b49d8b1adc762513588b200fc06a8485075a44d485488251f1a1f5c41f83d30a8e12a289ac459007e035429e854107a644d4254411d808204725fcc53d0a82150c5fc52a9a22e0872913c6fb0bda25d6913872692d725d44b5853f12cd25d62a2853b12e94a062f6864b25021c9a91dc62924751f663ca87d904894a9e2cb8510a54b134c27c45cf8b9e229a3c1c7830e8d476634786408fdb161c0e04287850e1fb48ec52a383fe1742950c8a703fe173a94fc59108f5415e82b87d0a53b07540688090a53700ec0e7811aa533046c3d587c6a13700ec068909aa52f189416480dd222a1014008801724814a561888894a5271e140385291855a024a947c8a50e554a361868f76a5171a1c31552898dfa1ca247bc92706da))) (q (q (ReplayFast.packedGroup 6 0x4cc0898dbe920b13440358349121a45ec423884f0a360c444828e74921b04544864d5f80d601940348d5f032e06746e78e27022a045c0375491869225cc03380230036243409581151b7949ae29088de9b734f446dc4f2d818602e403580651016133c2184db98a422604a47833f0692256c46e813312df237447e80c10172019c011801b121a048c10e8203021e36e2497c06500d209f400d802522a6523433c8256920b0e0c49748df818603042e1464587da49a2290c7110a42191449e45218a421c5c38d871f11be25bc1b6890492df148438f871b0e2e237c38b80c3018215542e0916b078e0fb4913836d1201237e47e80c30182250449a88df0ab217048b583c707da489c49848df923a23242a58ebb113a3a949998f2d1271148638886f711fa019c03280230036148446f893d124615144b788c90252355c0ff93ba92df248c37b806700ca008c00d949091bf148438d86f711fa019c03280230036191493588df12de235ca48d3bb03fe04ac0d148df8a2a1bdc03380650046006ca4a88df034e04a446694970a8a378c6b18e0d022a524246fc7170dee0d2446688df0a8a1e0c39486871e5a2362a4ac6f700ce0194011801b03fe525c09594950349525e9dd88cca92b07fc37b93bb069223329ddc545277549ae47e86450a421bdc03380650046006c0ae854b02521ca49358d568c8b1c4432254938692069aa48c0d703c2081c3e88f9f0f6601c4002813aa91f01a40328280a3a308ec13e508f806e4744847476f8ede01ca8dbd1b70e49523633e9152a2b3456444f548ba2460a5c9de51238cee448a4c5c51512d625cc29c898a9ff712147fd5017859a405aa44c15f291140f62cb903c87ef1a0c1fb529181a64a4290bc675242d45ae2c7916a82f303e40bc4f7580be3dd28bfc76922fd43f60f190fca4ff017c93f4f8b8c523e2c91d548983c237e2a43c7e10f1601c4003825ca1f305947fd8ee11132005400290f8a39b02148e6548580923c92a41c4110abe10c2355c7150d561d52a40c26b0c7d44a630a93b724251a7634e9128a8ff0e341c580caa85b086c1d353db8102052c2af81a4a4970bfc17e871d249617d4a16921327b65162a3ecde31ac6058470648b19162486a19ec33704e20cf2a3dc6e50dce042aa3cc0e3014551de2fc83e50c294ca60b5815f1a914afe37586e3066d08e61328238a4af1f143c34e618c6e1bba72cc0550251307e95f8c1e9c6f0c943774dc39b86355492b8d3c9c671c6c9944da39cc239a41528dac9b3f07f41ae4d959b2a39646d182a91c6d36566ca82a1055a367a6cacd95054a38caa3ad459244151ce24985c2a4431394910547183e60552a37c0570c29424601f9090a4170bc4905546d83e604040a9546b876a00ba89fc6f9227d2bde1b5836515ed355e6ab8dc51a8205946df5469827600344354df981e604ea6abcd571a9e05ac6fc4d5782be05846ab43c18782113aa33c339066a07e40aa543b817650ea9f4d3e90b15479637c91e51e4d519638e94590ddd518e19c9461820a1bbaa2fd459066938ee7348e3b05423982a2ec71f2651516617e94589f6301447d8545b83f6069aa2cc2ff005d3aa637c8ea88f071be43c144f98d9e13e2a2bc71f09d20bfc37754558dda0cd23cfc0630f3d514e39086ee9013202445b545181fa03fc377544f85fe0cd2a26c1f10b854c7608185349f4f08947d34c1f8df6307a905d20b0e9142be98e927697cf0dfc8574a0797ce14ec2a48a06a897006c013806500d60fe42175449893a10c2a23c54314012f9e4fc854317cd2bee6058a2f0a7a30824dbcafb0a7615244db4afb95f6150c4da4b0795fe2c1c29e89bca88b431429a4bad8df21bfc5d654438c96193c5c554418dca142a784c4d11e1150fe58c8241172150f6040856f0865146638185190e8d50e6418883c8ec31c3c3b094389f831c0c26b8fc10e8d50ee05f85c4a87315b47885027897a409a9ecc39527b20d6a607ca170a86303a99bc53f266d50de2a589fca66f152c50552f98a7e2faa95ac71b0dde17fe2ff92b4a07b19ec1f3903c90ab10442ff86428a33215428c457989a6227c44e885f1d4a4cdc2bc4f2d8ece22744538ea510d24be479654358aea16ea947d28f0c1950ce19f911aa5f34be42e654318cf612fc9d7511b8ece0e8a7dccfb9223622da98fc6f9263d4816902889ca23b14fc88e542f8aaa451aa16c71d04da17fc2058642a85710d42bb54298ece0e9aa13c349226d50963ae83a28d2f1d6434b86c2a51f21d49474287858e0a1a899c6ff2265508e2a4853b141150862a59308a83f155c8a3541d86960e8a83fc05320fd506e29c9368a83317b444b4b1386d62c4a828c7110aba4142203c55d0e650f1620383c490a704cc38584d71e3a214c28c5417893216f2802c4b120090ef61de8412a82b14d424e85c0a82701340945411817e170a754cea90e51447637e911ca81f12842de540d8e2a1d52a05c8531d31502627384090789501e1388642a417482c45a540586e24722a01c4a50dfe3c02912c4a51e01400645384a5200146e69e691b924495006452887b0c5947b608991eca7e31c6c9f853ff882210c29fec38327f73fcc2e65145868245129fcc41126cd4fde3429276a7eb0bc418a53f38cf218729f8c4110c854fbe129861ca7db1c143a44bfb97f6) (ReplayFast.packedGroup 6 0x34e60ff91e30ace075c69c80331a7e175c9d58fe51b7e36dc0b890929a7f07848164d39a3de175c9d58d39082a34fa69ccd411a72059c28b89a2a75747bc2c985d703f614342718154a65315d40e04fe58b264eaa121c365048537d67f282e69aa74ca46a981651be94eae878850ca6e7145c2a6535b876212241ff532982e2059c6a24567a3de164c2b381a9034614341a081fb262b04140ad52cd83ee06fa69dc1fb02b11b5e36b93291a7549ae3fb92f0a4b70cac19083a0816f0b3405b47e984460a843f4476d9aea35bc3b68d72a4af29241b58a60a49b03cc926480f9af235a46b58d71101e35ca926c1e102be075401d8f54a48f07847e48138a48b057c6bb523d810e0b1c1508f42a41b0b1c17651e38b261da40ff8423084a17a28e4c8210f31422e06f908aa2cb0404a384bdf808e2f7a8acc047025144fe24b83bb082544c6311923d0fca2204328512ba22a0ffc890c01121db005c7a450cba7561a2a847c4870b95417e33c915289b719cc26d4fe38e720af27dcc67d05793cb622391108d131a243a34f0b81f2055a73bc58b09320ed45f393e09ceb052c0d34e578df6417a713c33f050138061b68ae09bfb036492d80729ba70b8c9564dcf80ae40cc12b4dbb8cf24eba6dcc4830955202693b8809062d357e02b8256880f1c442034d4d8a7e3ee25e3c11109fd2c2e1be911a960f44fc2e54ac38932113a4dccac3137215144da4afd95fe2c2c2a389bc9587152c2a48afc932726dc58348738d7221cc305498b978e0dcc5cf498193023aaa28ec51d0cee24f24bec59708fd1a4e9b986930ccd0846108896f870e0e824adc87b1171147628e889d1d4a25bc90c834b0ec62b044ad897d158626048e4497d8ec6262c365495b92fa2afc11d895a92fb0d2c90686e31a9925be4b78993157d25be49e896f158a147444e8ea5113e21c46af92ab12fa29fa6afc23b0c1a29642f5836514fe353e9fb912292df2b144c98abf0c9625ba4c9c9932241353630b899384a224f24c5c34b1daa109c141498186e20e8a4bec36514b125e63268fc292e713a429a451d8a3a24f6520836b14b1147628e8abf127a08ec4ad8ac51f864db44b7c64f15822b0c4b5c7670d1e1b0a4adc8fd24320d2c3b18ac107460ea41b881ef10de2b0c36586c305ca3eba437d1c910de48ba49ec2bd12b624f4562495b857a0b0c28e8abf11fa3f0c793936d0c9e14dc5608ac322a61d9c365869920b60b7c26580cb21ee3f8c13e89478c7210ba49ed2190696497449cce9b04f524d602b946a926311848b2492f8a764564793491385924b32486c8711092183c18484fc8ef71c143bd8f2091bf038417484ab108a1fe246ec03501ea072406b81b324ae01c246cc4850a2e42a246bc0eb00ca07f47c848d389120ec41fe48c781ea077c0d948bf88ae432a423c10125d91efe230901b0142013c95547a9806a1ea2398c3ad09ee0f4a385c0e7091e11840508021089d1b5e0b581651b751af633b851d8bee4c5226dc5f70cd1136634886c282eb1a443344117822e23da0b9c1651bf9045e46f81730e1a23f40ba88bf02e601ac03281170266237494488a710d244ac21841758a7e150446e411780d601940b98431094622fc0338d4f194605d4178870b11fa030c0608023003616f426c81291b9e36fc8f184db119a525c08b811521d9136e6ab92a11d45136603580650862163c26f8f2d09b244c20bac173117e237c47e80c301822324386893d1d46227c44e8871109e16f478586d309a2248c26d916a82e71cc429b817311ba4a2444f8871119215cc46f81370d7a163c0ba851c8d7b030c06085bc82eb01ac03483ed02ea234c2f585ed0c86235a28ec4df0046006c091851082eb1bd41e383ed11a6182c1b5864f118e236433e8ee682e715cc29b88bf11be23f406180c102ea24f4751889f113a21c4427851d0b7a3c2c26f86d302e6136e1e383ed1262136c3054173927a23f40998ea3113a213c78586d723c60dc445387bf0eba14440868ff302e5147606180c10b1e16f226dc64f0c9624e4926893482eb22fc099817512dd136635e892e82eb22fc17888df0ae61d7409985370e1623f406180c11d46478c44f889d114e1ff4402884f0f7e21a418b85bd05aa3c2c28e85750b1e137c26d84d902ea141c21085cd00ce01941008205108e05ac6a68d51090a18949ad48478dea13c403380651a720c2c423908e82eb1bd42788511021a05cc0ba830b108e081484748bf8e62030406185bd11be23f43ae890d123a232c4ad85411d46227c453884910d249144a486f50b1e22fc3a1490d867e491a482c81d07a9189e2fe91228a4310d433341378186148406085c30eba1d4437b81370a42189c39488a710d22412470c36b11c124169fd88fc917f22fc460c36b122522fe341867d128e4b944ab46278e2a23f429f862712f9211e46088bf25c649b2313c06b00ca14dc4b5842f078e0fb49138978826f04dc398893c826f148447e8db90e62260493587150e32264c4ad8dcf026e1d343a886270c52524418883491ced189e38a89930e32256c17886f712e613440348023003624348bd812b108e374c31386d8826f14846dc873124d61c644ad8dcf02ba26044c589730dee23f4035806900ce241472b8e01026e357c7254dcf9302262c4b980670046006c46e81290ae6)) (q (ReplayFast.packedGroup 6 0x11c47bc4bbf8a5e44fa5cbc4151a2d2a9e06a88d308aa443a4c5c6f30de2262a4f2c1e91bf11c0606d8f5a8d371bc45b586f10dea2a9a0a4c5370d361bcc37881491772308c380888320ba52f2441c6f30de21bd46034701a5ea0b1406280bd0a6e532c5dc8c230db61b8439b873d298e1b2c36186850d3a0b7c17282e306b62efc671870111063ef45cb48838de2151c0898b7e8e031bcc37886f5140627545158a251462279427985ed0e021d1c179888299c7335467182251a1610542118d0d18a205bc01a90d8977f1bc437a84f726962d725cbc6f10dea2e5c6068373177d4bd629b8bb91846509c97a8537299e50dc0f88737298707f41d35437a996530c0655427a98e509a611c6f3286e1524a6994c718462884a6ac64d1445534e2a485451432192c50b54378de61bd4a6894c717ea192ca1b8bf297eb2fd42a589fea0bb41745c386491721533619f9154a9931bc437a8b5d1406043c5504a198a8a152450c52f58de61bc437a8c070de2417497a8b7ea84f1bcc37886f511e6308ca6489af27b72a840898a6098475344327864b1845286e2a285491435301e6008c0b0c92301a82ec6f30de252f40898a2f0c922892611c54914512ee6a6586f30dba1b6c37a86df082218f4321853504da0b8c0fd84a102a6007401580cb00fe10c4217900507f1052634d86dd0db641740a4841104d6190a0a4d05d0de205245dc942715a52ee63798bb929a2308c5c181151591308ea68864f288604545684bb981021cdc39e93da82931a6c82e81491772308c04087370e7a53249edc6c305c64d5e1a48280984741745dc86490dc21cdc378873d14c22b5c36182df05ca0d6c9ab4bb98de61bc437a8c0113172e1c08a8acc8ef70d149ed4149821a14dc040814929961b6c36f864b0c9a2ee42a294cd29a614d4218812f02961dec2ee914c8ef702f437986e10e6e1cf46118b9f05e21b0c16f82e50d3a0d6c613898b0ef52ee637986e10e6e1bd439e94d116ae1b0c16f82e506b60d945dc54cd817a043429b80810292532c37986e10e6e1cf427b8545299a535461186cb082a1b0c67e82df05ca1a741a28d0b06b6262c61354d58de6531c56554d38de6534c5bc54cd8de6533408a94d3a98e2e12a68c6f30dea5344326864f17f9534637986f5180b2ffc3258c04829305240f881a2a99f1cdc39e94c0a99b1bcc2a2811516f1417629b869b20ba532e36d86df00ce01ac29a505d8a6e4174040810d0a5e0d240d254c98de21bd4a138649181604545c854278de21bd4603811517194176040905d08615086569864915ad417639b9105224d1a6e37886f50d362dac553cbf1022a2aba34dcaa70de61a6c82e864f16ca0454554505d96d204545564aa78d36151439b873d20ba2a9a34dc6f30e6e1bd439e8beb0c9e192c5f78bed298e2fa4a1086cb0dea259c5a88365176a509c37087370e7a1b0c34d81ef03d60d72a63c73d25e553162a48a0aa9871cdc39e84b90d95530626586caa97f044c51754bd8de228ac0898b8c8d371a6c7d754bb8e6e1cf436554b981ce038c21854b78e7e1cdc26482170bd127de37a89c9134604544fb473180821cc2553c6f5154e2d8c08a8be8816f038405b54b58bfa19a29eac35921e24f52a59c5fd0d4219a2a58c0fb25d952be3ae8383074552b695b9110a957456c98954a98bfa4d9e20886a126cd529e1498360a94b1a8431e54a3939a52861b689a6a93f0134053549d8d424502a4dc2510d02185aa4cc0e90439525e3ae838907455256250849921fd367e0fb8d9ea9231c54350863ea8f313941e054718ac60fe2a2acdf51fb54fee26f8f2ca7ef193c56453ab89ba1c7c0a58534a4db1bd49364f038dfa3c0a7aac0f303c23d5291bc3af087648dc1ea52e9808a51e2970d1ef0b26154c94dc0550a1516262c48360a4cb19dc14b835f06b61bac08392ed0cd949660298eef024606f41ae50db8cfe1872446c6490d0e1c0444644c38986436a926c68f21fd478e16f8faea29321bc5184c1d983a28ac29e8c06a1770b5412f4f8b8dca5152703c2c91ac318948954d5b891a4ba26a9c039075e115c9328d49819e01ca3ecc33f04da09ea3cbc5970a25159e2468221075a3e2a107c6b3163105f601e82ad0fb24a420b9c0d123c6159c283817d041e07fc0ae85930ed217a402a81d70b8e05cc14f8797074e048c0fe802301f63ab46a982c503be0b9c10587d30fe9351e92c817102ca38320b9c20f02fa159c28381d723c6171c3cb81730ace083c0ae80550ed2164c37a81230052357c30987428f2f1e5c0b881651c0d1e5e6ad8d4882e71e5c6a3817102e51e5e068903b1ffe1e5c05887d30415356e0b38d609a8f356c0b38d46a12700a40914d658066023a6abc0f70275083e2e381d701a2083c3e88f9f02fa07fc3b485930ace141c2f491e307da105485d949309e2171c10787d110b2355c0ff8593229226a44d6864f22ee26ba6abcd511ace4dcc6b24d45a8a2048a0bec1ff0ace351407c805502f935163b483a89a7308dc14e4567a3c607fc3b485930ace34e46a2816d0ac617a49d58d569fcb12642c392329a8b03448f181d71a7213c42e3924d212607fc2b38769041e1f443d5929b0ac6164c2f48fe527563512849c5c701a234e401d81d702d640b682b820e9a7307fc3b485931a724b826dbc4992465) (q (ReplayFast.packedGroup 6 0x89c01c802f077235eaab1cd77064235a2834c06501d210940f88d7b083e109c6be8d81075a12146c295630942032c16282df05c635cc8348d70aadf07740f081df1ad235ac0c4852302020552ab6cd8303123f4aab5c1fb02a955a607491af1a6a559e01b956581b601caaaad55507fd55860cc8d76aabf03a403295610022005c1d88d7f2ac6557c24d95650c4a35c417191c4aacb03a403284850806145428b8d6903da06048b292291dba35ac1718d751af2079c6b880e124815586ab095639b0e43bc6ba556181d21214aaf83ff07fa189428b8d711ad20b8c0f684a12451557e074806510563d34250955e9e8303847a0555f83e2032c16282df05c635cc6b882250c4a0972aaed0ef1b09556e15082e8aab30c846bb55578c4253ac8c39555a72e1942aa9c3bd1af9554618e8d76a50f021c943554f84be3ddc7b3800325255516aa59544aa9b005c91d554b81c2427e16b8d5a9fd7121446b8d808f1302a43118f930fca205435982c9213e121c6c08feb000e08946b982dd11ae1e2469a4feb8d66188c1648feb04b9551e359862305925524007954704b9552616480610f46218c345550b8c4613bca8555459a6a550e13b8d7697631acc31180b303ba0b246c090ef1afa01ac24b95432a8a35e45d8919b1ae63e4caa3c7e5102a1a2aaa2c1e70b0e35aaaa1c6b31d861144255909f21af218c4214bb19b0243bc6be83bb00d6077412c8c610b0e35ac0ef81e51ada35a42978583227e2ec40aa8159003a17f4a324bb181d2060c140480f9ada03bc0f18edd1af114ae6c0861f059213bc0368c610f3612142438d7d1b0e01ac1b18d6d01de3b746bc92951ad207ec29544ef8006003c86b43638c3e07c424e806b0c7235c416486a5220a032c6c080e91a6a13bc1b18d7e89df0224241879a86c703a469a86391ae2187c0f88c6109de35e42958d6906c60c446bd90bb1eae440a295c40b082218bc30f806b0a560c3485d8f670f0a3f74039815d00620554082946489df104407481f1093a31843a991d32876170c2198583042e0d8c1df832902b1119605481e91ad214bc8b2815d03023f7469a43638c7235a4630846306c648ac3318659073e203a1b1c4630c7235c46c28d7505923184228846508ba360407086b7073e35e40f4806b0c7235c420b81f1093231846bc83631ad648ac27786a52016032c0748d3486c735e431c8d71082e07c463081ab2a8614bc277852b0d1e198c6b9836306a22ec2aa1d00b083234d2277c62f00d60ed41f583e7082214aca3281050b0613ba295c15b0a56040c1df500b9ad246cc80555418e8a170aa9fd5331aed43be80b82cd0fde20bc877553b9aea0b340708d5b1ae254eca9ec2711aed54ee6ba82cd0d6a03846b780370f1154e617287532a0554de246865f1b0d54cea998d6d1f9e04046b581e72a6b0e6c6bc553383be35aca98c34928d954be35a9524aa5b061c6bb552b8d6635d2a94c629075a123420249a79342269c2a289aeaa4f15242a58bf29e73149c2968f38aa4b03847cc4f9da55a0a0a57ec0d71f3926e64dc8afcaa474cb45025155a8b245524dac9b52a4628ec0898a32aa47043c0888ae2936b26d44cb8115136537b6a918ded08ae3602a91c45908a635faa90c0391fb3036c7ec8db8aa3f059409f551799963254662951718f154761d69186aa37078428b813ea57b121495e55199a66347c3148cdcaa2f145c0a4551580ae0fe28efc0cf23bd544e026812a9a1b014437986f51a1954462298db9107a543e418843aaa1b01540954d0d876a34326dcc4531b7140ce37986f5003e40caa85c2d70f35431e06d90c699af335c31186251a41335e66f862119ad54267e384aaaa0f209c93f801507f954164d58a9d022629729cfc1f70afe070a996d32d273e298aa81c6eb0cc24ac2a80c23b255553fe08381bea9fb19c434a86c288c7118c2be8db6a9f7105430a50e9835243a40d154f984da0a02a7bc4a50ba153d6268853b09f553ce1f692d8a6231a04988537d88224df2a78c5632581372615482a51b9153be37386eb0c7953b613a8642a9d735bc3048d7aa9d3170ca73c58d0b1553960e58208a94b1c542fe94a4a9c719fc30a41a5823e05142ac81a4a9c300ac27592cd2221537ea6e829327cd537601781bd27c1536e2fb802b052e0c0c891909d06c2126c0de844ea297157c8a554bf8de21bd45c894bf181553662208666a9af192c51454d39eb204f2a64d443170619345c254bd881a14d2a5cc5871dad50de06d80d919e9509e2338f78a5eb21c430752818d0a448a72bd01d11a52ee61b589f781c20b9a4cdc3091cad1a6e17281f11f5d13ce14b918082930524279833f1a0d13ce97a869b0dea1bcc47985370de227dc2799427286e04544d7899b0dfe0bc45dc9281135550dea1384f70dea1bcc47985370de227545dc922713a1509e37885490226044453049f7a5ea1a6c37a81490dc253244fb836d138e2c840b1854b02da2d546838ca5196e0e6ca3685a506ba34445af8373165d27dea6486f51342058c2a5816d1532341c37a8a690dc2329465b946d073616941ae8d1115460dcc53c469b8dea27dc34d8549152a043c5a8534b8a3a2b1a97ac3490292341a887c22121b30b2412e505d81360b0a7ded01d00e93b1e2428ec711a5343623383f89a1710bc21894b919c7) (ReplayFast.packedGroup 6 0x560cace95a505fe560c0158c6105b20b446c38d730c721984a2ed45d2b2d409601180eb20495676ac180292346361caccc2cd1ae939863188e60ab07517c6b8557b8ea6560c27685c4aabb12846c35525873635b2a75c7451ada078418680cd02ca35dc18e8d792aba0dec4088f9f04e2566271bc0f1037e464a5dfc48705b23e3a4b1c82d1af617247e4824518c21fd46be8063090a4af41d688d921521abc35a83ff1ad214546c3861f0cbe198c84a8d731af2021c0f1957b0f9a08340ae81551a7635dc17f81051c6d1fd61dd849700d6172429b8fc9094609146c284330d6e3d04257848708a2361c32f8ec30fea198c32c90c10b0635bc6b989632b2e1a9403f80ca92c7012435b806b18c214b4a3a822d2346095c6b8829f044a5492407cfc9094635fc6f6848309511fd60ff84a300d61fd4407959c8feb361411d806b083235eca7587f51af201fc76e47f58d6e17247e484a325e21fcc3fa87f910fe1f4c422865112c612bc30f8d69177e37b2acecd351fa305c47e8551b8c4a3612967c0d702e201c293fc7e51ece20b43c283ff001201d23f7d27f07f90916ace8d811f9209149678d34848b09146be87b50fde35c4ace8d8103fa35e40fd8d69062207c46b681f723263f242e48167248d419e0b38d829f93036c06f95a685ab01c400483fe848b56acace8d81090a1fbc6b8806103ba09146c181f11ada037c0fe81f71af235ac8c982d5062202147c78f751f1a059469a84251b0a419c6bd4245ab3a360424287ef1ae2145c7e48d6d048a07ac0f78d351ad635e406d88aa9f9356746c081dd01be17240b38fc902ce1fbc6b8951b03fa56b2acecd751b0a567469a90231ada1fbc6b881dd05920374213841d0846360c6be8d7b0c4a0eb489595af0fca20b40fd84010a2e35a2aced2cf01ae5672a85cf591fb90b5e16b950aa59f1fbc6b881dd03f607f40f88d69259e35e2ad7c0b50fde35c4312825f03f607f46b495ad862235e2967d2cf1ad91fbe3f7959d83e235b23f7d59d0fde0594ad5c1fb1ad156a606e80d92b4f35b48118d348fdf35dc13a87ef1b093e5e1668f96ab4b55446bc559b8f7220b420147ef83f607f40f88d692b3635b23c4c86b0fde1e22ad1c48d090e35f4ad0c41b1b01567e0b2959d9b7234d2acdd59b1b0e34d406b8d7903ba35d4a2a830d1f06204c3fb8379208a0d3c14f8eb91ae60d440fb8d6aa8ab34d46bc82cb01ae54f46b7803728aa0a846b98eaf1d3635f430f8663221a35faacdcd3501ae35e46ba86b325e21fcca9e8f9f2b333f6c6b747899f2e35d2130c06b0196466c1708d731ae235d4043822504c203643c49240a363160c8d85597893e104aaafd55f0c3e3a6c6b982c71ae955860fc815aaabf02ac88680372afd55761658d74aaaf120c1d7843aa50735ec1d69556a0d355746ba5023848a36e613a8d768fbf107c6be4245848a41a46c142cf81c21adc6dc4245ab2e01941228d81059e35cc16f9104859f35c46c282cf1afa1894acb82451b0256646bd8065220a03141728d792ac2408c7c98d690fca20b4964851502b2459418687df1ad5408e18890130fca20b428b92c8859f091420e8d80848b5664acb8d852abe35f48118d731ae236146ba80e10d6e550c11282cf1af635bca7580430542556c9418244ab2f565caccc4251b06361421184191b02557c6be55979b0a35c46c3952b2a865512a95d52b1b0955166b794eb22614e5e9cb8654a047127c074806505be47123dac41f1b05098631286231afa408c6c3401383d2017c18887b51f1e3e6c7d1801304c11ed6006800f0f693ba635a80e1058a0b8416e8d711ae655146b78f931dd2556aacac087044a4902992c6b52649564eac6820cab2307840f18d69065635e2ab7c0870c7235f40318d85019a564469a80eb01d236046b68d75090a1adc16382a105d60ba43fc88452ade4af46c15591819a00dc03987850fce46246ba558f8b8e0832a30c10328c13ce66308483090a35fc6be8f39227d56360ae816502a635a2ac5c2c705425152ac4c2e118c200a408395890dde517438d826eab1300a417086312aa209baac3c8232aa23abc74d8d7d0c3e100a86bcead21ae56162438d80a1af0b342e38ead1b021ad425690d70d15560e0fe87530cc65606a7485c48ea30d5c2b081fd05ba31841cc87511a7219dc9cf8ee6aaff35dc1388d6ea8d3550c6b7483b907e20ec3d99468aafb0d3c0df557b83c60b2c4355579810e0b447c750e980f255dc8748183830635da1b1c0ad01660d8aabbc18b1aed01e60c48078aaeb3d5c12f545f859235d2835c4950ea6175c2e14079830201e46c0906b1af210746be848d1fd60b946c34079830e052c03384850906121c6be8d7f1b0e0eec89f95750e3a18e403c945ea1d306a419090e91ae154b605680b3235e0d8e2428483090e35d46be8d7f1b0e0d8c89f50e99a6a052c0ae830d015a120463081a9064a0c6c18f8d7920d636042428d7d1fba0ef43c2861f2aed41ae0a58143028e41ac07590e8a0d7052c0a3806702ba0c34056848118c254b469a81a906420c9418d8d7120d635f41de861f082a35ec7ad87852aef3d9c85d506b815a02d4240848d1b0e032c16f8d73044a41ac12d5575890e361c03e8edcaae735dc1908d709fa706147e9518f8772463aab8c06918c23f6c0388d6f0062))))) (q (q (q (ReplayFast.packedGroup 6 0x1f7469a91b302ca105c20d8d6d1af636046c2836300723f244318d751ae21adc31c8fed0d8a09b44ac486389de3dda3eed023083e419c6b644cd9dc2000c8ca42d9820a35a4078802b18c207840f28d6d1ad6408c88381071a6a18cc20985150a3e46cca698fdc842f1f1c7d182250622096a082c02b042e361c16c81052b5635f2082c105042e361c1718d71099a0b7c6b982250156546c12e44cd820a085c6c382e31ae204046b582e51af20b7c6b98351044a02aca7442d9820a085c6c382e31ae20b7c6b982e51af204046b5861f2b59085e6ba82d91ae2133469a805d020235ac08295a9042e0214055826b2b4e1e8c3fb95a90d173e5c6c244cd820235ac08282d91ae20b846bc82db1ae60d44ad487e904e635ba197d5a90c5249cca3442d785ae361216cd5a90156007401482d9090e1234ad38d811afa187c20a841d1af634d46c286b3220655143c687f710b60ba4328829f0c0e095a16cc2172b52551c6c24217820a032405e81011ad602ac01180a90166077c0f38d6d1af23b7481182e11b0e34d46b882171ab635f210bc245035f09846c241058046091416c8d711f4e032c06681af1b0e04146bf82171ada03b46ba832f17623612197c023048a3e9c06582171ada46bc0d78d871aea1ad424380cd05b235c40808d6b010a1334aa44217842e35f40d78d87004609147d380cb019a0b64266832f090e569c6c08d750bfa14bc86b9491200a132c8eb44cd842e35f40828d7f0202040c266432f820235ac0ef82171afa04146bf8103065e133630f9494865f0b646b88061020235ac04280ab004609147d380cb019a1e8c43181af1b0e54ac3454217835e361c01182451f4e032c06682d91ae204046b580ab0c52123410b4105835e361c01182451f4e032c06682d91ae204046b580ab091604146be8629042f085c6b681df2255085e06690231ab634d2082c2171f4e0414081802b18c20cbc20987152b390cbe08081031de9085e0808103042e35f477a8435048a3e9c08081052b01085e0d78d8705b235c4314954c835f008c1228fa70196033410b8d7905b235c403081011ad602140828103015600ac63092b12b3235fcad7832f099a1bbc33095031ae60c340a8822520261f747d18f9510623e3c14681af25190cbe7d382450202040c10b8d79065e14c4abd55af98c209140808103020a085c6bc95991afe187c1df954d1af9566632f8663065e1bbaaa6c023048a3e9c06580cd05b235c40808d6b0156122489581df1ada408c3bb8d34a563085c3a98d78a51b17f421e9597076235f2197c74f065e4ac27d3d599042e35e47d38d77063e54ca7d3c48105b235c403081011ad6021405587a31f1e3d347c684a11b0e3e9c24b8d7d0c52553424083fe9f4f04046b580850156120416c8d7100c212846c38f8f1f1a35fc24e8d7d0c520ec41ff4217842e128410b81011ad60b646b88105020609146308fa70c3e56b49468d72ab5b02ac11283511f2653a63ee8f9505194a3633086630d421bbc38d94e92b593e9e01182450196085c87681011ad60b646b88105020600ac2668fa7251a35fa7d3c02b042e56ac6be90ed020235ac04280ab03ce0b646b88061020604140118245019613343d28835076201841228c61087a15d4ad686ef0cc23e9aad6c74d0a621712946c0610cc63e9e7d38d72899b091463095ab1afa12146c084cd091235fa266d28d099a197c34886ef0a62170aad5c52f2b2d560e3318d72a51b1ab432f874d0ddd43b60118245019a3f2406584951b01085e0118245042e0b560668fc92b06032a10bcd87020235ac0f382d91ae2018404280ab042e569c7c78f8d05aa14542978d7d0c5243b420242d5ab4e00ac8688d7d1aee0b646b8862900c204046b580850156079c7c78f9f1f1a4a3469d815d030e0b5469a528d85b235c431481011ad6021405581e72519569e0818101091a122c6be8d7f292b3bd489f42179b0e0b646b880610202008c12295a70dc61c6c38a871d02b2085c24084871b023ab42e142179ad6079c1b88085015600ac00e802300521e843e9821709325254337867727c20a7210bc15d03ce008c12280cb0b86171c10b820d1ad9569e082810318c256762fe86ee85b3556416c463b806e3fb216cc105020600a4630826f05b235f4319c6330c761bba16ccc61020a040c014826f1cc2361c16c8db91a6a124ca9d8d80ab333f24ac1c4931b010b666308105020600a41378e611b0e008c12280cb05b234d483480eb1b010b660118245019603346308105020600a41378e611b0e123430f81011ad6021405587730046091406581df1ada54ec8d740ab8052318416295832b32361cace826f015635a408181051cc102ae1628023048a56646c380292b06567413786a301961a8430f82d91afa02d405880f1015651c403f8d352b3e04cc0b284031aee35b441682710f1e55a46b7559f848a04ec28a85170b86360c2ed85d701dd51c612281390282145428b85c31b06176cacf8d6c81570b1412295991b0e00a4ac1959d04de1a8c350861f05b235f405a80ab005600743dc8ee1105a1e2c1ff840300120ec41d685150a2e01cc6bf8d7b0b8a170c6c18d350cb2160c2c38f2d28e209cc93e55a59b0246bc0758d6d1a6a05947ee559dab0635d416595a4a8bb00ac01491a30c72197c17f945c85b3) (ReplayFast.packedGroup 6 0x101609e8d7d01561e7a1a8c087011235cc3318d7e865f18a410bd115224210120d1c43d034604140d5947b027a35f410b84891afe54dc3214217865e361c1a88d790ea635d410b8023048a56a426680cb020a35a40f280850356017c05580f1005600743ce87c50c5e0c341cc834f27ba06d4085857509d250ea317c085034635c40828d6903ca35d4ad4843d0c3e02ac7bb43519aea068c6b881051ad20c441a844cd865e557221ec32f1b0e12846ba81051ad2068c6b8843d062235e41868217065e361c0d5947b048a3184011802b003a00a43a9953907324f74995957b06c110f66ba8217034635c409e8d7d020a35a4011824506a235e421e8481090a3fac06591af1a6a22546b6443d9aea0d446bc95a9065e361c0828d6903ca021409e8d7d015603c41228f9b0a2a145c6c184a1212a1d4c83586710b8617643654351842e56a41978d87034635c40828d6903ca021409e8d7d00be02ac011824506a21e743d188ab099a20c440985151ae6128406586631afe0ec421e857528761d141bd4351827a35f40828d690046091424084850196360407591af1a6a4a546b64217ab520cbc6c381a31ae204140d5947b1ad2079409e8d7d015603c412280c905ca0b7c6bc8d7306220d4410b84cd036a12142ba8d810d5217147d584e91f490cbe0d18d71020a35a40f2813d1afa02ac314848d065e35d4ad48773062218bc6bc432f85aa04f46be848d034635c431481051ad20794042805f01561e8c3d28f4d105a1dcc6ba832f247634d400b8007080a04cc7b84773827a35f424681051ad207940558085034635c43148f7685ab008c12282d4834718cc0d581a30f1204146b481e5010a04f46be80ab0f36361c6bb82751b0a34d431087728f3702140828d6903ca02ac02f81ab03461e243d08ee10f46204c09e8d7d01e200a4171826f061a1284a3887450ea60dec6bc4789827a35f40828d69004600a41228481091a12146c38d8105c63ebc13780cb05fe03ac0858d3509da13a4a75943a85b31d4ca1d41a38356041409e81a30f12360416c82e10c6604146b481e5027a35f40788023048a12547d780cb1ada569407587851a6a1ebc0b287532b3d1e266ba8633020a35a40f28085027a35f402f80ab090a1e8c3a8c7f720f63612319d5a91ae913360828d69010a0794055805f0f46204c82942d9835604f46be81051ad2008c12281a305c643b416c8481090a032c6c091af2b4a03ac6b687851aea34d43d78ff702ca0c34a2a42d9820a04f40d581a305c643b430f81051ad20794042813d1afa02ac6bb82750ee634d20d1d47b29de18f4374810a827b04146b4805f0156318416c81a3027a35c431c8d871b0a13346b5808503ca1e2416c813d1ae209ac0118245019a3f2406584911b01133608381090c6504f609e81051ad20c442668d791aee0784a9244cd9aea133469a81a305b2187c05595a909de1e6a317c2dd1aea35ccad49286899b04f40828d690ea21c3412282d9034604146b490231ada078426690251b023f2430f8c611aee09dc6ba8d6f1b0a49ccaa380851b0e35ac31a862f1e29133630f826b05ba35d46b88d732b5256520d1c1a31a6a04f40828d69099a1d466bc83110e1b36e46b844cd834634d42408023048a01fc06582e51b0e1074ac241a3827a0c340828d690052068c8d981652b4635dc6b68d8723462ec20d1c1a3015a3f720d1c06d016612040828d6901e21e143d78f67027614540d18d8109060d8c6bf88151ae203bc26641a3890203c405981051ad21e143d7813b0a2a01b4122841b1b0636146ba8751099254b42de85c30346457c38694a30a7214fc50147518f1a1fdc3c28f67015a120416c84cd1ae218e47cb8d86899b0b6430f813d020a35a4011824506223e4c6bc919b1ae50b660828d6901e200ac24e84130a2a13346c0841b083a34d48d982d9016602b409d8f5910c50b666ba849d099a360420e8d351b0a04146b48023048a56a416c81e103d235b46bc91af1dba09846c344cd80561274209813d061a04146b4851f099a34d48d9880f03d207946bc8d6b1aea1d446b98d351f9242246c2480f80561274209851f020a133469a91b31f9214546b480f10fbb542c09d44cd80561274209851f1b0614540828d6901e2408c20c87dd1ada35ec0f085c902761ee44228d750fea203a16cc02b093a104c28a81051ad202ac07882d90276133441342d9827a0c340828d692366059420b8d771ada35ec01c82d9176335c4188953485b302ac74d8d73010e3fb209ec49d020a04f4770878b05b234d46ba89632366105c8818d7a92c756a47ee4863883610548d98f5b1af52056630848728ba361a16cc13d0f722114811841d0832107c6b68d811af6360c2e4880f12c635d20a0d101000e096a09ec1051ad200ac1228c61176235e40a080a9016607840f28d6d1ad6408c08381091a6a0b646b8813d082620541df91af035f06bc6c3413d820a35a407885150a3e46cc09e48159aea02ac015824518c2104c30f83bf04be361c3f286b5108a2054256868d0b8e550216cc0a905b105065d88d79020a35a405580f10056050409c85150fba104c69a861f2366059420b841b1ada35dc6bd8d811b0a00e47e483631aea218c35b8d711fda18e418e86c512b12ec60828d69015603c401581e9173604e428a84130c3e)) (q (ReplayFast.packedGroup 6 0x56a106c2c92b52004c1228f9f1f463f740a0815d23660c340a941a3894656a4295413d9ad207a480541318a5e0552084c05d1d364ab46b98d6f010e0b4401b8f70820b19dc1614059882a35ec20d8d3500d6004c1228d7128be01646c38d750502440c3c28f67020a35e40848d6d23c635cc809830d06223f3c6b44109ab52004c12281e3201614bc8754105848a01ac24882e50196401475684cb212a1d4c20891d680b301646bf806b1ae2517c69a84151af6124425182450916041406580cd235e0a0416b8d6d03c607840ef8d791ad235ac18f9530820b36146b88623091634d412280bd04c235e46ba82812b52440c16b878503d23d9c6b4825f061a54ca02ccd71082a35ec02c8d871aea361469a95a922061e343fb8f9680b30eec035945f082a35ec69a84910026091463080591aea440c3c287e71ece041406590050996113c32f86631ae608947c99013051a187c186834f2b2e1ab4272871726b208b418241059a6a10546bd8d7522061e147b382e505be35e46b98f932026187c18895ab1ad101661dd806b082a124413e805905c618e401780cb200a565c1198231099651e49ac86ac815735b469a81051aea02ac0b280ad0166004c122806900d635c46be8895252a12241868d791afe3f743a9878b25da0e643e991931ad60d3cac985c7021104166b68d351aea02ac0b280ad0166120412280cb020a35c40988d7903460c34a75813d0b8e175c923820d1b0600143e88f9f259d04f61868d6d1a6a02ac0598481048a31842e185c1027a14546b5951f0f6e204c8298d730cc2488418c8d76834734d40b29454827b12049578d7f091235f431c84cb0d5904c66b68d35020a35c424082450156032c3a98131027a4abc6bf84891afa18e42659082827b09143a980ab232635ac084834f2aa20e62098c2451d5904160558165015a02cc05a8013048a225494a8d77061a35e43a98399073a0d3c08291931ad604242e391192b2642543e9861f290d04263a980b30902170c96285150aea3f5444c41058ea61204122801318c20d549768d7f091235f408285c3258a149c296857f0dde195c3a14105a232425487883be81570b8c1728d71252a35e2009cc61005604f46be81a31ad6041c08480130902123424484851b0e35fc6c08587089e197c377874d097a4aba009c01305aa0d440988d71027a35f40828d6901560dec6b681e1042f546c10b437b827a35f40988d711aea408c69a951b1225004e1a881311ae204f46be81051ad202ac1bd8633080a361c31480131af20b746ba8d731dd23e4c6c087e5105a473ca948d7f0b7e35ea202c351026235c40828d69015603c417282df1af235cc0f48311203d0dee1a881311ae2068c6b581051ad202ac07885871afe0224319837b1b0e0b946bc81e9200d0dee0d18d6b0b0e35fc2ba8351026235c409e8d7d0c5247521a8c633027a35f40828d690a2e360c28a81311ae2008c1a881e103d235b46bc90230ee634d46c3837b220a3604aa58d7486f703241c591d286a304c46b8813d1afa0dec6bc835105ba0b946ba8d731b0e021c11293ea86a3145421e8351080a361a21ec1311ae20dec6bc813d1afa546c0988d71034635ac0828d6900be02ac01492871ae6460c14f8f431ae90dee09e8d7d020a35a428a81311ae20c441bd8d8706a2546c05581311eee35c21bdc37b026235c409e8d7d015618a47bb8405827a35f40988d710c521a140d18d6b004609140438089120e35cc6bf84990b0e032ca1d86650c8d0dee0988d71034635ac09e8d7d048a03241bd8087011235cc6bf82df0b0e361c2e286650c52191c483437b826235c40828d6900be02ac7c78fa306f6361c16f90131ae50dee09e8d7d015618a412f413182620b6c6b98087015635d4ad481051ad2017c1708d7903d21e9441a843d10d61f343d188131f1e1ecc06480f1048a10146b6837b104e226492282751a690dee0f485150b7a17142e38745041a04cc1bd443d834635ac09e8d7d0aea161c4568d7e880b04c416d8d73010e02ac6ba95a9020a35a402f82e11af207a43d288350192068c6b5813d1afa101428a85171b06176c3178ed71afe15d44564405a04634d40988d752b5204146b482e11af207a416d8d73010e02f405580f1104e05747f391b28263068c6b58109020e04146b480ab01e2008c014824518c20b5409884051b0e39841a884a104de032c1868f9b03c207a46b68d790ea6562410d85c2880b13342024131880a04f46be813120d2361a098c1051ad210f40988133080a128c16a81a31ad60424083813d1afa017c05580f1004600a41228c611cc20d44250826f10d61e8406587851dc251c43a98719067a0cdc6b782752ad203ba21ec40505aa068c6b58109020e04146b480ab01e200a4630843d1a6a408c6b681e1099a361c730835104de0c347ba44cd827a41a46be443d827a35f40828d690a2e360c28a840505aa02ac0788029099a10f40f081e91ada35e43b9953b1b0d1dce250875323a518be24c94b8899b068c6b5802b048a02240018d7f00e212642c3844f0f1e16f42288845233910f602f8f750f4a3f5c186882d001209bc30f8892880b0b540d18d6b027a35f40828d6900be02ac01182451b0244142498d6d019607840758d3502ca101428a85171b06175c2de85871afe022443587852b49) (q (ReplayFast.packedGroup 6 0x35bc6bf8fdb0212187c201848d1b0e55bcac14131802609140ad9573026235f4a8d8d750592018469a81311afa004c122815b02aa43a403c80cd0eed04c6009824502aa55dc009824502b60554874815d061a01e406680bf00c234d46308131235e35b40d48d7506420c7c192831b1ae235e41de82c903c6187caa7413180c2128c009824502aa01e40c180ee80f306746be849d033a35f40308d35041a01e46b481e91af204c4122806b035d01e603c82171b0204c40ce8d7d1aea091c6b882c900c234d4009824502b60554186815d06f61e147b3825b04be001c30f913f20ee35fc1828d7a86f7018469a89631ae901e603c8d79026206746be806b00c234d412281af9dba06ba1a8c52f1af901e6106819d1afa07a403c420d86a235cc098819d1afa01ac6ba82471ae20b240308d352b520174122820d1f1e02246bf849701960b7c6c3837b0c3e13ba1bdc2471ae2241c3118d8486a304c46ba82471ae20b240308d352b5201740438f8f041b018469a8d75048e35c410b8d811f3e0cbc6bd819d1afa105c106432f8072559210bc131033a35f40358d75048e35c416480611a6a56a402e82450922085c06582df1ae6021c1a88f8f1f3e0cba1a8c217033a35f40358491048a032c1728d7905be35cc1238d7103ce078c1a88d6b1ada404c7ab8464842f361c0ce8d7d1aea091c6b880611a6a56a420d820d1b0a1fcc7cb41a3802609140ae8153063635da098c19d1afa01ac6ba82471ae20b240308d352b5209142408131034604f48d98d79233635cc1bd8d81042e361c20a8d7b007201c43c28d851ece188c7c9437b9aea091c6b882c92b52018469a8131034604f46bc819d1afa01ac2438edd1b0d085e6ba82471ae20b24ad480611a6a04c40d1813d1af206746be806b1db9068e0ce8d7d0a3e56840308d35016606746be8d75048e35c42418d7f034644fa098c19d1afa004c122821702610cbe88184151af5085e0ce8d7d00260914874852f02b506760098245065e02cc0ce82170a2a0554874815a865f091c6b8951b1aea0b240308d352b521dda10bc19d00ce085c244832f1afd085e6ba82471ae20b24ad48216865f0dec6c082451ef635d41238d710592018469a95a91ab6361c6c282df0c4a35cc7c987e51ece20b43c28401001244020cec37b1b0235d41238d710592018469a95a91ad235dc197861f073a361c3bb80ab033a54d418890bb0fc23d9c770878517360014880419d8a2e360c0ce8fe6873b018469a8d75048e35c416495a91ab50cbe6b48d75048e35c416480611a6a56a402e839d1b0e18a4246832f120e3d247bb886b000e04cc949439d86f636046ba82471ae20b240308d352b5236143128ecd1afe198c6b98f931ece1e147ee9103236610846bd437b9aea091c6b882c900c234d4ad484852a361dda1bcc05d10d63e3c7f68fe90f0a3e8c0038fdd0266096a1a8c1e91ad20c34a9f424786a20b6c6b982e31b0e35d4ad48d850d6654f41238d6e86a30d446c08069048a3e421a8c0691aea09146c280cb093a35f4877955c86630b1caad432b8d06445a182c4a31bda0ebcab282d58f0a088640b843a837f56346b640798a5e35a2030cd752a8606fc6c3806500c23604075824500f212440658d6f0e1a361435982c52b52408c6b68623044209747758fa305421fcc6b992f105ba35e20dfc06500c23604075824500f2124406595a905be550c3b6418785aa06fa03cc0611b0203ac8118d6d00ca09146be8079030e361c24a80cb05c60b7c1728d711ae635e47c98fa30fe64b1ca3441879afa01846c08d850d66550c211928280f303ac6c28065048a18943108d711b0e0b8c7d640618e1a361435b8013048a01846b48305015e35f40c387f9108a3d04297815b00f205520c3d0231ada004c9788d791aee061c7d440af859212143128f41107e3e347d190a080c30b24ad48d85204635b40f080611afa12146b0406186561ed405790231ada07846c286b72b52019403f841900c2121c2418d871afe3b743fa8d7924d6210a030c2c900c23b12057d0231ada078416480612b52361404480af001e35fc1dd8497083e360c0b38f41107e20ec7d1851520ea0972195d0231ada07846c282450b8e17246c1832b011202140578d7f1ad612642c385bd0a2a147c94b8d7c8657408c6b681e12a86408c6b685c91b0656a46c28d6f04421f7c242862524810c168118d6d00261724ab642d7890a419209fc2d71b061274034805d048a35d418284130a5e35a48d989631f3e0cac09f80ca86573f2417082db05c635e46b98d8703d2021c5df4305876635ec01c83bb1afe3f6435b8d8485af105c28f8d7b227e00e46bf8d851aea1adc7ec42d5869e0de2130c2612b220c346ba95a900260914aa88d7905aa35dc1908323063235a4ab88e3723b50b561309591061a56a4009834f05f60de440888131f3e3e0cab883311ad109860b29562827f098429b8013048a35d46bb810902ba46cc1908152821309c46b7878d0fee004c16a8d79027e35a419088850212078c6b6413f8f0a0b546bc82711ade1e343fb87af017e31840f48109061a0c8c18c813f0a2a145caa94109819a02f4084826f1d363ce46b991af258e35b216ac2711ade033418e8e9b05a3562c6b94261aafe08ce01b8231819a01ca112c013048a145428b8d690656) (ReplayFast.packedGroup 6 0x38946ff81651ab92bf613c8af985c209ba50cc5ed087927ee10a83a892c719cc30e491385ee225a447d3cd278e223a46ec485095522b601f83d323920242455c5eb0d9a47e4334489582121ba479648738a963c9a31bc0630c6d218e29f92889077412484c48358a464592413cb9106ca2f3240ac6c90859204e24290f884130784104481182da422a407c16d20f91fd60b588dc8fcb148c69d47e387d2436a3f0c36f06d22be23efcde91bb636fc6a08dc5252a37423dbd5050f6e044408a89d08f6f27fc0878b588f6b039405247a98d2245023cfc0e9243902b6412878707fa02b4038479d9d863af4215479b8c1201d493183d68f1303d43d44779aaca12149304777a212234a3b9c67722d11db607d81eb03811d46072874d809a0282386c36d16d91a561b68b808d17157c81746618d22197e38b87590ea9195e33a927486571b6c19546478c0a042231dc64f1d5518dea8e848d0ef118ce01f80d1039646840d942c18cee0a5c160462f894a1ae230dc8710ffa487c306457f8d221d52295c37d270204047df44fba2524edc896921327dd13be3478626899b1d9c33e86ca88cb1a54853443d8796182a202c3f5254d100e39d847e880309b4320439d8d9e13ea1bdc68305850de6015802102450d8e088811314b10d461a881110226297a1a8ca9f021e2d6a19dc325152e043c5a943258222044c52b430597f20c142a4854b17d10c8e50c8bf4863f12648e24013802636946cb82a11b410c6e39c83a2860b2fe41828c12863312f4767430597f2151c5f842d18ed20e8a130c1eb2931091e1238a1d140614e4508425f83ee505a0e3c1f7038d0976a3e825d1b7a05bc6a5425d82d2058c69e4247848e508c4fd42478a8a4c22122cee50b8508ce37286ed066d08c63b183a2844b020c16382a505d5085e32485ed10e508362ac9146837f0f9c3cb41af87da143c374926883471a0430d41878dc61b9477e41838f56046a0a0c37305ee04cc2a191e4827f14ec9b4413d878e24ba09cc1fd0b8504c633b82970cd9042622390c281571a04128927c80f304dc92a406185ca471a02cc0fb0381004e0098e5b055238e2009c2ad054a38d2007c6ad093619b2006c67521fd000e007830d00b235c40308d35000635d416682c7001a361c6b98d7d1d36557c31b92431afd003e0848d6900c234d40078d6d02ca000c03c80cd002635d416382cb1ae635e47ee91cb0f0a3db46b54059a8be000a007c0031aea0b2c6bc82c71ae60b346c382c91ae202d40068d7d001e1e14ac38515044a1dcc6c1400f80f235d400182c91ae255a4abf400d80060b2c6bc82c71ae60b346c382c91ae255447574003821201e406680611a6a000c0068d7d00b246bc1b1800f1ae2147c09e95351aed0166001806100f203bc6b6800d1afa0164abf81091ad2018469a81651aea01e40668fdb05a21e343fb8d750156000c0068d7d00f20334757868b1b0d02ae001830d015635c409884a3001a35f405981091ad201e406680611a6a03bc1b187e30a3e46ca098c1091ad201e40308d35235e35b444a8d74815701e40308d35001e46bc1308d6c801f00346be80611a6a121c6c38639027d00360848d6900f20184242848d1b0246bc0558d868007000c0308d35021235a40068d7702ca5492006c003021235a403c80cd00c234d46ba837b0f161e3400687d30fee35b417381e106de2bf2006c39b1aed000e6ba8079019a018469a805d021235a46bc81e9001a3e3c7d1886b0f0a000c6b883110281000e00181091ad235e40f480611a6a017403c80cd001a21ac3c2800f1af604c401880371ade089c03c80bd0172018469a801304de187c017946b076635fc7668d7c826304246b48d7903d2018469a805d00f20334006886b0f0a061a007c0611a6a00e403c80cd00c234d40098245065e01c48d781be801b02146b580891afe004c9764003821235a46bc81e900f2033405c80611a6a004c186800f1ae204c40438089001a35cc6bf822f030635ec49a8d6f000646bc6b681650271000e00980871ae608bc0448d7f00f202e449a8d6f010a35ac0068003061a04246b481e9019a018469a84a301de04e48d981870f0a1ebc5cd8515033b176c317418780c234d41188078827304e47ac8fda830735d409880851ad6003418681091ad207a403c80611a6a004c1228183235e35b40b281390f6e204c0c3418380f203340c187510f19060e030832f1a6904c618681091ad207a403c80cd00c234d402e886b1f1e1e143d9818302620cbc6bd4183821235a403c80cd00c234d402e8013048a46bc6b68d751fee43f4abe8d6a826304246b481e900c234d403c80cd0172004c6308d7706320c8c098863b1add04c6113918e801f04246b48d7903d201e406680611a6a49ec18681091ad235e40f48079019a018469a91b302ca35b48d78d75026235ec20b8d7d06f2000c00790d3220104c601c832f1fda1e140078f6704b5042609883511aea04246b882c9026214540c1878510463d9ca8d825d002e10020c1c0611a6a01e40668013048a060c19d81528307018469a813100f2033405c801318c21c7c294823300e63f746b78039034608b48c78d7a8213004c12281092ab2054a084c13106a2057403c80cd00c234d482a813102ba35d428a8079019a018469a88231aee062c13888d31b06)))) (q (q (ReplayFast.packedGroup 6 0x15d40d94d798a7e35e2874c06900ca09f286dc0a900e1435e3ad940ca1a701ac0328430a18315542b18116a1774a243bf94f4a16b15c42ae856d022d429e03580650a6e151421884c711f942862f69400a1330fb477550898a7e3c0283dc5ed0c92182a575ca43271e2baa750c4df1d4141de523836d15dd34e637783591a71253637e86ff129941d6a3f942493f70d244fd506b8cce19b416f8d38a0d30fa4a714f1187da15a478887390e7645ba77ec6e30dca15a477e50678de64f4c995506595d215145714e738d621adc7395043a1ee3dcc2ca904295eb1cdc1d447ef86ca2bd2008d50700221fba6c7c0830112363a82ac58309320f02758ceb109da01627e3d59b02751a3624382cd0d6a1a325cec6fd17393e66241845509523f1c0494f858ac6164c28943059d3a1442123c305048d143e7b8850e9d233a442de43d789ee01041eb4eed8eb61aaa276c6ef09d713b4275802e9d1f3a3c35a8e6886331a0c18c4e95810a077c16680631b913a462e2875b0ea939be01d81cf234d397e24386b50959368e0f885e8873b21241ce4c2f88ea3de2616c1310936448a0d1c5f7034530861b4836514c130466088c2d184214e46054c1386da2e1258dc6770c0a0a5433447dd82d21f7244ace9b0cd1222614b8f468fc314eca234355837a13b408541f583ea0d54a7f472f859203647768dfc8cdf180c3028f7088971bd485a414180960fe2092c08101d207bc032821d0b3e16743978f85035603a40f7821d0b1a04941cd83710732032416e82e505c2225426d844b0cee19c42c5866f089a46c42cd858d01d23f9c2ee850d00f605023cfc351135a04544e9465b86da28f20a0d0f722ee09ec12b821f02821f844448c2f1636152429d8a0b1826283a2c5c6e90cb6162a225c2e505ba397a092c39b01d207bc032818d008e08742c6859b024a162c2cf8edd08960c7c7f382e1070a368c3cf8e5fa24a0e7a6d1c0e9031a45dc10e873d0cb6368c8f9841904f6190477794529b47011c0964b1b9d1e368c746931f0d622c6a0a0ce5f1cde2a544d08a6914f205045514e6f86d20dbc57a47e18fc22a1c1b38a489cbf1f84550412589be13b40924dc9890e4c9261fcdc9000530f674a86b31cdd30e661e8c3f0c9230e2617ce6b1b5e397c7314b15981a151c6174b0f962a2c643248b0e9cbf03541528f992a5e1adc74848899d1636ac72f8e4f1cce3a2431182a51111414e28b88d2a05f3b8c6ab5027806a035c0b58070a0233d3480888d289b31d6426c5025852e136a811c3cb26f210f22b0c561256e4e7c2864ff988f63fe423c41a384a2068a80fc49b246508e614a86050471402e2b191f30a2644ec803c4e302453e0e2718f829fef15ac0df4feb8ad645b27f4c1f703853f6e25286ba9fb30fa47754fd78a8a47aa7eac6a121fd1de61d687789f932b1c2a28aa29f8b126c2274fbfa65a548c551810f16bd3ebe015802102553eb60a8810a9f531a9487f49f993f21f427d2cec3078214d24e5d45913953da659f8a89022a2f02127c249049e00ba4fcc7b31aad272e38f8f6922a90cee19d89f9022a272a7c9cfa51f26270a7d3c639098e1ab27d2c10f02222cba7cec4dd22e5280e50193db0222043c5ae4a03940626bc08a89d49f371bac17f93709f2b30b42a38c0a868f0d1c8ee4f939f2629e4089899c9f27045408789dc9f232ef4542811516753e0e04e81228eaf09e474d82ba826f04dc3ab4f7fa61a0d941b68a849ef70db41b48b309eef040cab04f7596620da452a4b9d8dfe1be45ce4f71823e04840174de983be37a269ac5fd1a69256e324895a8d171c6c345452b85fe14aa3fac1df0fe93cbe1a48f2e9edb07f48354f5981be4af27abc44329c11efe07387be8d2719c43494f4d891249ba7a4c4532aad35ce2b58d729ad71a0c6b5432b8b2a0caa3cfc0650f3d3d1624290a88aff1d642bf4f3982f62f7a261c67b09853c9619f94969e3b17f4a484883a9a2220a6a4c0331a913c562ac93aa9e0715bca5b48558e362152498c48f1261231e0e488c682eb19c40ba42118682084277fc55522a1307e3918c1e9deb19f41614eeb8ce64302774c67124993b3626e92e09d8b07cc7a24ce381ce338a75ec06529093abe17f94629cc303648864c1f8df2307a72dc595204d10fe2c8843e8c030bf43004e399f3a0a0271bc0e51ef138d607280a084bf161c12f4ded80a63c926f4c0d129c93746091812700aa45aa6abc1e51aad35961528d64811f034c7bf808e9b7f1b9496546998d321b126dec5950cfe12f41f484789b730f2c2a294aa9b4b152c77f8f309b434c9c3954d978efa18ba6c3c7110aae3c426c2c53f1e05239e3ae88e69b071d8c8d64d8186e63cf26bfc68724ed35f63b3867929813186a468c61099935ee37991fa9af33f1494441cd9e3a07342e64d77886641dc218424583e209126bac685215d35ce09083ef0a1d35c62b691769adf0f742854d6da40a1c926b5c3e9262d35a613693509ac304448db4d5b8d061d0a6a5c68126c9350617d810721c134f638d85349163078c4584d3b8b6616d40654d358d4243fc33786771d71318624a911b226e03b40304c138c92193c506876114212fe61f4926892b717b4999895b25152fd6336866717d30b7c35642178d0e085a5e6c5970a152efe1a28126976314d407c94449737) (ReplayFast.packedGroup 6 0x163c8de51cfa38a2b228e4c081068a0a0a8e3c6f30bee515a8e2c33f233736ec8cd911a91c323844a68614898b0fb42b584c4a37b07f4a0a43918abe52f20a3c14707220cca88ccbb50a7e2eda754d363153117ee9bf82be8b871d9c1b893c91d511316a3b86150dd217ec287443f887e170a25ac4c5096a032a5f5d119298a2faa5f6c9a913da02344dd49ffa37a2fb42a189fea37b152429d8a0ca20b15ac8af910522d546ce554836d16c92a061b68a8093fb285c2a289fca35f16343a151ad86fa50ca564cac9235a46bc3b391b3236f19c436551b3867e1d9c8d8c69b075146bea198ac8a35b2b248d6919b0d8946b619f8ac9234f1d9c18d86c2a34702ec05f85c0a34302eca08519b870e0e148c7414d829a48a28cac6f509be1bba8c9c3ef0866011c289518f8972132c0654bf3a5f22fca867c04d05850e3e1c7839101950fd619a8339071e433a1f0c59707ea143428583e11b710fd62cb84e1114236e41fa8512a2df1ba4293863ca2d34a6c28651578e821cec3615155a2aa271c2a18b50a2ab14ec2a489c8a2a3433c0d3512d83fa032a895c36d13592b26564912b224b510c325864f22493c2645e8f09019544ae564864f222544a60ff83a0a24b0db45685113a1a63dfa73ac2fb06fa4cfc9c04c13868a156c04082191ce92b265648c128fbf13643ef4ac98c9a444c564512186da2e22889d0d32183430488951198a8614ec4fe511394b60d945404bcb97120d945e5510587ba36e287fc5ab11793e6e1c48f9aa1d301fc13e50d386fa0cfc96e50c186d20db459b50bf9d5e519a797cf2f019542d629f8782a14f104478a4ac997060db45644c1398262b2a55fcabf06da2de284bc7410a152f9e2738be69d1f086c1d44e879d1e3a1a83ac20329ed419e484892a9f3b0d248bf4d618a9235827aac15f1ea91a462a98f9c8173086405c46618d461a94065457f87061c64833914088db1a4433886610afe1b9c371846d06b9419e9ea9180a093230c365500581ca0e9a7cdc34128493a0e1e391bc9cf722842864e7983da05626d5c5b70195369e6d58e7908aa114c6d34e799cf211646d44dab9b563a0c22b8e7a9ee30b1c7214f2b82ca078484b4f09843617a2182c21b0195006e00d83049dbb006c9734eb180364c6a756c01b1d613a7600d907489db006c27644eb803613aa287c01b0a1d19be00d866e9cef006c8334ded803637b2127c01b049d36e600d8f709397006c4e54d3b80363e6a34dc01b0d3534d600d8d3a98c3006c630431f80360c7a2ffc01b0bfd2f9e00d92b488cb006c23249678036463a49ac01b1269018600d806092c7006ca6f4957803651924a9c01b29b9253600d912c9293006c99549418036478a495c01b27cd249e00d947e9247006c73b469d80361a7227dc01b09f5247600d94749213006c5f349018036401247ec01b27b923de00d93e091c3006c90948cd80364872465c01b2335232600d91129187006c88248c180363b72065c01b019522f600d8eac805f006c01748a180363a7208bc297022d20ee327883a90cf1b4c21e46cf879636e436686cf23fa182a427d3a5262505d62a4883a822f42fc08b817490774e9499c47dfa94a3c747618d348ef31c5435093d71fa9026600d8f2d037a111c3388357107619ac76e84c501324a7a3b2c297277a04c21aac0a72422013c4b14145860605141aa46d78dae0d5c79646d78cea111c084866b0bfa4252360c5cb0ddd174e18181228b97006c82444d98d42189a236c25f0ccd04de1ca86a90ea9045e3018ac28187164482c40c18ce2136205cc349074102de33b874280f3006ca89802f1d3a01ae1f08bcc80d31d44033c123024e03fc40540658eca1b0202dc0f902a9009ea3081548037006c85a9176804b00e43bc4023875a0f4a00dc01b00d201949ab401b80d201941409279067e016c00d85372182008c3b485e50ab62534394889d100a00944918967119a252417892f71e3100962ad894d218214dc394889f1092230ca7a88f68047430429b833f094623f42e5886510ce212445087290d9e1bfc48e88cb2752252200dc06500d209f40128117026e006c06180b9249e43fc267401b8172030410e8117026e230c00d80230252532c03c85af11fa01ac032842f00d2030c0338027099e454c96287df214e152c466402788da2402012c06b00ca10bc034827d004e006c25e802507f21bcc30985d3222d00960358065085e01a413e80250dea0fb42c98d5f0cee240202dd27900d60194011801b1182523c19f891d0dfe446444f889d114e2124752884f10d2434c1a4853721822324491812911c223f42b9805b078e10b202dc6ff117a019c032805b254a24ac2d789411e421d1c2e685cb06ee423c05b86d691c31bfc29b90c10ab6248c7848926918349e4470806900ca389c460806900ca434c8608949050201a403283491196044c13e84cd047609444ab8f2b12a52306a47833f11812406773911700f1238693c836d00d20194480827d04a22382480c6ff2232227c438806b00ca240487489090c9e10b40348065078e474430750c18ad6430288cc06b00ca4e8439450e980d60194012842d21d213346af51158e760ea2884c4a31b09441e33b8668a04715240889022a1ff19ec33c944aa1fb163c8ab50f981ee43aa877c48507f943b62ba844ea1d7)) (q (ReplayFast.packedGroup 6 0x51246bb53398b4e22f2996d35901924cb28e3c26504d24d625f2d33917c942768e383b521394e8657f8bd1011a2a829cfc3c723e530969c38f73014a029c13e80bd003e09ba2a3cc010a8e3092748c29d1e0e031406486a91d214e4e334866b0c06113a9c7c433081a133a6e3cc3f1b8d4b862b992e08c5b17b4316530d89422fd280cd01908f14466986847897432e8c3268ba09787446429d854517854e1637f884ea70709c478e5379a11e1e0a9b8c5fd27f125f61f3897c95931ca456487268fc32fac32787e095f71f8457d51498b2e4162852d45b214930ee05e80bf0d5930166028c0a945728bc5159149144930e661d8c38a6d312f433a8ecea6cb192451753639e2610a261dcc3b0c9a193c6195359853a003a861c44521854d462aa83dd081210ba50fc549143d4cfe2128280a677103c2144b15848a0e82518cb1514613e567ca8a2ea6730f2c6055337888a42724eec9dd040629e28d8c76723612f9e2fe8e3317ce00ba996d23317e94cae1d4869b07454c9e9c0837d22ca0cca992c48308aa10ea98fd31d074111f62cb847ca02b39440b48dfe9d03405431186251d01405672586211ca9003e00786689acf38bc6b381651c25179e2f3901483f307e41d2531d817a031410e518d806a00cc0014f6b85022be41d14e9395fa0e8a69bcd5902e634da747c7691d1d2cbe5978e971ce21ad4749446f88de112a708c6832551382e0648f6a9c0b384470586b51c092c264df85431611243625e943c8bff46342ff89568d2f19f434b486790ce243298dc53b109d4c5e2ac84dd17994c4e2c794f2a61f4be46dc530da27e10aa984c78d0fee0bba97cc30105264bde1b093ad00b136ae2c994f29403268429d89a29273271c2a289cc8d0302ac128868112720af23cfc79f06a22802489c4d3122516e62dc8daa8fd30d943f452e7a31e1b2a4d4c9a906da273a45fc0cf117d45be38d916e8d9f15143674e6f81aa39ba72fc0e11cbd35960678d64a157037c855481381ae204a30ec5030c39162e3a0858a8bf31d8ca0e43e38bf20f8a6c7c0851b1d3dde1948f7686af0d5c9ea4231868608c2816c4832a211dbe02e876e8f3700dc3cd422581a608926e4c2cd1b91307606b902c917f00fc45f478982de1e224ffc9ff183942ae24290aa9d533aa42a2853f15290a9e1538e6293bf4b9c29d854913bd4b9e4ee854317694176341905ca5c3091c74652dd80aa0fe2965c71b082213742aa9444872f14dc2f48246872b0e5c1ca80caa57b53b4216528d882210bc94684289ce7104438d84dd1762453a61ec251050516de2db92d2965f39cc61e47ef8fde2b8c1b38b2e8fdf0dac3f752b5953e2ab48f489aca56324c4a4152ad83fe53da953c3fb27454a8e2c9924c981f4cdc6074c3b986e192c61d4f0b87f610a260dc1571e16138c9604c17982e192c60d529ba9ae288a0fcd0a503f2524a923d31d0ddd396e94d864d27ed2fbe3b482191cb51f863f08bef0a92283a56fcadf248e28ca897c203225e53da8ddd0f723754a6e568864b15954876327906aa0cb41941b78a530a8a2962590cb250a8a2c8251ad21d14692e9e09e8ba30c962e9a94bc53b16c5453610c914c95532a6ca7a8aa8a52b080c2e8529397fe14ec60b528d80fe124c267528b835203e40d352878c9e3dfa941c555229d49ee1f693f2a4f30b246fe46418c824c3c31f8415288144c63049130a4eb0fbc0298512a4e722846b78123005e0f7400d4d6f8ad614342b58d6f1b71496692c90fca4df2de42a28b56836f1bfc37d8ba0829f132c266410b860613a40a781b7021540c62af90310dda367a935c8c3074d49a63258a0a8cbf16e434e865ea4c74a8c1d34bf3a70a2fca191c3230c9627f2601cc030a92289a604cc090a9228b24d5c9d106da26aa930d13f279549566048545185527f6a9389fca49f02041a491a785060a0495682e305c2469a926c71b0822155426e8bb1285d40c638d8411206149262a48a988d331a64065524786ce293a56fc36f06d22b7a8d8d157207e46c436552458ad645aa920c36d270548261a49208a4530dbc56e499786d6265a910c36b1469487e8c786c4a43b0dac9c945fb8bf60af2909c36d06ca2a0a902c0e5057d25fe4bf8baca3fb039c9bf420d8ab213742cb806b1b7208328fdc127000506e627581b9222128de51b836706d20d945194a37a3f62b7c1b68a36a3f70dbc1b58a4e8b6f16dc49351f98322065c1d251dd81f255aa8e7c1fb0b790f8e1f194e2827b3c9409e51c789b64274353844e97ef026c23d4ac98646193450d496785060c7413e461987da186209ec13d21322b2230cc56323e6186427084e323c504f656485f72936259c09e864d23ba4e4209ec967239e2d6c56491cf238e259c5c98b6917ee04f40d151dda3ba2b224b3c9670c9a2b241b5836d0bee526c52291dd8ce617dc77586f30e3a09b492483b323ba0cfc75751e5822615248eb4967959217dca4d91cf12cd471e1db8ac8a0d7259c5fbcaef06de297a50dca1b17ee152c500496786d641da1dbc71f0de617dc33992d11dd6471ca4d93b723c624d44b383b705f641aa8f1c253049600ba8eed27d276e094c01751d78e52227c42487fd26760c2a84bc3850665187607f8e588c33186430e86e9212d3c4e78984cea3ab156c9ff51d184d2389a8ded2d90aaa) (q (ReplayFast.packedGroup 6 0x2d0210dcf9d25a22ea410d89ab13524fcc7ce8725113e2124968922713e216a42c58a0509f227d22d4cf9d27e64b4491389f10ab64d0c5ea8a0484373e745d48725113e2124968821b0ab616a44798aa906da2d5c8f48b648b534fcc7ce821b0ab62ea4392889f109212dc2d4934317aa4e2c55145a98f3e2f3c95a836d2795086e7ce812725a2086c4798df084374fcc7ce8ba90e4a227c4248127043612dc2c58fbf1be1162e91383c70bda1c94452887b23721a1c31584a31e1512de25b836d153a13e454644b796b2406c6d0421b824e1e7c6f84173858646ec15e40b9843202042b780b8819305cc06481d7a95e28da0b9c0c903ae154c25b853702e6086404081a7214a14bc28a86910b3636dc69b8e3d1c5a39fc742803701ae1dda0b9c4b703ae154c5d480c927e638f46d781730e4e2274752906b132e0ac42a18b091afe2c120b9c593285e1a442cd85a70b46418402c81731b6e383c7108e2d1d0a017c0f2821b0bba032c74482c509063f3473544b783ae03242b18e8c83af03249e68219096e14dc04080b9a29a4a2c095801f15fa02e2064d3f30ed203240eb858b212a0e9a2c5c21304361a9a25bd3f325a238020ebc0c906924fcca20859303ae12843569083018a0b7c25b85c5285e01641af8a36896f14dc2c986f50e46162c88b41d7a882164c9f980c9187602945d4868506921da43918725114a1df42b184a10d5a420c06282df1b2a41dc35c84a30bd251244ba85c48193032496893f303ae167c3b484b707361d5437286e729e21db48a444b78b52158c3b485930bd2132449383a683af16941a489b71c0103261a493f30ed21c8c61294410dea164c2b181d7096e084c10d839b0bba51248c9900b07ba3afc4ba87210b8a032451b88f711fa48b4750865d1a7125d6a238a36896f158c2c98c2525a21da42f484b712ea2c0c2e280c503fa0c12581c5930ed2158c2f4942f0d22169c7668123084603f413e8bb71d360b84a1e49758ac61bd45d487230b3645ac8af8721078e108c6e8827d28a23a6c2f5801312ea2c0a0ebcdb51d2e39c472082cd1ffe0ab483b8b2f0bba075c71749b7936e0dac8aa54498b1649b2a23c593285e3b343b6837911ed162e37a859b22be1c846e880fb0b165142a20c349279b4fcc96891bda7323806835924115d620ec6d08e0125720dac52851499dee28da182c769060a0e9a7d3c2e31f4d06e600e81b8a1871bd48a44f118c06430a035c4e100d53bf677e8f109d5b1bb4756500b8b26402a816c4dd2379266e325899a80f3013403c4fa7893e3e9a36bc3af205915fe2bf938080d30134034409981321b5a69dc2fd1a7518ce0ef8632a28345049f9924f132e152c57b4a3fa7ce0dac1b68a3ea28345049e2d3cd06d64f128a0d14127e62ea439288a710d21a143b38eab06e22bdc1d381ff0ba2128c8db543d86b628da9e6d3cd14954fce3b384c7236d459e8b38ae8a28319c48a94af795ee4d2a6cbc8a51b2e50422d5d3f322820e243ae85ab15024604a168edca7e7296c7cd89cf1b4a4fcc5bc5417a82e2d2aa19c6850c5d50965748ae10d9e2b8a86bc6a121ad4006800872a95130db41b28a88a84714fc972541d826230b42275389a26e446c77280e511994c1e1e3810d1f09219e4388866a2eb0db49834a8186ca2a025e9c6f522e92f3e5e794f517a52c1e93b9389160d5066528836925562cb2a0bcb7d0d9e2d6a609d2fb0d9e4c0a4e1d4111f86227c42486f925f6213c09f85491eea304c4ccc99906d2270a9e5cb5b2796274aa08ca5106d22cb2908c08b086a116a8bac67722e913e61e584f9109d406e5a483cb16b1154e908901b0f6a527c05290fd0aa544868908acea2cf369451948678796219a7ccc3cb0c1d2bb63b39166934b298c0468b4e8eff0dbc1b68aec8e1b1c7c0a884e92829156619082828a4303547cc450f8d0a148227fc4dd0ab2143a192c77f06490cee3868ab0864b13fc9528325067626920bfc17f032e4afaa06c12b035150063b48fbaa7f3164c3b4837d27020e9c1098ea1258245a49a745538ed2164c2f4855328754fdea27956b0665496e19f827924b606824a9c37d23020a6c4a9430584260c129f9c769071245042d5942d0d4d4fbe1b98f20a7d74a2ca8653e795ce0dbc52b4a6586da0d94532522186da48829f0caf714b14f7e3b48349043215bc04085a503f14e664cb8549248349049cc53dd9c0229429edcf9d0245265e9eb836d132d4f5e4d9836f133124f649e8af786de0db45744adf95ee2b7a9eace0127734ee45284e0186de38029e9c36d15254f361b68af292931c6c4a44a1f8a8a287a8d7c769235d4f2e2a4884ea047408c2a486cd109d3cc62a08f3080cb19c4347806497ab1c9444f8849109e2a4c5ea920313e935b637e8d6ca793240423f536b920210c2924c67925e548de05d93de9b0b11040654bbd808248da489ca411b0a28f2353c6a90d4e032a355c5ed12250e2e3ae838b0d55269e4d3854b24911e0637f82f70f012a5e33b8a971fa90e363ae87150cee1a847ea875509320e342de4a978afa3b9a54ad3c9152a135c54b4bb7917a17a25d7d36b180127765d78bbd176e2774a7b53c989a6134455253c7894a36129dec4d728312c0e4dd854316052a865628aa10a722aba9d5ca3d1d3228fa9d1c5691e514bde14b92f69aef) (ReplayFast.packedGroup 6 0x423c88f8fdb29ee0b341018201040a23947a1446d81924b4423680c10b5111b60648a3707061d7405c872b114e21a4236906b127a4f547f994f688db28dc1c1846c8ba30e2c38a875d07061d541d381f11186087407490e90c7210c22d5c67702e5162e1a480811d26007c2c545a98c96193c58994c8896f294c3678a50879f04f45d040c981924b4443d40c9879e02e40649209096d162e1a482790eae3a6c05082bd0e7227ea25bc4b70a9616ac4eb44b78d2a2b1a064d2090b160f3c25b854b01924aac8ba44b7819202e41b6851c8193162c05c83cf019212dc904853727c6137438d87d908222ec4739924d22be1d048d18c2f058512de1e7858b0ba2152c25b9209138912de2d4858b0ba212dc252888f14ba0da49558b388ba302e495593028b570db44d845a98b16318419f867d0b51162e1e780b915ee48242a58996879f02e41e7813d0c9e12dc3b3867109aa46dc5d481730946132c25c8a3715ee242439492a1074d0f3e1e7858b06da0dac54492ab1495162e1e78a6306d20dbc59f92ab15e50f3e05c85ab06ca0db41b5934b0b1617441e7836d06d617441b2921b114e21a444e8ea5114a1df444f88370df212dc955911f0d1253dc7ed862f11da22c41668f4e8ba3486c453886920d64b9451c458b8ece02e42d5836d2696486c44e8ea50ba2162a2d5c5ab28324f722d5c5ab2436229c43480b90cba12dc95592e52605197690d88a710d241ac9728af68ba319f458345aba41202e42c5867d1f723bd49c4833f0b5325ac0b9458b935613548a04553972613545c744f996962d2426ac67112d50f269728ad8856319dc9bb417597022d7c3678b4e8193482405c92d1019204f40ba83c9056227f41b6934b1596400454542b182ea0db41b283c9019204f496889f10cba1c8c05c89a7027a1cac4538869056213cc53b43c9819205d409e83c882eb032419f813d024e4b440ba92d1019204f44f886b90df24aac2c5417591e63792064d2d1019205d426a84b70c9e25fa26ac17501924b448de89750e4602e4064817525a20db44d3872b114e21a48de83650cba02e415883cfa55629da158c723134e20ec95589dc82eb02e406492d1165605d410d8b7924de2e144e78b4714b623cc8978b568437193c50d879f16b60ac45a54175965602e406492d104361c9c453886902ea2de493789cf168e41d452d4175a5a205d4064c0b925a203241e7867122a61a3c5d4832302e60db41b59241257226d479943cf81920f26968897f0e4602e41b689a70e56227c424812709f20f249e9886715450f26968836d06d6154c77a90f70df20f2495592fc87931cac44f88491b42213c1e783c902264ea447891d709aa08fc6a18ddd01b21dba2a9c9c32481032605c92d11656032433891530d1e0c8c0b9924115d64f741e5864b0f6e3cca064cb2b01724b4439388a710d203245bc926f139e296c57582030ba2128c26640c98b164aac3f040b99f3a02e409e92d1019216ac06480b9067e04f43b492d107460dc41be92851795150e35a88de819302e479285a917a616a406480b9067e04f43b48543124e26dc2a9492786d6249a2a9c36b20d60db44c086871489150e19f89cb0ac6154c09e87690a8626dc4fa454395e6275c5b689a50a8636b24fad06b13021a1c9c849cb8ac6164c3b486910b4e3b348a383dd024603e44e585a31e1126de8698a368b5302e479280c901720cfc3b483a306e20df44db87d915123dfc1b2836d0b523cf454149f18fc249041b6836b2732270e95c8da08fc31ae49cc87e0936f04f44e186b8819302e406489ab867e2c2c51b47e19f86227c92093a527b9032619f87691f720e8c89b8e8f070e233423284bb0d8902e69f992d1019202e45e98aeb17a6487205cc0b90fc207e610c83490ed202042b781f88fc302e49f992d101921f844d5897f139e2d945ab8b2714b6478490149aba7e6032436cc64f096d02e67ce80b925a21b644bfcaeb12eb4aac54046d9939e2d5c5938a5b0dfe4c8c2cd8b6e8173156c36c8349043202e4040914b27d647da36cd3f325a203242ad864f12fe049c3cf86d912ea17f438d937108221a9432189ab1bc64e6495585a893571da413a91d5117a084ca61497586da396a36cc64f0f3e2d6c5a58307860e0ac61e58f3281933e7415880c90db22f4c1b5836d2546265c9108a3d0a8625d2158c6d917a6032451b862b132e032436c92a3133e150c2a982b0933f2b941b78a548563158c6da8c1b1c820ac47098add02662b924bac1330ac6306c709492786da292a36ccf9d0db1162e2c592fb109e504236cd2d10db221ee5758721a556430236cd3f325a21b641b2836d237a4aac53285a925fa4e1453b46d9a7e64b440bad1bd20c6506414b899902ea4bea35cc9d716be05d45a7465d86da2a7c4d68175151d12de25b906a8c570e0c86b421b970a2d6c52f8b4b2046274a064c0c917a6086c0648f9d2556162c2d4d2fd0a9245d22c5c9990a924bea25bd2ab1efd0c1e5ad854913a5086e0648bd31f3a4b4410d872b113e212418388f3096e0db42d28aa8896f23cc4e78b5723d216945b2430781923e7410d872b113e2124438889d0b1612dc37d830689f3268427c899e860f0db425b85ed22fa0c1c36c859f0b4a2a522c5c8490b5213e42c589c48b534aac97d458b909213e452892030b4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22747528a3f24ee1a1433a889f10be0f3426b84d30cce490421a90ad27560dac4cf43cda4ee143c2bb41d7a862019208bc3c91f86229c434889d1d4a227c438874500ca075c3b383cd01323dfc981821b034a17ac2fe860b078e4ccc8ae8545022d026622381310eca1ba404c43cd80ca3f0c44e8ea5113e21c4303906b034a17ac2fe860d26661dfc3ed43c980ca19d47e185950ed2075c82c844b0dc21b741e48bef08da0c1c1e68373250911b69208a3f146e1b842bc443fa74e4f9a1e6c6f9079a0db47c992fb13323cd459943cd8df2293c53e8a79268e26721e4c0650ed2165482c86dd0dc20c141838a35244248a2183c297126e30b48c58908860b29942d4421b8cea137c85683e71e5a07dc21f41d781861b740d2cd750cad0196303806482eb4fbc53c413f94e24fbc5414117953a0da45dd4065822e01940ba864f0c96069426a813e834b0db45474175822e01940ba85fd06da0d949dc8a772246136434290af152505d608b8065017208ec7da813f86da2a3208bc065022e193c32584f8822f019458f86ff14a202e411d8727113e227442f836f1d4a2b8433b81170bfa3adca0886d3052e04c426c8435169e15dc4558b4306e21134444804f12c5045e03280b904762c7c37f8727113e21c48be8b4880cb01941b681170c9e02e409f80c128864e0ca578f7e827f045c032813f1656192c327855302ea510c5be906b1efe19dc31382970bf62224342807f01ce42d45b493ff2906155410d41758ece135433886cb16f6128c92789d110e6080c2a585ce827f2cac08b864f27e641ac5e98f9d16b61e7c183411780ca0db409f8065017208ec1b481d706de05d437a8fb5022e06941828377152e1f7a1bbcfb516720dd61c19264860b4f8451b94af069236944cb41a596562e045c98af3167e3adc39385eb114a1df41ba41178dea1abc26a8aed0aa64e4459c858f022d05d60ba9425017208ec7da81a50d2e505c182853708da2c8494686ff1d050c1641d84d925f5075e05c823b1f6a075c393889f10e2183c1e383cb060a164c5e98f8523e6158c93a93c509c64f7c0914305a5f6406c5af84d92481075e59185a5165506965bd86cf16b104fe37c8065017208ec1b68fc306d23ed475b889f114a22741b785eb10e21df4752860f078e0f2c09f81a503ae0c141bb868f07920f34252862f0d0a189c8448f7a879b17ac9818d7522450f263a293e10cba14fc4cf437796f62ce49c88375a50218ba182caef1a9e2cea0ebc4d51672353c9c841a59f8622943be8c1324822d645aa84ef224650cc5ad413f81721da409f86911f0a07e4029900723e504fe92092fb0cee0a5c4558371111240142fd406580ca069409f864f0c9602e40eb80c11cb64e0c1b294af1509075e56a84d515b104fe05c823b034a019409f830506ea3ed437f836b0e4e227c453861b25ea21a408683c721fa4a0c1bb80c103ae0e345688ac1278e2aaa1bbcac715aa2ac426a853f07910dd605c823b14ea3ed4538922109b22992182c0b904760c1437f8727113e186c98392f4860b2f4c910413f817208ec09f80b904760c1437f8fb50e4e227c4338a9d25fa490426c8aa2860b29a43678a6c827f04fc37f8fb5060a1c9c44f8867153a18ac97e430595460f2c75a413f94ea29a41e5860f10ee1694426813f14d506960328a63034a193c0608a5e834b0194531875d149a1bfc05c823b034a1bd47da872714ba227c38a86a110e21d543078383078e174451b868f152e0e320d2ca53096e4c6c52c85a514a904d637a84dd26a2069438d822d1ae600ba032c0b904763ed409a864f060a0d941b583751cb641ac7bf85fd0c4e04c4444868521ee01945e989310a3a42d4556855527fd0196327906b1efe22242fe81310df2019454f83cb125e479455692b113590dd626a8a83148a13348fe888880cb0dac0328a9f1f3a47944d6406580ca131c2668a44860b297426a8a5e826b02e411d8fb50df23f0c75b889f114a22742f586d30daa21c43fe885f0efa3a9430783c7079604d41b2836b0616043418290fd1f0a4a0c1ba84d51f86227c42f8377114e21a40eb83cd0262448c21a86850aee42d455243cd9efe508c53d4375950629141ba8ab686ef29fc5208ab306eb50ac098430586d617ac51d8a9d25fa19dc14b8c2d224613bc45586850d4a2a7c1b8862f060a2a6209ac23b1f86227c438860f07960f341e388a710d21be475b85f10bde1b4c7da8a4d11d2239452e8a530ba229643478a550a7e35347808d6d26f20ddc1ba84a7026a3d82347c55523ee39ca2e8c3cb14a60f1c9cf8f8509c6014c9ed458b8f0e01d227ecb991a9a2e7a236c46d0d9e14fc5a8446da52e2d52102c3cb09f9075e5208913094a291a0dbc5fd12ad02e696880c903ae02e457584d9218102e605c92d103ae03243ae8aeb157e3c942c581b71352152c39488a710d24ff486041d7a412032479281d70172081429b85d10d1d08160648f2503ae11b434b86d901923c940eb846d0d2e0a7c05c84d926063dfc102836506da2994a018a76840b081474f85a9963a0da4526446d8e2a1d7451b83830d421d520ebc0c908da075c2c5c75d0b15075e1a481d688db02e4236868f255616a2347d3030a9616ae8ba89988b53265c2a5893c88db16ac2364205914e21a4452877d113e20dc4cc8d972822) (ReplayFast.packedGroup 6 0x6a287c4a1243d112619f83f080371bd403d801b04ca097422443f19de2445200dc8a1003610942864245867e525c19f94f9067e0914140425d8dca1672122c68f06fa497419f900f048a091c2b981271ac639a406c869504ba02c47ee878d0272124c25087f71d0e0bb2122c245065b1a3c1be838722e2143a193c0b90aed0916347833f048a42041f8837d201e0cb4193837124ba0cfc6e185bb232a457c2f58537050608ec515813d251e4302287c50f0b751a567068d63061a09746f1919701e6476a347c33f16291a2e014801d04ad19ae3cf8fbf0d0e1eda32ed2050bf508de88284df045a08da32bcf15081236e2315c49517e9183e9888e8f1ef2068a259c4bd0b2a158c6d184b30b89129e17f84a689db4d0427645f18de617c2305d25d0a2117fe1be83a289db12f46de867f07d2498476743f18ece0e141c392e687271bcc38c8eeb25a217dc33983f107d2092c27d8d3b09da050c377909d07263a422f8c71d249609b42fa90be8bdf471c84b93588b471bcc77592d10bee19cc1f883df07d2092c27d85ef0b461c741368eae8bdf254c2dd45a3a38e4cb49ac84eb018a0e1481f85a30665174602790288b9f095c6af93b08b6b2bfc08a8a488b6745ec78f8f308b53000c61f82ad1ba91446961925684630df411844498a1a1094288423985fa08e21e2c44907ba0f122d1d16527d112ce33a80bf088212cc7fc459d8dd21bb485f4579972219245c6457798422cf41b68a868aa70204a7c450f8b1e143a28ed23f0a1508de11b82bc8473092411c447d8b2e406423e450f89be4fa227cc26d271913be4e692e51389139e029825689b30bec2ff44b78cc24662253c4e91f5908ce273802e8297052c34584e504664b148b7444b8d063a3c3b4855b0b2a12f41d183a91b460e142d1844a88db1674065444b863e232476d443f80520bf4132946687d7202c80381be8793158c1f3880b037e0c644868f82872b3fd47ee438d84ae08a483c43778452095a182d30d0ccd0be6222802e85833f2c6a4423d943e2fea10dc6092691083649c85490a962d520ebc6750b823eaca6c41cd86e221ba0dcd16d0ac6086a08ec303049d045e33a82970582027404d8f1111fa24ac9d683950d4e110433540c380ca030c08b9431224a17f41e49286821317f433a8591013204fc2238f571f5200340848295005e06e4330890117ed045e061864f03ae41aa061c0c30dea047403286830b2e3b9c08b8bd3039a08341b68a750dfe0a5c78888892556027411d88fd1d6e17ac183420d822e047406186f500ca1a0c2cb8ee717a62a240e6c06514c62cac5c08727113e229c42f836910d22cfc04c8b77039a14fc10641cd839a08368568b6c81870474106823d06ea030c37f830481870be411e80650e4e227c42480c306da4c0c532836525fa15141788a7d23d6134c4cd8897150617ac9b3838c8187227c438875d07d6030c1e386dd0c1e195c084823b0b6a417476e42f9847a167c032836d14ca0d9497e86ff14fa4d1c5f79174847b045c03282f906ee026411e86ff0e4e227c424885f06da2a8c55e8fc9158e134c8f68fd7226626c44cd85eb15aa04c421a8e9922460a5c8c5866120620cea1bbc6830b2a445c37086dd060d0be608b8a88847b0db453a420d823a08f41ba823d05f20194981830525f6151437f872b1b42227c45383c710be21a41f58377071a3dd410681cd06d22cca1bbd4a90a8a1cac44f83050dfe10fc1b48b3306ee4c8c11d9209133110fe5278a570d5629721f5c75d0d06111c06192170dba026c33682911a6908f617c811700ca298c5958b5f05ee2e043938099113e2ddc424885f04790be603286830b2a445c37086dd060e019408b82f70b4a167c18292fb0dfe1c9c44f8f7517de13444cc8d610266293c106878106e2435a17bca6306d22cfa08ec11d022e4f14032875d218508365278a4d14ae297452a82f72779047608b8065041a04749e28a3706d619d41b69241148215143958da1113e0f1c424885f07d610fc2698fd70aee266c21a8fd514890476106811700ca04745198af315c62ba42a2872b1b42227c51b83c71092217c1f58ae7047b3f5c0e891be823b0834832811703ae083451b93c500ca19d4395889f114a212442f877d06de4f84835924111d22934472915b0dfe0f1c1f58a5709a63f5c2bb84351faa4e442f68fb5112e08f415582f90d7604744198f4887d71d742da8f05242e030c2d980e70dc21b6c9ec80ca841b28dc0328117278a1da42ca90590db61b841c18ef727b250b487a4175902e40aa09fc09d07d6485a08bc0650cea3f0c44e8ea5113e217c37c8117041a075c09f836d06d205d493b86850e960dc4a458f7f0d0e2ce42fe83cd09ae134c59890ad25f505d67e1889d1d4a2dcc59983c90dd617f449b940516e104fe0eb820d022e019433a8fc3113a3a9444f885f0df2112c93b86850e960dc4a458f7f060a1a1c1b9813f0bfa0f3426b84d314f642b40ba444b9f8622747528ab914ae0d9453e83c90dd617f449b9405156d0f2614b8f110cea0c1c47e809d057d083608b83c900ca19d47e1889d1d4a227c42f8a37147e075c835844b06da0dbc93b91670d0a1a1c4d9877f0bfa0f348cc84d709a60a6c4cf820d2481112e7e1889d1d4a227c438860724ee1a1c22585eb0bfa1f6c306444b9f86)) (q (ReplayFast.packedGroup 6 0x3e42e546978176015407c86968fdb114422a88aa84171fb46e6417581de39440758e4f019a02ec07180e91b3238942e4820b1c92116448e81d50396373470b87ed00b239342ba848302ea4aca48ec0e31b3203ac727820b1c9211640778e5101d238942e48e45019a42443cc8845123a12ba105c20b0d1b1064725420b81c636640748e2501de39440758e4f019a334c3468e490096255c22884551c9a0ed482a8db70e3215d470b81cb03be082c46381b31b9a03c407b86c11bfe14c40bd956a841717243e187cd0415255e0758e4f090a03a471280e31b3203bc72880bb215620fc41e8f8d10621e4c94e8dcd105e00241fe85150a2e37fc0bd805a905f038c6cc80e91c4a4a746e680cd01760244417894d839615d402c8e168d1b03a471280e31b3203ac7278459007e42ac41f8f8d103a236401187311bfe13c495d8dcc81df03ac72780cd01de392c03184850d1a36644a680e91c8a38944ab8e4908b200fc4ba8e471ca61adc46e883f107a3e3441887931e8a0b5c41785151d0215d416c497581d23894722808301d6393c06682cb03c624747fe4957884a25363468d991aba253472289571a9125ae28a8f4492af1e1c3c982af1115254e7228e3111e23f2c948494d8d1a36640758e4f08b224f699f8e48924f385c455cfe51c9920be06680bb253a02447a688aa8d1b038c0728d5d1c4a213c7ef80eb1c9e03bc72580e31aba039471288131c8a121406680bf0f0a1e343c7882f0fee211449384ad0b8e394c9788e4702721d143a98e551d021a32409c5150a46204c6ff49398a2a234a493ce4501d6393c48ec6b71ca5213e712884f1ab903be07789139b32038c14040ef81de39121dbc487076d03be20b8e4901d6393c22c808b19a602fc729851f0d6e107c6ae80ef121a176c76b9521090e393472a913f0b060efa486c0eb1c9e03347298d490d6e467a47bc2c1111523c66ae95671c6123b620c8d5c91cb39147a08e52916305bc6e648ab9b9a1fb472648a183aa3d7ca44488f83aa081a3f6c1cb1c2e03ec3f6487ba5da385a43bd1df054a198c72140eb81d60a02439c1e303c2391c6ff85231ed9219e70b80f125d9213e0ae8b9b02d6148c8ee8dcc9077148c6ff4827991e1d0a3f0c13d25091f7e0f1886a8fb31f645c647db987617ea3ecc36d15a51ede06b90848f0323cc0618a028eff0b8c74d800e8edf0db45664757a4a64b6a38cc58715851c46249912c8db3065435dc5071cb1085e4e789d7042e274a314cb7d0c922de22ffc9cf13a219244e945ef8a7a14e44e645798af22e1a2d4c6fb21424db22c2c5a91b8d007e00f909289f31234314927f2476005c0038fbd07fd0fde04390b8876f1ac425543939756030c5d1429b929a538a12bc6bd0ce617dc19f80c9076e4b4427d807b0726471412582ff028613e42f740c99e4a46b41fb833f21a6460414c829b09e64e041be831b074240fc35d85ff019204f436c85850cce095c6af84e70dc64afc00e80311cea3f4c46185751d0a3a246f28e7d1d1a13dc91c46d9867e0e840f58c3b1db91aee1fb833f1e4a434c8d69181053213cc36c86670dc639d4461929f01ca1aea36cc2b118761aee33a8ff88bff13cc11885108b6b16d457843f79e4a4e041fb8769255d0fde19f85fe860f17dc1fb8297266e23f418346b986963182347c68f1b751ab612a824d005d1aae8c680708d4b3aa4550423d847a28c234bc155123a054a34ac6ef045a041c49a468f8d1e463c3b394fc8d1f123c77592330b0e118c34786bf1af51a3e0628eeb25a2015c1da85f70cf219a447b949b2385100e39c84028cd704f4061463b82ce05a46ac4619845253f414e460fa2861bac098443f8ed21bcc21f452d8ac606fa293c52d0a4e08b2305c5a328724aca1e6c89f113a217c75283cc8be31c4439945a38906114c459459d8a5e4612276c0352219120607082eb1ffa0a7c22892e8889300e4038870101ae38a221fc67f1d6510069978dd885a307a47f642b1892a1ab203dc33f003601ec15882d10ed2186492485f10802182c09e81271bca3efc335898088030cfc6b5860e85a30cfc158919b067e1af42d142b18e320e249fb407b803601ec122c27325a101ee00d807b2132049a03dc01b067e30f403d860b027a379419f925d027a4b843b48269136a13b496885ff23864e1c903407b80360fb487e8619067e525c2dd401b80f6049c19f824500f6006ca4b844900fe0b441c28387117a032c2408371067e4c9c2e3925d087e04f46f28fbf1d561a149cd82b1081e100221fc33f140637346ec8de10592038421f829f05ce1fe44228f411bc910fe19f8dd91bc203841c28f73000609ec21f91c3043e3df46eb42d1867e0b4400d44499c4e091603d801b024e091221fcdd91bc2379407086b71e82210c3fb82ef241a0a7c7838dd6865b1adc58c424584d250041c3837d067e525c136925d048a04f49f983711bca0ac64798fbf0f3e19ac31d4245917a280c6f093f3140637646f286b7104d01ee19f801b0dea158c2c9824500f609748b48123005209ec5e984e680f70cfc00d8563065a01ec13983eb27f20ac451b432d803609b41349401070e22f42b18d76848b164ca788f850dca138c1f7843f24e5006e00d8127067e497400d8573048e378c746813d1405006e19f9497067e091403f8449065a) (ReplayFast.packedGroup 6 0x4e5a013c0051aba05745ef400583fe01b40b8884f1ca1000602d800500fa389415780011c92009c6ae80bd007201bc0008e4901d601f401380bd1aba11243c587d300b6001471282af019a03bcac7923681df06546cc807d1c4a03bc70b81c91b9a013402d80fd0002544c922812281df000472480eb00fa009c05e8d5d08921e1440b805b1c9e02ec08381c125da03ba0cac0011c9203ac03e8027017a35742248785102e389402d8e4f0176072c0ba8e171c9a041c0e085752565009e000807d1c4a016c05d80e31b32009c0e581d51c2e373408394ff0382011c09585d3032a45aa013c0011c9203ac72780e31b321164722805b000a01f471282af21221e443cc87c3108a3e2472a80271eee07d416c8dff21f2385a013c07d0741009620f8e4a8003082c6ae8001084a3942000c20b1aba038c6cc8e4500b6001403e8e25055e03ac72780cd0176172401381cb02ea385c726802529fe120c290834f06b2000400382871c85009e013820b1aba038c6cc805b000a01f471282af01d6393c84587d5108a074c11a83b3076a392c72684552155074e0758e4f004e01f4712805b000a0abc84587cf0f2617241058d5d01c6366472280cd214602440e98455076a3932157c1e303c2391c7bb8dfe846b038c6cc805b0dce1bb4669803d007638c46e680fd1d79009e03e8e25000a016c37586e70176334c0ae8167004e37fa105c06d050105d60ea820a817b01f4002805b0dd61b9c05d8cd302ba009c5cd407d800a016c37586e7017e02ec66980e91aba01f472480bd02ba009c6ff901502c2474c2ed8dcd0a0e48042b940bd80fa392405f80bd1c8a02ec4648d9901d2357402d86e70dda03ac7278cd3217a1e143f3817508a2115472683b50e32385c0e9889b039e373407e8055005e37b411a8e312312390a0e9c05b017a0a7c15682a51c62390c115805711fa0a720bad0bd0f0e1e4c019805b0dce1bb406680bd19a6477c9488091053e0a940128e311c86385c115805720e20a740e788fd07ca3ebc6e6407d817e02f472280bb119236640748d5d00b61b9c37680eb1c9e0334669845900fa385c0ba90cd23be073c14f82ad1b9a38c407e80531bda41c41d5860724cd05d605d80bd017e23246cc80e91aba3914002805b0dd61b9c669815d004e37fc0b08dcd02ea0ab47778e3082eb03ac727845911ed01f605d80bd017e23246cc80eb1c9e116472280e91aba001402d80251116477c3c8807d102e176c91b825f01df15d4157407d9ca214a480a402580b61bac37386ed017a334c14f82a502e9001602d80eb1c9e145403e8e49004a03bc6ae87010f0a1e3c41187af102e21147a28e4b0a3e14bc7288dff000a355c7238e1713ca041c6e681d31c4a1db42ba8587055f4acc72641d38b92168c9768e4c81df009403e8e490a2a03ac72780cd01c603a40778e451b323894725808308b2147c2978e511bfe172402f81e1114237246e68e55008e074c3ca87b310b2355c2a68e1709e24c2a0e9c05b0dce03ac7278cd32122437c0e582a51c2e390c1ab92b6804b00940748e2501de392c28f852f1ca2059c6ff40ef80fa39240718d99007e03ac72784590a2a3d1441288310f2620ba012c51500fa39240758e4f1aba03bc0128e4a81df147c297901480fb14540758e4f00fa02d405984850906392c72684170a5e39446ff84191aba4054729805b0dd61b9c37680eb1c9e033405f80bb017a334c6ae80ef1c4a23246cc8e4500661adc3ee8dfd01ee0a7c1528e1702eb34e472140ef9aba03bc3c287af1132355c43340ef9fbe357203ec51500b603ac727817500fa394428f85231c9637fc07784251aba3fec77082d081df016c07780e903a63892077c15d00b635740b08dcd01fa1aea03ec17500b614dc03e8d5d01de05c480a816f1c4a0ca47ae8dcc80fb14dc02d86e70dda01f420c853480fb016c37386ed0652040c297807d288903be0ba851500b603ac7278d5d055e38942e480ef1bfe0ca4081852f21ca392c02a8ffb10361534278812a81df0abc71280051dc21e2c7ef4005855e38940f0851501d6393c0668899000a03ba157c51500b602fc05d80bd1192366485e87850f5e0abc6ff82d19aae07d470b42af80b60ca40818215218905d628a805b0dd61b9c37680eb1c9e334c72381751b3244a471280e91aba391416582af1ca20b440f381e91c2e37fc2978e4b0a5242f43c2882321de234c1d58e4d0e321a5422889528a5305740b7946d1b9a0bec87142d19aba00cc04180cd1fd90abe72391291c4a391416581751b3203a46ae80330106033429182d11bfd074e0af8dcd01fa1b620bac0eb1c9e038c0728d5d1c4a078c0ba8fd11ca105d628f88131c9503be2e481711f424b3a02dc91302ea35740778e5101d6393c05d82af1c92074c0ae901502de44d46e68e4b0a5e016a0e9c2af1c92074c72281751aba03ac72790bd23be1e143c782a5102e211472190091caa198c7a48e4c855f074c72281751aba03ac72782af217a477c3c782a5108a390c8048e550cc624341dcc4831c990abe0e981751aba03bc72880eb1c9e02ec669815d202a05bc6e6805b01f214c429483b91bda254a0e9ce4502ea35740758e4f08a2115422c8e4d1c920ed46db87191c2e1a5c15781d311351a5e0ba8d5d01de3944669815d202a05bc6e680550d2e))) (q (q (ReplayFast.packedGroup 6 0x47bc8d990a2a001466984191aba42f43c5881b0a9e153409e80c30b922fb471286771d7d0abe00288d308aa20a46cc881b0ea215342e48e24853727b44f9864b13dd08967288e4f000a3924219916b08523b0c726845313d6172471281f583e252620b1c13b004e165c1f39193015104ee27880271c9e14042838e490aaa04ec22881f51aba107c2828e531c9615ac14382d71d0200142b48225046a40f424d867b0d961d640b142879f1a20fc72280e10d6e237211ac21b29aa2892112c67f03464efa10dc64b26c907d60028cd301b600e438087870f1e1f5c422802307a60f6472583ab075e3934729913f076e182472a8e3121ba18d46f6413b8276141c72480271c9e00142b5855513d2282422c84a51b32283c3a89136827714dc0138e4f000a15ac2b4813b13e61bf4394889f0ffa00142b4856b13e6141c724810d1ca604f44e28eeb13b2086c4f6413b8a0e392400080f788b203ae3a68d98804f03ac72480f71c9a0ebc01384f1000a000409d8e510e9a366401f845707a6206441088230f1e42f46ae841d1e72392c8298dfe82c7474c89b40f781ee394409dc427050103de0138001091e133c075853722d6113c1e08ec30042142c39d853719a610bca7e80f711ae0e9207bc18d00dd03ae2118280804f009c07580f71c9611bc7248bcd22d610746ae80390dca137437686e91ca211442788ed91c4a4b3c0b1878708be1f5c72683af07a503de0758e5108a213c400283e71c922f348b583ad09ba12c42de81dd03fa07dc0fd83331c2e37fc07b851702761ec43dc87d710ba0f44061854e83a7355c70b41958a2e064672b90bc81d711442788005084e141c6ae8e490072106c0758e4a82af03647224155a39a37fa013c451004e055c0c881551c49055e1f38027262e45ac25891cf1db247fa013c73908a2009c712815507ce39440028cd31c922f348b586e50dd21bb426e80ff04ba055c6ff81631aba011c20e829b1ca61ccc72586430a2e05f650692691421058e2588e510b2e11442788cd300724b3c3c387d700460f4c72583af077a39343208663296616ea0aac4f1084e141c6ae8e4901ae00e4002841b00e2392c3c387d70045009e22884f1000a0f9c7248027084e106c6ae8e4b007203ae01188210f1e01dc7224027a15a45b476c4005804e393c0028e250bba058a058c5dd1c4902a6093812301fe142a037c7410e76179c772812703de0fac88d8f12804f0014712815d0002009c03780a91aba3bcc87b40a980de009c0028e2502ba0004054821d0bc21654728874d116102a603780051c4a07bc81f406f80de392c2428027000a38940ae800119a6058c2e3817d02da03ac6ae80a902aa057400080051c4a058c0be80eb015202c43b48cd3004e05b414f82b91c8a37d4478417d804e0014712815d03de07b4199817d21ee3dcc44383c91ad61e040938dcc82fb001471281ed1bfe05746ae901502c237342b1812681d7058c2e3806f1c96121401380051c4a05740008cd3042605b46ae80db01d605567d987b520523734228801d00a205842548e491bfe20fc1d681551f1a14541fe40eb99a600040ae80051c4a009c0b1821302da357406d876900de392c242806305724aa40758e3082db43dc7088f7282c70014712815d000207c410e40eb856e391491e8e4280df009c0028e2500020574140841f00d2373472881631bfe011487b809f07d63b4476a8d6b0f02112c03d404980f60562013ce45004e39246cc80d501060014712815d0002334c024842500963944729827b0d6e10647258063090a01bc6ff81631b9a18740918127005203ec77883ed1c2e173c0f2829f044a0bac72182cb056a391c0f792a8817b286c76a8f9480df009c72480490002391472986b7000a38940f6806f1b9a02f41f680ea81df286c7ca40eb82ba08749248350817b001471281ed004e3924024800102ba106472584851c8a394c35b827b0096366406a821d0b8e3d0442187f7241a0bbc721829f06ed024e06a9509012101be0258be08093009c72480051c4a357413c80570092394480a816f17c23732024c93d004f36640138d5d08b20cbc3c3879321220dbc44540279b32116401f8027009238c472986091c8a4a440be8795002e2412013ce531b32116401f83c701aa128c0028e2502ba0004722827b0d6e009c70b81eb00de12ac41e879301260a7c152821d1c86402c3b483772616458c3cf8dcc80df128c0028e2502ba00042438485090639547258e4d07761c64779865908fd009e35b845901aa0014712815d0002009c16784af1c9a171c98e831e804f116401f80d5107e20f440e87932122024c0e7829f054a3734721812706ee13c430383d8800b05740028d5d004e37fc0b3815f1ca2373420f8425008e109c7258e491c9e0eb406f8e53269e385c07b806f1b32072c22c909100b618cc3cc8f2300fb391442282ce80df009c6ff815d02be37340028d5d008e059c72884271c9e107c725934f1c2e021424281e100be3dcc7298e4504f61adc24082b31ee1016e22c88ac804f0574013883502ba009c08080051aba39440b68dcd008e048a013c0051aba057470b80271b9a072407a816d1ca210947248427083e393c7298e4b01be0eb47258063090a00040fd87e5027a016c4608edd1c8e3d8c721405b9c96395474091870d62) (ReplayFast.packedGroup 6 0x1646ff80f900ea393c07b80eb257635741e495131b3103ae2c986910a1645ac0bc85e903f61d6c79d40758046392c09d8e4901d610746ae803900e903ae3c387d70046392c09d8e49077a009c000841d097a131c6ae874d1ca61cd401c8d9901d60eac1dd840b1c9a115c5ee83d481d7008c725841d00b237fc07c8cd301d61bb43738ded04fd03ae0118e4b0002009c25e874d1b321e2c3e9849100b237fc2e3800501d638946f48e1721e614bc2ce90d10e3a0fd2075c49102f240d47ae8533070a0cd202cc13b1c92009c2e380050002016407d8e1701d6357401c812b1c9e01d43c587d3097a17743a68e251bd23662095c0eb1aba016407d8e170046392c09d8e49000a334c1dc8701090e1e1472a87af21ba14546ab40eb80b2009c1de813b01fe45cc19740b1883a392a02cc12f00b2385c05880eb1aba011c9a940eb9c4a04ec72483bd1ca2009c2e3800500da00fc0d3878b0fa637a46cc804d024502c609d8e49077a009c0008cd30bbe07c42ee85d51c9e03dc0588d5d07920ee46cc848711221d3472a82b91dba544c28e80788163011c0c6812280b304bc09d83bd004e07dc97690f100b239348b98575024e02c40d38047025502c609d8e49004e171c2ee818d1c9e182c6ae403f80724b3a011c13b077a394401385c7000a00fc27885930a1603fc0118dff0a2e4dcc42b88230f5e234c6ab887b1c99008e013803f0b2604ec1de850b01fe45ac34884f11c92171c002800102f24cf47128e172ad605ec6ae803901ae01c43c3878b0fae1f4c0118de908a203aa01fc0b11b3200fc16c8dfe807f00fc00080b11b32224434180270b2a0ef4728813b1c92001428b84bd1c9e11e40e982b4816300fc0138163097a393a01fc13b1c920014000874d1b3202c47268457007e37fc95d8d5d117e42f40c887850a2a205c0bc8f4d1c4a07ec4a6403f8162393424480010e9a366409d8e4908ae00fc1d683bd1ca2009c2e380050a2e42a48088825105215d43eb8ee11036049c1ea8d570aa2385c06180fb00b2051c0e240b180021d346cc81631c9e0ef472880270b8e00140588dff0a2e17747128175056b52c470b417593f237a2058c1631c9e04ec7248027257635742ee81fb108e38940ba80b082c70ef4728813b1c92009c2e3848501ee03541dc84a91aba20fc95d8f8d11b237fa09dc3bd1ca2009c2e3800500020e5472580630276393c6718d990106058c726848906a2357485e80cf03221e143c585150a2e0ad43e98dff092617740fd8e25214a37a470b917101960e3c16287df1c8d0d4609d835082c70ef409d8e4f084635746718d99072a392c02a8e51000a42f43c2878b0f5e1f4c40d816309e204ac07c80fb1bfe385c28b8d5682c70ef472880270b8e00149b9854d1bfe145407c817925da058a09dc395077a128c09d843082c7385c6f48e2482770e541978e4b077a121401385c7000204ec1da806b1c9a3de46cc80d508aa0f242548d5d107e058c7c68938827713c472583d102c6357406d83c101b60ef47288485004e171c1d284a91b32114409d416389e2392c1de8e51090a009c2e3800502c6153442c8e53107e0f621e8c4f11c960ef47288485004e171c00285150a9a215c42c8823107e234c726859b09322b0c91a84511b320354254439591da0e5420a8e4e872b0e546cc83b3004e001485e878f108a0f2422884551c9a125c76183d10b8e23921eccf411c890f4600084871caa166c2d0866108250f2600290bd0f1e211406780270b8e12a424384831caa393443b8e44872b00146718e4f0832357406d8395074b338c72780010e9a009c2e380db07490f06112883e877b009c2b1856f024d0ee601385c7000a03dc3808ff511650ede2118d5c874b114423383b909510e2e72183599aca39121abc4231c910d462118e4e86673e7c85e40b19c2e009c2e38005219a42f4727878b0fa637a4058420ba17a033c8644027804e082c6ae832f8102049a194c081048d0b6607c951280eb3574002807485a3037c0028033217a1e1c3c587930fa602448d48de908a2249a157c8c11ca908966ae8005206d074e8178f4481ef000422880f682c7145c15a817b1bfd04ee00290bd0f161e3c3e988450276145c6ff81791c4a17246f490ab1c2e115438c8e4c8277001485e878b10361e143d781910a9a39342e48e2502f21c640e98dfe804f04ec72880271c9e13c400280011ca6058c11290ad0be21d346cc8f1b081236e4168881b0f1642f46ae8419031a45ac96c8e250e82172426282ae85a314540028cd30a9e149c05c422582c604ec0138f1b02c604ec013822522750abe87b8ec31b4e2f641948bd6844b058c729813b004e393c002800107ce140c28483dd1ef210646cc8d5d01aa42f43c78845044a44fcacb8e4d1caa11541db42259ade0004669840f0c0242940f8944d0716032a0b1ce53027639440138e4f000a00040b1822507da0abc168841905b235dc207832f0b92389474e944c865f285c50e8329827a019216cced31aed0b46729813b1ca2009c72780051c960ad44f48a09094a283c76591d902f90ad628b91dd1bfd0abe013813b02c608941ee83ed0a0601547298e511c9e13c400280010a2a17c415a8e4b086212140918f3901e203ec6ff8d3d1c2e0a6c0f282af1f8e3934740823515860ade2d88464856b)) (q (ReplayFast.packedGroup 6 0x393a068c0451ee643dc147844311fa0d8205ec001063e02442ba834f0046373401d8e1701ea06d40f3837f1c8d02461a784990076385c00c8d991ca2008c6e68005000248d4724804109ee024c7128091063d024e07a81c92532412a048c0231b9a394400c8d99093248d472484f700820d3c01d8e1701ea001400082c50532390c049811b0f4e1f9c85980910516391c10f8223053e230471884db25d5024e00c8d990002024c05080211585024e0118dcd0076385c0e48e2500323664222809311fa011402782788127450c2e88f7304f100ee00c8d99000200ec72784990b0e07dc06582c525da070c00e81070142027c49b8451053e230472a8e45090e150a048c2c5069e0a641468e42807705ec00cce5100463734002803b0032389406881d5002a123c0488e170b0e16fc72484f7108e37fc0798f552136171c22892af04be1c5c7d24091803238940118dcd03aa005472880f503be02443d5880f027639243e785bf0f8a43aa048c7d1028d006672880231b9a001400c8d5d019e42f40488e17039e1e240bc801502563922048c0191aba001472880931c9642f43c5881b0f0e1f5c3c28823004637342c380910b7e3b64724851509ee0eb485492c90a9e0f5c246864b0b51024e00c81f100020c7c24c8d5d0776024c70b85870382070c00e829920cd024e1dd80231b9a073c10440198032107400c8419092e022c0118dcd000200540e78e1703d63ac4915858708064da476f85c1026e3fa200cce510122108c7248e53003237fc2ee8ed08033392c1d680231b9a13dc031803b0106001400080f30a2e07c404990a9259202cc7408df900323b743d887b91c861f5c42e822307ae3ed42a74093904a3d4c0ec907c8123008c6e681d90029023e20e81571ab9016e24e83bb1d8611440118dcd0002434402d80eb03ee07c40fe87cf0f9a1f5470b8e251c8e1e4c42281c902c642cc7278e430cc612a42438e5480b717f406585bd0b8a12dc4658eec804b0ab416686b3011d005602d8d5d002a008c6e6802501ea385c727803b000a1fb4105405b8046373401280f31bfe03d470b80f10282393c72980051c8a1adc0f9808122ca054c203813d145d00960118dcd007600140128d5d00b642f2012c0150832005404880231b9a00ec002809308a2009408d87a70f860ed40118dcd0e3236dc70b8575118e48c471281e7024a391a012ce4f01aa05040128091002a0ed47258485012602f472981191c9e392c24280d50046373401d8005095a20fc41e87ab0f26423205ec4f108a2394400280010b8e172429c84a51c4a0c7c38c82c5017a385c0c081548127393c72584850046373401d80931ca6046635b8e448123009472780d50046373401d80051c9a115404887950f56046c00a80050046373401d8e4f1ca2393422a820b1aba03540488799108a120c2548539154e1a32012c0251aba393c06a80231b9a00ec04580050d56016e0ba889a804b109400ace4f1c9242443ca87ab1f1a00148668d5d0046373401d81831ca2005427a805b023200948488795103a3e343c884590106018c10383ad1e8a0b5c1ea876b0e0e08fc32482f51ea1016e0118dcd01e603d46ff8e17031214948b2896b1c95005684887950f56035401d805b002a046a0c1d0910f2a1eac06a84f720fa005402d41419c9e03540118dcd007600140e98e510282392427b909100b61e5400a818282831abc72780231b9a00ec0a08e4d08aa120c04941418282074c7288e4f04fe38942e482d111d909fe0a083b311da08260118dcd0076001485e820b08a23b0c38c857502f2385a0a0c1d31ca21abc72780d50046373401d808b000a392c242809308a2115472683b504123894231871920aa36dc70b850d0aea05046ae81790d5505061da81250d1e0502104c4850046373401d809308aa393422880050b923d6442087d31bd21c6470b4207890a08220e9c1d3004a1abc72780231b9a00ec24282071c92082622c8092840f10940e9c6af1c9e03540118dcd007600146ae90cd1c9242f410587850f1e114422a87c3108a39340d384171c96121425685c704be36dc70b8575118e05e471241c588ce06c60008f78834f0ed428a8417084a10847258d5d1c9e036c112883f107600147fd8ee1090a008c6e680011aae279470b8e470e3223042288e55204239120bcc0231b9a073c07a87850f0e1f0c3c98179036506360118dcd1c2e073c6ae80cf006a017407a8085000a000472490cd0f12393c728848f083617942678e4b075a226c85e8e530f0a1e1c41187c30ed61e4c8c3821f02f239540d886bf069e0a14a7e829d1c8505e60118dcd039e00040f38e47093223341c541758f0e3d4c1b5811881ef03dc2138d5c81ef05d472580231b9a05e43c2878b10461f4c07b81d502f736642c3870a81ef00142108e491ca6547472a887301ed05e601190271b9905d60118dcd000a109c6ae803501ae415c0118dcd1c2e07240a3413b804637340e480f5000a394409d907d06ae35720b1c0231b9a1144230929d1b31051e0ef800501ef03dc722413b804637340ef88111c9e035c3c48e490b7e15d43fa412b8aea16fa07bc0dd040d03ae0118dcd000a07ec0f881f71bfe389470b81c9041101d69bf80b880b31c047fa85a2804f127489f85871e3a1712011c027077a04ec72480231c96) (q (ReplayFast.packedGroup 6 0x11440088e4d0016389422a84531b3238dc724400b8022393400584890906392c7278015082a392200ac01500223934005848b1caa39440118dcd0032357401a92cf0f0e1f5c3c287e7000213dc1d783d308a2115c21b8d990fea385c0fb8edd1c8639148c4937f1c6100660088e4d0016122472584830061002e00c8e4703c6005472880111c9a02240118dcd0016357401a80d700a200ea005c0191c8e009c0058051007d002e00a8e51002239340118dcd00be002c0318dff1c96013c72784191c9213dc229802a809f018c058403f8032391c0f180111c9a022400087a310d61fdc3e6803f1b32011404f829f208a391201fc1e300463734002888e8077017479f92ce80631074727402b802239341d780231b9a010400283d31032207c40b87ad0872046c2ba81c9267a385a013c0dd1c89006600a8e5103fe00447268023000207f400c84931196390c0138e49075e00ac6ae81a900ba035c01f87851f3e205c4608e5507ee4bbc0ef81e10aea385c6ff8ec502020e3c862402b80020abc01381fd0002006424988cb1c8a390c1698e491ca61acc058951d0c42432a013c019076e008c6e6803503fa000400c84931196390c00a8e51259e1e1c3c98ce31b3207541ac4019802a39440118dcd000a000472785c91182395400c8d5d006a431c35a8e44803300547288e4f0002230472a80df0032392c0088e4d0762394c35891871f1a20fc7ac40198002230472a80111c9a391435a86d70061005600c8e4b002239340118dcd004e00ac00a85150a46234c0478dfe8057008c6e680271c9201040088e4d0032392c1d88489000a171c2eb856d0ade393c06f8453095220fc7c6881d1ca60b5c1ea861f0c0e086c261829a804f004472680191c960ec42448063004637340028001084210947278d5d1ca6037c01a8071044a1e1441183ff1d02230472381e32af2390c76e81f703f6385c6ff81c91a7d00560088e4d0032392c24480630112008c6e680050002392400a8493084e357472980d721f63d6c740878510e621ac16280cb03ee07ec70b8dff03923caa00ac0191c9200447268e4f08a6037c7258e53002a385c0fb811911ba20fc41e8f8d10620b5c9598e810aea503a00ac0111c9a393c0118dcd000a00540e481df10821f4c7a540198022393400284171c92106c727841f1aba394c380807d0f1d00561678e448023008c6e68019009e38940088d9903aa005420d80111b32013c71280231b9a075400a80f7003100460088e4b009e389401584611c9e037c00c80231b9a147c013841f227e385c6ae87f50aea016c2e38f1d0b75009e28f81f7004d00460278e250056118472780df0046373401d8e490082001403184850022385c04280f503be0724048886b0f421e9c3e48ff08123126400082c5019607f4723805185963912008c499005611847278485009e389406f846b08d20064002800119a607dc06582c50e86176412f85150a4637fc0f08010805712640288e4f009e389401d8e490032008c6e6802b0a2a147c2918e4b1bfe1214854808f9dc65222015c04f1c4a00640118dcd0056392c761922b0aea107c70b87f51ab900ae01590f71ab900ae0288e4f090a00ec72483ad00c6013c71280df004637340208435000a1c0487d878510461f0c7a287070056171c12f8e17010a03d40ef81c9114606cc825876b1d32135c17985f31e1d00ae00280511c9e00ec72487010f161f4c2428063009e389406f80231b9a000407580cb058a023c70b85870e321714015802107861a9c0e391230145023e04281df03921eda028c04f1c4a006420d80f6809f008c6e6803b1c92010400c8001009e3664028848f08c2179420d84cf1c96109c729808f018a119472a951d1aba00147de408f80020c7a028ce4f0502013c6cc803b1c920064000841f1c96394c1d6848500a20a1c1ff8e81093601847238e450d6e0b2c46f829f1ee50146000804f1b32011422880a0809f00ec724801900463734027851500a2066c0478e4b084e393c00a80d508b23d1424281cf1f1a385c41f919d04c1023e028841f00310146027808b00323574067851f1aba145401d8e490032008c6e680051c961aac3c288230f5e42a40598df91075013e0118019007637340278e17039e00542138d5d1c920104002820b1136114414f818c809f067400c403b8032008c6e681c51b32069c01d801503aa073c712819d1c2d00ee210801880631064724401980323664027846108ce10cc02780191b32008c6e6846b08d200ec70b800119a600c40e48e2503e2020495440319c8a00646cc804f08c2393c72986b70062008c6e68e5108ce392427b879718c22a7a018c0231b9a394400c8d99009e119c72484f70f2e00c43f7404f8032366400080a5004637340288e490082126401d8e1701ea021400c8d99000a000414f809100420114027844f1aba38c42ba805d0fea389418f82c50522390c11182890fd63e7c3b8870100e20eb4727808f1c95024600c8d9900020282028c01903623662018c03b0032366472880231b9a000404885830afa00c404984f71c9201444914031812215f42c1803b0046373400080310082248c7244093869e008c6e6803b1c2e00646cc80050002024c71280bd0f8e3e7c06894271c910346000831f012200ec00c8d99000a03446ae87010f7e) (ReplayFast.packedGroup 6 0x2274402889f10be02cc1b8831304da276a059c779086a097c74c92e5142a4fec4f640b1815a00342b58537027a193c84c89db144e1a8438a8f1d00e20964944889d100a0c4c1b890b6815b00342aa856b0a6e284c05689e92002193c84c8a0a815b4d0450580a5a93a030a051c23b0171003684c800d013f027c061400d8a6e1be40528725113a3a9444f885f0e8a028c2aa856b13da282c75393330d0a288400681b9086a4d52052c74501461be42aa856b0a6e1934327909913da288433a81b90bfa285439483cd09ae282a051c6f90a6e489204fc5550ad601ea048ca1713da4b94511406580ca018a038c06300e2273c032c09124a22752031c06313aa024403889ce80c74f4404f89d700c6271403889cf012227546b880a480c7114403289d70146018c2ca8761097a15b44e880ad139e19fc3f183e9223209dc44340ad813e274c4eb9333116a21c44ad907b07f60f1c21440a381461d8c39680a388a201964ea809100ca273a04fc0a313ae02b4058809f1ae2018a058c75f24921cb403140ad8146275c4ea8091139e492405680628147028c4ea80912132273a051cefd0ad2028c4e740ad8e8a41444ea8091139e1bcc33c9249015a14dc10684dd035e49eca3b8187262637b407e80f9282a367c4cc40ad8ece41444ea8091139e3c9c45388692492273433c8997099a128c2e1926280c702c405689cf13a6018c05940ad812202b44ea40b3938e27242f789cd138a13bc432884928363bec4e783c71dd502c605984a3016102ce4e389c90bde27343ab8685291a265a058c4cd132d02b630389c713a63c5c4e487030bde134490c925d13a217fc4e085ed0d0e4ccc28c88b5116e225c43c830f0c5902964e989cd094a181c3a289c70796085c90c89d0814702448bb89d4813f273c048905113a9024e2ab8d82812301d44cc408fa42e137c87e802b1e5901f62ca8d5a80eb03240614071a5a209444cb4065938a018e6b593d680bb0db45a6405ba8de185a02cd1110dda529c275405188221c6c965855512e5013e50191fa8093158c8b684b280830944955403f8bee04c4126825529b611340174031806202e411d803f170a01947da9113171500fe01880b904a241aa01dc3f31dd500c68358f7f060e03240618b84805701349a74027959a396c7e18ace804753242bc4019a6322d5200ac1ef293100462ca80b88017127c24a8428800b07943ee4001802239340058e25002a000472484151c9e00ac00280191aba008c6e68035002a000472484151c9e036c038878f108a004472684831ca6046425540018046373400c8d5d006a00142c580231b9a009c72884f7000a00646ae80111c9a0ebc01a8e530f3638c400087d707a6114422b937f1b31009e00c8d5d002a002c71280111c9a001420d84171c9e39243808785102e4acc2ba8be28033005420c80271ca2006472780111c9a008c6e68e4900820ebc22984f707a600c440c4027883e005200cc41d002b006400a8e4b001638940088e4d0046373400280271c9e00ec7688d5d006a036c8da403b804e393c00c800b1c4a00540f68e4b002239340008cd30b8e00ec0c0803f1b32035422a8ec6807f43dc0b68475208500ee0138e4f002239347258489007e3572013c00b1c4a177400c800b1c4a00540f680111c9a392c1d880231b9a00140008ed1043a35740c280351ca206446cc88d3015a338c41487d71c92206c39884f708a201d42a740198016389400a81ed0046000428a80191ca2009c10e803b1c9e3b64a39915f1d921a947cd800b1c4a07b400880231b9a000498a815b230a007470b9111039e02846cc403b9c9600647288015001638940138ed11aba008c6e6803503da14540088e4d0912001406d803f00e214e43c38f530076056c8c280f11c2e074408d403b9c9600540058e25004e3b446ae80111c9a00140118dcd006a036c03887850f0e1e4c40b85150076392400081ed043a334c0a180491b3238dc617845108ee3d3477394348093002c712801503da392c0088e4d0046373473784551c2e4ca47a640279c96006428a800b1c4a00540f680111c9a122466985c70bba393c01f8d5d0302056412e8026807f002c71280111c9a008c6e68005006a036c02c80711c921e3c42284a90057114422a8e371b31009e01192c11ca2002c71281ed00223734002815922ca4e047948e1729ce280c5008a07035a277a00cc5150016389400a81ed030a012200ace4b001638940008dff0032005428b8e5103363f9a00ac0150022393472588d3002239341d884892a1e209200ccdff1c96004472680231b9a00146ae80350032009c46940198056357400a8dff1c96145428b8e510046373401a80111c9a392c1d88489000a006472780db05aa01c200cce4b001638940088e4d000a3b6400c857508e23d346cc8333106500ae0118dcd1aba00d400a8dff002239347258489001638940028e490056145401d8e4f1db215d47a690b1106500ee0088e4d000a1c043c28031902e3d2200cc00b1c4a176c0f88e4b0022393400084931db251cc26785751ca63d34419869d1f1a3a049ad40158022393422880151c9e006472484571b3243dc8fe8278805701048548027905220b4770878f21b637e200ccdff002a393c72580191b320edc0088e4d000a10840ca8e50803300546718e4e802b))))) (q (q (q (ReplayFast.packedGroup 6 0x1c32002c1510e3e038c4b980050b4e106400e8029007a0164093850923a20552002c1510e3e038c4b98419003a00a401e805901f6041409386f507ce14241f68d5f021e1c7c0a882ff067a07f40788515067e525c1c294572082032c33b8665019a19747158d551c2a00146fb410f80b21c7c0a880e312e6106419f852b1a8e16aa082c1510e3e038c4b9841901ff0cfc14140e380b2155409340d39ace031e31d81b880b313a40a8871f0722157c17f914504220e14797404b81c616642aa842a808f16dc35485b8802709ec0098282807b10344b982330a6900961d180e91181004e13a8013004a1d9c1d480e907460b840f7803d008e032c25d8ee4808f1b1431c8428807b108c34c4025802609d4012826b007a011c3b48e8f0752084c025404783ea0e8403f912d018e011a025c0cb008f240499d403d804a00f407482730fc6011c0df82751de645dc02587690f02320482c404b84ea45dc0128047009600f40df83db04e61f8c0098267002a0e8c01787370f02009402381bf04ea1064211801322ee378c194871b036618c4082403d8832012c211801304ce09ac012804704ea09cc8bb83a1222a420457a83a924fa1da43ae80ff007a119c1ed8f730f02411c7db81fd005e11441cc805911fa16ec719863101a6041620080ee81a737146f58ddb1b8237bc74a8df2807b004c13a9115004a108c84083a104d611ec03f81fd0932032a012c273002600f493e80b904ea011c133802525d245dc06980df01fe1e040278dd91bc6372c15689b881bf40fc00a911481a709cc009927d04ce011c13a91770ed23a3c1d480d307e2178c3c0804f1bc237946ec8dcb055a0cb2069c06701fe1e02033cc810e8500f61398275008e004c133802522ee0c6c84080e903de4b443a080b925d203fc3308781009e379c6f28dd91b960ab4107402580ce1a048bb937721ee02e43a0831b21020aec07f80e9119a1e040278dd91b9600f42508de70d6606a401240678d0245dc6f293770f021d0407f401384e63a6c009904721ee0aea009c245008e09d41398013017250c40df91770f0237946f18187064615240c64013848a3a6c023827504e645dc0099431037e019c6f28dd91bae372c1508b0e80cf065406f82a71c79004e1228e9b008e09d4139917725d2034c009819500ce446a009c0131b5e39ac73191c1137a2bc4163810f1f01019e033826304ea44dc07481ef0a1e032a069c5851bb2375c6e5800315e2034c3f440679d36011c13a827315f209bc1d1903f22360b8c07f87690eba3f8c968917700ce030c4fe8de3032a3a32033c7d9020a037c03341059c7603bc11e86871c7e39941508e6c81ff144c0258e7a80cf26e46f1404784ea011c840827301fe019c16140ff84e603fc8bb851081ff06d405c4047808e041407f8122820b011c096827300d245dc40580b9020a14420e3c22b04524d8477c40a98a26011c05441c5a1e245a49a7850c838324241ae41b99aa205c46fd41b5824e011c1f541b389d2491a0d8c00b17d106be26591b6835b030c57541a986da058a0d3c99f06d6196a0cecba70c9e0f3a099c1330c9e06745d34133834e0f3c0998c14834f192c32683cf033b04cc60b4195830e008c0878e5b03235084566418d8a5a035606a8c05180e030c3268bfc830f08d45148a21030b193c3ec41838682154a0c0c5f70fb6441a0bec2c7044646aa033d0f7009a019a0bdc13d0e4d02a6054851282f30dcc9f641758dfe4fd20b6c4e10789058e0188b9082af1b7c75641558ed23c220a9c7412361051e348902c8287549c2a3413b8aaa39ca09bd41f0e76361a092c13d1f85046e09d811982322df435c93e08233046c5bd92190231046e09b8b79024a494409b8b79024a046c45c8142824b2dfc09280c282872e04a0285f882831bec96f411b823604ee5bf812501862de409bc6bd27c104ae1b8926482332dfc09280c302322de2092d3e109e64c0208dc11b24a204945bd85fd27c229643b9836901d604c42348888824b2e049f0930324ca0c1c1b88b792a0221ba08dd3e102361af45bc411b968a21d408d8125164a04ac21e93d1003104ae3b185eb0d9a1b4c36a85ed16f61c3c3968f37272a2d8c00c80710bde04cc9d2880710a20c5c953851a824b0d0c9d1920f003228645bd411b8c0e1abc314921916f5046605593e0820f0f7c90a41018de6497a07bd38106fa0cfc18d83a307420b0c3b480e503d6472410e40f5807e4aaa024c3e7215a12f48f980490806137ca1d889081d72cd41b68a7e81af04f401180d501ae1f6206fc9bd15e2044c57f40d7822608d206ac13d180d031606283750ad215da068c3750aed03162b48510815b502c9f2409f8ad615a404f80a5815a26ba04fc56b001a027c8958070813f027c09e90990ad6030c4d4409f8aaa15ac04f80ad1345027e3b3809f014a15ac4d4910922c502ce1b489b0816317dc32240a58ad60292056c36d00e100362b1856b001a528a052c0710ad6158ca50400d8aaa15a42b58537001a029484c80ad113e21c40388365135248bc03a89e2815b1cac944817c814b08ec968856b00e2027c1b5836513764aac4f0400da13200342b58071014a289c1b2807513cd029684c80b1015a17f42b185550ad614dc3508715014a02cc31f40bd84da030a059c25900e21bf439288a710d2) (ReplayFast.packedGroup 6 0x12c09e8085003e16ac0158053003a02fc15980cd015a02e2066c085011238748798e08817f02140438e1921e6380a056c02b08c2026c04e82950cc638141488441029a0be2029c04b0112021c6eb8ddf0566198c05c846108010076097815f1c5a38840f580e51a8243840e1821d003a38d4195846d06720b8419b402b809604f40418dae803f525c00f917f009604f404492af1d09007e35780850112020c0438e1d1c3236343318e231c3645fc35a89311c3d003644f806f00960034029804d06f602e2006c8710c0e003419f802b0192007a015c1270037001400d401f803e198c0258085010600ac07d8d8d0566084405c905d05223612015c6af010a020c8bf802b1b1a388c4988e1b0d6a387a015d1cb21c20e8200fc0850106021c8c08d9d1c3245c4108802a801b012c09e801f001a17ac306823b01720cfc04280890106021c70e8da91cba03ec0158079239605fa00fc0850112021c00f83411c3a3974149821122e1003602580850112020c0568907245e08ec05c833f1c3a36a407d930b005601e40ae800c815b1c740568341024e1bd46a240ad8e3a02140448d011c3a51440ab84d9259902a60258075122a0d94488406f84ae24cc1b280c912c1014623091608097012c6b880508097012c037805122ee4e5405480bf015a15a446740ad817e03341b29177011215a42ae895f12d208c4056894a819b45dc2b48924817f45dc29b9139017e01c408888e8817f0224042857b10c2212c8bb8537227247b408a88c4815324b41b688fa80df012c4c6898302320d9407591770a6e08c44a8811900de25dc2ab834d00322344089913880df45dc29b808510a615c4468404b80a2012c8bb806f0ae22312037c36d22ee15c4038404ba6ba08c48bb806f0096157405488e911f23c3447540a9810a020c101811103b61f2c425917b06da24a2025c04b023101be3b1806f25c649b2037c92506da23d2030c089010636c46cd405d86ce2442028c90f06da24fa025c36d11fd011e03a8a36805f030c14f80c9146d00b66458c7f0d6a3242009c767002646dc88d838106fe463a009d3f30ce20574009802f0ece00b4973402f870a4c7a016c1f112dd004e0ae802d09aa1d9c63091b7234e054c2118f731dd6109c00980a90c32049c3c08dd91bae000c6f182a5137100b69078713234e49448bb8767035e109c36586c521020c6c7058060804f001437a802d004e0fbc01792cb00a200a40818be6805f009c1f7802d000a024c02380c3005e50bc09180fd01f6450c2bb402f8126001402380c3004e0fbc1ee858f00ba012c01781c70aed01763a08005215a05ca025c0270a12163c2c987410096024c0028047018642b42bb8297021617ec7d580bf2725012e0238093000a030c0684047804e0fb40168555008e163c8af8dd1038a03f48a190c0808f011c5e9802707de0f740168555215a001426e804b052e507449586eb0dc60e041b0946d2829012e01383ed2181011e01383ed06ea4302013c1a30aaa45dc941804700a600b47778005024603ec01384cd0972132c0e0804a804f15540d18005004e0dd48bb804b8aee00f606190c0804f009c2aa91770346011c11d9283021a0014016813b007a0c2c9a4836d0daa1b445378a73033a3ada01ec027250600b42aa804700a6048c07c81a306f245dc11d810d000a04ec348916b25b242b437a80710046012c88a903f01be01a4772806f21061e746d3803c809709dc025843301da034a013c6910aaa45dc941802d008e014c09180f9034608ec002813b215a017413b804b086603b4013836d00e2008c0694027900622a43ff8875004e030c3ec922f15ad01763489283005a007c96c873b000a04ec06f8f6a807b00f402e836d2692299a02ec0710236058c2a58e8680974e3c2174047a15a15548bb92ab064d00f602e8a90805b00f494190ad248a00b433784ff2812102496c87410d22011c3318f470bf611cc0254047a15a00f4922802d019a455c96c402d805a011a066c03d09fe0d2401e928325b219bc0b684090e761a442aa90ad26c5011e33b8605019900f637a803d15da03fa01ec03d215a001439d8677224e38dc0f7865d042a22241488047073100f60789429007a03fe33b83dd09ba35cc37a942f1dce047c2e5802f0cee0f7485686f5052a2c6c07182370e361f6a078c67707ba13746b990ad1c6e00f4a17811f1e8e0b0c114802e819b0a54071403d8e764c12002c00505fa0bfc01e80cd01e200bc1dd8f15024503c600282fd05fe033401783dd019a001417e82ff0dd6502401740cda15a00f402a80cd000a0bec01e8053064d00f600282fb007a1374202928300ae02e409b857681c719a47e2866c807b001417f82fd005e0f749414005800a15548a784dd0e3e1bd401e83ef0d81001638f92230c0a180c00284dd0dea36e4071400589ba054400285550a161cec7dd871f0712051a071c67706f237b48678122819b4f3c2ab873b068d016620c842512e500f602c803d0842109407f8005094e07dc38f80f1067e033473a81c2819b07dc2d6858701c64744065403d80b20014253871f02a207dc00e802912e600f420a84190a563fa42c380cd070a032c4b380e301e31844379945681c700a481c8d5f0d06026c94f40cd82a20bfca664059800a129c0fb86f523de15548af85610afe)) (q (ReplayFast.packedGroup 6 0x440206ac1190e7e1bcc39b86f10dea1cf46768c4f1a120b3401c82811a0e089c35991031bfa1e1414f882309ce54740338cff0836341427b80d517fe302ca7c80c282331cdc995411199fa11c46344051807200dc6614045808a0142087cbf3175d042e0ae873f0e6e1cf462e8cb718e6341c44d819703aa209a083cc5d23be31ca082c2411315040e41680e28203310c0b28c7681ff0dac58740fb822216ca060c07106da2682059c25325a102ae37186e7126e1d3c891403d805615dc1ba8510805700f435e802a810f4a2ca06402b946e00f401580ab11cd00f601e83751e4a06b2015c087005600f6792803c810f3c94061802b06ea2baa015c02b010e0d24a57405b8692478c040928a80574b4412880b30056016c92085af2176069a02dc0b300b603043cf405b816600ac02d859f0eba1af44da8997146e49041b7836b0b5e0e0c1b18a51034e4a2445383a710d24ab2015c59f0e4600aa02dc6f30eba016a059d2d101f6163c379875d01660e0c3a1861324b103ee96880b30b1e1bcc3ae83830e86184c87e91f922d502ce2c78101146d00be48481bb06b90016017800502f61bec37e80b306ca52740648bc4816705ec01780050df61bf4a4e8b66805f05ec09e8fc30dfa0cec002c0b3005e169409e8fc3000a4f12017c0b3000a04f47e18f2501f600bc07e85f527822b7a017c0fb1e4a02cc002813d0e563f0c2a580ff214e26fc0178a2681ff4df407dcf250166001426e86f5027a1cac0bd86fb0dee3f0c58b8c2b005e152c6198a2d25a23bfc1168656816703ec1a080b3027a1cac0bd86fb1f863c940a5925481f702cc09e872b1f861c8c792823c81673e7409e8fc302f61bec2d2872b181202cc86980fa816704f47e185a50e5602cc2a48369154503f6613802f161903ee5e085490b550036006848081e3003431b40ef801a3722072c00d1fd9038e00687a481bf00347c740d3801a0baa053c0a71a0903462508753027103366e181a1014902fea5a87d880a7014c6bd40b18aca45da056c11323ad02ae379875d213219cc2fb874320d217542cc40a981520aa41568ce0815332ec1528cbc814f0524640408d8e6e0e9a044c1ed1281021683f91a48107061c0778323028619243ec406f940604f43c0406180c239b435b8e8a80c31ac43598e66802b01848bc806f0ec60e8c443801480df1d8c1d491770336018692e920f0ec638e47b582630501017616e88cd22a1016e2c8904c80972fac60c403f878e4f22015c5af048d007e04f81be803b2d34530808d15e1006698e88c2801b0064006804b003a030c03a81250f5225941b28942803b006400f800d009601bc03040198032007200fc01f0033012c006803f02f6030c01580850e521c9c32689070032261402d834901023e744c3911d0a8a25ec4b681352411016e4aa804b11aa3aec7518549130e25ec951896c80330034025803f0e4e193448387290ce61bcc2fe853709f6006438d841103650066025803f001a1c9c84c864d120e05ec39480c300b602ac00c836b122d006601f800d00961ca40bd8ea30a7e14ec46781f90031016e02585fd25ae24cc9db805d0de6426402d8107124224944a4853b125100fe02586ff0df21bec483803f123e52744a1403f80961bec48386f90dfa1bfc1b2803f129e25744a283830d424b4a01fc36500961bec48386f9019252744b2402b809600fc061802b0106263c339804b007e00ac04189590dfe030c4c786f3001a46bc4c48ebb0e52236c2a284c512e1020e025800d010605044834083809602a49ae803f0186003405685af09ca1c6c05880ab25a217d41298e7707c621541388089010611340538da88163012c4aa89910dfe0bc439485370bfa47c49b893f1025e1a1412c8808815b012c01f80c3001a02b44bd8ea310c623540fc8986815b4d7497192d104a602ac04280832682041c27d88fd037a0d840538d911b1e198c6c986b31b1502a69ae804b007e030c015800d12664b5c48f86f3235e046c75d8071069252bc4a180a9120e4b441258253015a218c49440ada5ae17d430a86f307be2522054c04b0e4625e40b140878d7a28da02ed2d104a2017201fc00d009604f4092808712861c9c37d890721a600fa043c04b027a0034a4e87270df6241a01fc36512c900aea18800d009600fc09e81250152021c01592d08153012c017833f292e318448d40879e4a264201fc00d0096030c01f806192aa4fcc26a8987249e3aec46a403f8d7a00fa015c0850112020c3798d7d0cf24dfc6d98daf1b221a3c2c09072801b003400f802b26ba01d40254053a49217dc0588bf90b31007e9ae801f003a1af4a18803f8bee1bcc33c87670e860214041808706aa00fc9ba805301c616046c44053807e198c82f403f86aa4b442fb86791dd2199c4838dd300c253ec6dd401fa35a007649d836d12150036006801d003e0dd49ae401f8096030c00f802b92060db4499401f8096030c00e829f12321abc44e8ea5003e1a1401f891f128605e4490802b060e4aaca6d81070d5900fe00f85f70096030c00e829f12321abc9af802b26be0c1c9558131007e407c90a402b852e0c1c0c0401f803a227c406801f010a021c48f8943204a0d4c490401f86ca0db481288ee803b0074488836d11c500761b592d4801b012c037802f01920cfc03780a9001a) (q (ReplayFast.packedGroup 6 0x33c07286b31a62198c02840e58de61bc461a8331027a3a6c67340cf8c3e251c32886b31a61013e01c80551996006400e8d150c12354c63880e7009e09f416d8051a006339a027c73711861c441d3401d80aa006401c841500ee03b400e8ccb18b633dc68e803722021e14411804f1a4a0ec473091870c3e230c698909500a1013e67b8ccb0de61bd439e83b51a1a117496e82c318e200ce05c8110803b007420a80551a1500760279033003a041c01c8019082a01dc07680cf01ca042c6628c6300660412085c0cf0e7a0b0c37986f5207240cc07686f1006e041463582ad2a1a02e42da8c86820b1bcc3788e610eee187c441826f0a7a472411a40e5807201dc0768cf1197a00dc3bb910d0a2e187c64c855904dd013e00e81070072006420a807701da015437986f10dea114425e847126d6033c0ee804f19e232f401b8777221a14546088649021d013e067804f198a318c244803301ca398416682cb0c3e333c84a8cc0809f00dc88087850f0e205c3c9929118d612241d8843a803b041c01c801d08a211742388cc719e60494636401d882a015468586f30dea40e40838039082a1bc439e82c32a1a02e4085804f197a319c63f93a1003a04142da404fa31a00e405c873d058601dc36d86f10dea04ec631804f024647249218e9a8277006401c80b900ee015437886f52742007414181112a2e31e4442814902de045465585391839044637986db0de21bd480182ad0b6a2c3c9218c7c82171cf416186f10dea331c6798c6d19120ab42da41078072041c62b8d0d08ba042a076c2e301d9041e02a84151a16041c01c810b988e313462082ad0e7a0b0c37986f520721bc4a8680b90b6a310a083c41518aa0ec42448039188e3134228847118824a4411087908203182465540f3988e182462940a98152319c63182a118c903b636e873d01e5015620d80770072175c02a80ed050503ce16d866881db1b6c36e863d0e7a03b418e889481db1b6c36e86e10e6e1cf43aa80ed0cd2199c75c92af06b903b636e873d058624c4333405580ee0b8c02a40c780720d241414077807209f202ac039003203cc2eb86f30de21bd40fe82e501a21a6c480855f0a4601bc05c812718ea040405240198072006402a841b0842010c68b8c5d19f2347c8808785104601dc28a92c92152187c24690951a6501de02a8c5d007233e466680d90836347c00c86f10dea175c7b685731a66427c66e82e111861c44073810b055a31ca02acd2f18ba006401c805519f2333406c803700e61e143c38f670f26443c66e813905c2333467c873d045e1c4407680e7196e0b0c63991832076072c65440558072015420a804318ba33e406c80730f0e1dd43c287e70c3e00646668cf912ce09f474d8af919d2087c150807680ab317401c873f0e6e1cf467c8ccd085e347c06c8037018e14540a48777104e349c02a8110818f00e430f8019085e333467c873d12ce09f474d8af905c20af4674802920664dac7d882a12ac211440f780c7020d01a60c780688273400c674412585824a42091cc412006319206accef19e232f42b38cd0819f03640678c6680ef090c0be401980320232028cccb18b6343c68e8cb501b20b2c0f1807301ca1e3424684890fee34c469292c70cc6339a021c05118a6010c62340198e6e1774982801880731bcc36e86db0de21cf406a803900ae105408882710c8601dc3ec8085071a19b4148909501e71cdc935408599ae546203bc0d5007209c436d86dd00ae1054321811100561b7439e862b0ccd00e609280d50072021403b823b0de61bc437a833f024609c40ca80f30fb2049c09bcc870c4a31ea079c8830de61bc4011819500562ea48eb408580ee00e406a86f30dea106c62d8cf71a2a0364881878d0fee03cc6468271010a336c14f82c905cd03ce37986f10dea01ba03bc03901aa1bcc37886f50a6e10bc03b808900de310a044c6f5024d01de06086f30dea05a40448271234a021407c829f1932325c1648076811303040b8816f02d21bc437a8c8518ea31dc138839b18f602242ee8246811307b407986f30dc21bc437a84110106008c44187d9097a188c5ed8c9106ca0f2c044812d86b62f22079c13d184610440ac40c18de61bc437a8187014a10443358bea80ef03043f98f9f00ee440c0b48c9c81830364173403981aa1cfc37987370dea1cf40798b9718ba33e401c80d90182209c1388cdd059244043c687f706923dbc04240c1818204961a480d4818303cc20d8d2f18ba05bc5cb84f70dea0302079c0d50e7e1cdc39e8c5d085e345c01c8125104e03cc652818b04e233e406c8d1f0de61b7436d86f10dea190c66e909f1a6604b4674906f026b0c343c0412d892a1bc45f48089005632dc0b580a4824b1bd40cb812681e7347c09180f304e23372079c16119f203648c887850f5e03cc27c90e71a66425468841238dba1b6ca0341118de61bd41da845d07f1035606a86f30e7a313c67e80570502089c6838d5f082a33fc21081110c3e18844418d091ba604f40918d0d0cc60afa091cd05189e33b406c86dd0de21bd439e8d010cda0acc63480330eee145c29e8c9b014a0224043411199fa105467f8ced01b21cfc37987370dea1cf40889515076a3404276935b00ce20b49a6878f02ba01da088cced01b233f422e811123ce340208fc2c92aea) (ReplayFast.packedGroup 6 0xb2c17687f31f3e01cc01cc0350071013e37982c905da1fcc7cf906d00e600d40448c7919061a2c1888fcf18e90136a1b873f0e6e1cf417787f31f3e01cc01a80390e5e02246418311104e31d409b852f1cf100e637a812718f500de00c8029286e003c0048001059200dc0ae9086806f1bc40b1873f0e6e1cf40448067006a0dac93c4029989e0d2401c86f100861bcc014819518b900a601b8043297e00ac014853700121bcc36e86db0c7e317434287830cd630da014c029003210ca021c00926ad00de0078019006e316201cc089188500a600c8c59001e00a401bc6b718b900a6007802900ae00dc620803900123124164801918b2038437986f505d21fc43c98043049201342288455207224d462b404d8e7a00dc00c8c59001e03840148c4100ae00e40048c4905920ba43f887930ff2211402182bf11be3e242418c5f0cc6315a021c6f102c61bcc37a8dcf08a20db404a40398de60a7c1528377189500de62e8037003231646868c57090600a4007800918920b2407086f30dea1adc46f82e908a21fcca8a8f8d07663154312935a806f00a402b800f0de60a7c1bb82a3189500a6004827c801f003c37a8029024d003e0078029869233b2007cc7f0de61bc437a806f19f100260048019001e33d40148039006e0a840268ce4806f006400486f30de2003c695802904e21bd439e804f057a3a6c1a280d70067049c64540298032340c007c0330012003c02180370052013619f8e9a80530a7c054805500520d2437986f10dea061c0ca8c791f6601340948cab01f2059464a402980ee1bcc37880230dea090461a86b700520d1406b8050805301dc37886f30046090461a86b70d6233ec171826f00520d2437986f10dea0654a098c7e80ab33e466682a119d100de021800f003200cca1b80090e7a0cfc74d82bd009e33e4666803719d1014637a8bbf18fd013e37986f100ee2c3a021c00f050500de83682c70f1a1fdc4fb400f8066002400c8271006e33b41388d0700ee09a411394370d6e010c792829f0dba1cf400782b318d24c246a440438de21bcc61a873f0dea1cf46af92eb19fa11fc5f2403784e2089c00487371ed500ce0198271189d00ce0048c5d00ee1bc43798c4d0032316435b8c35132a008c070873d0506311c079943f04820b0c15e8d0d1d36315c4b383210906314462282cb03d2034a004c00918ba006402780330012187c39e8d2b006e34cc31c8d1f085a341c1388042809f00cc0048019009e014431c8d2b1a6600de01b8ccd04e2341a01bc0370d6a0b341558dfc80a3006402782670066002430f86f31a3e4e742168d5f199a00dc880878510464d6c69386630271013e0048c5c80870b0c6668d0d006e4404693901d1f0d00ce0048cf8803b07a406f4009803a00241388cec803b00740048c4d003233d430f8cbd2ace1e34136885b009d00760048c4d003233d406d861f0d6233ec31c8cf1085a121400e8271221632f4ab380370f0e44343c9877519e6343463386630152403200ecced0013187c00c801d00121acc35b8d2d0c72340c00c8d1b085a50dc379873d04e200e401b906d221a1e1c6918793076a343463782c32522114436480328013007430f801904da010c166805104e2013ca1b861f10fa2204411878f00e641b40048039199e224c31c8cc480a3010c166861f003a00641368d0300a2342443e88810c72208c3c78cff2aca002444940438c3e007400c826d0085014630f804e808750dc021804f8caa030c328404390fe3fba01cccc904e2340a00ec26d0de2006462c86b702c6038430f82590de6007401c802b175a030c3288ba310fe1ca43f9889d100a22bc189403998b6006462c86b70de61bc439e8655186a21f44118c4f04e2311c079943f082e0b0c62a8d0d26b6315a00ec0190e7e1cdc37886f50a6e10c49ff840f15f630446d18f0304d6032a00cc6f30de21bd401c801900aa00742178043189a316c079827d009e251c2088c5f0d664a4c61a404f8072006402a801d0086316c62680f304fa1bcc37886f500ee30d43598c5f05c60ac487f80c70105010e02a8019003a10bc01c86f30de21bd40218cf7197a33bc304828304fa013c03b8c3500a202f41a48082817b1bc403b87d90de6169461c8fa70d0e33ea028c88309ee31fc24886f51f5e104a027c42f0de61b7437886f50e7a251c205841104d6043c45e84bd0cce16845614043807209f40278039003a010c06c801900e61e3442d8055085e1bcc37886f500a2187c4a38411017a1acc6678d190c12194c08784bd017102f630f8655017a1942028c039003a010c06c801900e61e343fb8f97003201dc37886f3009e007401c86f500a2030416d8e9b2392020c99c8afa81831bc43798c350dba1bd439e82bd163250fc0548cc317ca118433640778dba1cf4015813d0efe2252028c01900721bc437980230e7a03040288ccf06da0b8c158807700560af407f40c18c920612028c0190de21bcc011836500a101de37886f31d3604f40c84051803200e437886f30506013c00e804301b201cc3c287e700aa10bc24886e10dea05f402882db1d3604f418e91c906422f2404180c106ba13240b481711d62324a028c6f30dc21bc467582e3056200ac3a9812c809f00e400e804301b20064039878d10b61fdc02a8ccb1a2a18240278d2500ee)))) (q (q (ReplayFast.packedGroup 6 0x439b873d0d86002400080070de61b7436d86f10dea002c69780812576341464682750c7e0652005c007001e09dc005400f8002001c20f939d03121cfc37987370de21bd439e8d07032a4aec033400b800e107c2128001001e002c699400f8002001c20f939d084a109c0c486f30de21bd40ca8275257602140168c7918623212005c0071a3e345c66682750ace3372004c0010e6e1cf43618009194633dc0008d31000e1bcc36d86f10dbe34bc359800b1a3a14d49ce86210fb20204099929a801700240058cb503e2001c07486f11a5e01b43798419093a1074065800d110602040ca81871a0a05dc13b87bd0f82005c1ce91f4801b000436e86db2901002e00080091a6233dc69786b31946017c166800701ba07840058419083a3454694848701de11640068c70801734bc67b80011a621bc468e939d091a188470387d900ee336a004c001000e1bcc39b86f10e7a0024361939d084e1094007800b0b8e156c2ed801d030e00cc01486b30032009465740298de61bc464c8cf10266008e31087d8803300cc00380191936327c6508275015e325a00cc6f10de6061c0ca813300321f643108d12803b00046998ca519f234ac68f8cb700be07841668e5f01c2121442280e280170024000939d000e1cf439b86c3084e003c21286f10dea15cc28a800b03fe03a42db80231a66329467c8d2b1a3e345c683805f059a03842428f4507363e3400e8d1080471bc437a800700da1bcc37081951106008c0c38c3902ee1ef43dd87c1073a3a94454886d06ca0dac3a58ac90b9a2c3c1b8893701d5002e000939d0e7a1cdc36186f30de21bd40058195006600a40938c84806700040038cfb1a5a329c6848cb91a42038424281e104ea381c66f4029800e00a4676827504ee0352014c6f10de6061c0ca82cd0d66009406e8019193e18840788201185100960038cb3196232b424283ad0c4209dc080955480330b3437a80dd03c203c40938c86801700046998ca519f234ac68f8d17196e0b34243805f01c23d140f081028013107c0034001800e000413b800b00121bc437a800f1405005e39b873d0d961bcc3788cf7199634a468a86b70c1230d2005c0010016005c0448007000209d4004873f0dba1b6c39b86f10e7a209c6468427083e109495e81370fb1005e003819f002d002e00780890e7a002c161800f00120004003873f0de61b7439b86f10dea209c00c89b9132609d497993f1161d002e3788009001e029429b8001000e1bcc36e86f50e7a09d4012800b005200cc0448c7918fe182460081430a7a4bcc0258c350b4a4fc435b81b117ea322c15e80448067001c29b80010e7e1cdc37a873d104e01a495d8cb702ce3292012c0070a6e000439f86db0e6e1bc437a873d08460094413806922b24aec02c83968053001c29b80010dea321403492bb195e059c64e4025800e000413a853700121cfc37986dd0db61cdc37886f50e7a108c20c86cb0c86020c3ec85e900d204da00ccc7918fe0ab400140098002001c00c819901d21a140f880250f06002485740258e7a0004003801904ee03a40f88edd057a066437a802b0de60094601866b00aa00ac4df85491601009639e8001000e006413b80e903e23b7415e802b0de6009467b8ccb19ce0a84588866b1a5d009639e8001000e006413b80e903e23b7415e84a103fe00ac37986dd0de2176c8e980cb01fa0b8c21393af24e24fc461c4019800e01fc460808c802f064c6464001800e1bc437a8ced0002341c00b8427083e10946818cff19fa038435b80810ae614547a2882b1f1a1fdc41f88dd08a2116463492e9053e0bba00bc0070102341468380070de61b6c37886f50dbe091c28a80a722b203e429a91f1083a52ec041400f8102001a000cd0719da046468180e1298e171c00386f30de21adc007841f084a33fc67e8485015e12b4000883f04e63e3465f82d70c12187c03b8c34801f0464003873f0e6e00942f440098cc2308a003c009000e1cdc39e94bb299e124c00786c28013002400387370e7a1b2c36184cb056e001c39e87370d963b0400387370e7a1b2c265865f0013001c36d87370e7a006400487550d3e005a004c019000e002426384930e6e51341d34019800e002426387370e7a03443614017a0920e9a007c2e522590026a5d80078086001c00c8029286e003c0048017006600d4039878d0fee00dc35b8cb719ba05ac1648bb900e100de37986f10dea01bc6954033800e006400786f500661cfc39b86f50e7a1adc01b401780321bd400b80330072006400b86f30de2065469540398032002400b8cd90052003c30f808919161bcc37886f5006a04d408f4017801e001c35a86b7003200a4a1b80090e7e1cdc37a873d19ba34cc00b878500e600d401bc127104d005e40b8f6705921cfc39b873d03e212840448827006e0c34809825b19d2005c16f86631192349c9928c72806f1bcc37886f50f01001e01b8af5006e1bc40b18019005250dc00780090de61cdc37a803905920cfc1a483a705da0e4c1b887f305e23e7c7d1906d00e6001c01a90d926921c243fd8805062a3f840938c76807350dc66c86dd0e6e0d241d3803900e61e343c787f7108a0bb480b80b519be12b44608753212a171c9f891a0806f00640149437001e002437986f1006e0cfc1a4839b0726013414f804f19aa) (ReplayFast.packedGroup 6 0x24001801723ae540486040138ed2004c00bc00300024dba009c0010022004c2a489a88027004c37c8001002223cc004800323ae08ec00680b880270004001802b2661004600486bd0026000c015800106da2b3c37c8f9d26961514394889f113a1ff4402802b00060db400480011f3a4d2c1a490c1159e19dc0208297255629bc11d808118c24cd49a48045021a001c04c865d074206848a58371025e0042009c00300020db454d86bd00130024009800306da28ea009c36b000500260048545002600ac57b4009802e1bfc001872900124b4411d91d7021a02b44cb889f10923bac1e38efb254a001c33992d104a6092c51b81a7028a238200bc00904ae488400140138012095c968823b00261be4920800323ca4b444cb83490035004e01593c48023000c015817500590026001800114850016040856f2299000e000800515d600040028a5b16ae011c37c802b0cee000c00880410011004600b8f9d000e4c8c031400980022c9c018811b008a15140038f270022227c2fe8109106e43040988b4724222222001c001000a2d5c02380031e4e15149f9811a8007000400284d50012227c453884910d20074a1893f3099a493c08d91fd024e08340014009800a000439040058d7a011c9208673001210fc00b80b91dd60f1c1ef800527320c947934009a482011c08d85451e4e22943be8a37001241ac33985f701663f6477593b700260f1c1ef9391125e00e40d340098bee19cc3b3905f09f600246be8693060600bc232404780564f1401580010d7a2e22022c6f90a8a3c9c44e8ea50d12229c434889f10be21240008fd721aa4a949728bbc80830324860400396ae2d1c52d807111e64a545e38459000500fe0008f311e022a2c2528aca805b000427e8ba4804704c414b8032803715bc10c808104a607e46d5808680271934343862f27b90046000872302c62e0c6c08f3d02562cda002c2190ade016a000c001017208ec061813d000a227c438917d0022011c303833f00ea006c2a9801300910046061803f005a001444f813d000201d40088a7706da2cb2008c075008e19dc43886cf1f3203ac11d8011004500fe0168005113e21c409e8001007e028c7cc403f80020d941b48a50805b01d497f401d867e3182009d17d2425000600980c3000a227c424800b003a00040868bef005a001c03a93031fae4bf2016c047000204fc04c8447008a13aca564001803a00ac06180470d0600fc04e8041009608ec03a804d0b22111c02284eb1eae444400090f3060a0d0495f8081005a496a026c0c3003a012c03a80130016001444f8849000e2fbc3bd836525fa0c245e191ea809701d40618005113e04f4009861b06ca010400e800b00563da47c893430306484a020c047007e026c00e80c30d0612fc89e821108c900fe00e80c3000a227c09e804700821cec34182c304220afc11d8291007e4bd2020c00b003a2fbc06183410056004c03a85531eca1dec60f81ff06ca4c0c6bc93bb1769007600580470082004c025836500ea0072025c01300960db4015934a8097004c0618005113e04f430d823b06ca011c025836d01ee29e2025c0c3000a227c453886910924c847eb8545078e4574003401d803a16aa022c2950c8d004e0618047027a004c01880450ed20cfc015807505ee4d0c3f08371074201242fe8d69034a07b40eb404996720da452e4045818604f40158fbb06e20df494282f680271a0c19f87672236004c1c3838500ca12d44fd84652279010e26b92db1f8222d40d5885f2856183a020c6830b2a008a000c001036d00ee00080b6807300044a44037800241ca01ac001077d00ce0008588805b00041cf402980021802011c001222d007e00086ee803b3e4c53c8113149d002e9e8803b003a007c061800b2181007e2bb800b80460f9c00f80290ac614b400591f306324be427180788053008c85685bb003f00ac0118029013e0294035801f261e1442014c3e70b2e00a40628512805305740118511022e3bbc97b40258ede2e1a011cfeb07ce023a00ed0ad00f6165c1f3867501020d142b58ff70cde04841f0850b003a099411c8f8b1b7e224423e897d0882413c02e8668803b0f9c03f84c10865006604c80f4802f00048d740158d0a1a1c05f400d800201f2005c0490a5900263b38052800f00341b68a3f000e1af45b74007801a0db40038b7522ee4e542b4856d0aba01c45a9811b01f62d82003c60700160024003400d801a2aec007c34b00290036006800b000e28fc06180411569003600580c9000d002e1b293448013002403a8ab480130db403a8b6e800f29f41b68b3280031b7c39e86f50de21cdc36d873f000e000400485370102002c20e939d001e001c0058001083a4e7439e87370d86020400486f10dea2bec4ff808504ea342467686b31a0d002e00380810dea049c003808100021bc437a87370e7a1b1c00480170a2a2bec0168537048e1cfc6d1807f00161bcc214849d019600340ca8d3319f21ad46954017800e002c004853700021cfc39b873d0292029c6488c85005a09dc13a8c7918f644c4413400b800e000420c939d001214dc39f86db0e6e1bc437a873d0dbe0204005800f8a2a14d40a492bb1922321c4138c230045002e0038081000210649ce873d0e6e1b0c21180090de21bd457d89ff010a09d40308d068013)) (q (ReplayFast.packedGroup 5 0x5a003c04d0032012c01780c906da002401e80130e0a00ac0028297002a00e400f8f470c4e17f4351808b000e04c41b88909086a008c8c5883908b6009a00ac03d06da00bc015867700260a5c00a80c900121c147a392ab000e08ec1b8920a803703ac252801a8057009401840298102007404f90a48043007403d4007852e0d6c180830329161d9424d835f0052001c01a8021013a0be2010c0a1004243b2003c29706b60c0c3b2835f0cee4ca400385fa80530a5c1ad830306be1d9405d8097265200cc47e40278082045401f401d8126009a006c0291add00167ce8d71009200646b8800d00ae35c40288045067e012402982f1000a1da45e9803b005617541d3837100b21fec400801d100a21342d28f1900aa011a02cd3492a02012a00ec7fb10023a9442680551e42007202ac4d3040a1af4000402f86d60db4017405386da0022006c769001a01266b8804c808b35c402687690752175401d4005808a04346b880050091008e00988bb0e92008c025404581622f4c02640318062058a013c02700990096012804c806f0db4009403186da00c2003c447000d00d60dd800680671134003402d8b1e001a015c58d000d006600c804a80471a143134019803200940b140198cee0a5c1ba8017002a03240168705003e17f40988435003222d43a3401fa55608ec14b8d4b0002013c0e692648033217c00c80071d32011401390d50055006604c92ab052e008c01993b500321bac02a85ca8033008c3578677006603249da84df0b1e006414b9123026230b422690671e8e19744b188fd017630ec07390f7006e0d8400f8035037a056c40a8052804702ac02c81310046113408e403380b219dc3578019052e448c098844d2a2a17ec7a380971876039c87b88fd006618d42164059852e1bac3018361037a093a00fc4e50e36007a02bc36d007d01560de8360804b009414b804a804b053c3b3867d20b617ea000c00100490056000801480a70004066405180020292027c0010fb101360008510809700042bb40498002280a023c00117e101160008b6a808300045e8403f80022a4201cc001158900c60008ad6805f0004524402d80022ca2015c00116b900760008c0c803700045d9401780022e52009c00115b500460008aae80130004539400389be001a000c0012132000a000c009000600049e18767002219f414b937a800300440018bd3002200ac0018013004e0004001800b01720924013802b220a16ea000c003001600045ce8c0f0e52229c4348abf012200fc8d9401381920022008c00115d5002651b86bd00024302001c0090d7a0004008801313fa00ac89086f911e6) (q (ReplayFast.packedGroup 2 0x9400085fd0c4e4aac14b8c2d02621a14018836d00720044009803f094a010c3ab802d000600cc2a093b320ce01441a482150051002600380010012000c016800d0042001a004c007003a50d2000c005004a002400390990002002c0278031009a00641b280150036223200ac04d0062007c004c03d006e) (ReplayFast.packedGroup 0 0x7803d000a012c003800b009a0064003801d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33881 : (runProg 6 (evenMask 217) (s33881,get4 s33881 0) p33881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h78 h84 h88 h90 h96 h100 h111 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u47 := (R u111 Z2401 111)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33881 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3569,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z765,Z4865,Z765,Z765⟩,⟨(R Z1789 u36 36),Z5777,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2548 121),Z7220,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3799,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),(R Z4973 u78 78),(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨Z1977,(R Z6130 u28 28),Z1977,Z1977⟩,⟨(R u126 Z2816 126),(R Z7753 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4098 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),Z5276,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2166,(R Z6546 u28 28),Z2166,Z2166⟩,(R u57 Z3029 57)⟩,⟨⟨Z577,Z4614,Z577,Z577⟩,⟨(R u96 Z1582 96),(R Z5402 u90 90),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2330,Z6896,Z2330,Z2330⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3641,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z814 1),Z4889,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1855 100),Z5814,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2619,(R (R Z7360 u28 28) u116 116),Z2619,Z2619⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z3860,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨Z1077,(R Z5019 u78 78),Z1077,Z1077⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6214,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,(R u117 Z2862 117)⟩,⟨⟨Z481,(R Z4259 u90 90),Z481,Z481⟩,⟨Z1375,(R Z5317 u90 90),Z1375,Z1375⟩,⟨(R u111 Z2221 111),Z6650,(R u111 Z2221 111),(R u111 Z2221 111)⟩,Z3069⟩,⟨⟨Z593,(R Z4741 u78 78),Z593,Z593⟩,⟨(R u96 (R (R Z1653 u88 88) u94 94) 96),Z5494,(R u96 (R (R Z1653 u88 88) u94 94) 96),(R u96 (R (R Z1653 u88 88) u94 94) 96)⟩,⟨(R u111 Z2431 111),(R Z6980 u116 116),(R u111 Z2431 111),(R u111 Z2431 111)⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3692,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z882,(R Z4930 u78 78),Z882,Z882⟩,⟨(R u117 Z1900 117),Z5954,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2662 u116 116),(R Z7562 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),Z3943,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1127 u94 94),(R Z5037 u78 78),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u100 Z2069 100),Z6366,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R Z2925 u116 116)⟩,⟨⟨Z519,(R Z4310 u90 90),Z519,Z519⟩,⟨(R u96 Z1426 96),(R Z5364 u90 90),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2249,Z6744,Z2249,Z2249⟩,(R u126 Z3207 126)⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R Z4784 u90 90),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨(R u65 Z1703 65),Z5550,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u111 Z2451 111),Z7064,(R u111 Z2451 111),(R u111 Z2451 111)⟩,Z3439⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3737,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,(R (R Z4950 u78 78) u90 90),Z943,Z943⟩,⟨Z1954,Z6030,Z1954,Z1954⟩,⟨(R u117 Z2758 117),(R Z7648 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4054 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),(R Z5197 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),(R Z6450 u88 88),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2953 121)⟩,⟨⟨Z548,Z4399,Z548,Z548⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5382 u90 90),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2278,(R Z6835 u88 88),Z2278,Z2278⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z710 7),Z4820,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1743,Z5744,Z1743,Z1743⟩,⟨Z2493,(R Z7132 u28 28),Z2493,Z2493⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3575,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z780,Z4869,Z780,Z780⟩,⟨(R u100 Z1793 100),Z5782,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2576,(R Z7251 u28 28),Z2576,Z2576⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3824,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1046 u53 53),(R Z4978 u78 78),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1990 7),Z6146,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2833,(R (R Z7761 u28 28) u116 116),Z2833,Z2833⟩⟩,⟨⟨(R u65 Z431 65),(R Z4110 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u30 Z1305 30),Z5284,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2180,(R Z6566 u28 28),Z2180,Z2180⟩,(R u57 Z3033 57)⟩,⟨⟨Z581,Z4663,Z581,Z581⟩,⟨(R u96 Z1586 96),(R Z5407 u90 90),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2339,Z6920,Z2339,Z2339⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),Z4895,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u100 Z1865 100) u116 116),Z5844,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2632,Z7418,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z304 7),Z3864,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,(R Z5023 u78 78),Z1082,Z1082⟩,⟨(R Z2052 u36 36),(R Z6286 u116 116),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u117 Z2866 117)⟩,⟨⟨(R Z490 u90 90),(R Z4279 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1379,(R Z5325 u90 90),Z1379,Z1379⟩,⟨(R u111 Z2228 111),Z6674,(R u111 Z2228 111),(R u111 Z2228 111)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z598,(R Z4745 u78 78),Z598,Z598⟩,⟨(R u96 (R (R Z1658 u88 88) u94 94) 96),Z5502,(R u96 (R (R Z1658 u88 88) u94 94) 96),(R u96 (R (R Z1658 u88 88) u94 94) 96)⟩,⟨(R u111 Z2435 111),(R Z6995 u28 28),(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z891 84),(R Z4935 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u117 Z1909 117),Z5978,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2667,(R Z7589 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z332 71),(R Z3986 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),(R Z5042 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2074 100),Z6382,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R (R Z2929 u88 88) u116 116)⟩,⟨⟨Z526,Z4330,Z526,Z526⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z5368 u90 90),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨Z2258,(R Z6753 u88 88),Z2258,Z2258⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z653,(R Z4790 u90 90),Z653,Z653⟩,⟨Z1720,Z5575,Z1720,Z1720⟩,⟨Z2472,(R Z7084 u88 88),Z2472,Z2472⟩,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3762,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z948 84),(R Z4956 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1959,(R Z6062 u28 28),Z1959,Z1959⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R Z7693 u28 28) u88 88),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4059 u78 78) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1205 u20 20),(R Z5201 u90 90),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2125 121),(R Z6486 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2961 121)⟩,⟨⟨Z555,Z4555,Z555,Z555⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5387 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u100 Z2282 100),Z6884,(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R u7 Z722 7),Z4850,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1750 100),Z5754,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2506,Z7141,Z2506,Z2506⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3609,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 Z790 96),Z4874,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u100 Z1799 100),Z5799,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2596,(R Z7256 u28 28),Z2596,Z2596⟩⟩,⟨⟨Z269,Z3829,Z269,Z269⟩,⟨(R u117 Z1053 117),(R Z5010 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2010 71),Z6166,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u117 Z2853 117),(R (R Z7768 u28 28) u116 116),(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z453,(R Z4191 u90 90),Z453,Z453⟩,⟨Z1358,Z5302,Z1358,Z1358⟩,⟨Z2187,(R Z6594 u116 116),Z2187,Z2187⟩,(R u121 Z3047 121)⟩,⟨⟨Z585,Z4691,Z585,Z585⟩,⟨Z1591,(R Z5415 u90 90),Z1591,Z1591⟩,⟨(R u126 Z2382 126),(R Z6930 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3372⟩⟩,⟨⟨⟨Z35,Z3663,Z35,Z35⟩,⟨(R u65 Z851 65),Z4903,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u100 Z1869 100) u116 116),Z5854,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2652,(R Z7491 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z314 7),Z3880,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u30 Z1093 30),(R Z5028 u78 78),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u100 Z2057 100),Z6322,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z2884⟩,⟨⟨Z500,(R Z4290 u90 90),Z500,Z500⟩,⟨Z1387,(R Z5331 u90 90),Z1387,Z1387⟩,⟨(R u111 Z2234 111),Z6698,(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3120⟩,⟨⟨Z620,(R Z4750 u78 78),Z620,Z620⟩,⟨(R u1 Z1672 1),Z5539,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u111 Z2440 111),Z7016,(R u111 Z2440 111),(R u111 Z2440 111)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3718,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z903 84),(R (R Z4941 u78 78) u90 90),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1924,Z5994,Z1924,Z1924⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7593 u28 28),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z336 7),Z4023,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),(R Z5048 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2086 57),(R Z6406 u88 88),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2941 57)⟩,⟨⟨Z535,Z4343,Z535,Z535⟩,⟨Z1461,(R Z5373 u90 90),Z1461,Z1461⟩,⟨(R Z2267 u36 36),(R Z6762 u116 116),(R Z2267 u36 36),(R Z2267 u36 36)⟩,(R u111 Z3256 111)⟩,⟨⟨(R u30 Z658 30),(R Z4794 u90 90),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R Z1733 u36 36),Z5715,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7103,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3471⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3776,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z998 84),(R Z4961 u78 78),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1963,Z6086,Z1963,Z1963⟩,⟨(R u126 (R u117 Z2800 117) 126),(R (R Z7728 u88 88) u116 116),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z387,(R Z4079 u78 78),Z387,Z387⟩,⟨(R u57 Z1239 57),(R Z5206 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,(R Z6506 u88 88),Z2136,Z2136⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z564,Z4579,Z564,Z564⟩,⟨Z1553,(R Z5392 u90 90),Z1553,Z1553⟩,⟨(R u100 Z2288 100),Z6888,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3321⟩,⟨⟨(R u111 (R u71 Z740 71) 111),Z4856,(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u100 Z1754 100),Z5759,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u57 Z2516 57),(R Z7168 u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 Z803 96),Z4884,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1848 100),Z5805,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2610 u116 116),(R Z7333 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z286,Z3837,Z286,Z286⟩,⟨(R u117 Z1064 117),(R Z5014 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z6190 u88 88),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,Z2857⟩,⟨⟨Z461,Z4231,Z461,Z461⟩,⟨Z1369,Z5310,Z1369,Z1369⟩,⟨(R Z2212 u47 47),Z6626,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u121 Z3057 121)⟩,⟨⟨Z589,(R (R Z4735 u78 78) u90 90),Z589,Z589⟩,⟨Z1605,Z5475,Z1605,Z1605⟩,⟨(R Z2396 u78 78),(R Z6961 u28 28),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3677,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z859,(R Z4926 u78 78),Z859,Z859⟩,⟨Z1893,Z5862,Z1893,Z1893⟩,⟨Z2658,(R (R Z7520 u88 88) u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z319 71),Z3884,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1121,(R Z5033 u78 78),Z1121,Z1121⟩,⟨(R u100 Z2062 100),Z6346,(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨Z514,(R Z4302 u90 90),Z514,Z514⟩,⟨Z1391,(R Z5335 u90 90),Z1391,Z1391⟩,⟨Z2243,Z6731,Z2243,Z2243⟩,(R u126 Z3201 126)⟩,⟨⟨Z638,Z4777,Z638,Z638⟩,⟨(R u65 Z1695 65),Z5545,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u111 Z2446 111),Z7038,(R u111 Z2446 111),(R u111 Z2446 111)⟩,Z3430⟩⟩,⟨⟨⟨Z87,Z3727,Z87,Z87⟩,⟨Z917,(R (R Z4945 u78 78) u90 90),Z917,Z917⟩,⟨Z1937,Z6010,Z1937,Z1937⟩,⟨(R u117 Z2748 117),(R Z7639 u88 88),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 Z340 7),Z4038,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),(R Z5055 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2097 57),Z6430,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z544,Z4359,Z544,Z544⟩,⟨Z1490,(R Z5377 u90 90),Z1490,Z1490⟩,⟨Z2272,(R Z6791 u116 116),Z2272,Z2272⟩,(R u126 Z3292 126)⟩,⟨⟨(R u30 Z669 30),Z4802,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1738 u36 36),Z5736,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u111 Z2486 111),(R (R Z7118 u28 28) u88 88),(R u111 Z2486 111),(R u111 Z2486 111)⟩,Z3491⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3787,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z4969 u78 78),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z1971,Z6114,Z1971,Z1971⟩,⟨(R u126 Z2809 126),(R Z7742 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4087 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1251 57),Z5233,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z6526 u88 88) u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u57 Z3019 57)⟩,⟨⟨Z573,Z4598,Z573,Z573⟩,⟨(R Z1574 u32 32),(R Z5397 u90 90),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6892,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3328⟩,⟨⟨(R u71 Z748 71),Z4860,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1763,Z5772,Z1763,Z1763⟩,⟨(R u121 Z2541 121),Z7198,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3570,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z771,Z4866,Z771,Z771⟩,⟨(R Z1790 u36 36),Z5778,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7228 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3800,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),(R Z4974 u78 78),(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨(R u7 Z1981 7),Z6134,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2818 126),(R Z7754 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4099 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),Z5279,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2171,(R Z6550 u28 28),Z2171,Z2171⟩,(R u57 Z3030 57)⟩,⟨⟨Z578,Z4623,Z578,Z578⟩,⟨(R u96 Z1583 96),(R Z5403 u90 90),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u111 Z2332 111),Z6897,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3642,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),Z4891,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1857 100),Z5840,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2620,(R Z7361 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R Z296 u69 69),Z3861,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u30 Z1078 30),(R Z5020 u78 78),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2030,Z6218,Z2030,Z2030⟩,(R u117 Z2863 117)⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4274 u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1376,(R Z5318 u90 90),Z1376,Z1376⟩,⟨(R u111 Z2222 111),Z6654,(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3071⟩,⟨⟨Z594,(R Z4742 u78 78),Z594,Z594⟩,⟨(R u96 (R (R Z1654 u88 88) u94 94) 96),Z5496,(R u96 (R (R Z1654 u88 88) u94 94) 96),(R u96 (R (R Z1654 u88 88) u94 94) 96)⟩,⟨(R u111 Z2432 111),(R Z6988 u88 88),(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3694,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z885 u20 20),(R Z4931 u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1902,Z5958,Z1902,Z1902⟩,⟨(R Z2663 u116 116),(R Z7568 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z3974 u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5039 u78 78),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2070,Z6370,Z2070,Z2070⟩,(R (R Z2926 u88 88) u116 116)⟩,⟨⟨Z522,(R Z4311 u90 90),Z522,Z522⟩,⟨(R u96 Z1427 96),(R Z5365 u90 90),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2252,(R Z6746 u116 116),Z2252,Z2252⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R Z4785 u90 90),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨(R u65 Z1704 65),Z5552,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u111 Z2452 111),(R Z7072 u28 28),(R u111 Z2452 111),(R u111 Z2452 111)⟩,Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3756,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z944 84),(R (R Z4951 u78 78) u90 90),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1955,Z6046,Z1955,Z1955⟩,⟨(R u117 Z2761 117),(R (R Z7650 u28 28) u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4055 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),(R Z5198 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),Z6458,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2955 121)⟩,⟨⟨Z550,Z4414,Z550,Z550⟩,⟨(R Z1499 u125 125),(R Z5383 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u100 Z2279 100),(R Z6844 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨(R u7 Z713 7),Z4821,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1744,Z5745,Z1744,Z1744⟩,⟨Z2495,(R Z7133 u28 28),Z2495,Z2495⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3579,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z782 u32 32),Z4870,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u100 Z1794 100),Z5786,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7252 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z247,Z3825,Z247,Z247⟩,⟨(R Z1047 u53 53),(R Z5006 u78 78),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1993 7),Z6150,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2848 u53 53),(R Z7762 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z436,(R Z4111 u78 78),Z436,Z436⟩,⟨(R (R Z1312 u28 28) u58 58),Z5296,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2183,Z6570,Z2183,Z2183⟩,(R u57 Z3034 57)⟩,⟨⟨Z582,Z4666,Z582,Z582⟩,⟨(R u96 Z1588 96),(R Z5409 u90 90),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2346 u125 125),(R Z6921 u88 88),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),Z4896,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1866 100),Z5846,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2634,(R Z7449 u28 28),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z305 7),Z3866,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u30 Z1087 30),(R Z5024 u78 78),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R Z2053 u36 36),Z6294,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2869⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4282 u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1384,(R Z5326 u90 90),Z1384,Z1384⟩,⟨Z2230,(R Z6682 u116 116),Z2230,Z2230⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z599,(R Z4746 u78 78),Z599,Z599⟩,⟨Z1659,Z5506,Z1659,Z1659⟩,⟨(R u111 Z2437 111),(R Z6996 u28 28),(R u111 Z2437 111),(R u111 Z2437 111)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z894 84),(R Z4936 u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u117 Z1911 117),Z5982,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2668,(R Z7590 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3990,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1137 7),(R Z5044 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2075 100),Z6386,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R (R Z2930 u88 88) u116 116)⟩,⟨⟨Z529,Z4331,Z529,Z529⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z5370 u90 90),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨Z2261,(R Z6754 u28 28),Z2261,Z2261⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨Z654,(R Z4791 u90 90),Z654,Z654⟩,⟨Z1729,Z5576,Z1729,Z1729⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z7085 u28 28),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3454⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3763,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z950 84),(R Z4957 u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1960,Z6074,Z1960,Z1960⟩,⟨(R (R u117 Z2769 117) u125 125),(R (R (R Z7695 u28 28) u88 88) u116 116),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4063 u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1206 u32 32),(R Z5202 u90 90),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2126 121),Z6490,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2962 121)⟩,⟨⟨Z557,Z4562,Z557,Z557⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5388 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u100 Z2283 100),Z6885,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3317⟩,⟨⟨(R u71 Z733 71),Z4852,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1751 100),Z5755,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2507,Z7154,Z2507,Z2507⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3611,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u96 Z794 96),Z4875,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1817,Z5800,Z1817,Z1817⟩,⟨Z2605,(R Z7288 u116 116),Z2605,Z2605⟩⟩,⟨⟨Z270,Z3830,Z270,Z270⟩,⟨Z1054,(R Z5011 u78 78),Z1054,Z1054⟩,⟨(R u111 (R u71 Z2012 71) 111),Z6174,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u117 Z2854 117),(R Z7844 u116 116),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z456,Z4194,Z456,Z456⟩,⟨(R Z1363 u28 28),Z5304,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2188,Z6602,Z2188,Z2188⟩,(R u121 Z3048 121)⟩,⟨⟨Z586,Z4702,Z586,Z586⟩,⟨Z1592,(R Z5416 u90 90),Z1592,Z1592⟩,⟨(R u126 Z2386 126),Z6931,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),(R (R Z4921 u78 78) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u100 Z1870 100) u116 116),Z5856,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨Z2655,Z7508,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z315 7),Z3881,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1108,(R Z5029 u78 78),Z1108,Z1108⟩,⟨Z2058,Z6330,Z2058,Z2058⟩,Z2885⟩,⟨⟨Z503,(R Z4291 u90 90),Z503,Z503⟩,⟨Z1388,(R Z5332 u90 90),Z1388,Z1388⟩,⟨Z2235,(R Z6710 u116 116),Z2235,Z2235⟩,(R Z3121 u116 116)⟩,⟨⟨Z621,(R Z4768 u90 90),Z621,Z621⟩,⟨(R u65 Z1689 65),Z5540,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2441 111),(R Z7025 u116 116),(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z906 84),(R (R Z4942 u78 78) u90 90),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1925,Z5998,Z1925,Z1925⟩,⟨(R (R Z2690 u20 20) u36 36),(R (R Z7595 u28 28) u116 116),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z337 7),Z4026,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),(R Z5049 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),(R Z6410 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2945 57)⟩,⟨⟨Z540,Z4346,Z540,Z540⟩,⟨(R Z1473 u61 61),(R Z5374 u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2269,Z6775,Z2269,Z2269⟩,(R u111 Z3257 111)⟩,⟨⟨(R u30 Z660 30),(R Z4796 u90 90),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R Z1734 u36 36),Z5722,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u111 Z2482 111),Z7106,(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3472⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3778,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z999 84),(R Z4964 u78 78),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1965,(R Z6094 u116 116),Z1965,Z1965⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7729 u88 88),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4082 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R Z5207 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2140,(R Z6510 u88 88),Z2140,Z2140⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R Z569 u28 28),Z4582,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1566,(R Z5394 u90 90),Z1566,Z1566⟩,⟨Z2291,Z6889,Z2291,Z2291⟩,Z3322⟩,⟨⟨(R u71 Z742 71),Z4857,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1755,Z5768,Z1755,Z1755⟩,⟨(R u57 Z2522 57),Z7169,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 Z804 96),Z4886,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u100 Z1849 100),Z5808,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2611,(R (R Z7343 u28 28) u88 88),Z2611,Z2611⟩⟩,⟨⟨Z289,Z3854,Z289,Z289⟩,⟨(R u117 Z1067 117),(R Z5015 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2019 71),(R Z6194 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2858⟩,⟨⟨Z462,Z4251,Z462,Z462⟩,⟨Z1370,Z5311,Z1370,Z1370⟩,⟨Z2213,Z6634,Z2213,Z2213⟩,(R u121 Z3058 121)⟩,⟨⟨Z590,(R Z4736 u78 78),Z590,Z590⟩,⟨(R u96 Z1638 96),Z5478,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u111 Z2428 111),Z6965,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z864,(R Z4927 u78 78),Z864,Z864⟩,⟨(R Z1894 u53 53),Z5867,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2659,(R Z7527 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z320 71),Z3885,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5034 u78 78),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2064,Z6354,Z2064,Z2064⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨Z515,(R Z4303 u90 90),Z515,Z515⟩,⟨Z1392,(R Z5337 u90 90),Z1392,Z1392⟩,⟨Z2245,(R Z6737 u88 88),Z2245,Z2245⟩,(R u126 Z3202 126)⟩,⟨⟨Z641,Z4778,Z641,Z641⟩,⟨(R u65 Z1698 65),Z5546,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 Z2448 111),(R Z7042 u88 88),(R u111 Z2448 111),(R u111 Z2448 111)⟩,Z3432⟩⟩,⟨⟨⟨Z88,Z3729,Z88,Z88⟩,⟨(R Z938 u20 20),(R (R Z4946 u78 78) u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6014,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u117 Z2751 117),(R (R Z7641 u88 88) u116 116),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u7 Z341 7),Z4039,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),(R Z5056 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2099 57),Z6434,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z2949 121)⟩,⟨⟨Z545,Z4362,Z545,Z545⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5379 u90 90),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u100 Z2273 100),Z6802,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u126 Z3293 126)⟩,⟨⟨(R Z674 u46 46),Z4807,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u100 Z1739 100),Z5738,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u111 Z2487 111),(R Z7124 u88 88),(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3498⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3789,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),(R Z4970 u78 78),(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨Z1974,Z6118,Z1974,Z1974⟩,⟨(R u126 Z2812 126),(R Z7743 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4091 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1274 121),Z5268,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6530 u88 88),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u57 Z3020 57)⟩,⟨⟨Z574,Z4599,Z574,Z574⟩,⟨(R Z1578 u32 32),(R Z5398 u90 90),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6893,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3333⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z4861,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1765,Z5773,Z1765,Z1765⟩,⟨(R u121 Z2542 121),(R Z7200 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z776,Z4867,Z776,Z776⟩,⟨Z1791,Z5780,Z1791,Z1791⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7238 u28 28) u88 88),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3818,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1028,(R Z4976 u78 78),Z1028,Z1028⟩,⟨(R u7 Z1984 7),Z6138,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2825,(R (R Z7757 u28 28) u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z428 65),(R Z4102 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1282 u90 90),Z5280,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2175,(R Z6554 u28 28),Z2175,Z2175⟩,(R u57 Z3031 57)⟩,⟨⟨Z579,Z4627,Z579,Z579⟩,⟨(R u96 Z1584 96),(R Z5405 u90 90),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u111 Z2334 111),(R Z6899 u116 116),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),Z4892,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1859 100),Z5841,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2623,(R Z7413 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z3862,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨Z1079,(R Z5021 u78 78),Z1079,Z1079⟩,⟨Z2044,(R Z6226 u116 116),Z2044,Z2044⟩,(R u117 Z2864 117)⟩,⟨⟨(R Z488 u78 78),(R Z4275 u90 90),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1377,(R Z5320 u90 90),Z1377,Z1377⟩,⟨Z2224,Z6658,Z2224,Z2224⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z596,(R Z4743 u78 78),Z596,Z596⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5498,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u111 Z2433 111),(R (R Z6990 u88 88) u116 116),(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3696,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z887 u20 20),(R Z4932 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u117 Z1903 117),Z5962,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2664 u116 116),(R (R Z7578 u28 28) u88 88),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),(R Z3975 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1129,(R Z5040 u78 78),Z1129,Z1129⟩,⟨Z2072,Z6374,Z2072,Z2072⟩,(R (R Z2927 u88 88) u116 116)⟩,⟨⟨Z523,Z4315,Z523,Z523⟩,⟨(R u84 Z1428 84),(R Z5366 u90 90),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2254,Z6748,Z2254,Z2254⟩,Z3211⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R Z4788 u90 90),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1706,Z5554,Z1706,Z1706⟩,⟨(R u111 Z2453 111),Z7078,(R u111 Z2453 111),(R u111 Z2453 111)⟩,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3759,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z945 84),(R Z4952 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1956,Z6054,Z1956,Z1956⟩,⟨(R u117 Z2764 117),(R Z7651 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4057 u78 78) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),(R Z5199 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2121 121),Z6474,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2956 121)⟩,⟨⟨Z551,Z4419,Z551,Z551⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5384 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2280,(R Z6867 u116 116),Z2280,Z2280⟩,(R u126 Z3304 126)⟩,⟨⟨(R u7 Z716 7),Z4824,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1746,Z5750,Z1746,Z1746⟩,⟨Z2498,(R (R Z7135 u28 28) u116 116),Z2498,Z2498⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3591,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z783 u32 32),Z4871,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1796 100),Z5788,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7253 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z267,Z3826,Z267,Z267⟩,⟨(R Z1049 u53 53),(R Z5007 u78 78),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1996 7),Z6154,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2850,(R (R Z7764 u28 28) u116 116),Z2850,Z2850⟩⟩,⟨⟨Z440,(R Z4114 u78 78),Z440,Z440⟩,⟨Z1341,Z5297,Z1341,Z1341⟩,⟨Z2185,Z6574,Z2185,Z2185⟩,(R u121 Z3045 121)⟩,⟨⟨Z583,Z4667,Z583,Z583⟩,⟨(R u96 Z1589 96),(R Z5410 u90 90),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u126 Z2377 126),(R Z6922 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3651,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),Z4897,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5850,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2635,(R (R Z7451 u28 28) u116 116),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z306 7),Z3868,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1088,(R Z5026 u78 78),Z1088,Z1088⟩,⟨(R Z2055 u36 36),(R Z6310 u28 28),(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2876⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4283 u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1385,(R Z5329 u90 90),Z1385,Z1385⟩,⟨(R u111 Z2232 111),Z6686,(R u111 Z2232 111),(R u111 Z2232 111)⟩,(R Z3118 u116 116)⟩,⟨⟨Z609,(R Z4748 u78 78),Z609,Z609⟩,⟨(R u1 Z1663 1),Z5507,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2438 111),(R Z6997 u28 28),(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z897,(R (R Z4937 u78 78) u90 90),Z897,Z897⟩,⟨(R u117 Z1914 117),(R Z5986 u88 88),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2671,(R Z7591 u28 28),Z2671,Z2671⟩⟩,⟨⟨Z334,Z4010,Z334,Z334⟩,⟨(R u7 Z1139 7),(R Z5045 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2076,(R Z6394 u116 116),Z2076,Z2076⟩,(R u57 Z2939 57)⟩,⟨⟨Z531,Z4334,Z531,Z531⟩,⟨(R u96 Z1439 96),(R Z5371 u90 90),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2264 u36 36),Z6759,(R Z2264 u36 36),(R Z2264 u36 36)⟩,(R u111 Z3254 111)⟩,⟨⟨(R u30 Z655 30),(R Z4792 u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1731,Z5584,Z1731,Z1731⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z7097 u28 28),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3469⟩⟩,⟨⟨⟨Z141,Z3764,Z141,Z141⟩,⟨(R u84 Z952 84),(R Z4959 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1961,Z6078,Z1961,Z1961⟩,⟨(R (R u117 Z2770 117) u125 125),(R (R Z7696 u28 28) u88 88),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4065 u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5203 u90 90),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u121 Z2128 121),(R (R Z6494 u28 28) u88 88),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2963 121)⟩,⟨⟨Z559,Z4567,Z559,Z559⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5389 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u100 Z2285 100),Z6886,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3318⟩,⟨⟨(R u71 Z736 71),Z4853,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1752 100),Z5756,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2509 57),Z7158,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3613,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u96 Z801 96),Z4877,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u100 Z1845 100),Z5802,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2607 u116 116),(R Z7297 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z271,Z3833,Z271,Z271⟩,⟨(R u117 Z1056 117),(R Z5012 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2013 71),Z6178,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u117 Z2855 117),Z7845,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z459,Z4199,Z459,Z459⟩,⟨(R Z1364 u28 28),Z5305,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2189,Z6614,Z2189,Z2189⟩,(R u121 Z3055 121)⟩,⟨⟨Z587,Z4721,Z587,Z587⟩,⟨Z1594,(R Z5417 u90 90),Z1594,Z1594⟩,⟨(R u126 Z2388 126),Z6955,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),(R Z4922 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,Z5860,Z1871,Z1871⟩,⟨Z2656,(R Z7510 u116 116),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z316 7),Z3882,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1109,(R Z5030 u78 78),Z1109,Z1109⟩,⟨Z2059,Z6334,Z2059,Z2059⟩,Z2888⟩,⟨⟨Z509,(R Z4294 u90 90),Z509,Z509⟩,⟨Z1389,(R Z5333 u90 90),Z1389,Z1389⟩,⟨Z2239,Z6713,Z2239,Z2239⟩,(R Z3123 u116 116)⟩,⟨⟨Z625,Z4774,Z625,Z625⟩,⟨(R u65 Z1692 65),Z5542,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 Z2443 111),(R Z7032 u116 116),(R u111 Z2443 111),(R u111 Z2443 111)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z909,(R (R Z4943 u78 78) u90 90),Z909,Z909⟩,⟨Z1928,Z6002,Z1928,Z1928⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z7596 u28 28),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z338 7),Z4027,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),(R Z5050 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2093 57),Z6414,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z2946 57)⟩,⟨⟨Z541,Z4347,Z541,Z541⟩,⟨Z1485,(R Z5375 u90 90),Z1485,Z1485⟩,⟨(R u100 Z2270 100),(R Z6783 u28 28),(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R Z3259 u125 125)⟩,⟨⟨Z663,(R Z4797 u90 90),Z663,Z663⟩,⟨(R Z1735 u36 36),Z5724,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u111 Z2484 111),(R Z7107 u88 88),(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3475⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3780,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1004 84),(R Z4965 u78 78),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1968,Z6102,Z1968,Z1968⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7734 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4083 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1244 57),Z5225,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2145,(R Z6514 u88 88),Z2145,Z2145⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R Z570 u28 28),Z4594,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1571,(R Z5395 u90 90),Z1571,Z1571⟩,⟨Z2295,(R Z6890 u88 88),Z2295,Z2295⟩,Z3323⟩,⟨⟨(R u71 Z745 71),Z4858,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1756,Z5769,Z1756,Z1756⟩,⟨(R u121 Z2535 121),Z7184,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z806 u78 78),Z4887,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u100 Z1851 100),Z5809,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2612 u116 116),(R Z7356 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z292,Z3858,Z292,Z292⟩,⟨(R Z1070 u69 69),(R Z5016 u78 78),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6202,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,Z2859⟩,⟨⟨Z465,(R Z4254 u90 90),Z465,Z465⟩,⟨Z1372,(R Z5313 u90 90),Z1372,Z1372⟩,⟨(R Z2214 u47 47),Z6638,(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u121 Z3059 121)⟩,⟨⟨Z591,(R Z4737 u78 78),Z591,Z591⟩,⟨(R u96 Z1639 96),Z5480,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u111 Z2429 111),(R Z6972 u28 28),(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3690,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z871,(R Z4928 u78 78),Z871,Z871⟩,⟨(R Z1897 u53 53),Z5868,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2660 u116 116),(R (R Z7529 u28 28) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z3911 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5035 u78 78),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u100 Z2067 100),(R Z6358 u88 88),(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z2907⟩,⟨⟨Z517,(R Z4306 u90 90),Z517,Z517⟩,⟨Z1393,(R Z5338 u90 90),Z1393,Z1393⟩,⟨Z2246,(R Z6738 u28 28),Z2246,Z2246⟩,(R u126 Z3204 126)⟩,⟨⟨Z644,Z4782,Z644,Z644⟩,⟨(R u65 Z1700 65),Z5548,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u111 Z2449 111),(R Z7043 u28 28),(R u111 Z2449 111),(R u111 Z2449 111)⟩,Z3433⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3732,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z940 u20 20),(R (R Z4947 u78 78) u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1951,(R Z6022 u116 116),Z1951,Z1951⟩,⟨(R u117 Z2752 117),(R Z7646 u28 28),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u7 Z342 7),Z4042,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),(R Z5193 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2112 121),(R Z6442 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2951 121)⟩,⟨⟨Z546,Z4367,Z546,Z546⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5380 u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u100 Z2276 100),(R Z6808 u28 28),(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u126 (R u96 Z3294 96) 126)⟩,⟨⟨Z705,Z4816,Z705,Z705⟩,⟨(R u100 Z1740 100),Z5740,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u111 Z2489 111),(R (R Z7126 u88 88) u116 116),(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3500⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3793,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R Z4971 u78 78),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨Z1975,Z6122,Z1975,Z1975⟩,⟨(R u126 Z2813 126),(R (R Z7746 u28 28) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4094 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),Z5270,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6538 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u57 Z3021 57)⟩,⟨⟨Z575,Z4602,Z575,Z575⟩,⟨(R u96 Z1580 96),(R Z5400 u90 90),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u111 Z2323 111),Z6894,(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3335⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z4862,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R Z1787 u36 36),Z5774,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7211,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3574,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z779 u32 32),Z4868,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z1792 100),Z5781,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2560,(R Z7244 u88 88),Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3823,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,(R Z4977 u78 78),Z1044,Z1044⟩,⟨(R u7 Z1987 7),Z6142,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2830,(R Z7759 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z430 65),(R Z4103 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u30 Z1293 30),Z5283,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2177,(R (R Z6562 u28 28) u116 116),Z2177,Z2177⟩,(R u57 Z3032 57)⟩,⟨⟨Z580,Z4651,Z580,Z580⟩,⟨(R u96 Z1585 96),(R Z5406 u90 90),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u111 Z2336 111),Z6900,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),Z4893,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1862 100),Z5842,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2625,Z7416,Z2625,Z2625⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z3863,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R u30 Z1081 30),(R Z5022 u78 78),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2045,Z6230,Z2045,Z2045⟩,(R u117 Z2865 117)⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4278 u90 90),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1378,(R Z5321 u90 90),Z1378,Z1378⟩,⟨(R u111 Z2226 111),(R Z6666 u116 116),(R u111 Z2226 111),(R u111 Z2226 111)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z597,(R Z4744 u78 78),Z597,Z597⟩,⟨(R u96 (R (R Z1656 u88 88) u94 94) 96),Z5500,(R u96 (R (R Z1656 u88 88) u94 94) 96),(R u96 (R (R Z1656 u88 88) u94 94) 96)⟩,⟨(R u111 Z2434 111),(R Z6993 u28 28),(R u111 Z2434 111),(R u111 Z2434 111)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3707,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z888 u20 20),(R Z4934 u78 78),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u117 Z1905 117),Z5974,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2665,(R Z7588 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z331 71),Z3982,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),(R Z5041 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2073 100),Z6378,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R Z2928 u88 88)⟩,⟨⟨Z525,Z4326,Z525,Z525⟩,⟨(R u84 Z1429 84),(R Z5367 u90 90),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2255,Z6750,Z2255,Z2255⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R Z651 u69 69),(R Z4789 u90 90),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1712,Z5566,Z1712,Z1712⟩,⟨Z2454,Z7083,Z2454,Z2454⟩,Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3760,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z947 84),(R Z4955 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1957,(R Z6058 u88 88),Z1957,Z1957⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R Z7692 u28 28) u88 88),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4058 u78 78) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5200 u90 90),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u121 Z2123 121),Z6478,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2957 121)⟩,⟨⟨Z553,Z4554,Z553,Z553⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5385 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2281,(R Z6879 u116 116),Z2281,Z2281⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨(R u7 Z719 7),Z4825,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1749 100),Z5753,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2500,(R Z7136 u28 28),Z2500,Z2500⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3608,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z784 u32 32),Z4873,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u100 Z1797 100),Z5796,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z7255 u28 28) u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z268,Z3828,Z268,Z268⟩,⟨Z1051,(R Z5009 u78 78),Z1051,Z1051⟩,⟨(R u71 Z2007 71),(R Z6162 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u117 Z2852 117),(R Z7765 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z452,(R Z4115 u78 78),Z452,Z452⟩,⟨Z1355,Z5301,Z1355,Z1355⟩,⟨Z2186,Z6586,Z2186,Z2186⟩,(R u121 Z3046 121)⟩,⟨⟨Z584,Z4683,Z584,Z584⟩,⟨Z1590,(R Z5411 u90 90),Z1590,Z1590⟩,⟨(R u126 Z2380 126),Z6926,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3359⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3661,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z849 65),Z4901,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5852,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2651,(R Z7484 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z310 7),Z3875,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u30 Z1090 30),(R Z5027 u78 78),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R Z2056 u36 36),Z6318,(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z2878⟩,⟨⟨Z493,(R Z4286 u90 90),Z493,Z493⟩,⟨Z1386,(R Z5330 u90 90),Z1386,Z1386⟩,⟨(R u111 Z2233 111),(R Z6694 u116 116),(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R Z3119 u116 116)⟩,⟨⟨Z615,(R Z4749 u78 78),Z615,Z615⟩,⟨(R u1 Z1666 1),Z5532,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u111 Z2439 111),(R (R Z6999 u28 28) u116 116),(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z902 84),(R (R Z4938 u78 78) u90 90),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1919 u69 69),(R Z5990 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2677,(R Z7592 u28 28),Z2677,Z2677⟩⟩,⟨⟨(R u7 Z335 7),Z4011,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),(R Z5046 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2080,Z6398,Z2080,Z2080⟩,(R u57 Z2940 57)⟩,⟨⟨Z532,Z4335,Z532,Z532⟩,⟨Z1447,(R Z5372 u90 90),Z1447,Z1447⟩,⟨(R Z2266 u36 36),Z6760,(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3255⟩,⟨⟨Z657,(R Z4793 u90 90),Z657,Z657⟩,⟨Z1732,Z5714,Z1732,Z1732⟩,⟨(R (R Z2479 u47 47) u64 64),Z7100,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3470⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3775,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z969,(R Z4960 u78 78),Z969,Z969⟩,⟨Z1962,Z6082,Z1962,Z1962⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7723 u88 88),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R Z386 u88 88),(R Z4067 u78 78),(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z5205 u90 90),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2131,(R Z6502 u88 88),Z2131,Z2131⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z561,Z4570,Z561,Z561⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5391 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u100 Z2286 100),Z6887,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3319⟩,⟨⟨(R u71 Z739 71),Z4854,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1753 100),Z5758,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2515 57),Z7163,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3620,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z802,Z4883,Z802,Z802⟩,⟨(R u100 Z1846 100),Z5804,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2608 u116 116),(R Z7322 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z285,Z3835,Z285,Z285⟩,⟨(R u117 Z1058 117),(R Z5013 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2016 71),Z6182,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2856,(R Z7851 u116 116),Z2856,Z2856⟩⟩,⟨⟨Z460,Z4219,Z460,Z460⟩,⟨(R Z1365 u28 28),Z5306,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2198,(R Z6622 u116 116),Z2198,Z2198⟩,(R u121 Z3056 121)⟩,⟨⟨Z588,(R Z4734 u78 78),Z588,Z588⟩,⟨Z1595,Z5471,Z1595,Z1595⟩,⟨(R u126 Z2391 126),(R Z6957 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3672,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),(R Z4923 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1873,Z5861,Z1873,Z1873⟩,⟨Z2657,(R Z7518 u88 88),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z317 7),Z3883,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1112,(R Z5031 u78 78),Z1112,Z1112⟩,⟨(R u100 Z2061 100),(R Z6342 u116 116),(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z2897⟩,⟨⟨Z512,(R Z4295 u90 90),Z512,Z512⟩,⟨Z1390,(R Z5334 u90 90),Z1390,Z1390⟩,⟨Z2242,(R Z6729 u116 116),Z2242,Z2242⟩,(R u126 Z3200 126)⟩,⟨⟨Z637,Z4775,Z637,Z637⟩,⟨(R u65 Z1694 65),Z5544,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 Z2444 111),Z7037,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3725,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z915 u90 90),(R (R Z4944 u78 78) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1931,Z6006,Z1931,Z1931⟩,⟨(R u117 Z2746 117),Z7614,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 Z339 7),Z4030,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),(R Z5054 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),Z6422,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2947 57)⟩,⟨⟨Z543,Z4358,Z543,Z543⟩,⟨Z1487,(R Z5376 u90 90),Z1487,Z1487⟩,⟨Z2271,Z6789,Z2271,Z2271⟩,(R u126 Z3291 126)⟩,⟨⟨(R u30 Z666 30),(R Z4798 u90 90),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R Z1736 u36 36),Z5732,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u111 Z2485 111),(R Z7108 u28 28),(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3489⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3782,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1010 84),(R Z4968 u78 78),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1969,Z6110,Z1969,Z1969⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7740 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4086 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),Z5228,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2151,(R Z6518 u88 88),Z2151,Z2151⟩,Z3018⟩,⟨⟨(R Z572 u28 28),Z4595,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1572,(R Z5396 u90 90),Z1572,Z1572⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z6891 u28 28),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3326⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z4859,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1757,Z5771,Z1757,Z1757⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7192 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z811,Z4888,Z811,Z811⟩,⟨(R u100 Z1853 100),Z5810,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2613,(R Z7357 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z3859,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨Z1076,(R Z5018 u78 78),Z1076,Z1076⟩,⟨(R u71 Z2022 71),Z6206,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2860⟩,⟨⟨Z470,(R Z4255 u90 90),Z470,Z470⟩,⟨Z1373,(R Z5316 u90 90),Z1373,Z1373⟩,⟨(R u111 Z2220 111),(R Z6646 u116 116),(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R u121 Z3060 121)⟩,⟨⟨Z592,(R Z4740 u78 78),Z592,Z592⟩,⟨(R u96 Z1642 96),Z5488,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u111 Z2430 111),Z6978,(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z873,(R Z4929 u78 78),Z873,Z873⟩,⟨Z1899,Z5872,Z1899,Z1899⟩,⟨(R Z2661 u116 116),(R Z7530 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3935,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5036 u78 78),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u100 Z2068 100),(R Z6362 u28 28),(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z2912⟩,⟨⟨Z518,(R Z4307 u90 90),Z518,Z518⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5339 u90 90),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2248,Z6741,Z2248,Z2248⟩,(R u126 Z3205 126)⟩,⟨⟨(R (R Z646 u69 69) u78 78),Z4783,(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨(R u65 Z1701 65),Z5549,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u111 Z2450 111),Z7049,(R u111 Z2450 111),(R u111 Z2450 111)⟩,Z3437⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3735,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z942 u20 20),(R (R Z4949 u78 78) u90 90),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1953,Z6026,Z1953,Z1953⟩,⟨(R u117 Z2757 117),(R Z7647 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z343 7),Z4046,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),(R Z5194 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2115 121),Z6446,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2952 121)⟩,⟨⟨Z547,Z4383,Z547,Z547⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5381 u90 90),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u100 Z2277 100),Z6811,(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z707 7),Z4817,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1741 100),Z5741,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u111 Z2490 111),(R Z7131 u28 28),(R u111 Z2490 111),(R u111 Z2490 111)⟩,Z3501⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3795,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4972 u78 78),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1976,(R Z6126 u88 88),Z1976,Z1976⟩,⟨(R u126 Z2815 126),(R (R Z7752 u28 28) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4095 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),Z5275,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6542 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u57 Z3022 57)⟩,⟨⟨Z576,Z4610,Z576,Z576⟩,⟨(R u96 Z1581 96),(R Z5401 u90 90),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u111 Z2325 111),Z6895,(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3337⟩,⟨⟨Z758,Z4863,Z758,Z758⟩,⟨(R Z1788 u36 36),Z5776,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2547 121),(R Z7217 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3568⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33881 ok33881)
