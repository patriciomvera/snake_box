import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s39394 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408215) (lf 90117) (lf 90117)) (node (lf 55528894275619) (lf 125355600674856) (lf 55528894275619) (lf 55528894275619)) (node (lf 1035945575865442438) (lf 7674512144379207122956) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 56631493189671) (lf 8191291226307494019142) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 385031) (lf 117656804573195) (lf 385031) (lf 385031)) (node (lf 97318121824393) (lf 8634058110177997701172) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449862223) (lf 8560009907512451268628) (lf 7449862223) (lf 7449862223)) (lf 925803)) (node (node (lf 810733705035423890) (lf 1008923973335646294) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12819226791) (lf 1053965465221333064) (lf 12819226791) (lf 12819226791)) (node (lf 52232641470535) (lf 1071971067906097174) (lf 52232641470535) (lf 52232641470535)) (lf 1859795)) (node (node (lf 1279038238836817932) (lf 131951596797976) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 450585) (lf 8855491123045232099428) (lf 450585) (lf 450585)) (node (lf 105784551419033653416149022) (lf 7674701309857208188966) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3473693))) (node (node (node (lf 1409359877) (lf 3440993) (lf 1409359877) (lf 1409359877)) (node (lf 1026915284316102818) (lf 1035922479140896812) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 57729259970569) (lf 7231844329804901122060) (lf 57729259970569) (lf 57729259970569)) (node (lf 135805726941351) (lf 8560289168072744091736) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187857) (lf 85770967253020) (lf 1187857) (lf 1187857)) (node (lf 90068884532267569981440010) (lf 8264979114614571089974) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62128917192777) (lf 8781505944386189901844) (lf 62128917192777) (lf 62128917192777)) (lf 7449960527)) (node (node (lf 18143619768329) (lf 15704342535) (lf 18143619768329) (lf 18143619768329)) (node (lf 97318390276241) (lf 126457528238156) (lf 97318390276241) (lf 97318390276241)) (node (lf 1108007568621101254) (lf 7969741125347505913888) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 210014640652350)) (node (node (lf 2080595991) (lf 1035913683047874588) (lf 2080595991) (lf 2080595991)) (node (lf 104466155389082) (lf 972852292208476168) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332690018337) (lf 7969849217236121141290) (lf 53332690018337) (lf 53332690018337)) (lf 3309867))) (node (node (node (lf 79790579942186610048679940) (lf 3391851) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100617059360931) (lf 131952938975276) (lf 100617059360931) (lf 100617059360931)) (node (lf 129207314784459) (lf 8560081960708442816524) (lf 129207314784459) (lf 129207314784459)) (lf 62129454227529)) (node (node (lf 11879456905) (lf 837768490630152203) (lf 11879456905) (lf 11879456905)) (node (lf 26941055131685) (lf 126456051843126) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080987069898653840) (lf 891800691847462934) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 1076488969238724782)) (node (node (lf 87971199090824) (lf 7895981166252251250712) (lf 87971199090824) (lf 87971199090824)) (node (lf 12148170899) (lf 8634112170965712289876) (lf 12148170899) (lf 12148170899)) (node (lf 123709622509721) (lf 8781505950983259668512) (lf 123709622509721) (lf 123709622509721)) (lf 3260681)) (node (node (lf 6509830173) (lf 8486529180390187106332) (lf 6509830173) (lf 6509830173)) (node (lf 860289795624386718) (lf 7305766411889671651336) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1013431976446263456) (lf 7969885249331675054128) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3375425))) (node (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 2751782921) (lf 12080185396) (lf 2751782921) (lf 2751782921)) (node (lf 114912724033677) (lf 5903651739295679725588) (lf 114912724033677) (lf 114912724033677)) (lf 7449960547)) (node (node (lf 1220629) (lf 12482723851) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 8412724206189379584058) (lf 3288719399) (lf 3288719399)) (node (lf 48933972254741) (lf 936853181466918934) (lf 48933972254741) (lf 48933972254741)) (lf 132507191877809)) (node (node (lf 102815008776339) (lf 8855355973274968883224) (lf 102815008776339) (lf 102815008776339)) (node (lf 12148048020) (lf 128657222615126) (lf 12148048020) (lf 12148048020)) (node (lf 120410684874907) (lf 8781650066171335786528) (lf 120410684874907) (lf 120410684874907)) (lf 3227925)) (node (node (lf 1008894837687255184) (lf 8633886966795087544360) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 15302492357) (lf 8560226073697495678984) (lf 15302492357) (lf 15302492357)) (node (lf 7047258149) (lf 8781587032269226901566) (lf 7047258149) (lf 7047258149)) (lf 3162443)))) (node (node (node (node (lf 155659) (lf 3342681) (lf 155659) (lf 155659)) (node (lf 88255274378863047984037892) (lf 810742495758942252) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 40136939708425) (lf 8781316788803793485836) (lf 40136939708425) (lf 40136939708425)) (node (lf 108202919607636519910162470) (lf 8781623065464292442182) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 81605370723245044590002182) (lf 702645113813434392) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 128104984289445) (lf 8634085131775761973300) (lf 128104984289445) (lf 128104984289445)) (node (lf 16040730831) (lf 6494019607249497178132) (lf 16040730831) (lf 16040730831)) (lf 925797)) (node (node (lf 954862087519273109) (lf 1053962166686400523) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1450033) (lf 15301640264) (lf 1450033) (lf 1450033)) (node (lf 103367511405016791359471638) (lf 7305631313796454940698) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2023543)) (node (node (lf 86322065875085) (lf 94568469331996) (lf 86322065875085) (lf 86322065875085)) (node (lf 1531963) (lf 131956831289446) (lf 1531963) (lf 1531963)) (node (lf 123710025162959) (lf 7969876236634862157862) (lf 123710025162959) (lf 123710025162959)) (lf 3211553))) (node (node (node (lf 4630618117) (lf 3391845) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 112161729380396) (lf 1368103) (lf 1368103)) (node (lf 57730333745161) (lf 8560009903114404757516) (lf 57730333745161) (lf 57730333745161)) (lf 9076870068535266394278)) (node (node (lf 5435957261) (lf 1026906486007955484) (lf 5435957261) (lf 5435957261)) (node (lf 102815948431523) (lf 1026920777310076982) (lf 102815948431523) (lf 102815948431523)) (node (lf 101553901350691461298487312) (lf 8781541973183208931348) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 132507192090855)) (node (node (lf 48929945346057) (lf 16107044875) (lf 48929945346057) (lf 48929945346057)) (node (lf 797232803100295312) (lf 8634040113371674230868) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48934106603593) (lf 7231916398394055458848) (lf 48934106603593) (lf 48934106603593)) (lf 1966304)) (node (node (lf 6375596055) (lf 8412670146501176623132) (lf 6375596055) (lf 6375596055)) (node (lf 4228341815) (lf 7305631303900850290696) (lf 4228341815) (lf 4228341815)) (node (lf 1585320401457315872) (lf 8781541985277836836906) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3244337))) (node (node (node (lf 79791760605869320014209030) (lf 3162479) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8486285992611741450374) (lf 100067638165556) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128657491853515) (lf 8781505939988143390732) (lf 128657491853515) (lf 128657491853515)) (lf 13282128667113555558440)) (node (node (lf 14027202705) (lf 1026919680147488820) (lf 14027202705) (lf 14027202705)) (node (lf 26941055082509) (lf 12482838586) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933443) (lf 1071944679626637334) (lf 5704933443) (lf 5704933443)) (lf 62129856913489)) (node (node (lf 118757994471560) (lf 7822230218754297856024) (lf 118757994471560) (lf 118757994471560)) (node (lf 12550824099) (lf 128657088397396) (lf 12550824099) (lf 12550824099)) (node (lf 119311374647448) (lf 8781532972581023940640) (lf 119311374647448) (lf 119311374647448)) (lf 3195149)) (node (node (lf 88521357631641) (lf 8855473069064303984668) (lf 88521357631641) (lf 88521357631641)) (node (lf 401441) (lf 7305793433487435923464) (lf 401441) (lf 401441)) (node (lf 7181492323) (lf 8191327243009885143088) (lf 7181492323) (lf 7181492323)) (lf 3178821))) (node (node (node (lf 112710479126669) (lf 3416479) (lf 112710479126669) (lf 112710479126669)) (node (lf 26940786647049) (lf 8486457135990288580660) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713499443340) (lf 7674539170375017906196) (lf 112713499443340) (lf 112713499443340)) (lf 61030076604459)) (node (node (lf 46732801187861) (lf 126452897726536) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243499) (lf 125356808634426) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522401300) (lf 1071961172301299734) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 16174948529)) (node (node (lf 837756402579759250) (lf 8043744270026546003992) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3691307031) (lf 125358956118106) (lf 3691307031) (lf 3691307031)) (node (lf 120410617757850) (lf 7969849213937586257956) (lf 120410617757850) (lf 120410617757850)) (lf 3277079)) (node (node (lf 2886000675) (lf 102265856147496) (lf 2886000675) (lf 2886000675)) (node (lf 56630151028807) (lf 8560289124092278980616) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108474425541) (lf 7674737355146901635140) (lf 128108474425541) (lf 128108474425541)) (lf 3178833)))) (node (node (node (node (lf 548883) (lf 3473755) (lf 548883) (lf 548883)) (node (lf 99517413499043) (lf 100067101294636) (lf 99517413499043) (lf 99517413499043)) (node (lf 57730333745223) (lf 936825693675896844) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108608643239) (lf 8191291228506517274698) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1695889) (lf 954846692946640920) (lf 1695889) (lf 1695889)) (node (lf 1044931881915957412) (lf 8855464075059188760628) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14966972615) (lf 7231916391796985692180) (lf 14966972615) (lf 14966972615)) (lf 827437)) (node (node (lf 84022336846697872777953286) (lf 15033491552) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7583703085) (lf 16107044936) (lf 7583703085) (lf 7583703085)) (node (lf 135804653084887) (lf 8191210137324945391642) (lf 135804653084887) (lf 135804653084887)) (lf 7986798679)) (node (node (lf 87971467575436) (lf 8264961085922410414108) (lf 87971467575436) (lf 87971467575436)) (node (lf 1414164371814629402) (lf 666607513118081032) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1008928926708973774) (lf 8191327237512327004198) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3211559))) (node (node (node (lf 581639) (lf 3408231) (lf 581639) (lf 581639)) (node (lf 88859811120682653817520134) (lf 119858310889516) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 6494019602851450667020) (lf 1663051) (lf 1663051)) (lf 9076870067985174806694)) (node (node (lf 3288604689) (lf 1080949679992307723) (lf 3288604689) (lf 3288604689)) (node (lf 129205167055019) (lf 8265096208204882935862) (lf 129205167055019) (lf 129205167055019)) (node (lf 132506252353741) (lf 8191327227616722354196) (lf 132506252353741) (lf 132506252353741)) (lf 132507192058031)) (node (node (lf 5972893717) (lf 8633778871607937433624) (lf 5972893717) (lf 5972893717)) (node (lf 1080961229026295952) (lf 119860995244116) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48934106505241) (lf 8191147090228696973344) (lf 48934106505241) (lf 48934106505241)) (lf 3252619)) (node (node (lf 14966595743) (lf 8855401011470265925660) (lf 14966595743) (lf 14966595743)) (node (lf 4228341815) (lf 8191093033839028895752) (lf 4228341815) (lf 4228341815)) (node (lf 15101321433) (lf 8781650071668893925418) (lf 15101321433) (lf 15101321433)) (lf 3424565))) (node (node (node (lf 92368641532038) (lf 3342703) (lf 92368641532038) (lf 92368641532038)) (node (lf 1384489) (lf 8486340042399976734772) (lf 1384489) (lf 1384489)) (node (lf 5436448843) (lf 8781541968785162420236) (lf 5436448843) (lf 5436448843)) (lf 128108608659625)) (node (node (lf 1812127763) (lf 12080701492) (lf 1812127763) (lf 1812127763)) (node (lf 97318390243469) (lf 8412670162993851039802) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 882802288551657494) (lf 14698586323) (lf 14698586323)) (lf 7584161841)) (node (node (lf 85231410240267290920763402) (lf 6863008534118911098904) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3557187621) (lf 119861129461846) (lf 3557187621) (lf 3557187621)) (node (lf 52232909840411) (lf 8781541979780278698016) (lf 52232909840411) (lf 52232909840411)) (lf 3162383)) (node (node (lf 123705863938201) (lf 131951865233436) (lf 123705863938201) (lf 123705863938201)) (node (lf 1613893) (lf 8560172030501967134728) (lf 1613893) (lf 1613893)) (node (lf 15772475619) (lf 7674728344649111994430) (lf 15772475619) (lf 15772475619)) (lf 3227975))) (node (node (node (lf 112160656195725) (lf 3441023) (lf 112160656195725) (lf 112160656195725)) (node (lf 57727112224777) (lf 8043744285419708792884) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465223) (lf 6272613642368306118676) (lf 5436465223) (lf 5436465223)) (lf 131407411962027)) (node (node (lf 117108257235091) (lf 1008922871206674439) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449600047) (lf 131953878499386) (lf 7449600047) (lf 7449600047)) (node (lf 118761551708356) (lf 972885277557686294) (lf 118761551708356) (lf 118761551708356)) (lf 974899)) (node (node (lf 981886983952621714) (lf 119856968712216) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 104465887019174) (lf 131956025983066) (lf 104465887019174) (lf 104465887019174)) (node (lf 6510338135) (lf 7674755351953225105444) (lf 6510338135) (lf 6510338135)) (lf 3195163)) (node (node (lf 15235063971) (lf 11274879016) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 6051198665889813790732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 127558718603460) (lf 8781541999571487998020) (lf 127558718603460) (lf 127558718603460)) (lf 3342673)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 125905692598437) (lf 102266124582956) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874309) (lf 8191048000041778364428) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608413863) (lf 8560262142076933308496) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1433759) (lf 1035911486239457304) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 8855491096656953032756) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 8560081965106489327636) (lf 1712209) (lf 1712209)) (lf 7584211051)) (node (node (lf 84023517546408279781031942) (lf 1080990363466727526) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 91882494582086001678942224) (lf 123158993305676) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076798002144061571270) (lf 7010501426313609642016) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16577650871)) (node (node (lf 2214846491) (lf 8855274910680699322396) (lf 2214846491) (lf 2214846491)) (node (lf 105015911276699) (lf 855758700152012808) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008928926440472734) (lf 7231916403891613597738) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3326247))) (node (node (node (lf 1122313) (lf 3211625) (lf 1122313) (lf 1122313)) (node (lf 127004935774371) (lf 125355869110316) (lf 127004935774371) (lf 127004935774371)) (node (lf 99740291179273090748661770) (lf 7231916387398939181068) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 57731273498665)) (node (node (lf 10805715085) (lf 92368037019688) (lf 10805715085) (lf 10805715085)) (node (lf 1053944579064430763) (lf 123157516910646) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1080987069898670284) (lf 855768595756695574) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1080995317913796782)) (node (node (lf 88520954912905) (lf 8264898033328603856920) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959873587) (lf 123159530176596) (lf 3959873587) (lf 3959873587)) (node (lf 53332287234073) (lf 7674701306558673305632) (lf 53332287234073) (lf 53332287234073)) (lf 3383707)) (node (node (lf 999903581619609754) (lf 8412724189696705167388) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 105015844192430) (lf 7969786148149640167432) (lf 105015844192430) (lf 105015844192430)) (node (lf 15101272273) (lf 8781505959779352690736) (lf 15101272273) (lf 15101272273)) (lf 3473723))) (node (node (node (lf 352267) (lf 3424627) (lf 352267) (lf 352267)) (node (lf 57727112241189) (lf 981883680853655604) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388872717) (lf 8781623033578455236620) (lf 44535388872717) (lf 44535388872717)) (lf 128108541542568)) (node (node (lf 14161191059) (lf 954865381221548043) (lf 14161191059) (lf 14161191059)) (node (lf 95119165653132) (lf 116560715481146) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698569875) (lf 1044931877552914454) (lf 14698569875) (lf 14698569875)) (lf 132507192074449)) (node (node (lf 120407194837147) (lf 1008889885857742872) (lf 120407194837147) (lf 120407194837147)) (node (lf 99517816152213) (lf 8855464093750886432854) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558295504352788506) (lf 8781587015776552484896) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3293455)) (node (node (lf 8264866511433774596240) (lf 8633850937998068514856) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 55531042086981) (lf 8560181037701221892104) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 8781541996272953114686) (lf 1876069) (lf 1876069)) (lf 3375433))) (node (node (node (lf 385041) (lf 85770966892555) (lf 385041) (lf 385041)) (node (lf 7046766601) (lf 8855401024664405458996) (lf 7046766601) (lf 7046766601)) (node (lf 6375989323) (lf 7305631310497920057364) (lf 6375989323) (lf 6375989323)) (lf 130857656139946)) (node (node (lf 99516339658901) (lf 1053958868151468043) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 14362001480) (lf 16040468655) (lf 16040468655)) (node (lf 1761367) (lf 999907975236206614) (lf 1761367) (lf 1761367)) (lf 1666396739890462770)) (node (node (lf 15944730714125) (lf 123155503644696) (lf 15944730714125) (lf 15944730714125)) (node (lf 135252682399910) (lf 126458870415456) (lf 135252682399910) (lf 135252682399910)) (node (lf 6376087631) (lf 8781623046772594769956) (lf 6376087631) (lf 6376087631)) (lf 3326235)) (node (node (lf 12013887651) (lf 8486466136592473571368) (lf 12013887651) (lf 12013887651)) (node (lf 127008023109831) (lf 7010429357724455305228) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 8781587035567761784900) (lf 1892455) (lf 1892455)) (lf 3473749))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 126455112319016) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535120453701) (lf 7969660049559096819724) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808136231) (lf 8560226107782356140102) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385055) (lf 123154362793995) (lf 385055) (lf 385055)) (node (lf 128104984289447) (lf 119858847760436) (lf 128104984289447) (lf 128104984289447)) (node (lf 14027448523) (lf 8781370836397368541204) (lf 14027448523) (lf 14027448523)) (lf 876645)) (node (node (lf 954848893111279762) (lf 1053959969609433174) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16040452263) (lf 1080987063388209224) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 999917870841004054) (lf 52232641372183) (lf 52232641372183)) (lf 1859763)) (node (node (lf 1279039888305586188) (lf 8264898035527627112476) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 434217) (lf 128658162139236) (lf 434217) (lf 434217)) (node (lf 123710025195735) (lf 7969849215037097885734) (lf 123710025195735) (lf 123710025195735)) (lf 3490077))) (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (node (lf 1026919682362613922) (lf 11543314476) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 57730333810761) (lf 7305631306099873546252) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407143297191) (lf 8781650096957661364312) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1140957193) (lf 954848891969896476) (lf 1140957193) (lf 1140957193)) (node (lf 96218878664867) (lf 8412553067204515938358) (lf 96218878664867) (lf 96218878664867)) (node (lf 62127843385361) (lf 7305793440084505690132) (lf 62127843385361) (lf 62127843385361)) (lf 7449960495)) (node (node (lf 2214797335) (lf 15704580202) (lf 2214797335) (lf 2214797335)) (node (lf 132503030833321) (lf 8855491109851092566092) (lf 132503030833321) (lf 132503030833321)) (node (lf 1108007568553951430) (lf 6494019613846566944800) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 210014640521278)) (node (node (lf 4228112411) (lf 1053928081825792028) (lf 4228112411) (lf 4228112411)) (node (lf 102816283967642) (lf 7969687068957837836296) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332689952801) (lf 8191210146121038413866) (lf 53332689952801) (lf 53332689952801)) (lf 3326251))) (node (node (node (lf 79791760533807327459983364) (lf 3441003) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005875298467) (lf 7822239241346715402292) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314800843) (lf 8781442889593360089100) (lf 129207314800843) (lf 129207314800843)) (lf 57731139051561)) (node (node (lf 14026940553) (lf 98965106786356) (lf 14026940553) (lf 14026940553)) (node (lf 26941055131661) (lf 128655075131446) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 936836688792256534) (lf 1728595) (lf 1728595)) (lf 1974385)) (node (node (lf 972865490711117960) (lf 8264916047727113371672) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12550856883) (lf 8855473099850629562452) (lf 12550856883) (lf 12550856883)) (node (lf 123709622493337) (lf 7674728328156437577760) (lf 123709622493337) (lf 123709622493337)) (lf 3293449)) (node (node (lf 2214797329) (lf 8634103132980131954716) (lf 2214797329) (lf 2214797329)) (node (lf 516145) (lf 7674701293364533772296) (lf 516145) (lf 516145)) (node (lf 1859683) (lf 8781541988576371720240) (lf 1859683) (lf 1859683)) (lf 3408193))) (node (node (node (lf 81000833945388945089052676) (lf 3449251) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7046766631) (lf 8412634130898297126964) (lf 7046766631) (lf 7046766631)) (node (lf 114362968260804) (lf 6493947549655459119124) (lf 114362968260804) (lf 114362968260804)) (lf 7449960523)) (node (node (lf 29139004497941) (lf 116557292929096) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228259887) (lf 8486511182484352008250) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522516036) (lf 972881979022753814) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 16175145169)) (node (node (lf 120407194820755) (lf 112160387203096) (lf 120407194820755) (lf 120407194820755)) (node (lf 1499191) (lf 131955757547606) (lf 1499191) (lf 1499191)) (node (lf 122060489244874) (lf 7969759141945038684196) (lf 122060489244874) (lf 122060489244874)) (lf 3162391)) (node (node (lf 1335331) (lf 98967321215016) (lf 1335331) (lf 1335331)) (node (lf 15302557893) (lf 8191327221019652587528) (lf 15302557893) (lf 15302557893)) (node (lf 57731139018789) (lf 8191327250706466537534) (lf 57731139018789) (lf 57731139018789)) (lf 3195211)))) (node (node (node (node (lf 286731) (lf 3359067) (lf 286731) (lf 286731)) (node (lf 95119098552483) (lf 98967589650476) (lf 95119098552483) (lf 95119098552483)) (node (lf 48933703852103) (lf 792710503452557324) (lf 48933703852103) (lf 48933703852103)) (node (lf 108203214755541699262988326) (lf 8560289158177139441734) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1187975) (lf 756688309341978648) (lf 1187975) (lf 1187975)) (node (lf 128104447385737) (lf 123157382692916) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893198023) (lf 7305676346494193844244) (lf 13893198023) (lf 13893198023)) (lf 925773)) (node (node (lf 30238650343447) (lf 14630838362) (lf 30238650343447) (lf 30238650343447)) (node (lf 3288703017) (lf 1053968763756265544) (lf 3288703017) (lf 3288703017)) (node (lf 122610110882003) (lf 8191093043734633545754) (lf 122610110882003) (lf 122610110882003)) (lf 974951)) (node (node (lf 88521223348365) (lf 8412526031313100505116) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576115739) (lf 131957099724906) (lf 34638576115739) (lf 34638576115739)) (node (lf 123710025162911) (lf 7969885243834116915238) (lf 123710025162911) (lf 123710025162911)) (lf 3195173))) (node (node (node (lf 73735) (lf 3457381) (lf 73735) (lf 73735)) (node (lf 56628540153895) (lf 116559775957036) (lf 56628540153895) (lf 56628540153895)) (node (lf 99135754527527676485877828) (lf 8781370831999322030092) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 8781695141208057757862)) (node (node (lf 2214731785) (lf 1053928083772227612) (lf 2214731785) (lf 2214731785)) (node (lf 129204227498147) (lf 1080963973643829302) (lf 129204227498147) (lf 129204227498147)) (node (lf 101553901350691461298454544) (lf 7969930269934786052116) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 132507192090831)) (node (node (lf 5972893719) (lf 6198808653873847435288) (lf 5972893719) (lf 5972893719)) (node (lf 1080961229026328744) (lf 8855401042256591503444) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 48934106603545) (lf 7305703374689027883040) (lf 48934106603545) (lf 48934106603545)) (lf 3162371)) (node (node (lf 6375858207) (lf 8634031075386093895708) (lf 6375858207) (lf 6375858207)) (node (lf 516155) (lf 7674566185375712411656) (lf 516155) (lf 516155)) (node (lf 1585320401457250336) (lf 7674755355251759988778) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3309873))) (node (node (node (lf 92919001391241) (lf 3244399) (lf 92919001391241) (lf 92919001391241)) (node (lf 8486322021408760414342) (lf 7822257255745224917044) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128657491869899) (lf 7674737324360576057356) (lf 128657491869899) (lf 128657491869899)) (lf 13282160193960348811304)) (node (node (lf 7674638256168252833928) (lf 1053941277911760948) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318390292645) (lf 112162668904506) (lf 97318390292645) (lf 97318390292645)) (node (lf 5704933395) (lf 792726996127137814) (lf 5704933395) (lf 5704933395)) (lf 62129856913457)) (node (node (lf 972865490711117960) (lf 8264952076524132401176) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12550824083) (lf 131955623329876) (lf 12550824083) (lf 12550824083)) (node (lf 123159866687640) (lf 7674737335355692335136) (lf 123159866687640) (lf 123159866687640)) (lf 3244301)) (node (node (lf 123705863954589) (lf 126454307012636) (lf 123705863954589) (lf 123705863954589)) (node (lf 175926021586976) (lf 7674728314962298044424) (lf 175926021586976) (lf 175926021586976)) (node (lf 15504023779) (lf 8560262124484747264048) (lf 15504023779) (lf 15504023779)) (lf 3195205))) (node (node (node (lf 112711552868493) (lf 3359103) (lf 112711552868493) (lf 112711552868493)) (node (lf 57727649128485) (lf 8634031088580233429044) (lf 57727649128485) (lf 57727649128485)) (node (lf 114362968211596) (lf 8559982885914686996500) (lf 114362968211596) (lf 114362968211596)) (lf 58830516477995)) (node (node (lf 83418980732527781374738436) (lf 1105992) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468971) (lf 8855473085556978401338) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530437) (lf 891820483057057814) (lf 119311307530437) (lf 119311307530437)) (lf 1085498367650955440)) (node (node (lf 981871590655615122) (lf 8265105198911463276568) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638307581975) (lf 8855473103149164445786) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 8781505953182282924068) (lf 1826911) (lf 1826911)) (lf 3293463)) (node (node (lf 11208532131) (lf 1026913080728682536) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 666609712141336588) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108474425509) (lf 7969885260326791331908) (lf 128108474425509) (lf 128108474425509)) (lf 3211601)))) (node (node (node (node (lf 548899) (lf 3490139) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 837764093523214380) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964745) (lf 1071933684510277644) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407277777095) (lf 8781587038866296668234) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1302663) (lf 963853892201398296) (lf 1302663) (lf 1302663)) (node (lf 1044928033423917192) (lf 125356405981236) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16040714439) (lf 7305703368091958116372) (lf 16040714439) (lf 16040714439)) (lf 630829)) (node (node (lf 84023517438318590189256710) (lf 1053967666190827620) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62125695672337) (lf 116561923440716) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804250415303) (lf 8560145018799807512602) (lf 135804250415303) (lf 135804250415303)) (lf 7986667575)) (node (node (lf 86321998758028) (lf 100066027552796) (lf 86321998758028) (lf 86321998758028)) (node (lf 1414164371814563866) (lf 5903624711100845686792) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 8265145767599913156766) (lf 8560262118987189125158) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3227943))) (node (node (node (lf 1122439) (lf 3424615) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952419553286) (lf 123156845821996) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829979623499) (lf 7969759128750899150860) (lf 58829979623499) (lf 58829979623499)) (lf 1908841)) (node (node (lf 5436088337) (lf 10470088732) (lf 5436088337) (lf 5436088337)) (node (lf 129205167022243) (lf 116560447045686) (lf 129205167022243) (lf 129205167022243)) (node (lf 123709085556881) (lf 8560262109091584475156) (lf 123709085556881) (lf 123709085556881)) (lf 131407411994831)) (node (node (lf 2214797321) (lf 8855139800492854706200) (lf 2214797321) (lf 2214797321)) (node (lf 1080961228892078224) (lf 8412724220483030745172) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 53332287332425) (lf 8781442900588476366880) (lf 53332287332425) (lf 53332287332425)) (lf 3260675)) (node (node (lf 12819095707) (lf 117658213859356) (lf 12819095707) (lf 12819095707)) (node (lf 105015911309487) (lf 6494001586253917896712) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025179297) (lf 7969849220534656024624) (lf 123710025179297) (lf 123710025179297)) (lf 3359035))) (node (node (node (lf 92369178402950) (lf 3482023) (lf 92369178402950) (lf 92369178402950)) (node (lf 26940786663461) (lf 8633913994989921583156) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921869) (lf 8560226075896518934540) (lf 44535388921869) (lf 44535388921869)) (lf 132506789404841)) (node (node (lf 82814444134824463330082835) (lf 100064618414134) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 792728653582860428) (lf 8486457139288823463994) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916691) (lf 891809487940616214) (lf 14295916691) (lf 14295916691)) (lf 7583965233)) (node (node (lf 85232590957989897410068490) (lf 100065759117336) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3557187605) (lf 8412724221582542372950) (lf 3557187605) (lf 3557187605)) (node (lf 1558297154224275530) (lf 7969930276531855818784) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211535)) (node (node (lf 123705863938193) (lf 774711499716657192) (lf 123705863938193) (lf 123705863938193)) (node (lf 46734412161093) (lf 7674737322161552801800) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 7674737351848366751806) (lf 15504007331) (lf 15504007331)) (lf 3260743))) (node (node (node (lf 112161729937549) (lf 3473791) (lf 112161729937549) (lf 112161729937549)) (node (lf 3288670217) (lf 8265105214304626065460) (lf 3288670217) (lf 3288670217)) (node (lf 6376005711) (lf 6493974571253223391252) (lf 6376005711) (lf 6376005711)) (lf 131407411765419)) (node (node (lf 99516339626131) (lf 1008922871206674443) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702699) (lf 13690830920) (lf 11879702699) (lf 11879702699)) (node (lf 118761551708308) (lf 1071964470836232214) (lf 118761551708308) (lf 118761551708308)) (lf 811091)) (node (node (lf 1286173) (lf 8412724187497681911832) (lf 1286173) (lf 1286173)) (node (lf 1107989974220161190) (lf 8486529217773582450784) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332690001951) (lf 7969930278730879074340) (lf 53332690001951) (lf 53332690001951)) (lf 3244315)) (node (node (lf 11476983971) (lf 112161460944936) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 6124985642184786214924) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 127558718603428) (lf 7969930296323065118788) (lf 127558718603428) (lf 127558718603428)) (lf 3375445)))) (node (node (node (node (lf 1335443) (lf 3342687) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 954857684640268332) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120437257) (lf 8781343810401557757964) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143526599) (lf 8781623070961850581072) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695903) (lf 10201653272) (lf 1695903) (lf 1695903)) (node (lf 58827831877675) (lf 128654940913716) (lf 58827831877675) (lf 58827831877675)) (node (lf 53331750395977) (lf 8781442893991406600212) (lf 53331750395977) (lf 53331750395977)) (lf 7584211047)) (node (node (lf 1253401) (lf 15436144742) (lf 1253401) (lf 1253401)) (node (lf 97318524526761) (lf 8634103159368411021388) (lf 97318524526761) (lf 97318524526761)) (node (lf 999917878962176198) (lf 7969732118148251156512) (lf 999917878962176198) (lf 999917878962176198)) (lf 135805122822326)) (node (node (lf 2214846487) (lf 102265050841116) (lf 2214846487) (lf 2214846487)) (node (lf 105015911211163) (lf 882780298318888968) (lf 105015911211163) (lf 105015911211163)) (node (lf 1004422578034032798) (lf 7305703380186586021930) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3162411))) (node (node (node (lf 40133852209157) (lf 3228009) (lf 40133852209157) (lf 40133852209157)) (node (lf 100617059377319) (lf 126455380754476) (lf 100617059377319) (lf 100617059377319)) (node (lf 99740291233317385788735498) (lf 7305703363693911605260) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 62129454243913)) (node (node (lf 11879456909) (lf 1035920282332479528) (lf 11879456909) (lf 11879456909)) (node (lf 1053944578930204834) (lf 8855464076158700388406) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1008921229322190992) (lf 999883785980035094) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 8855513644349823500462)) (node (node (lf 119307817394325) (lf 92369177608216) (lf 119307817394325) (lf 119307817394325)) (node (lf 12282405043) (lf 8634103163766457532500) (lf 12282405043) (lf 12282405043)) (node (lf 12691792317210438467608) (lf 7969849211738563002400) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3178761)) (node (node (lf 1318945) (lf 8486511165991677591580) (lf 1318945) (lf 1318945)) (node (lf 105015844192414) (lf 8191147077034557440008) (lf 105015844192414) (lf 105015844192414)) (node (lf 123709622460577) (lf 7674728336952530599984) (lf 123709622460577) (lf 123709622460577)) (lf 3506491))) (node (node (node (lf 614411) (lf 3473779) (lf 614411) (lf 614411)) (node (lf 3288670247) (lf 1008905279020531764) (lf 3288670247) (lf 3288670247)) (node (lf 114912724082885) (lf 720657306387398676) (lf 114912724082885) (lf 114912724082885)) (lf 131957033582760)) (node (node (lf 12013756563) (lf 1053944574500093963) (lf 12013756563) (lf 12013756563)) (node (lf 96768634421388) (lf 8855401027962940342330) (lf 96768634421388) (lf 96768634421388)) (node (lf 981902380739747986) (lf 1071953475719790614) (lf 981902380739747986) (lf 981902380739747986)) (lf 132507192074417)) (node (node (lf 102814874558611) (lf 1080947480969412632) (lf 102814874558611) (lf 102814874558611)) (node (lf 12148162724) (lf 125358687682646) (lf 12148162724) (lf 12148162724)) (node (lf 122610245066955) (lf 8191327234213792120864) (lf 122610245066955) (lf 122610245066955)) (lf 3326223)) (node (node (lf 1008894837821505688) (lf 94569274638376) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 97926681079912863791333380) (lf 7674755336560062316552) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778806341) (lf 7969903271426765963326) (lf 6778806341) (lf 6778806341)) (lf 3408201))) (node (node (node (lf 647185) (lf 98965106622475) (lf 647185) (lf 647185)) (node (lf 97318121824421) (lf 117659824472116) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449731147) (lf 7674566191972782178324) (lf 7449731147) (lf 7449731147)) (lf 130857655943338)) (node (node (lf 117108525703317) (lf 1080980467862077524) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 1053962166686400584) (lf 11745452199) (lf 11745452199)) (node (lf 52232775721031) (lf 1071965570347876374) (lf 52232775721031) (lf 52232775721031)) (lf 2023651)) (node (node (lf 18143888187405) (lf 125354526933016) (lf 18143888187405) (lf 18143888187405)) (node (lf 1107989974220161190) (lf 128657893703776) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6376087583) (lf 8560081975002093977638) (lf 6376087583) (lf 6376087583)) (lf 3375389)) (node (node (lf 15235113123) (lf 117659019165736) (lf 15235113123) (lf 15235113123)) (node (lf 117661570228358) (lf 7231790286609372577804) (lf 117661570228358) (lf 117661570228358)) (node (lf 61029942616135) (lf 8191327254005001420868) (lf 61029942616135) (lf 61029942616135)) (lf 3490133))))) (node (node (node (node (node (lf 286725) (lf 3490135) (lf 286725) (lf 286725)) (node (lf 55528894275589) (lf 128654135607336) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933166964805) (lf 8191020978444014092300) (lf 48933166964805) (lf 48933166964805)) (node (lf 65427854647335) (lf 8191327255104513048646) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 647199) (lf 125353386082315) (lf 647199) (lf 647199)) (node (lf 128104447402121) (lf 8412724202890844700724) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027448519) (lf 7305649324896429572116) (lf 14027448519) (lf 14027448519)) (lf 876621)) (node (node (lf 954862087250813074) (lf 1080981567373705302) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16040583343) (lf 15033172040) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215151174) (lf 1044953867785797654) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1728691)) (node (node (lf 88521223397525) (lf 8633832917002489233436) (lf 88521223397525) (lf 88521223397525)) (node (lf 434201) (lf 131956697071716) (lf 434201) (lf 434201)) (node (lf 123710025195727) (lf 8560145025396877279270) (lf 123710025195727) (lf 123710025195727)) (lf 3522845))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 1026919682631049378) (lf 8412634126500250615852) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933703852041) (lf 7674566187574735667212) (lf 48933703852041) (lf 48933703852041)) (node (lf 135805189808295) (lf 8781695132953935151192) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 2214731789) (lf 954848888546885643) (lf 2214731789) (lf 2214731789)) (node (lf 102816082665643) (lf 8855274924974350483510) (lf 102816082665643) (lf 102816082665643)) (node (lf 101553310987325458780586000) (lf 7674737328758622568468) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 7449927727)) (node (node (lf 48930482233367) (lf 15704342539) (lf 48930482233367) (lf 48930482233367)) (node (lf 132503030833297) (lf 128656551526476) (lf 132503030833297) (lf 132503030833297)) (node (lf 1777753) (lf 8781415878990712094752) (lf 1777753) (lf 1777753)) (lf 210014103650366)) (node (node (lf 6375596059) (lf 10469572636) (lf 6375596059) (lf 6375596059)) (node (lf 855786745484361882) (lf 6493974564656153624584) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332287299617) (lf 8781505956480817807402) (lf 53332287299617) (lf 53332287299617)) (lf 3178801))) (node (node (node (lf 79791760605864921497911300) (lf 3457387) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875364007) (lf 8264961099116549947444) (lf 127005875364007) (lf 127005875364007)) (node (lf 119860593524939) (lf 7674701295563557027852) (lf 119860593524939) (lf 119860593524939)) (lf 13282160193960349040712)) (node (node (lf 11879587985) (lf 954862086109429812) (lf 11879587985) (lf 11879587985)) (node (lf 24741897609229) (lf 131953610063926) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 972865486348091414) (lf 5839167571) (lf 5839167571)) (lf 7584211049)) (node (node (lf 118757994471572) (lf 94568200896536) (lf 118757994471572) (lf 118757994471572)) (node (lf 12282388643) (lf 126458065109076) (lf 12282388643) (lf 12282388643)) (node (lf 123159866687700) (lf 7969876233336327274528) (lf 123159866687700) (lf 123159866687700)) (lf 3326217)) (node (node (lf 6509830169) (lf 8855464061865049227292) (lf 6509830169) (lf 6509830169)) (node (lf 516129) (lf 7969849198544423469064) (lf 516129) (lf 516129)) (node (lf 6913040483) (lf 7969930285327948841008) (lf 6913040483) (lf 6913040483)) (lf 3522881))) (node (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 57727112241161) (lf 112162266251316) (lf 57727112241161) (lf 57727112241161)) (node (lf 936861435992506508) (lf 7010456383720266088468) (lf 936861435992506508) (lf 936861435992506508)) (lf 7449960491)) (node (node (lf 46731190542357) (lf 117656804573256) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449485359) (lf 8634085135074296856634) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522515988) (lf 999903577189629974) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 16175145137)) (node (node (lf 120409073901723) (lf 8634031073187070640152) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228309031) (lf 8412724223781565628506) (lf 4228309031) (lf 4228309031)) (node (lf 122060489244826) (lf 7969786163542802956324) (lf 122060489244826) (lf 122060489244826)) (lf 3211543)) (node (node (lf 2617548835) (lf 100066832859176) (lf 2617548835) (lf 2617548835)) (node (lf 125358554316997) (lf 8560262102494514708488) (lf 125358554316997) (lf 125358554316997)) (node (lf 6778560549) (lf 8781650082664010203198) (lf 6778560549) (lf 6778560549)) (lf 3293515)))) (node (node (node (node (lf 548875) (lf 3391835) (lf 548875) (lf 548875)) (node (lf 99517145063587) (lf 6863008545114027376684) (lf 99517145063587) (lf 99517145063587)) (node (lf 57729796874311) (lf 882782497342144524) (lf 57729796874311) (lf 57729796874311)) (node (lf 108203214782563847118569510) (lf 8781650087062056714310) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1302673) (lf 810731504870522904) (lf 1302673) (lf 1302673)) (node (lf 128104984289417) (lf 8486529193584326639668) (lf 128104984289417) (lf 128104984289417)) (node (lf 14966972619) (lf 8781415872393642328084) (lf 14966972619) (lf 14966972619)) (lf 925741)) (node (node (lf 47830836387863) (lf 1026943869403299936) (lf 47830836387863) (lf 47830836387863)) (node (lf 26941055115281) (lf 15435874376) (lf 26941055115281) (lf 26941055115281)) (node (lf 119311441748167) (lf 6494019610548032061466) (lf 119311441748167) (lf 119311441748167)) (lf 974935)) (node (node (lf 720662262378037388) (lf 8633886960198017777692) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 34638576050203) (lf 5460866824533992112136) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245099727) (lf 8191246172719034187814) (lf 122610245099727) (lf 122610245099727)) (lf 3309861))) (node (node (node (lf 188423) (lf 3506533) (lf 188423) (lf 188423)) (node (lf 88858040197222780681601030) (lf 8043744281021662281772) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99135164195684672269221896) (lf 7969732107153134878732) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 9076843046387410583718)) (node (node (lf 3288473609) (lf 1053928081825431563) (lf 3288473609) (lf 3288473609)) (node (lf 129205167038635) (lf 12214403126) (lf 129205167038635) (lf 129205167038635)) (node (lf 123709085573325) (lf 8191291198819703324692) (lf 123709085573325) (lf 123709085573325)) (lf 132507192090799)) (node (node (lf 2214797333) (lf 702645109585575960) (lf 2214797333) (lf 2214797333)) (node (lf 8855234388183685070992) (lf 117661971955796) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53332287348809) (lf 7674638256163890004000) (lf 53332287348809) (lf 53332287348809)) (lf 3187075)) (node (node (lf 10805829787) (lf 116558702215196) (lf 10805829787) (lf 10805829787)) (node (lf 516151) (lf 7969714090555602108424) (lf 516151) (lf 516151)) (node (lf 1585320401054597152) (lf 8191327239711350259754) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3326257))) (node (node (node (lf 756688309946753158) (lf 3285391) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 8486322024707362447494) (lf 8264979113515059462196) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1679437) (lf 7969885229540465754124) (lf 1679437) (lf 1679437)) (lf 13282160193960214593576)) (node (node (lf 1204243) (lf 1053941275965161483) (lf 1204243) (lf 1204243)) (node (lf 97318390292621) (lf 7896161328929044070458) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 1071950177184858134) (lf 6107619411) (lf 6107619411)) (lf 62129856716849)) (node (node (lf 1269787) (lf 8633886957998994522136) (lf 1269787) (lf 1269787)) (node (lf 6863008549520194945170) (lf 8412697199984778100822) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123159866671256) (lf 7969885240535582031904) (lf 123159866671256) (lf 123159866671256)) (lf 3260685)) (node (node (lf 123705863954585) (lf 8855491083462813499420) (lf 123705863954585) (lf 123705863954585)) (node (lf 4765294659) (lf 7969876220142187741192) (lf 4765294659) (lf 4765294659)) (node (lf 15772459235) (lf 8781623053369664536624) (lf 15772459235) (lf 15772459235)) (lf 3162439))) (node (node (node (lf 112711552966797) (lf 3383707) (lf 112711552966797) (lf 112711552966797)) (node (lf 2751766537) (lf 8855392017465150701620) (lf 2751766537) (lf 2751766537)) (node (lf 1695823) (lf 6051252713483388846100) (lf 1695823) (lf 1695823)) (lf 13355938164155175485482)) (node (node (lf 86321931657363) (lf 13690830855) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243495) (lf 126456320278586) (lf 4228243495) (lf 4228243495)) (node (lf 117112149942421) (lf 909834881834975254) (lf 117112149942421) (lf 117112149942421)) (lf 974947)) (node (node (lf 981886983952629915) (lf 117657945423896) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015642841255) (lf 126458467762266) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332690034775) (lf 8191246171619522560036) (lf 53332690034775) (lf 53332690034775)) (lf 3326231)) (node (node (lf 11476967587) (lf 1053934678895558696) (lf 11476967587) (lf 11476967587)) (node (lf 56630687883331) (lf 5682263784414951669772) (lf 56630687883331) (lf 56630687883331)) (node (lf 125909316706469) (lf 8191246189211708604484) (lf 125909316706469) (lf 125909316706469)) (lf 3244369)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 8486340038001930223660) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729259986953) (lf 7010456379322219577356) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407277777063) (lf 8191327257303536304202) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1433735) (lf 981868290710913048) (lf 1433735) (lf 1433735)) (node (lf 1044931881915957384) (lf 8855473082258443518004) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 16040845519) (lf 7674638249566820237332) (lf 16040845519) (lf 16040845519)) (lf 1957999)) (node (node (lf 84023517546404981246148614) (lf 1080989263955099748) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7583703081) (lf 117661435084876) (lf 7583703081) (lf 7583703081)) (node (lf 122609976631495) (lf 7969876230037792391194) (lf 122609976631495) (lf 122609976631495)) (lf 16577781975)) (node (node (lf 87971467526284) (lf 8264979100320919928860) (lf 87971467526284) (lf 87971467526284)) (node (lf 1414162721943142426) (lf 7969660047360073564168) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1008928926708973726) (lf 8781623047872106397734) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3260711))) (node (node (node (lf 1368199) (lf 3457383) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 8634103141776224976940) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979639883) (lf 8781415867995595816972) (lf 58829979639883) (lf 58829979639883)) (lf 62129454243941)) (node (node (lf 5436219409) (lf 10469212171) (lf 5436219409) (lf 5436219409)) (node (lf 837765199746654370) (lf 117659958689846) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 132505178579089) (lf 8781623037976501747732) (lf 132505178579089) (lf 132505178579089)) (lf 131407411994799)) (node (node (lf 5972959257) (lf 85772107743256) (lf 5972959257) (lf 5972959257)) (node (lf 1466419) (lf 8486511196778003169364) (lf 1466419) (lf 1466419)) (node (lf 53332287332377) (lf 7231979448788838760480) (lf 53332287332377) (lf 53332287332377)) (lf 3318163)) (node (node (lf 14966579355) (lf 8412697168098940895260) (lf 14966579355) (lf 14966579355)) (node (lf 105015911309471) (lf 7010510420318724866056) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321425) (lf 8191210149419573297200) (lf 15101321425) (lf 15101321425)) (lf 3391803))) (node (node (node (lf 106507) (lf 3359091) (lf 106507) (lf 106507)) (node (lf 2751782949) (lf 8855274923874838855732) (lf 2751782949) (lf 2751782949)) (node (lf 42336231399437) (lf 8781587004781436207116) (lf 42336231399437) (lf 42336231399437)) (lf 132506789388457)) (node (node (lf 10403094675) (lf 954863185621057590) (lf 10403094675) (lf 10403094675)) (node (lf 96768634470564) (lf 8634031091878768312378) (lf 96768634470564) (lf 96768634470564)) (node (lf 14698602707) (lf 936845484885409814) (lf 14698602707) (lf 14698602707)) (lf 62129454063665)) (node (node (lf 87421711769747) (lf 102264782405656) (lf 87421711769747) (lf 87421711769747)) (node (lf 3557072917) (lf 123159664394326) (lf 3557072917) (lf 3557072917)) (node (lf 1558297154224275482) (lf 8191291205416773091360) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244303)) (node (node (lf 123705863905425) (lf 7895981175048344272936) (lf 123705863905425) (lf 123705863905425)) (node (lf 55530505183301) (lf 7969885227341442498568) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772442787) (lf 7969885257028256448574) (lf 15772442787) (lf 15772442787)) (lf 3293511))) (node (node (node (lf 112161730035853) (lf 3506559) (lf 112161730035853) (lf 112161730035853)) (node (lf 7046832169) (lf 8412679166894570913844) (lf 7046832169) (lf 7046832169)) (node (lf 7449747535) (lf 7010483405318030360596) (lf 7449747535) (lf 7449747535)) (lf 129207851638955)) (node (node (lf 117108525670547) (lf 1026937272333533268) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702695) (lf 14227767368) (lf 11879702695) (lf 11879702695)) (node (lf 117112082825364) (lf 936857579513495574) (lf 117112082825364) (lf 117112082825364)) (lf 811059)) (node (node (lf 18143888236565) (lf 8634085116382599184408) (lf 18143888236565) (lf 18143888236565)) (node (lf 135252682399922) (lf 125359358771296) (lf 135252682399922) (lf 135252682399922)) (node (lf 6510338079) (lf 8191291207615796346916) (lf 6510338079) (lf 6510338079)) (lf 3277083)) (node (node (lf 12013854883) (lf 8634031081983163662376) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 6272559594774731063308) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 125909249589412) (lf 8191291225207982391364) (lf 125909249589412) (lf 125909249589412)) (lf 3391829)))) (node (node (node (node (lf 10872832134) (lf 3375457) (lf 10872832134) (lf 10872832134)) (node (lf 125906229502117) (lf 963864884029227052) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745221) (lf 6493974566855176880140) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407143526567) (lf 8560289163674697580624) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695919) (lf 810733703893778460) (lf 1695919) (lf 1695919)) (node (lf 90067113590792198824411146) (lf 131953475846196) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62127843418185) (lf 7674701299961603538964) (lf 62127843418185) (lf 62127843418185)) (lf 7449960551)) (node (node (lf 18143619768341) (lf 15435874315) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030849709) (lf 8855464088253328293964) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108007568621101266) (lf 8191093047033168429088) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 7449862207)) (node (node (lf 4228128799) (lf 981870486714122268) (lf 4228128799) (lf 4228128799)) (node (lf 104466155454634) (lf 891787497707847688) (lf 104466155454634) (lf 104466155454634)) (node (lf 1843297) (lf 7674638261661448142890) (lf 1843297) (lf 1843297)) (lf 3195179))) (node (node (node (lf 40134926016521) (lf 3309929) (lf 40134926016521) (lf 40134926016521)) (node (lf 127005338443943) (lf 8855491092258906521644) (lf 127005338443943) (lf 127005338443943)) (node (lf 120410416455883) (lf 7674638245168773726220) (lf 120410416455883) (lf 120410416455883)) (lf 62129454243881)) (node (node (lf 14026940557) (lf 11275395112) (lf 14026940557) (lf 14026940557)) (node (lf 1053944579064422562) (lf 125356540198966) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1080978823360118928) (lf 792721498568917014) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 1080995317913600174)) (node (node (lf 119307280490633) (lf 6641602569237720039448) (lf 119307280490633) (lf 119307280490633)) (node (lf 12550840499) (lf 8855464092651374805076) (lf 12550840499) (lf 12550840499)) (node (lf 123709622509781) (lf 8191210140623480274976) (lf 123709622509781) (lf 123709622509781)) (lf 3211529)) (node (node (lf 2214846493) (lf 8634085118581622439964) (lf 2214846493) (lf 2214846493)) (node (lf 105015844126878) (lf 8560081958509419560968) (lf 105015844126878) (lf 105015844126878)) (node (lf 15101272225) (lf 7969876242132420296752) (lf 15101272225) (lf 15101272225)) (lf 3522875))) (node (node (node (lf 1155085) (lf 3506547) (lf 1155085) (lf 1155085)) (node (lf 26940786663433) (lf 1053941275965325364) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724082829) (lf 792714901499068436) (lf 114912724082829) (lf 114912724082829)) (lf 131957033566376)) (node (node (lf 14161240211) (lf 1080966172666970123) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 117660227125306) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 882809985133166614) (lf 1744981) (lf 1744981)) (lf 16175194321)) (node (node (lf 120407060603027) (lf 10201137176) (lf 120407060603027) (lf 120407060603027)) (node (lf 12148162708) (lf 8855473100950141190230) (lf 12148162708) (lf 12148162708)) (node (lf 122610245066907) (lf 8560262115688654241824) (lf 122610245066907) (lf 122610245066907)) (lf 3522835)) (node (node (lf 1008894837821505680) (lf 810740296735686696) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125908377247941) (lf 7969930263337716285448) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778806309) (lf 8191264200311683235902) (lf 6778806309) (lf 6778806309)) (lf 3424585))) (node (node (node (lf 253963) (lf 9060286475) (lf 253963) (lf 253963)) (node (lf 92919941079177) (lf 8265123228703135580212) (lf 92919941079177) (lf 92919941079177)) (node (lf 6375989319) (lf 7969714097152671875092) (lf 6375989319) (lf 6375989319)) (lf 129207784521898)) (node (node (lf 117110136316053) (lf 1080980466318344203) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226795) (lf 14630469704) (lf 12819226795) (lf 12819226795)) (node (lf 52232775720983) (lf 936859778536783894) (lf 52232775720983) (lf 52232775720983)) (lf 2023635)) (node (node (lf 1279039888305635348) (lf 126454038577176) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 450613) (lf 131956428636256) (lf 450613) (lf 450613)) (node (lf 6376054863) (lf 7231979452087373643814) (lf 6376054863) (lf 6376054863)) (lf 3391773)) (node (node (lf 8338730055520019054755) (lf 119858042454056) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 126457663250566) (lf 7305577262904345001996) (lf 126457663250566) (lf 126457663250566)) (node (lf 61029942616103) (lf 8560262135479863541828) (lf 61029942616103) (lf 61029942616103)) (lf 3539285))))) (node (node (node (node (node (lf 548869) (lf 3277145) (lf 548869) (lf 548869)) (node (lf 88253503491431971867082756) (lf 131952670539816) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729259987013) (lf 8559955859918876213260) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214782563847118798918) (lf 8560262136579375169606) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 647215) (lf 128651921014795) (lf 647215) (lf 647215)) (node (lf 97318121808009) (lf 8486511179185817124916) (lf 97318121808009) (lf 97318121808009)) (node (lf 14966989007) (lf 8191093040436098662420) (lf 14966989007) (lf 14966989007)) (lf 876589)) (node (node (lf 954862087519248530) (lf 14362402902) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8781505959783715651750) (lf 1035953265466703944) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511432038939215151126) (lf 1071984262045827094) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 135255098540210)) (node (node (lf 88521223397517) (lf 92369446043676) (lf 88521223397517) (lf 88521223397517)) (node (lf 335897) (lf 128658296356966) (lf 335897) (lf 335897)) (node (lf 123710025195679) (lf 8781505954281794551846) (lf 123710025195679) (lf 123710025195679)) (lf 3178785))) (node (node (node (lf 1409392645) (lf 3539297) (lf 1409392645) (lf 1409392645)) (node (lf 1026919682631073957) (lf 8855355984270085161004) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 57729796874249) (lf 7969714092754625363980) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266394310) (lf 8781695136252470034526) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3288473613) (lf 1008892084880637959) (lf 3288473613) (lf 3288473613)) (node (lf 129204361732267) (lf 102266795671606) (lf 129204361732267) (lf 129204361732267)) (node (lf 101553901283135817486237712) (lf 8191246162823429537812) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 110620845065368920025317422)) (node (node (lf 1677910025) (lf 16107233392) (lf 1677910025) (lf 1677910025)) (node (lf 132503030800529) (lf 131955086458956) (lf 132503030800529) (lf 132503030800529)) (node (lf 53332287348821) (lf 7010555469509138186272) (lf 53332287348821) (lf 53332287348821)) (lf 1974497)) (node (node (lf 4228112407) (lf 112160655638556) (lf 4228112407) (lf 4228112407)) (node (lf 1564735) (lf 7231844327605877866504) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 7674737340853250474026) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211569))) (node (node (node (lf 79791760605869319544422404) (lf 3506539) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 6715398561535624495238) (lf 8412535051706494795828) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128656686547147) (lf 7969849200743446724620) (lf 128656686547147) (lf 128656686547147)) (lf 108807456308923179341512744)) (node (node (lf 14027071633) (lf 1008905279020367883) (lf 14027071633) (lf 14027071633)) (node (lf 3020251173) (lf 954865381221662778) (lf 3020251173) (lf 3020251173)) (node (lf 6107603027) (lf 1044923081459761174) (lf 6107603027) (lf 6107603027)) (lf 7584210993)) (node (node (lf 118757524668552) (lf 810731500642664472) (lf 118757524668552) (lf 118757524668552)) (node (lf 12282388627) (lf 8855491114249139077204) (lf 12282388627) (lf 12282388627)) (node (lf 1008925627905638552) (lf 8191237162221244547104) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3178765)) (node (node (lf 87046200935750735069642768) (lf 125354795368476) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4228259873) (lf 8560145008904202862600) (lf 4228259873) (lf 4228259873)) (node (lf 7181475939) (lf 8781587024572645507120) (lf 7181475939) (lf 7181475939)) (lf 3547567))) (node (node (node (lf 95118293082253) (lf 3219847) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288670245) (lf 8412670159695316156468) (lf 3288670245) (lf 3288670245)) (node (lf 114362968260748) (lf 7305604288900155785236) (lf 114362968260748) (lf 114362968260748)) (lf 61030076801099)) (node (node (lf 46732801155093) (lf 123154362794056) (lf 46732801155093) (lf 46732801155093)) (node (lf 3154468903) (lf 123157785346106) (lf 3154468903) (lf 3154468903)) (node (lf 1531270608053633044) (lf 1044939574134423574) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 132506789224625)) (node (node (lf 120409073868947) (lf 116558433779736) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228309015) (lf 123159932829786) (lf 4228309015) (lf 4228309015)) (node (lf 122060489179290) (lf 8191147092427720228900) (lf 122060489179290) (lf 122060489179290)) (lf 3227927)) (node (node (lf 2885984291) (lf 8264979106917989695528) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 8781623031379431981064) (lf 1630279) (lf 1630279)) (node (lf 13134550210374361710628) (lf 8781695118660283990078) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3342667)))) (node (node (node (node (lf 286739) (lf 3440987) (lf 286739) (lf 286739)) (node (lf 125905424130211) (lf 819749695013699628) (lf 125905424130211) (lf 125905424130211)) (node (lf 44535120453641) (lf 909804095509020684) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608643271) (lf 8781695123058330501190) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1433745) (lf 83571943997464) (lf 1433745) (lf 1433745)) (node (lf 792726454291169416) (lf 8634103146174271488052) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16040714443) (lf 7010555462912068419604) (lf 16040714443) (lf 16040714443)) (lf 827469)) (node (node (lf 47832447000599) (lf 1053965467167572064) (lf 47832447000599) (lf 47832447000599)) (node (lf 62125695672361) (lf 15704342600) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110881991) (lf 7969849208440028119066) (lf 122610110881991) (lf 122610110881991)) (lf 974903)) (node (node (lf 87971467575444) (lf 98966515908636) (lf 87971467575444) (lf 87971467575444)) (node (lf 1414164371814629418) (lf 7969624018563054534664) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245099679) (lf 7674755353052736733222) (lf 122610245099679) (lf 122610245099679)) (lf 3162407))) (node (node (node (lf 319495) (lf 3359079) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 117659287601196) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99135754527523827993837576) (lf 8191093036038052151308) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 9076870068535266164902)) (node (node (lf 5435957257) (lf 1080949681536499740) (lf 5435957257) (lf 5435957257)) (node (lf 102816082649251) (lf 112162400469046) (lf 102816082649251) (lf 102816082649251)) (node (lf 132505178595533) (lf 8781587009179482718228) (lf 132505178595533) (lf 132505178595533)) (lf 132507192058063)) (node (node (lf 1677893641) (lf 8412417942723020161048) (lf 1677893641) (lf 1677893641)) (node (lf 1080961229026328720) (lf 8412697198885266473044) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332287348761) (lf 7969786161343779700768) (lf 53332287348761) (lf 53332287348761)) (lf 3227907)) (node (node (lf 12819112095) (lf 8412679153700431380508) (lf 12819112095) (lf 12819112095)) (node (lf 516143) (lf 8191075019440519381000) (lf 516143) (lf 516143)) (node (lf 123710025179345) (lf 8781623050071129653290) (lf 123710025179345) (lf 123710025179345)) (lf 3391797))) (node (node (node (lf 83572548509830) (lf 3309935) (lf 83572548509830) (lf 83572548509830)) (node (lf 8486322024707295297670) (lf 8412553066105004310580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 8191246158425383026700) (lf 44535388921925) (lf 44535388921925)) (lf 132506789404901)) (node (node (lf 1543675923) (lf 1080962874132037643) (lf 1543675923) (lf 1543675923)) (node (lf 95119232770189) (lf 8265096210403906191418) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430150867) (lf 855780690384781334) (lf 14430150867) (lf 14430150867)) (lf 7584161873)) (node (node (lf 50031738724379) (lf 98966247473176) (lf 50031738724379) (lf 50031738724379)) (node (lf 1482805) (lf 8634058128869695373398) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 8191246169420499304480) (lf 1794139) (lf 1794139)) (lf 3293453)) (node (node (lf 88521223381137) (lf 128653330300956) (lf 88521223381137) (lf 88521223381137)) (node (lf 5033746499) (lf 8191237149027105013768) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 7305793463174249873470) (lf 15369789603) (lf 15369789603)) (lf 3211591))) (node (node (node (lf 94568470151309) (lf 3408255) (lf 94568470151309) (lf 94568470151309)) (node (lf 7046766629) (lf 116560312827956) (lf 7046766629) (lf 7046766629)) (node (lf 5436465227) (lf 6125039689778361270292) (lf 5436465227) (lf 5436465227)) (lf 131407411962059)) (node (node (lf 99516071190675) (lf 13690830859) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 128655343566906) (lf 7449468967) (lf 7449468967)) (node (lf 119311307415701) (lf 936856480001851414) (lf 119311307415701) (lf 119311307415701)) (lf 974931)) (node (node (lf 981886983818403986) (lf 8265123213309972791320) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 135802505322663) (lf 128657491050586) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510338139) (lf 8781541981979301953572) (lf 6510338139) (lf 6510338139)) (lf 3162395)) (node (node (lf 12013838499) (lf 1080956277062434856) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 5903624713299868942348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108474179749) (lf 8560181070686570725444) (lf 128108474179749) (lf 128108474179749)) (lf 3293521)))) (node (node (node (node (lf 1204359) (lf 3277151) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 8633913990591875072044) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933703852101) (lf 7305604284502109274124) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805324288199) (lf 8191327260602071187536) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1695879) (lf 1008889888475185176) (lf 1695879) (lf 1695879)) (node (lf 1044931881915941000) (lf 126455917625396) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8781650092566125297862) (lf 7969786154746709934100) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129856929895)) (node (node (lf 84023517546408279848181766) (lf 15301927012) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 62125695639569) (lf 119860458373196) (lf 62125695639569) (lf 62125695639569)) (node (lf 135804653068487) (lf 8191327230915257237530) (lf 135804653068487) (lf 135804653068487)) (lf 16577781943)) (node (node (lf 1302559) (lf 8412553052910864777244) (lf 1302559) (lf 1302559)) (node (lf 105015911276715) (lf 720650709317632008) (lf 105015911276715) (lf 105015911276715)) (node (lf 1008928926708908190) (lf 8560289140584953397286) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3309863))) (node (node (node (lf 1630343) (lf 3178857) (lf 1630343) (lf 1630343)) (node (lf 100616656707747) (lf 8855464070661142249516) (lf 100616656707747) (lf 100616656707747)) (node (lf 99739700883462732043010058) (lf 7010555458514021908492) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 57731273498697)) (node (node (lf 9731940489) (lf 810740300963545128) (lf 9731940489) (lf 9731940489)) (node (lf 1053937981860438178) (lf 119858981978166) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 132506252353681) (lf 8781650059574266019860) (lf 132506252353681) (lf 132506252353681)) (lf 1080995317913796814)) (node (node (lf 5972893705) (lf 6862945483724127797272) (lf 5972893705) (lf 5972893705)) (node (lf 3959857203) (lf 8634085149367948017748) (lf 3959857203) (lf 3959857203)) (node (lf 48933972287513) (lf 7305766425083811184672) (lf 48933972287513) (lf 48933972287513)) (lf 3350935)) (node (node (lf 14966841503) (lf 119857237147676) (lf 14966841503) (lf 14966841503)) (node (lf 860289795624386718) (lf 8560036922513145774088) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025113761) (lf 8560145030894435418160) (lf 123710025113761) (lf 123710025113761)) (lf 3440955))) (node (node (node (lf 221195) (lf 3391859) (lf 221195) (lf 221195)) (node (lf 22542605918217) (lf 102266661453876) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436448837) (lf 8191327223218675843084) (lf 5436448837) (lf 5436448837)) (lf 131957033582820)) (node (node (lf 12013707411) (lf 12214919222) (lf 12013707411) (lf 12013707411)) (node (lf 96768634470540) (lf 8855392020763685584954) (lf 96768634470540) (lf 96768634470540)) (node (lf 14430134419) (lf 972874282441244694) (lf 14430134419) (lf 14430134419)) (lf 16175194345)) (node (node (lf 102815008792731) (lf 963853888912949272) (lf 102815008792731) (lf 102815008792731)) (node (lf 1387137825643986964) (lf 8486529212276024311894) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558297154224209946) (lf 8560226086891635212320) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3260687)) (node (node (lf 725166411895472272) (lf 8264916056523206393896) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 55531042054213) (lf 8191246156226359771144) (lf 55531042054213) (lf 55531042054213)) (node (lf 1053968771944571042) (lf 8560181067388035842110) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3342663))) (node (node (node (lf 253969) (lf 3539327) (lf 253969) (lf 253969)) (node (lf 57727649128457) (lf 8634040095779488186420) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302214727) (lf 7231844334202947633172) (lf 5302214727) (lf 5302214727)) (lf 130857656139978)) (node (node (lf 117110136283283) (lf 1053958870097805396) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819243183) (lf 1026938369496236104) (lf 12819243183) (lf 12819243183)) (node (lf 118761551593620) (lf 972886377069330454) (lf 118761551593620) (lf 118761551593620)) (lf 679987)) (node (node (lf 18143888236557) (lf 8855446045267516456984) (lf 18143888236557) (lf 18143888236557)) (node (lf 135252212596902) (lf 8855473106447699329120) (lf 135252212596902) (lf 135252212596902)) (node (lf 6376087639) (lf 8191327236412815376420) (lf 6376087639) (lf 6376087639)) (lf 3293467)) (node (node (lf 15235080355) (lf 116559507521576) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 6493920523659648335884) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127558718357668) (lf 8560226106682844512324) (lf 127558718357668) (lf 127558718357668)) (lf 3424597)))) (node (node (node (node (lf 872488965) (lf 3408225) (lf 872488965) (lf 872488965)) (node (lf 810742502202319010) (lf 981879282807144492) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 48933166948361) (lf 7010483400919983849484) (lf 48933166948361) (lf 48933166948361)) (node (lf 127008828350631) (lf 8781650092559614853200) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 927837191354318982) (lf 810733698323546123) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 90068884478223274941366282) (lf 8043618185729653817398) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192781) (lf 8560145015501272629268) (lf 62128917192781) (lf 62128917192781)) (lf 61030076833839)) (node (node (lf 1677910037) (lf 1080992562489983082) (lf 1677910037) (lf 1677910037)) (node (lf 132503030849705) (lf 125358016593996) (lf 132503030849705) (lf 132503030849705)) (node (lf 1108004270019068102) (lf 7010510433512864399392) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 210014640652382)) (node (node (lf 6375612447) (lf 1026906483658915868) (lf 6375612447) (lf 6375612447)) (node (lf 104466155454618) (lf 936823494652641288) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332690018385) (lf 7969786166841337839658) (lf 53332690018385) (lf 53332690018385)) (lf 3244331))) (node (node (node (lf 40134926082057) (lf 3342697) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875314855) (lf 128654404042796) (lf 127005875314855) (lf 127005875314855)) (node (lf 129206509478091) (lf 7969786150348663422988) (lf 129206509478091) (lf 129206509478091)) (lf 57731273269289)) (node (node (lf 10805715081) (lf 11543830572) (lf 10805715081) (lf 10805715081)) (node (lf 1417261) (lf 8855473083357955145782) (lf 1417261) (lf 1417261)) (node (lf 1080987069898670224) (lf 882793492458504214) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 1080995317645164718)) (node (node (lf 119307817394313) (lf 7822194189957278826520) (lf 119307817394313) (lf 119307817394313)) (node (lf 12148170915) (lf 125358553464916) (lf 12148170915) (lf 12148170915)) (node (lf 119311441764505) (lf 8560145022098342395936) (lf 119311441764505) (lf 119311441764505)) (lf 3227913)) (node (node (lf 2214830105) (lf 123155772080156) (lf 2214830105) (lf 2214830105)) (node (lf 105015575691422) (lf 7231979435594699227144) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101206689) (lf 7674737344151785357360) (lf 15101206689) (lf 15101206689)) (lf 3350935))) (node (node (node (lf 42334217805837) (lf 3539315) (lf 42334217805837) (lf 42334217805837)) (node (lf 57727649128487) (lf 1080962874132201524) (lf 57727649128487) (lf 57727649128487)) (node (lf 112713566560397) (lf 882786895388655636) (lf 112713566560397) (lf 112713566560397)) (lf 1925227)) (node (node (lf 945853788618653843) (lf 12483354682) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 3288719403) (lf 119859250413626) (lf 3288719403) (lf 3288719403)) (node (lf 46734814781461) (lf 891817184522125334) (lf 46734814781461) (lf 46734814781461)) (lf 16175194289)) (node (node (lf 120409073885339) (lf 8265060162915189489688) (lf 120409073885339) (lf 120409073885339)) (node (lf 99517749035156) (lf 126458199326806) (lf 99517749035156) (lf 99517749035156)) (node (lf 122610245001371) (lf 8781623044573571514400) (lf 122610245001371) (lf 122610245001371)) (lf 3178773)) (node (node (lf 1008894837821472912) (lf 8486313014205142695976) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14228750533) (lf 8191291192222633558024) (lf 14228750533) (lf 14228750533)) (node (lf 7047258181) (lf 7969930293024530235454) (lf 7047258181) (lf 7047258181)) (lf 3457353))) (node (node (node (lf 385035) (lf 116557292929035) (lf 385035) (lf 385035)) (node (lf 128104447402149) (lf 8412697181293080428596) (lf 128104447402149) (lf 128104447402149)) (node (lf 7449731143) (lf 8191075026037589147668) (lf 7449731143) (lf 7449731143)) (lf 1071985919098699946)) (node (node (lf 117110136348821) (lf 14228185172) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452267) (lf 1026943867054456904) (lf 16040452267) (lf 16040452267)) (node (lf 48934106488855) (lf 1044949469739221014) (lf 48934106488855) (lf 48934106488855)) (lf 2023603)) (node (node (lf 1279039888305635340) (lf 128653061865496) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 450601) (lf 126459138850916) (lf 450601) (lf 450601)) (node (lf 6376054815) (lf 7305766428382346068006) (lf 6376054815) (lf 6376054815)) (lf 3440925)) (node (node (lf 1351717) (lf 123156577386536) (lf 1351717) (lf 1351717)) (node (lf 126458200121478) (lf 7453151215494289850380) (lf 126458200121478) (lf 126458200121478)) (node (lf 57731273252903) (lf 7969930297422576746566) (lf 57731273252903) (lf 57731273252903)) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p39394 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cea027c541009d3ee60648fb7890a027a7dac0c91f63121c04f478f8f1e01923b3c28d00a11d56015808900561d443aa886510c21cec3b380411f6204427d9c6cd094d3ec61288363048d3ebe02c8f3c9f5b1f3439d47378056016c39b8f909f571dc43e74f87879e3e1a78bcf1701113bd61738ef49f5303247d24fa78f9e1f8e43387e29f4b0bcc04f4fa3805602243a888650e7601140028f809f430c9404f4f1981123c6408947d181121d443aa886510c21cec3e88043000e0fba7cfc53d07bd3e7601a82f5013d3e5e0d180571f2d3e6e2ce84aa9f330dac3cb4f9781a23e561b58f3c9f2311bc01583cf1f213e4e0158f91881e0fc27c5cf8b01113e3e3f484a69f1b12d404f4f8b8eaa1cfc022475b8eb602227c4c02b0242044a7c3c66908753e1639f87ec8e6300ac39849d98cd227627c1c75101113e0677c822e9eff049c3cb485790d2215c37c4f7d8dce0cc27bdc02b04ae008c0204f21824202ac12e82e10f2d3c0e2d184aa8f2f00ac79088190f2e08b400780051e053c8601587430ed63c8278bcf1704653de6373832c9eef0afc19447a190321e827bac2231ee707b416b47d78f7e1f5a3c7c78f01113dc61678f6f83da087a3a9c7530111397e04484ab1cbe1d427b6c1eb043d3dae39f874a9ed30344088429d871a0a727b3c4cd0ada1552776c0351dd93d9617b83bc9ec7016414e4f6183660dea7afc86f0f6b21a43da4f5d86020ef23a7c7a110321d3a7adc0bb05a20ca27acc0bb05a201ba39ac7350fe13d5e17a82469ddb0bd47764f5590de2036434880c9ea73c6c3cf47598eb202227a8c805104a21d23fac8690fe93d3e38685710e453d360d983c09e5300cc7944f4b86720ec41c84f1181723c427a4ca310aee28ba7a3c489013d3d1624a85969e8702dc0374f05811a01ba3cec0891e0a1e723cdc8650f353d062d7851e9e7f07a430182348f2721843c9473f90c21cfa79ec02d01123c6408c4f3b816a02223d9c86d0f653ce60d78ef3818e16ec0ef47a78f3a1e9c18c474990ce1d22435cef306311ce639c886b0e453cae02c802f03d23cac14f8f378f223cd6433879c9e2f3c5c3c94f13805e3caa3c7c75110ca1d1a39bc7d70e6b022439b875a8e5b1e3c3cb872d0e6a1cec3ea8f129e671d54044473181121d443aa872d0e621cec3e88f139e260112798c08907e21d54797c8610fa13cb63cb88190fa93cae0f4822e9e53046c0274f27879e140c1fb4f25824e3bc2791c02d015a09cc09380890ea21d5439687310e761d9c790c041000604423d3c8670f4d3c7e241809e9e3b3c640444f159e2a022278dc8610ecd3c663b38f1790c21d5278ac7571d0204423d5c7350f553c4e00383f09e23062c037476390ca1d8a787c02d004602ac0908ef180820224778873a8eeb21343ba4eff9dfe1e3a786c1a102213c2e019804e9e1321943c7404d806601323b8c8670ee13c1e0f682bc8f9b21943e64f0590ce1d4a3c3c72d0f0e071a3b4c769109a1e52781c11100823c063b18eff90ca1cea77ec7350f2d3bee1808376908321a44204ef98f2e022439a87589def0bf415c4ef583d208b2779c0890f4a3bc643287509ddf023c1e04eed83d6091a029c03300a53bae01a830103d609221ddc4910b350ee61dd809907713ba604d83bc9dcf07d40fb87069dcb01a42354ee3829e05f2770c1cf03291ebe43487ae9dbf03e476c4edd818e077276dc71107d6141276cc33b06b93b5e0db83bd013a166276ac34500393b4e76485a89da339e400e4ecf8e1e1c8a766c33d06b93b2e2d38ec98fea21a440f4ec7839e03ec0c74ec5899e14fc761c0fb09e53b0619e8ebf81fa0d7275ec52d07d6382242cc8590df13aee3bf87f790c61fda405c80b10da1dea75cc0db0e0d3ade40988250f753ad63f98eb390da202a758c0c506513abe28287f30fff21b43ff4ead873e0e841a482b68f63218c3d84eab8036175a754c06903a60642753c1fb05fe0ada752c2fd05693a8e17d82b69d430f7423144c18882118a25cc4b90122130274fc5291d3b13142714e9b83de07b41d14e99873e0e8c0f68e9785fa0ada74ac51501bd3a4e01980c1050e0132748c48b08953a3e7478bdd081a2f52747ce8917c210445e9465d8e4e1972746c3191d171e3c43287a49d13108c2058bd89d0f00dc1fe871507f53a1601980bf0272013a741c7d31d0321343b44e7f87fa183c30b87069cfb0cf41ad4e7b812e007273cc1ef03e21c1a28dc7150a3639de01b848b07f939d601b848b07f539ce246844a9ccf00cc0638e669ce3125404f4e6f81b2136a736c6fb0e021472735c1b10b2539a605f80331ccf04fc02741e18116024c0ee41db83c202340ed4e6581320772731c03301820a1c0284e6180660a2c0284e5f90ca1fa272ec0ef0422007272dc2f90d7d396624584448a43148437e851a9caf147428d87151cab12142cac03707f916462ca809b0b21394e24284be9ca300cc06180509c9f06c42db84870b2d393601980c3009d392e22d84830889392624283fa9c8f085400e4e458a160512721c2ff057139060f982b4905321a44144e3f8e0a1bf471ec23f06ed38ee3118e309c7321b44354e3781ba05aa71ac4d3003938ce19c83a9071d38c60f982fb049d38be2b68e2d899a154a714c52d093638a2715c49d09422c62714c3eb0855) (ReplayFast.packedGroup 6 0x1fdc27250ad85fa0ef2855c217206942a62e7801ca14f12642d350a589a2158a7d0c31d1f41428e3d98392a143074c0e5809ea13f03fc1af509d81d2060284dc39521331ecc3bd5097855a19e284ac5cd0be5424e156839ca1230ab4847c33d0739423619b8394a11707b415b508981fe0d82843c05700aa42160e0817e896f121c25b809e9e9b131c2ac4d1185fa0e6c7a64ce5805e1f547978efd1e66002c1174cbb80b611ec412475d906a1d7265cccb90342339265cccbb197206a46884cbb834e068c0d58cbaa043031c8104ce5834a068c67250838e921f3a840c3cf082a41fe1f8907d9f5a011261bc2e505e230da835c491035a1454835855d03a6164a83dc1b1018e3ec283cc02d0a06217c7418118a0ef009c01680a520ee04743a3c7630e8d41de0bd8060a0eb0094056827708420112839c5d10ced41c6012840907e241be7d680428b1b1634836c4d50ac541ae2ae8e36a0d31b242fd86a69ef30a247bc506786ce0442832c329065e1b6c149478985ee0ca20e3c0610f12071a831c0db067a05a281ec0c1207941860d3836b0221417e2f783e0a0bb13542c18562a0b7089c110833f06b94166054802908b2019282bc4230c9541560b4816d01ba158a829c2c103ce1e9a828c73b00893c3e17381e9071a0dac787504f89fa0462826c5d50039412e2eb87068f3b0164174838d0f39412679a82a0a08f3bfc117504586d63da43b4822ca087122435f5041899e13c281fc1af077940f61468050a0773d4c1504f0f9e1e0a8281cc4c70aa540de0f28f7b1dfe08b281ac33b06b53df60648f7ca06712442005031803e106c22c80431ed6018a817c2f90dbe0cba816c369022140ae36186a6a05317342f8502785f21b6c19650258e4e0cc2811c09d097540862db81dca03f0e340d18150a03b0ef480dc3bf06860e8a80cc2f7036e3ed2738c1b71ce1405e081810901ae0d6a80ac6ab013d404e3098594a02317e42ca47898e921e22807c4ef07c5403624a8ff0a0170b842fe86cb0d4d39c61828e708ec31d843a5500986d23c34803c769046540162438598a0070da47865001866e0e3a7ffc5ed0e0d3ff622c8062802b3a0400a4ffb890a12ea7fcc50f07f53fde412875b0e761f5c022800707dd3a3617085fd0d963a341174ff58a0604627c7c8251f1d3fce3de86f89fe30c1435f4fef81e63fb6106801c9fd73a6c10f4fe986c60eda7f3c67d0b9a17541124fe58bda0f8a7f1c4f91fc317e42004fdf8e7e01127eec4930b293c3e787879e9fb70f341f84fd9860a3f5e249809e8f4f0b7c3d3829e9fab3bd43b48f0c9f73201442a4f978ec63c327c9c0b700a13e2606881990e961d1c78d876f022205441b18389076d3e1e05e846100e53e0e2f783e29f0304bc0204f3f86c60efa795cf0100813c9e0208f011e193c8618283be9e2f031c25d4f0f8f263bd2781c1211e190de638c837286e30dc437f83789d1f3cb41f84755806a1d522bcc1ab0af11e3e02a878e9d1300bc7c04e7f805e3c5a436c0371cfd1cde23b87368e5b00c4396486983363c3a28dc51b0a390a7602c829c90cf11cc781486580b63e1a431c2ed1f2d21860188f3e90bf11e4793485d8c663a3a08ec19b02391d9e01b876690b700dc7dc485983363e22429c19b1e4121462388f92909f0b9c795484d884a3a22022c02b008901060158040808f00ac02340438056010a024c02b0091054602b8150845b00bc116406580aa019214fc059053d054e02b815287e700c41f943f180620fc2030c05500c110e602d843887df00c41f743f780620fda1fac03107e908c60178230846b00bc11a422f805e08ba119c02f046504660168118822700b40894115805a045208bc02d022d04460168110886f016c21b406380aa018a150c059054110ee02d843a9093218c42c483390c620ca401c86310051f7643187dc8efb21a43be472f90c21cba41dc86110751d864308760904b21947c1472b90ca1caa3f0c86510911f1e43287e081a71f1c06947c58f8e1f123dec7c70f791e163e38784904720944114813904a204a402c82510091fee41287fa8f0720943c1484590a6211241ac85310691f7e42987de9057214c415473390da1cca417c86d105d1efe3df8850907f1efc41f481b8f7e206a404c7bf10111fc63df87f090332064427483d903220f23c6c8190f19205e4268816900f213440347cb90ce1f2a3c5c8670f151be642f86f890ab217437c475d90b61be2399c8550df1034e3ae80d2802b1ccc00a472f8e5e0052395c72b00293bd60178ef49e1b03440168f0c9eaf00d47ab4e49806e3922729c0c31ca538ee01a8e3a848f00d4123424f806a093a125c0350495092601a8248849b00d412643ff806e0ffa1fdc03707f53f4e0618e609c6300d47184fd1816e3c2a7e7c1d10e513f362e6867c9ed3068c017836b1ed13f2e01b84910a1e0fea1fec01707f915e62bb85791e793f262dd84be83b306c42d981d89f8f16cc0ed4401806e100279dc25d1e753f162cb85991eff13542b44f3b815a3dfa516c3690f2d1f9e2b88a2c8f0f1efc3f3476f90ca1dba3a8c0b100b63cec2d287870ea10476067811d02213f0e0da8fb480a300cc0284fc181aa00727dfc1eb04411e763ce82a09f7b0bfc3604fbb84a621aa3abc0bf1e15013e019804e81131d5c0444f3b88de)) (q (ReplayFast.packedGroup 6 0x2f245e9841917b147868f08bd108062f82900c037006a1c543164b9f88062e7a8f0c40d23c147fe1b58852a3fb022c0c3845f00e147ee01b91f98e021bec29151f7815a097417088251e321cec0018040a3eb104420e8bc89bdf47d46f584291bdd47d620f84211c0d47ce2048415082637f28f8c413081e105470c51ef83d23a22789c2e71e2540de12b9036a2b71c648ad51ed8622249a8f5cbd9080a2f428f4c01107ed0fa617081e505921e3c03283e90e961e4c11751e784a646ca8aed15d0c0d47966aa840f1a9d380e7018425084e381a701cdff0852380a8f1c7d31e5e3a047998009022547862038bcaa3bf172c2f951dd8e021bec28f4d09838222ca60bc7e30f2118be1768f988c5718bc37d862a8ec3066c5f5417982f61d820bac1751a1205e4611417582f605d460b51db8ec604428ecc64f0e2a46fa8ebc4410ced4756036846aa28706848a150718126022c08d81df20e11d86031876101d5474e1aa85e6a39f17147dc51c79d9213a283fc013000a41fa444c017020a442c00b8105111222440e091c68f97009402183db0f961cf28e5c4c51db5238e47180e9114141c601991ca97d3103c2068be8920305240a380f903c1239e1e6907091cb025c04980370b32473c2cb4897912e239c480853911c9239e297853111cd225e44b888f0a5a224a8e8c4cf0a3d473e26a851e972f04ac5cb51cb825e472c09691cd82462e428e5c12f00662e4e5cb811f172504be099812f024e316a8e4c2350ed20462713c5ff0c06389a884d1091039227616583289123227444851c7806a00cc6408c6f04ca2e4a44cc899111e0fac44951c5843a439e873835aa38700d48e0c33b06ed22de8e08387070a22da8e0c88d0706222a8dfc037006a172c3164fb98e223ee476d51bd898a3b6c2d387ff103946ee140804ca3731d043e9840f07de001c02151b78ce619d431351b583e6458c19182b6a3670b847444a2d824e28b2396c72d045d46c606d80d7031d46be15e8343073d46b61e6840507dd46ae0f291a985de08ba7efcfdf0fd9469e73d8594a34b18648a551a38122023c36047e588be11122aec55d02e11d3e77382468e9b10e435388190fc901861c682c300c20544001800f0e9d01863bb87750f421d3414e800500c146862a881528e9f0b7c3a7519f8342034408c5173805a06a43ac47a3834e033c08f90668b1b022c00e431785ce08d2189c1a702310c3e21e858c861b016c33481e9061a3a24117884f0f320c4c3df86a6861b0c3414f87a31e6a1efc3a983170d4d0c36187830d22e61a9a8cec387070a278a8cdc191032a03540b85199891e19bc22348a3908a2042448c889112203a4446489da332227407388a2a333039407188c4a32f00d404f417f8aaa202c0bf5195899e464e38c8706a3231c648c7c4d50ac639dc291518d835e447a8c5c44108d146262e682a70cf1461e38c8518a30b10fc233518388d616e42785181868203dc1af50478ade154a608c06d05ad30360c18ebb09cd1156823804488a7114c608844f1819114e229845519dd45fe71c8720a2fb21543fd84e2a2f71a5439051798e060d6a8bbc3e308d145d629e90caa2e720643ac51718866154a8b7c4c709c945b61d8856b1d9d45ae42287b8a10311dc84051698b961c1a8b3c56f0aa9311e6878d3b02ee311a8b2c84910e1458e17d81f3049145867808110a2bf0bd40f5827b0491457637686f30a09456e26791598a3a147c8abc4910b2945563d9838ea2a707e40fd8706a2a31c1c0fd83a2a29f203440f85a8a29b016416f8758a29707ac13f82489f4f11dc1e783f71f4e10ea8a4c5b30b311cae01781e50e55451e23d83cf0c060fda8a2c60307e9450e0688f18a28343d4225513f80b611e4412513d85da06ac799420784ae079410341298252045a89dd13b0b3e16946a3513b9bf6168c6a2513983660e6c0b451378e161c8289ac0c5035e027a899c0c5226306c404f512f892610026bdc2f305962ef60f682b4976f2edc5de82611af544b605f804c976f09d412d8273176d44ae229844f17f541be83783eea253300c0948beaa24f3d542aa5125806e1482891c0c70172300283ec471081e41f41fa50538cd2414a3a7c2c300c21d3c7b151218c46093a7c2cf85094d3dae7b58060a23f0bf404f511d8cf23a4288dc0cf01a22fb278cc02d1e31446638b8706a22f024404786bca22b01ac16b511385be079c160829ea22311fc2fd83f0a21f024402850338a1e40ca78ec19b1e3a045a199c39b1d490cae199808f065544361a1839ca21701b40ca51099c721c7a883c4c50a4e139287ec4c521f944162b891039e9e44062d490ff904621d287ec5271e9e139487dc7f710e143e61d68ecea1ef03e41ae50f589aa1592879c0d502d143c63be881ea1df0bf41df50ed89a213c2875c06d05b543a622f83dea1cf1c0c2fa50e58ade16a2871c4d109e543860af833d0745437e26884f4a1bb0cf41af50db843a0d8286cc06d02be064a86bc7190a45435619d90c2a1a7086c1b050d18fee13a2867c701219b0f7c2f850cb899e13ca864c15f218f11042b450c587ba17d2861c71906e9430610e8e7ca17f0ab41d150bd8b9a19da85dc3ab072542e622085629fdf0cec7f7835aa16f207c2d350b58e3214fc28e50b382be15922abc56f0aad42c626390af901e) (q (ReplayFast.packedGroup 6 0x77434e83b10d0235046f08d871b7237940de80b308e608ac43548a7932a229c4dd89910d3a0ec43408de11b0e33a46dc8de508e608ac0d480b510d5299e84e87810ef621143d9866d211a1a74571490f921e2cda522ca4d15122a1c522869d1e96290e8b5866c9233270c48c890f14861a0c4dc4a43a13a1dec34187b3211a2b824e1ca850d062a2248ccb330d062cda487c9bd15222b92486c2a502ca027a3bfc90d0d06243a369c905059e01742b0814d05321b4c3bf89190bea1c0c37d85cb245e0bfc17d837b1486270c73b918f0a8a299c19b83950f761e0c84289ac94cf2b4c5638acd14971a7475e4a43949629ac5348a430e161a744e6c3b11e9627167af87209233053414c88fb13861a0c4d4891915a1270e56a89ab12330cdc84d9084920b0bf489c81b3002e027a481c6810d062cf247dca670d0629aa3bfc16705520594083801d11ee1a0c47a85f703ba240c34088fa8da70b3416785610efe17dc2fa87030df6172c4e186d3245e026487981dd09c21ca432a8051231e15140a0811f115e03a449a48af98fa32ac2d18cb08da717dc2fa89c30b9607ec15f816707360594083801d23f607743698903249e1a044574903806619540a088b68da700d445589030da60704074857318fd22be4578919120a03a434e8571196d270e2e581fb0df6234400e816303ba035427087290caa244e028918f0282151408f894e8eff0b34167805d029a0a6492689130036005c0b380d502c60af488f82fb03ba13843bf89cf122b1a0c4e3477f81d242743bf877b0f621fdc3d984e509d21bdc1ab83950bca0dc41be8aa292270afc89c8107122624540b48093032e06b400e81f313861a0434186d31389270e4e186d381d2070462d8c7b0da631ca4e1c9c30d12273248ac2a502ca245404f4913a2720afc361891302d2024c0cb81ad003a07cc636868318b6271a636c9cf18b703a40e08c7b18fe316c6398c6f18da31d4239802d05c602d47dd4a9181d20cdc84d818092270a940b2809f03ba245c3418913115603a40e08c6d0bca31da48fcb8b0d122e0a48ac91f0d021a0c48a491f92261a2448f45a185fe1af2270c5250b42167c2d2913b09c231fa2d0ca911bea16846a15279a176294a926ca930d062a6a656c52714f52a662998a609523138465685a118f5232e29a894e91932324547868115212326344868315311e760d681dc8e9b232434188ca838f11ec3a6406185c60182052c0a5038d068e0d1879ca3e7102492651b9815e46e2516c261145944f6017913ca0fb02bc83e51b58a7e456a83cc1a920f141a623f9068a08b0bb48224e8d84be3a3279dc2e11e751cde0578736a3430bec8da4defa3e637ba8a2c1a52341413e0d4904e840f008c1034ffd88fe4512054c0a91ff944d617b9134a29306c48a44f7981923de2833c1a720cd40c60549030853b0ba414e48678166219a432c47710c92186175886090bf00c442f4f6d84fa3db2896c13f225948ae0da922a80c7009c03151218606448293bc1b71e4140860d89020823b00b408e476781821d9a2aec1b50ab920e630888389d4f19c47534e4185f6390293ac3e109e149ce301872ca4e3057c2b3526f82be49b62b28705074549ae02b8059211949a624a82ff013d499e0af9236a4cb0d0c1b952638e1a1c7a930c01b04451f463e88001001a41ba92fc1eb049549761b48b94a0ff41fc118525b8e0618b292cc1210c5d495e056872ca49b0f34012826106d2493439d87cd1e120fc404382329f030da40938261019e00847c08111010601dc1198eff00813e0601082610ed63a0477e8741046601e47c048d386d2234a92acf010085494e3828376a4a30cf41cf4eed84f63bb2927c48f05fe19cc35d472da0fe1cb2926c127008d2e560f2825504592e4624a8b23836e165a18bc1e9062d2c6e5c88b230d161a2458d4b2397222e043478b2297231a0434286831639047e0978ba1023e2e52098c12f025604c45c8524b819203142e046418c8218ec5bf4b0b8d361a645854e038e2e172c313463d93e218f4586485d9c062172924c28701820cc28f8c3a305963a62426ce0317c221345f24e03a3e2380a923c0e921f918d638c8376814718d43208b0c803f007c05143bb8a2a0eea2aec0dd0ab949160438085045a490e3b48116a48310442ff82310f2a1e6474087d7022e02141fa523f83ca0bb4116523d816e01c291dc289059617bc91cc1ed044148de2688564a46b06d487952338e0e48c62e9801c9ed7184c7ee4ea383e63a8a051c0a31ed60102917d1530e0e19d415e522d826602ac020522b891a157c2cb5025818a40940ef5229804202b402052279dce007235cc1eb049d1ade35b809d0d71489615682d490731bec38082831dce0bd412445e188e21b3c2ff85e103ca191c41c883710761e2c3e68f090fda0fc4117800700f2082434984a69cbf0b8c05a86d51cbd488e295852f167146a630191a8a443100c5ef521f830e01c290ec4c709c5486e2618522a3cf07948f352198b5e153c2c95217833602c478c521586c63442909c4f910b1484626d8706a41f025c045846109761c9c25e520d8352482e2818112a413116c72590e307bd018e0bd80a500c5481e892890682f3009c0528178a40b17c4901c70109e9478626784f497572e9c5d5840317512f6601b803323c2) (ReplayFast.packedGroup 6 0x29e40ac856102ba22a454a8a7514da01b416d82f31f4a0af485084b32496442c235852501c20f448a9870915362a9427489a2954b1fcc71c8a9d14ae1a641d5872094f3064c0c8856509b229e453680c51f4a07240824a9591521ca253cc2db14eb07b46554a6d8032025415e437b80da0a940af82a921b206442b280d90dfa1c141cf81af06f600724d8c37d11ad22a6036843d115226c453649f5870627d2536c8a900da064c0c8856501b232ac08281c9115526c60ae8159195622ae00c81ed1f420b6a454c06d054a057c15490d90322159406c86fd0e0a16341cf918d035e0dee01a8aa4837b10f414c81bd0aca43d426186fd0e02136455d8a6706f622a42d088ab136210f42d08a67053210c41fd86310d022b5c5958b43066e1c342e489c3967a19b24d8cad5168e0eac80087bd10ee2cec6748b4093471a0453648a994de268c4e188a893470a6456a8b29075640043de88771e9e265e3938b368cc30fac303437b837a2aec2b284d90e021bf426190f50532268c1bd89971332176465581ed0d0226c43868af1066e0eac80087b70f7a212443b86610e4119b62e4869d0cd926c64d883ab15b5265e4cb89c394ea32aa4cbc43d0e4e1a0c5ba8b5b14ce0a642938571138629e40748ce9132d29e687e8a5587562ba24e1c70d0d2a3ef436b871f0c5a21c41f389c1900614124cbc997075627021bdca67087a0a64218837b0b42232465589c314a307b42fa49c387a20fec318868114aa29e454a8a5f07561a745288e9e86f71c9c4e1837b14eb07b42fa845b1187117c46149c38d06270c527898b14ea2d662b885270756070488149b195b626c45ac900101d217d43db83d10fee139a64fc0e9220d27064cb89c1066e40042e487111fe529463fc87f3108a1ecc33686f50b920e3c5284c7587a2126423549a3837a2aec2b284d90e02130c87a82991536350463a81ed123e17d41e88b6115de0eac8008c9f0f6e03a43fb8e9f134535063938b6115de0eac80087bd10ee3d3c5bd4ce987f618c2655c2bd012a007264fc4e715de1fcc19b915498fb1fcc71c8b3a9577159426c87050dfa2aec1cf4c7592460072639c529161d2aee15482a5157531be1be8abc98db0df45614abb9576007259acb7515d7271c9238b5a957f2dec4e7924716c12aee01a8093154b0ddc1df46c790e61c82362c141151608ac4a7437b820e00740f0888c837b10f40de87270b421ee44dd8905123227243628681029a10f42d089bb120a2464362856106f62d2c14c870915e2274419b908d075603a43db8ca10cc21a744248b8906fa131438b871515691b1648f8b8b1692273c57780e90756328436286c70d36327c6478b8705e6290e328833093932a6c3408a9c8f730aa40b387270f7200724ccc68316691ee64918681124d0dee533814d053210c48a982bd012a007406d870706f6170c3408abb0b961ee44cc80e915ae290c5a1499993322724521d08d0d3a290a3dccaa5211a1ee4422866d0d3a0df455f4aa5954a2bac1d6869d19412aee340868306fa2aea62dc9d101d22d2a59ec84910852cee34d913695c706b404f41bd887a06f448989bb14ce2414545837d06e22ae24acc8f716f5244e488888a91ef1a0c5ba48a182622564294896a911300b478e41bd837a10f4450874d1376246444488f7097e116c37486e30f3a0b6c2f882190df6172c028918f0a8a24360a188a7023e259a47bc8890e9a246421e89bb114223dc25f845b093215840a686e90dc61e7416d85f11522086437d85cb00a2463c2a2811f02862ac449a48f791121d3448c843d1376228425f845b0ac21ba4371879d05b617c454882190df6172c48948898e9a228424c8561029a0a6444488f5969222a63418b3e91132a444448ae31562273a444ca9b0d06293c4c581c1075616b41c987b310391d36450845b087a1d344458919011600cc25f86e90dc61e7416d85f1043247ec2a2814320e22222446c03320e20504446488b8552059c00e48899112222a3a6c8a1087a1d3447a890d096a23da3a6c2a902ce228421e874d1152163425f4b358d022e12572c53316112b8e3418ab1138d2b862998ad38d062c22568c533161d238e2928527240d22a624c8561029a10f425a890d15222ac4454474d914210f43a6890d096a2322455ca6d0d0229aa450c8a108d615841f188ab0df61ca4461c8c3118a35ec46ac6e50be5231616d85ef0dd5230e36f82ff1e0e0b6a455d153057a0254179801d05b6036c7ff48a182ce0e6c15488a1003a00d4462837106fa2352450c2a902ce11ac1e8814d12320074045879d15a2230c45088e311552b4601985331122240e0a0854c91572b3c0e08c7f0b3e31ea454c8a90d0622aa47bc90316761a245a348f591ee1a0c47a46d38da622460198143112222ba567c0e9159a3aec2744acd838205f2563c1c11ac12ac60748a68954701440a04a918a4a146c4874a69838216b4878817c94cf07cc17d82bc948b03a40e08c73078631d24ddc08f011a0af400d8168932b2d2c4c8c6811691246606a8106921f14cc2938af891e30dc438d48a78262259a369c1410a8d08ae29a811e837b15840a6843d053210c415f805d059e0b3422f845d00d624143698911121a24642fa85c30e061bec2e5922f01320b7417f82fb06f6291448788a714ce23c45678b351562)))) (q (q (ReplayFast.packedGroup 6 0x6f41ca8ebd11464556036913b132a05c40c981911f9e04124cac01b132944ee04d844aa2070bf4868c1b3077942de40690b695c30e0c50349a18d362a42451c1bd1d7a0e544518a47134223d2451c1bd072a3af452388a3134326840368a4f0dc61b9446248a388621c9c86888a322061a0c5708b74a2070a642188e0d1342193c56f8b6d075619b48b5900091471c9c868829908622a0c3418a931342193c54588a3152d434654d8b6f053210c45778b7b0756267475b9000a137006c0b84ebd872a06f475e8a7e9fff17bc16d4ff3829a064253fcfff14fe0aa452987291fe61a041c289809fff29fc1548a530e523c1c7f9c1d122163eee076801c9e0f0e144bf4ebd837a3ad41ca4ae1898e15bc4ce880f101a1fdc40f8ae116ad3ad615488c29c1b1a0c5b44cb7898e10c45bd856f208e203c40687f7103e210c5abc5a909ca06ec070910a908714942938842968f17c42fa82190cb52b5638783ad0e412a360e4809e9503073c0824a7f85522724461c06d0e4e230c529c0970895293e8ea89978906112a461c44b003a024404d815b0326064407681de908f21d438f4395837a211c14c8431072a230c4cb89ab149e1a044e84a4f8d022bc40a7908d0f76204c7a68b4a93571a045b84997837a211c1ca8997139e230c14c843115de053c84687bb10263d344c88b46932f06f45b748c39186265c3418b3f1186265c3418b691356271a4e1c5c90e16270a4d5c43105321a0c5278ae8932f0a642188b6f14a62b544d5814f211a1eec4098557132d294e5b78299139e10c45778a4f829e3d3475b908c948f123c2254395837a211c1ca89c9118723ec15e81fb03da112c2fa84af118526864088995857a23ee04e844a902307ec0f685f2872b299c14c843111f626543418a4f14fe262c0a78f4d1022205442287bd0cda0e4c1ca8f4b151a0e9c19a8a470e2e0dca4caca53150226344ca814f102a1ef493c499594a62a044c6814f1e99211e4d089951d6a26840de8cb70d8f0a945b982a91d220a6421886c70d022dbc4e784c701d2211c27287f31c723acc7a68553029a15dc5b0884916762e1c2e587150c4e19445224849874e0eb48d78ac2908f14945878529108714845b046c79d2210c45c58b710d8e2e241c1837d140e383456246c78e161a743368843108a0e9c3634843898e1724385866d1086211c4248813066a2d5c7a64eb593422722706c6511c0537863408a9a9a431bdc2724cb7934231fe4cc891e96e7123c35e4b57829a0e7a59ec1c103052c1e29990b113392a462bb8a9095ff1c2c34d871e91472674451866c95ef03241984aeb876a0dd2563c0e9038231fa548c3eb1c1926161c18984936b320c65b85a3195d26be1768a2c934306f40bf8b3c933f0e0c500499d898e411a496c4e30a0a100c2d3485d90ba2bfc5a98b651d7a2dca42ec85d0a6624b42b88e051c2e100c6fd492d969a26bc5ab86c58ade1b1242ecaf7160e267c2b886c58d3a2b1a2f0c01d069608ae26b870682ff123c257809b0122025c393817f059a11ac1e8832305960a94748843103ba22843628b35136a014437285f30e021bec2e591a10a4615144268af50a461514783822b077e2a3c2a2890f109a17840e0899d134215bc6f045e1909a346c6a98d4d1a4235745d682650bc108ae1a5839f029a24645488523159e15144268143045624b2426c85d109926d61e88683167e2dd41a589b5073e0e9c1df8a8f15d526d60a689b50a4a149c2908b5a936b2b3c4da8d41898e35047a64b3586462912362c1dd06460b2c92680510dca2cd42f987010df6172c53782a50d8935868238d419d6a138a450c2a9003905fe15482a51d2210c422686eb0e4e0774674846b00ba0b3c00e817f0bb217d432786550e021bec7c98d611a8222841d383bf151e15143e58f1d9672292e57a8b4514962cb23e5c7cb1e0f2c145b38b5516f23af629485771bc31a7471147cb921e1f2c2b78de08f9737ec7028dc91c2e356c5f183cd080602c40e287ca9bc326dc9238b5091430d2c1cf89190a4615144504d418696361c1cf8d411691361e1d383bf151e2afa6a0c14d1a81358659a8a6f0d8b1b141df8a8f1a8715145458baf94c229ec5258a968d8b0d2c1cf89190a4615143624b35950226345448a5d0ade0704405d1e5175d05fe1a5805d054a05fc1cf83a7077e2a3c4058b35157f2afc5a4480b91f626a44054a8f89ae435a405ca81131a2a245478a5d0ade07041eb8d4682ff05340bf880b169235064e7909d0ef63acc7a68b6e966b1a0c59a8b3e99d3117c46283e2966f2cdc5bd4b3d837a112a59bc56f16dd2cce1be8ab4948b0e0c50248a1921a050452288a1023e25e2522c1410456291449a4b2f8be22ca6371846a950b3acc40e49a98d062a4a405c683150a2ccc4d4880b165d2a16542909d138d2a163bd8eb31e9a2da2405d0851016155a535c80b213905fe53588fb0d0629fc4c5817f150929ae5358a81131a2a240bfc4c7038215bc0bf4adb8d062a120dec43d037a01b4454837b14f205340ae815913462a54552ca6d00da0a6456d8a7505b60bcc7d290a10966492c885846b0a4a03841e88aa50d022bc256dca6d00da0a6453a82db05e63e9485084b32496442c235852501c20f445778aa5a11a2a944ca4ad78d062ba2552d0d10f6d268e21e806d06f6) (q (ReplayFast.packedGroup 6 0x1c9c0de837b227521760d681af07411ee61a183b5073906f60bf837b037a0e841d183430efb23ec1df445d8e162dfa0dec17f06f63a440a6816b1a3e0d2c225839d013a0e9c1df8a8f11ea25640bf8e91089612bc24781bd00362afc3be83090646088c16c805d08ba1dfe1c189868efb0b543758ce924c2194c341854510b906f654d8adb1536006c3be83090646088c16c805d037a11760e0908508ba0f2a3bec2d50dd649843298545175d1b4e1ce8665836605aa1bdc17f087a49b40b3816506f61c9c270891111fe1b1c21e926d02ce059427089190e4e078404a88e30da622441ce8545077e47648c844e19f42007410982d486f70dec47a445d8efa1f0a1bdc17f24da0594393856106f600dc04a81e112321ee422f845d0efe1384369839d077e435c33247b980320b5c16c874d8646088a332c8e30cc91b4e9368919006e158437f85230cca1b1e22e86e905ad19960f080330da50dee0bf843d24da0594393924d02ce3e840c0801d05aa0b5c047820b03de041c22e879d073a0c1452288f7122a03a44da8665038231c20dec683131506067d09115013d05fe0c0817f037a45540de818114fe05fa0dec18102fe01b40de805700aa0dec523913b132a42b40b88c1518361c7460c437b83023ad40bf418182fe01b40de8057087a22a41bd89a3152a29e40ae8159154905fe0de817f0d8e1d34393818110f21ee443d48798d0222c23dcc05700aa42743bd86810f6649ac46e474d85321d343dc88f311b222949359099210d1ee645a805700aa42743bd87b324d623823a6c05711821d341d590a30ef51d3644f9087118d1b1e02b8055119a22b447c88db213a4264935417f8f7205fc3a681bd08621c9c43c86c710f71a0447e46c782fe1d343938431037a21e4363818090f3015c02a8909119a22b447c8a6b1e991ee60de87b9133224923dcc72702fd1d363dc8aba82ff05fc39441818d02233a0bfc18102fe112a0c0c2a9037a015c02a8abb02ce22143a682cf08be17d400e91fb10f6220c43f8879110203a40c08ebb220d1d363a68aba910b2aec0b382a9037a221400e474d8e9a244a442c8850d06221a482c45b090613c4268844a87d31c9c1f447bb890612fa1f4c9050f762124292843107d21a0c56b8e0d138e2dd40a78a7487d31eec4248a9b120a0fa45238a671d2226a43158653148926a62928b0f16f62bbc5c18b6116de2e1c2b88337099a473a1f4c7bb10922654529801d03f207ec8ca89c307d226a259ac1c1037e25ca4e1c7bb1092294c4ca89050a7e007408091e108be07b454d8b3505b5241663f8b730f76212489d8a4714ce294c7488299086232ac26186fd0e021c1471a863108960a8c04883bd0e4e07741b989051d7a2b5c19b868313862dfa655c7bb1092265474884f108b6117c2258cab012207b416d83230dca01444268ad3161d2dce3dd89ab9d221482424c7bb14a60aa4424806d134222ac52749a19c6a13cc464c0f5003922ae277801d02b6064a424c2a90f76294c71a82a51d2221241ee88c911561c9c8c18b73059e43142e589a113561a045b18b111712423634e8a9093432dbc5c58b61161e26845c348ab8f76212445588a09193294c71a83dd1d22112c29184830df62322450c2a914a638d41ee84f509e20a9484691a10a95212642488a10e4e266248fc5770aa5228615487bb14a638d44504849923e0aa43dd8a531c6a1c9c4244fc18896120c23548a18f760a9415488ab10923f048468a5311420d2c8c7854aa35f0e144bd518f81e2037a7e0ca5309e6112c00e8091013603c40ee868316ea271c5b48b0912f615bc0e085391ab521263dd88ab05520a942188fc10a4a2122846ca530a7e463c8464fc194a613cc7e081db234303c400e508d820242328c7ce9106962a3c225839f22d7026c1df508d803a0d2c06f4849939e2dbc5bd81c1109215bc2d4881f103a203471c90470dde1c8a7e0c51b120b24147e04931838224c27e0c9cf16de2dec0e0856f1ab524165878b7b0a5a2d82455c2a90f76294c71a87bb0552294c48288aa919317d4167846a91571eec7e088ab133223227e0c1ad1a3e05ac2de80d509e52326455872911923f042a18f069f8313c422d85c091571eec1548a53124222aa68fc1ad03ba3466048844a91571c9c52988ab1f8210c4341814d09e614945ba8a7594ea271a5a6c571169929d65b485570ade07048a74921855224161ee8fc109e922ae393814d14a610c400e80d509e614945bd89cf03822dbc2ab856f229d228e89d816a8f77134421e8565114629b43dd806d02ba056465581ed054622ac16d809f018a032488591d509de492c39447bb89a2159445187bb07ba13d406a8cab14ea07ec2fa47bb840631fa3c1cf0b0529080e2688565114610f44dd890514da299c101801b02c6035415e8fa509ea0bfc22d83dd08be1bac39382db0f3a39841b88141249a3c1c1f4c68318dd080e2688565114610f44dd890514ce053414c844d02d232ac0cb81ad03f607b48a990c51d0e1c9c92682030d062dd43418ad7138e0eac84681c11a321eec3c183551599080e5bd8aef139e24845878b83211a07041d587bb0f6a34dc68f8d190f061f0c1018205210a0f2c05383e89d7b295c4c78a6115162a5c53d8a4903820fac1d48d3691470e6c445803506e20e564d888d0837b) (ReplayFast.packedGroup 6 0x56c73d4ab18caa17c2451c49b0b4d199638284d3114619941d14a6b81f64812527c3dd149d23ee47d86c4933f0d0c8ca48ab9156268248cc01b069248cc1ce8717077d228e38284d311460e92462c57716a5211622f844b05ae0b6404e809b0646498443c47818e060e72336c3dd132e11ac225809100dd0dee2689274840705fc2688565029a233c933899f04061c9c489891915620dec21888c50f021dec4228e390d0a2c8434e866d15aa44dc14c8ac7155d080e4cf817f09a21594467843d0406234427088278d0e282a101c17f09a2499c2b2843d133e233c41384e1040623f41c188bc904f499c53583dd09a213d439380e109e214942b2814d119e499c56b8acd03821e1441385a90d0e040429f8cab8ae228ba638c6550bed306e2e7820f0be513860b2888b09c130662e5864f0be1305610982a905b10dee46c821306f523168428acd00ba038427a84470906123c73d88c50b9e084c46a4baf870a24d24cfc683133d2dce1be8a10933f267c4ac4b578e2a1c1a4cfc8f3087a05fc268856502ca233c93383e9249a1a0c48b8fa1003a0b54105899e95b70d0c1d9839c94a3120c470c48f0dd5060638b923282ff06040bf8b488d8b294415b417f83021b14470817f131524367488a4712191b1634186c4959f027404d801d077e0d2c1ce484386460b6a362c181167d06f62628b5083031c9c0c081bd0d8a3a444d38449089612bc247890d013a10c45b784c716f62e1c4ce856f0e16203c40987f710ea43e43918ac3074e0d0c421839d09c60adc1e88a518b9e2942440ca4515351b160de8449037a060436289cf1d2232dc5b741818e4e06f444081811d22112c2478449095e24342188aa5159e2b5e3438a32959f26742b7881310ea230c3438a3a954b1a1c51848418b92131c406884110ae3d34552866c958f0e9c8864abf878a16a2558c6851631230e34e870b0e3d060644081bd089205fe0c081bd118605fc036821305b1242611f89089103261444088f3030205fc60883230d06267a54cc38313f922060de8431110206045418a8b098e26742b7880f101a1fdc40f8a9916ad1b160de86c508621c9c54d80e916de2dec5838b0e954b0a6455246c582e62ac40c081bd1d222afc2258091013612bc247890d0e4e07743438a3b14661b145184abf82e62ac40c0898495770d0c1d187b902d52ac60de8448954b053419a83a290f305ac43c83a0952b140c6024a81907a1f5253fc5710e3d29e619486ea922b172434e8660837b24540de89c294eb42a42f949c39692262e3438a2a925b208c40287fb0e1a24b248ac1bd122a262c4d489c3139e29ae3438988925b13142b8892c9353233c21e815f24de159438087051d320e7c2fa82fd08be0adc0c889a9003246324e1c7271385298e1a189e18e2e0dda4e1ca63037a262c4e18a3313bf1a1c5bd49c381d206f41be89c313c21494299890f155a0d0c4ef49e183821a1c4638ac316c20d0c4f049c3838203a45118a110a660d0c4e189df118e28ba531c1bd141629663438a9a93c3270c4efc4d5230e1c648b48e769387151426a91910e3245a24dac0bb0dd526a603481911502064a4c5c1bd1316269e5c18691147d268e690835693331c6428e498b837a261634189598d0e28e2492c69d152d246634289a6922b06f447c81bd12271a143438a28921b193c46c862b0dd6380c77649098e2e499247cca3f0d262c9246dc5f50be2195410f48b187be17d222bc8b114dd06f622b8b49037a115c47048a986fa2ae222bc72708ae236c45488fd0efb22b45454457837a1df446d88a911fa23e422b89851319115e4418a9b164a0df4561834310860e8c0a68acf08ae2ac247cc8db037a1df445488f911fa1dfc4c748f991b606f447c48fd8646086416a48f9910623dc342837d155e0d0c1d1839d0ac20e9c92390d7162923de3428a6491eb1e143e281c107460e740a683a7210a0f2c02e830905ad22d645a8b8291e71a143418b1e91c70df455748e18d0a2c4a46dc1bd11b523761c189f291b70aa4467837a91b3172c32785f2919f13640b38564919b120c22348c78ae23b4c88348a9837a22a4460c683116b1a3c59248a9837a2e0c3428b1e913f1c5431348838916111a440c6850d06298a3e5c9df13c21a7489b477d82be159493684d905520dee73d8446837b05fc937818186f644ec44081bd0e4e05fc363837b14a63a44441889f0efa2d243e581810dd60c9418e832303ba0efc1a183a300a2151448c890c8303123c18281808f971c9c32786d70a8a3c723bec17f06f606f436388811106227c1d3872714a63a443be834307660e8c0c088791a32347c24787cb0dd60c8c0288545109a2be44d2924716091f2e0bf8a530302123c1d387270bb23a44226864f0caa1b946c380510a8a33a43e5489f8e4e227c43c808f063a0ecc0ee82d50432041c45488b186fa2aca454c8a5115222b61c189fe915315bc563837d132522961be8ab6913f3a44547877c910729bc0bf837b14a6220c43d83a29123278c443c37f1491220e44081bd0e4e05fc363837b1d2210c40a6816b0896027424783bf151e2a6c44182d705b211ac37283d10a8a398c4268a5914b632b46a048838e4e117c44188858dca3d642fb48838dd6193c6a1488182fe0dec529887f873a21ee1a4834b003921e60b5901a837b))) (q (ReplayFast.packedGroup 6 0x41442e8033029122360c086650a8a246444980330116024c446814703bd224e39486650a8a224c44a4919957627745c085910cca1ca40bf8181121e15141a187b9074624646fa8cb710b924663328b8106860e8c0ad84db073a0ecc3dc859102fe22340ca885d159e24642308fd107fe213408f894693bb199455d890f0a8a17bc0c087290b2205fc32786e30dae195437283ff08ce296c7c98a711b922f8c7028e171aee103c13489dc921f293c4878b4c9703204444c4a91949e243c4b392231659293e5c08b3891332a4456741818302226456348958cca1ca443d8acf0036173c26d81050e0e2254543871b14ea20440ab81eb073a2464790809d114f0fec315489983021644332872902fe15144d88897912639bc44a8acf01da0d2453a8ce91a812256327871b147a2b3a449c87b159e006c2e784db0e0e1c6c60a88d8830319942a28d430302005c0828897006e00d42c8907114c6224c44a88990aee38120c0cd430b221994394817f15762b3c00d81050e520d0c54381571bea06547e8801b09b606041ff8591149e365c4534df5830e077c25a8466914f15140ca8461109a2c14453811f12b9365e37186d7092e361e2338069013d350e1a185910cca1ca40bf854510ba00640198b53196e06140a44cb78066051a42ec85d068633a40768cb714ea35060a48e9903122b3c233820f1ca133a60e48f11039e06142338ad3074612bc88f4cb78dc619542338f931e22052242ecacf0b9e21742f98c15841e051c05b805090bb1b8c32a84671f26051a362cc1503be0264362885c982b031c7724b81960a14a45aa4b4d965a14b457a48a7921e229a55dc59115761ca2157c6c5012a0abc5674abb8cca05fc23186e90dc617c42fb85cf043e244e5678033006a0a52332c9130cc929ce46c91d90e2a39e4567498d929e0e0452446658cca2634268926702be13c427a8569114203fc24685990a2228f45a988d110f527064e0882094e315c42b78a70931b1ca43328a73131a17c432a84cf09ea03fc4cf8890931b133c27a80f50b9e263473d80930b2e47ea478c8f10e0d2a4604a82b6951306ec0ca4a8795760e7c53ec1af031d29ce39485911832199453e854b09e213dc38080ff0be20ffc36b8a7294fb164460c866501f613d438085f107fe1b5c7608a7395362a0c53d892514c22a4454b4a5b8b2229f45398a871512423452d4ad390f60e7a567c87b003a056c5a940b7839e065405b8142958f0df41c289529577063c0c980b903bd29de07d81931d8e01ca534c38313c929767e084688ccb0d3c33284d102be15a4933848d148a22842cc84f10a2228f45a9870311b62112522c3dd088d28f61a485cf0e0d265e2b690b71c5d1996332891387ba23e2332c6651226211642286870d022902489c99711f3244c47c4a35893638424d3c717047e172c3288628932f3a8423486e30be217dc3808703196e3a624c6c7010b9e232427a49858aee498a48fc243118f18b431488ab89260fea332c665091a48ac2cb88a1813206dc7564665869e19922acc14d0ab1222e266891e910b131c6b048498a4e231a422cb8b0d1a28fa363c5051006203a336c66d0d1a1a2451a466d97021a4451e46658e52080e393820287d337d4700840917bd080e270844904062a6c336820302fe138444286c70cca0fa442284f5157631b2363c88500da05fc270866d0406294c7488b6f16f62e0c2b788490d8e0b6416b91d50dbe1b9419188ab140a2c3c0f586430c56365c7058e27170d22163368203134d19b61018a9b09c2265c0bf83dd08d6080c529866d23aa221433288a109ea0b5455d8ace8ccb294c33282a91c6919b61ee866d158e173c2f8865514891386393820302fe499c27088cf116a111c491801d012201c460a88f890171b9416d44e194d2080c0bf84d124ce1594491843d119e1384405845f134e05947d0888b05ad202e0bf820324ce233c2688565087a29a42708b7b124613d4278801d020214fc09e813b1cea26144c68a5d14ee07042b8880a930b05944d38fa111160b541058a4489c3248c1ee84e1183211ac037808f01761b044c286ea94d305fc26885650406499c22d84f501c224142928499029a2dec53489ce949f09041d98370930b1954440490d8ade2d32413c0510291080e3938203104e112247dc38512e1209e10188fb151605fc4138849121a293c926490d8d8e2a0c2b7898f0cca21140e084f109ea11ac29280e100ba16a48788182904f209c47dc17f0406294c7488ce911f6293c4868e3508960aa404884af1822475419186e509d601444268ad2921b33a447d82030d0605fc527806d14a610c45b48b750ade212436382d923aa22ac1a48e791d360e74384814d074e1c8c7aa855691f733a40bf820311f61a0c101817f0896123c25784cf130a24344ac498584063a443438a31147628bc8468a2291f726144cb8ac7069223ea690c7170ba61c1a47dc3dd11f613d42358189074533a63418ce89a3f02ec0374ce9840605fc67488490cca211427a8abb18de211427a8abb0d8e11ac529888505aa2b3e1098ace924315dc2b78b54908b0f7442248a182fe294c49088a099d305fc101866d12b12b3e567844a95770d0c55d80d5074532de0c484f496a70e8c74b839e958f294c1ee88fb158e112c1a18ace958f0f7447d844b0746) (q (ReplayFast.packedGroup 6 0x123c37e84d9003a02548df86be99df1734156867919de057c93683a1060a06dc80e4cef99de1734754c2ad1d2f19e433e848f088939161e985331be52246362889099df1734156867900da304416c82f90dbe0864109833101160314675c01d02b6064229bc3a3073a055c790452b99de33ac29b852b15f1389e73984669c231c543144cef965a259c2988af499d72574294896c973733bc5cd840f19d537d60af85689b2f103c3964d738e162d7a6b0d19d129d350e047808d077d350631b8b889a3710cc58a4ce985ee0efa336c66d196f1c9c08f4c6d8e2e18a2594cfed06b50f661ec8b288cc31a5c3304c15870a29ba5ecc70d0e1e2ad25ddc70d0aee1334893871e970302442cd4b4d823e057c5a98ea90032027c21e858524e12ca61eb8af295af131c2668b2c895b12cc256809e95a30e144bc4ac78e2a48ca37bc6f70aa92636563898c91f723ec541411f823e2566567895917052b3e3488683147d2aee2b788871eaa3b3a552c8a9151529ce6368a9a91c7238c53248a5914a2a0a538c0b50d9a0b944354919829a2462534c3e70c4d296e38684cd0aee449c3914a4fa2021c8a525c34b16a519b633686810d0e1a0c51b49f5a21216a23f3c56f0fcd25a62b7857112d126a68a88b52931714cc1eb921c929300dc7eb48af929222ba389c51d0a3e12442cb45078e26141a270c0910b31047e270811e92cb24f42b444e189c2057c4d44913a1fa28ba420c53915e91fde04d84ba8f970e1c4b24665a2fe1fca270c4e116f62b5c270c66509c22d2427086651315138647c811f0fee2dbc2638ad10e520cf42b78923161e28fc3e584e10c9e195437186e5170e2814385830b108248743f98e391d661c8c5258886908319542b783d11652118c2fa8f9308623a64489922b08362eea3fbc11f11f21ca43fb8aa489c30cf4270815b0f96391c2f947f78ade1a1c51185330fee193c3718a3b0e16230c43787f5108227d490e4a4b829a0e9c92849f588620f4423147f78a6615bc19e84e1029a221c407880d0fee207c90e85a707a2106c24c85f117b21f2a4eec0e11db126a619e8e991cf925361e9849b0a66252e765921c9293203c3fb921c928f0e8c877839e927b1234223491981c2063a489c56f120742dc82348db898e10cc29983d31ac1047e08f88f8915f131c2aa4899831e064c05c807289c3138474c85f2912b172c88c4887898e459a3e5c5cf159d0abe15788a08a6b173c10785f4855f14d429b8b0483030d241ce4131957214cc556411f823e0abc0c084e10be63a6438286ff0261138638185cf16a5060608f8181055f0e7c1d083491131060639486550c9e047c0c082af07a219941d384e10dfe1c641d182fd077e026c0db81af0b2a14840c7852501c21b1453787cb09d113861d387290caa193c0c082af0bd2047c1e886650262130c38283a31d460ddc362889314de1f2c27141318e0e0e5c43d8093012a407208fc72902be055c0ad811f026248ac2cb8097013a121c24a8e7b14ea119c375820f1eb504c60c08729055e047c5c0815702be0f44332817f026229cc27086ff0df61c641ce85f3077e3c841d3809505ee2b3c375820f08c2225444386c5153629bc2638aa48f132d9c2638b3882631ca4332817f03020abc08f8b8102ae0f4426186fd0e021c142f9839d074e04c48928acf041e07ac3c48467095e12d436e809f0c520ecc44388958d8a224e5308a8b0a6629ba443c4670932221a3c4c7050dfa1ca403484610f121bac1bb8f20911b29841c2895c8263060439482af023e2e04382839d074e1c042f986fd09860f4433285250a9a143409884670dd21b7444f888d041e244a446c4670932087c0f58377110f221c070819503761b1453784e30fea207c2d68a8a910f1b1453784e70f971fcc71c88870f951b161be8a68826306240c3814100663e4c1078ace823f060439482af0cca17a43718655112648ac2338189030e3e4c0ab815f0b2e025c43d86c50e0e144438c814b111a04c408f46c58a163914362811f112e2252450c97912ba14cc4b348938e521954371866502fe119c7c981870312224c292814b0d8b04c43628897870624ea449c7290caa060415786e30cca05fc23385ef1f26061c0c489030296047c4498895927a1a1c4a64893915a22bc1aa8d1b1aee168c6b9488d958e253a362c9491196252a270c15b147a469c29142af89c20abc1d187030692236a270c66502be055c27085972456121c23144e182b605fc23186e30be217dc38086fb23f63b420c0c6650302224c0af88a10b32121c21e8467112a15a426c8097003a1c141d188110e5219547c9809d1d5a1b9437e8491092a1c04751863109860e9c1e8856b09c203843628a8b14de43f453d46c5921e1514456888d0d8a13a43fa881f0b4e0f241c18bb91b82103c4f84895890e10f42314893935249c2270c665121e06040af818f032606ec27083d121d249c42b4856b0362130c37e87010e0a3f141d18b53073e124424a8ea310220e9c31887290caa2234545910514f522364878545115a1b1476984e28d8b292c4fa44e18302057c0c7818102be1ca436281c909c249c423184af1f891386270885d891a16620c2c44b08cd06064ee85910cca1514394888d030a1644332872902fe06042a288d1112e22520c2c17f06862e041d1815b030a) (ReplayFast.packedGroup 6 0xe4c16785ef05a217b48aa90e903a6294452241d383a619e28aac3930bda0b442f782cf042608740368f931f9a1c9c448915507be481c07d8ecb0dd6483c00e91cf068e38d406f4ecba3ee3b2a903c54b116e2682765d2070d82026c7655207860a0dc28f2c59109a247928aad155099e433a8aac8910e320f7c76288b722aa00728fec347003947ee24384ba9b6f1b043754bc79b6e2f1c12e8d84a3ef0c0c12451e58b2215a40ac8599092a121c375430d85de0c328d8c4951f8a02643605071830e06240a54ebb805e47da4e2c303049d0e4e0368ebb072643a45228449012e027404d848d09a222841de85650e4e05340c3818902ba13cc00e85cf0be61b9416a829922a61c244e2854b0e3241c24e2cec50efa34c42b88add16be2d8434e89c487271c9c1c948a181fe46021c9d1890726228418e91e5236203fc45b89a10b9e23528f2c4ef0a9641c438c86e50be61c0c8f251b189e61c0446a518789a215a40c490e291433aec036918700ce0b5445090239022408c37548a19d760b5453691890726019c2f488a101320a8c0ef89a1003a13bc2a591b1232a41c2450c2d5057a07e41ad88969083126c2d642af855e22844208b38a047408c15e439387260b5418e918901f61b942f987030df647962e7824906ee41c28ecc01d013e07240aa818e87273aec0369187053229b48ec809d057a20441ef872701f63b14371918107fe125c2b5859109a215a48a9814d0e120e4c4f4838314ad0e4e1d587231ebe0e4a8ecd18901f63e4c75d8a6d22c6019c8388141231a0dc28c0d18106be0cfc00e518980da0f7a788c56f1b2f15c45a84d779c4635dc6e48e151c0a36445f18e1708f6180c12980ad1b2d3aee8c385cd217a19e48c4872721d2458c1558f11013639ec85691811d75473e0c381409e2343a40338f930fca3c448e79089116d473e04990e90fca134407d8ec50b3215948fe81409e23134404f89a102b213bc7888564a33b05640e4818ea30f461c8cd86df05a9466e17f82bd0dae20428c3c5cd0dae17ca8c1c0cb0322055404f517f82aa03b40e4818ca2d31c6426b9155868e1c1a893c4cd0aee3b6a54fc721153e1c7a478c8f10d52074c15582a719de173489386d70dba17c42f98219043a0b3c7ee824922aa26840199167909a23aa8aac4ef0326434475d51278b9a449c8665151832a064c0e48170a24f1b5c47848ad9126428c45683830a6627c288ccb9106f2164254fcad507562a842b78a9e948715bc45748f183a619cc15385cd11e208642fa85f30ca21afc2448495221a290c2b184d107bd443603684669487074c67782a711e2173410c85f30ca21afc04d80970bea0aac52182cd07be38d473d872901ea466c2de84f29a7b03e41b04a4383a633bc15388f10b9a08642f986510d7e124c24a80970bea0aac14c86951a7a38c41ef8e351cf62a3c1a380f50e0e1c2406f814d138a290a880d0d70a8934f604885f51cf60f7c26980f509e61ca42a18d3c938b0eac4e28392a03b224c1be813182622aca6dac70b158134f6785828e92e325c42bb896c92df0f0c1e28d2e92d735dc1338dc8871f0eac1c7496992d225bc2bb896a9a6334c41e183c91a7934c66da83c51a611f4601887d091e323c480e88911ac303e488448f183a60a9c33988f10b9a17cc88685f50556446488048979ac2467444b5119868e005c32d83df1c6a2252886c06d05b63df42335109a2120dfc1c0893aa213254c1c389e4a203173447885f303a60a9c155865b0c2a33bc769801ca1e327ec1c18a7aa14727dc1c18a6ea13b0eb41d58aa6a03b173447885f303a60a9c32d86150d6633bc80e8067213a428c39450b782b215a24a6cad915be2b2c573894d15911c961d5838f1ebe1c92521ca4315bd428e769809f2142063c0d98370a03b0a9c16d83310116407284ec8f120e30d844484bb7a43a2b7a478c1d305560a9c677821d059e41c44784bb3976e09e413a8263176541c644890710d7e092404d908da15a0dc2843c0d701b21c1a80dd01b032141c638b8eb4a03b06548508728a037024404d81de9f830d1c1b94f1d80a2073c0294ec783621662546c1cf15193ad61a3889501ba03641ba903f031923c60e98cef043a0aac15388f11d6a007476391be9e2306c40c74ee5832204ec0c94ec78e2e224275ac21d0c2a3b1c00e4a4397762b72478c1d305560a9c73d86be8c7b18f458841d399de173433e848f148617cc10c821d0426074c35486ad04923ad422286df05ae3b1c033801d013e057426c85650b1e39c40d891b111e13b1e76988909d6b1b7c60841d383a61ca2521c5cd0cfa123c75a82d50db6290a75ac1d30bde3ad460c87289d6b173433e848f1d6a1b5c35f4ebb86e22242722c56f16622bf47228b169d6b074c35687289d5b0eac59d4e45893639120e9c5cd0cfa123c67787271486086410981d31d6a3aec2228ead0e2e1ad48df8ec69d5b1c9c24784451d5a1afc04a801d02ba15942d889a121993aee2e6867d091e1c9c5218cef0432074c75a82131d761afc30a8ed31d8e1112769c0931d970ef41b84ec7a1420074763815d00ce0642763c09f02b2161c00e8ebd89b2159275dc5cd0cfa123c3938a4304321ad432d41d380da304422082f9066202340e9919a94870b642f982d500ce0be45218e5a9d6b086410e88909d5b))))) (q (q (q (ReplayFast.packedGroup 6 0x466410982cf05a22f1c375920f097621ec71a9178978f2f1c1d1839d0a6e056c1d98e7b0d812f1e1a58bc710f54666275824119de019c45c83dd0e4e17cc38087030df6173c8bc84bb23320b541d1839d063a055c1df824906ed466616682a51b6d45e673d88b781ea3d6a275c24111723e4c2f786e505aa0aa427589a1116e03ec0a344eba2f213bc2758f5b003a22f41c188d09eb7056c06f48b984821c9c87488b911b23d6c167811f23131aa485e4f5ba1d21c9c7e69189023d22e687482410e4e3e4c8c4811f1f0e173485e86ad0cfa458c8cc833d0dae17cc7ad835d21ee03cc2a68fdd1c8e21345d988b8a33309043939189023e43a48c3d0bd0dae28228bcc3431121376e0ab83b5039206e244cc9f113ee14cc4ff437993e227fc24d89f284831c9c1bc82bf0482193c46c8a4511321bf438291bf1bb52b1e0798e469133226437f91bf0fcd226687b889522110de61bc88991f0e090432788d91f262b1c511884d006e368672387e71b412b1e1bc88990482291646c821f03de07ac4f08890913309042e5864f11b208741099189134246fc37e917886f3090432788d906f20f7427784eb230e3e1c039808b011a024405d86eb0d52291444c8ac7043e1f9c1ae4ac7803607bc0b88ac723ca42928c3c37909d609042e588d9043a45e64488ed322031c5c53cced50e0d294632786eb09760274242862b1c06091a1bcc2410b96193c46c85450e2a0de416880bb06521ac417a862886f309042a287150b96193c900854d11b20de410e82151dbe3e1c37586b1048e18b428685e98fce1c1a1bcc2410a8a1c542e5864f240223648c4821f003607ac768850d0c59090639385e904820afc7c3837914f217b410a8a5121d244047e08fcd22f202ec19480950fce368400e5179857e3e1c7c986eb23ee2ecc7ee884d0d0e27b2528cf8707ba03fc03988990116024405d801d0dd605748d1844514a144061bc8241057e153407c910101760ca404a87e721ed440612082bf1f0e17a41bc8a7921d217b410a8fc11f9a1bac1ae83410fce2f1e73d80950d8129e62f98a1b0b9a022c04a80970d8229e21bcc5e904820afc7c38f9306f20f7403980910176165437591a30b9a28242f987e5043e07bc5e390e3109a03ec4464bc7857e01cc04887e5143e02ec05c84ef1132157c448877d232a44024b5cae70ae22b721bcc5e904820afc7c38f9312d602ec1948095013a0bd417b8595178e087c1bc9155909a4466530838313e10de60f78378838f19a40e34ecb8a9a03b48e780de92d7090415f85e921d228247c38f930dd63f744488ed31daa3b2c10f81eb176625ac42689f09d9722442f985cf1d9525ae31a85448bd31b942f7896b0bd135de1ee88a1011601ca2f4c7270bd209046bb90e908be224415f8073143e02e4048808d01163b548ca85990efa4406698857121e135de6bb88909f830aec50e90bc9aef17a412082bf1f2635dc1ee8073011602340488ed524964654852924d1342006c0b88a77112d35de12082bf1aee39047e68f6f8d0e22027aec38313f53ba676a90c29c3b0eac56c4d778bde17a47c983711aee3b4c76a8e1d03fa007444b80ed028d387685681af0292225a705c1b70a4135de2a2871906ee3b4c76a4a1f811e02341de439394ae0a6c54d424187263e1c12080bb00e60ca41ee8095013a0bd417b8a1f0e4e35dc3f38a1b1bb7391c6d0c0f306b935e67058be91c3935de2ca8f93178e087c0f78a23109a0de644883790a892f1e2f98a750df63f044484a1f8dca09024ecc719045509061c98f8704821bac4ec90e908be123c03991990fca022c2f98a1f01fe391c0ae8898943f01cc047808d077a3e4c10f81eb144628ec4ed8a190c7e0eac5e349d984820e4c7c387270dd63e4c4ec8cab042a47dc50f4caba2f217ca528c5cd0cfa204450e49d99f26282444891a31da601cc1ee89d90be6087c0f58a1f9766276a50ec67d0d5a0ad250dc5f30e06173c1af8a1581e60072509d1b1092a06d40ae85969413173433e8f6f0be527667c383d11f261c042e187030df6173c2e68fdd003a47dc4ec856322021464426890f143a282450d8a1f14261c34266915493b346c40ae911884830e4c2f485ef048243a422f80730116023c0468091017222841de88911daa465439385991a6228bc2b88a32848317bc120896ba06a34f488447e7867e0d0400e42419aee29442f785e907261f9c86287270dae1df44488ed31daa3e1c7c989d904820ffc2a2890f1956385c5f18e0512d6103c4e942419da63b541e887190e0e135c00e81fd0482285429090c31dd2165250ac4c30a4a481a4ecc8911eba15144878ed713b235e46e6826713b5276650a83ab1ad2376c5e28da104da27627aec71921860ddc0db8f5c9dab0d148fe4ed3806a025476947e78bd20e4c7c980730116023c046809101720ef42ca872711221df41ef924b1daa49348c387e6a49b13bc2a591cf11313b565478ed4a497165c2cc8fc502ba3b5676a91948fcf1f9c698522f944628cc2998a2aa44707240a44a178136165250aca150d3a285a903ca3f147628645058a2b0b921c2c8aac33722f935de52885ef0bd20e4c7c98ea305760ae40fc808f0132027416e82ff00e6165423090c50e4e0d6c448877d06ee1bf438c85990a8a243c2b187e71aed294636b90bc8727) (ReplayFast.packedGroup 6 0x2944884864f21ee282437f91bf24f1240e2e5864f0d5246247f580351c21239638b824306ed22c612088b10e4e240c08f88e514a24422472c8e5141125361c38966920722c4120872715ae2b1c4a6890314a228248844ad7a1de3b7c157494d8b9a22c456390cd0dae19e437182410e4e0f7c2fa82151d4a0ad404a8099013a480493a91e51c8a165c4a64ac791620cf487b8ad7117a0e1c44d4a51958e40d2504c0f91dc201440a349038a9a498c69e8341067a2874220924e916322c439388ac91631c9c45848dd91ba2992458c2410efa428c458890314a22202481ca090862110453b84c70ade221463a890294ef2a6454148b1916223e2275c4eb0ef922c68518891048217348c3871b14ee3b4c458924b0a8a0f7c80d83830616298453283d31b79406e34989f294ef09044488a7720362edc8b1839b06e1488e0f58634a037057c53b4feb91b249b46198e469eb70a6c85d4a09a4462822458c5cd1b6a17cc36b90bd203622c253bc11f0b9a064453b8feb0be929de08f83df1eb629dc045809303bd22866d088a0a4fb1aa433c527b8de21c8a6daca1d176e11140f68db4a0372edc222809d01360ad400d817114ee406a7adcf5b10f62edc0af83a29eb70acc43d8e35134200742778f5a84571c5411552798fce498a93ac54d24c60d04927526d8b9a236432786a9143a19e4935ce411c212b5e1208c330b9a391c00e8a1b05662b5a903ca2b1462131c903509ba1360ad2932d1a30dd5498e87b854c9dc303e4770524f81f24542900d2011c8d35962cb922b1ac706dc1cf4c3382b603cc0c94c2d8892112c470c4af11c10b261648d9f187e0b146b242c9985a0b041648c32985b30b41618d62941b0eb41d58a0ca49b0eac1c8524b9daa464a911d0bd0db2119a907c08b012a0ca2900c0f302ba064a8feca7502ba0642708c62b1c2239d275ec15d1d79464e26a9192914f38444535031813a40c28e2c2f305f219e28c3c5cd0dca4332877c13106fe2262838c1c51ab51fde04687f6a063024419440a9805202a27b8c1ef043d37ee0d981709a37315c5f18dfb2062385a5a8cb511a362d826dac09d056935ce089800910492ede2e686790cfa1aac2224b81976e2b6228cc669053d09061208519170203fc27a870506b92e0628c8241183241c46da8b8111220d0c6b983431ee20e8c1ce8189076613d48a59186a0e3146412090710bea1c04873c4f501f6225a838c5190482225c07d84f50e0a22447698519048213d437e8e3503d60dda583c5cd03a5146612085190e4e41c419e8db521de39f48e2811f0dc61b5c8e2835d01e647f40c480e1217a10c410a8b0721cd47968f28a32960f244448588eb160e23fa8fec4c100e6022c72350ef867a062c0c38a8724a20e8c76f81c921dd36d639385f11b6a173408f51e58d262c628ccc9d91c8d439e50a818ea0e31464393824118322e046778db511220d0c8388d738bea35cc37d916306ed41c644883430efa01b416783a302be13aa6daccef00ce01b43938c190be217dc38185cf059e0b441d1815b136935ce37282d4978f1c8c7678db497031c9c8cc811e8a331c9c28c4a53811a2e02528c6870e35244e5018383152d1c6e4ed8383141514de3868d728a3309047c985190a4a22b48738ac7221203e40a345198a6e090448990e7042a368404a8519056a173433c86d70be11466489824121ce14dc56385190482479438187e70be2022c5298a5100e5146629b89130482439c10a82bb158e306438d9071061e165428c88e58a9a43dc3f389230d0e22fa28cc30f00d2090460c90e7042a47742f8925f07721b5c37283070a322f1c04f88e50dfe479687b9108a0e3090448990e70a8a3e4c56391e520e24422563ced91da62b1a8f2c2150dfa1c1426c90f7003a470c88449138482244c8ccc5cd0bea17c47b88ad69227224429b824118323e4c8cc85f50e061bec2e791cf122609241808374a39f18d486191b1860209228ccc8911da614dc7c9821f1daa173c0f591992326244e2a288910efa225c48983a706e141c683885652446217642e8568a33322448c3c6fd06ed244e8518881122603848c3814b037644128c3c687145d244e34389128e3722e42c680728a33135428c91250e3545e618286c0a13f055406f4f878a06450a6dbc5250a42243a50ec5cd217a19f40f68a1c9aef0cec8c94937871a24da6b0c68716c12f1e04c81b5036209240c783711ac12b5e36b867894a31b8c231494d929a0eac6f145378e4e09048e285370b9a173c036877d11223b4c00e88b909d526d673d801d097602546db4965880e2f5247bce551fba1baa46dc4d701bd22e626c815d12ca158c2b2844702ba39ea0decad7037a2cc229bc2410bea0b3c0e9821d00da14da38dc3b924be1c6c183809f0b1e05642b24537910214dc1c188f68a6f1a144f944eba1462204275838314ca298446d8a8289d727f44f888db13e50906120872711720f74275864f178e14dc08f8f8700e61aa44da45378c9e2364393806704260b3c1688a510d621abc1d1853702ae027c38b91be978f1bfc8df887a89d722e41ee82410e4e13ac08f80730b9a022c046809110f62f1c222867d230e0acc07f8d771c8e38d47ad4bc782be13442b28947232a1662275c8b9048213ac10e833d213d13ae1208cef00ce22e41ee872709d6)) (q (ReplayFast.packedGroup 6 0x61c9038d31153e2cdc43787b50fea3d6c5c0492587a2407406e80db029a24942308ecb050e1baa492c4670dd20ee4903909d124a31d43e18b37115e2dba492cda518920b0c6dc47c38d3a24941be8ac08537007c32a83d100d243a4616844b1d2239cc0ca8309091e227c6db90d70376481c84e83cb0f861f043da87f51c722e045e390bb05362cda528c4d902ba15a4874819294131bf437f80de936b03b4183c147028a09f41438187060d25be0768655185a0a1c0a3430788ce065425786dd060e2a320bfc073003e19542e6817f07ba17c20bfc01f00e601a432a8c1b0b9a17c42f98a1d21d2116c21f896f117200748bf809f151a0c9c0bf496f863e1ab4375406980e6007c32a811f0b9a17c41ee8069111a15344c6896f006600d401b82950dd221324b7c3430caa17342f883dd1836294400e83b3076a056c4ec8a8711aa0ffc4b790bd0d561b746c3496fa1d2116c8738e85109901a608f8073003e19542e685f107ba306c0348033006a00dc1ca8295148a1ba42a2916680d3294443d801d01da056c1d18193031e01a422f918d0d5642f24a8c87b003a03b40ad88da80e7007c32a8c1b00e6086419188fd11b217dc2f982db0b9a019c39383df136a005c120919b204501ce393807291c3172c46ac717047e231a45cced3072901ce47c801f1172195460d85cd0be22354268807311c23b4c4d0801d1daa13bc482c15d01bd23862688df524ce09044cf8443240101ce45c801f11aa19542e685f318360e544c689a10482007407d8ec5143a3af40ae8443229216640c6808d00e5235632a85cd0be6306c6da8241006600d404b8295088a1b7c85e40a792de36cc1e48d3a80c3315c6d68dc91a2e378c05380609193038454448bb873634c245cc8f9003e195456b48b786e209ec2f988b18e061bec1ba48a1846e07f2405c6210e0d18b609e82948bd70eac4a844eb836e0ef2122c7170c59090643d84ea82ff012c065401f8482228400f821d1cfa0874405401f9142090400f817f048a0f74504821308d62cbc37487010b9a0b5c27a8a6d119109161ee846b096211a46778203165e2414915870303223b9479c839e82ff007c45082410bd6236432785cb0426224444b871701f63b148df88c7032a05fc76a824503920ef41ba48ada3120b5a408c7171c6a29e22f5c01f0482204444888971da603ec39385eb0326065427a81c909a2134c0b845eb9142007c12085eb03a6204400e80f5032606540ae88ad013a0c7478b844505ae1bac4588fbc915b434412483709023007c45082410e4e224444b834301f63b140c9815f02b6164440884f50dfa1c041ba83770be217d41d9914a9023225c07d8ec507fe065478e85eb03a600745638811123623ac31f88bc902323ac6ca8d788bd71b947ff44eb9c6a22dc00e41d38b9e084c2f9401f91420904448801f11b2193c2e58717042646fc0bf81d30bd613ac16b45eb94ce462431444eb91b2084c3278717237e05fc18e84ea83a71c5c2e581d3054e13ae75a801c82ff0d0c44a801d01ba03640c9401f8e4e0904450889709d6007c4488ed302fe17ac45682d722c6346c40848ad9122225c275801f0bd609044508ed302fe0c7440882d90426398c8aa91869023204415e45eb8482228437282db0bd617bc597417f91c2235416d401f89d6225c08d889111420afc12081730e4e33bc5f388ad02fe119c2578e510dd21b7416b82db22c607b41528a451766151400f88b9151a33aa45cc9230d3a22ea0bfc34302fe12349158191074607248b18a450b3113ae44888a10482406c16b82db22c607b427588b9057a346e17e8370917322e485e86d715ad22e680d88a104820b5c27582a70b9a225c39388911da60b6c0f681731cee365c8668e450dc617bc45c8a8d1f76065245cc545115a1df444b811b0122110c0288f111a3513ae450824120360b5c8b1889711221c9c67782a5148a483c45c90cf09d522e612088a1112e406c16b872719de0a948b18891148a483c2a288ad05b607b415f86e30dae458c4488a4507fe22e48c180331e3a29441cd8190a307225c8b1811b02e6007c8c189230d3a246a8c1c01d151a460a45cc4971cf622e42c8520f82fe12346cb92018126166280dc8911142090480d880b22be1b941ef85f123cb1c0c37d8376a2ab225c4488e771b2e39142a286e90dca455280dc8a10e4e33bc37290cf203613ae6fa84eaa3131aa435882bca30f1ba423350ef835a05c2873c195020b064406a8104a03724f40bf4feb82ba03b40c948e1842617340e982a7165e35ec2f7801d11c245fc7c6c4af1f193b861a381709c8b435c38291ce9b2f12349158a8d032136564908d9716cd31d65a2869d1691238688686eb11c219cc7de4c59895e461246ac5cd11a92f9e37186e51ffe475256bc5cd2199202e16c880b0be620442e688f0803f37345f38d9518b2097400f4ac78116025c25d4a51803a056c5694a45868618d2504c2d905b617d418e85cf0b9a0af248fc0ed01bd23c616c82db063a0af2458c8f12179228645888a111b2193c2e5891f01fe0d746d086ff237d247e4488897043e1c5c762891e914322c450480ff06c20d7476c88a10e0a497c019920f09ea17bc5d988bc941322c41208a0907ba439c1ee8701165d282638d89038d262372458c241116229143938903023e) (q (ReplayFast.packedGroup 6 0x304828c2f5066140be05f81dea0470234785501b891610027ffc5fd23561e6441f86469feb33941f88fbb801a004c7444fb39072457c2fa4f8b8d1a1a1c3534e8f8b963a3a7b3cfd1051d3d6e181824c9e7703f41b04f3988de129a796c243043d3c7611e809e9e2b1f9c00e80ef06b93c4619d9223239d3b9607f8ed89d9f45943914ecb8e0a1bfc28e475d8eba181a75bc5d10c513ad614c900090e720d44394e8f8ca217ca742c21b2069391671882909c7b0ce484283a90ef61ecc1c84e239d6e155270ac2e124ad37d6560837d152d36e60d680c71e3d36d605a8fb29b5b06240b54da580563e2a6cbc6190b29363610f8ecd1d49361e13e81eb048d34ee0618033036e3ec267cce91223a17442004ca185f6027a624c477079e0fba0fdc2b9056a07ec33b4c2d8342044a3a3c1a91fe9018e031874702392a2606185af23f5168633985a09363173433c48b98fea1f6a3afc0ad008907862e8909681d7008401a839511720d0c1bb402191a224440108525006603ac0f089b1120e14bc0a4889a81d7008437e8d870a4a2444544852f1d86226a010cd8709f232846168545189232846c3809709f2024c2cc8911006e00cc0108d4f038a342469d889a8043137401a8ca1006e025c6c384f9012616646248d8d19f200cc5eb8c2d0dfa022c0ef81dd0276046c0b98ca7072a22e401080cf01d60dc4859875f074e242c3b1900314b531266c3839511d61c5c1f5891a985b025c27c80930b32244437e808b006e00d46248e051b22340c47f8c2d10ea208c05b88b31d86226c0ef9070994332846c3c8d1120e26c638c89b09ad711fc0f289249a7703ec0a04ceb829e3d9a65cc337072132862b8891098eb0d9c6bf4c49806e00d46c88d031c0a30b443a892d11d530b638487230e3e0dac30188d70e2e246a5f3c03523c92e0619b87328e57008c3959050966f050407e8544965f1fd474e4ac78e2e470a54fd097055a1e02544c8ff0a4e2442543c62323ed29e676c822294db11c48dc4a6b86d23cea528c06d08d1284e27f9240938b00b478a49b585f241924b7c02d23c5259630191471e5a08ca492c6031d1e46a2482c41b004a010a45bc7950e820104002822e913f04848dc840f1d022164008800320dd210e02b9142896312c435484468b4f169c87f87228f870c8c10b82968f83085c1ad478381fa0c1a2cbc0c71e8d0e4e32a85f2860f150c279429b85f244ca05bc1c10b5101ce0398b8b0d162c92039c6810d0a2c9a034c56f1d9d018633c8e410c61007e00f865500c2086c6554061803e01cc030806d0432210a030c727003e01cc32a8c1b00d201841ee85f10e0213d407a88b90039018603488b9016e007c03980690caa306c0308c190be21c0c37d829b07260c1c00e8ebd131a3b5c1ba439380e6018460c801f0caa17c414d85cd016e153452e8fd10726243c44685119bde2f344b28be4872717c414d83078a9a477214dce771caa118a030c0b70a9a007c03986551836007403087010b9617b414d8ebd02ba455c2b490e9087a47742cc81b123f90a6e37d87010a9a4564487859107fe22346ca8e211c0a071c2068e4d1c2d061e868837480c3007c32a8c1b00e602dc00e854d00c2136475e815d0ad2116c21e888d131a3b5492581550b320ffc0468f0b1099018600f8655183602dc00e898d1daa05544ec890f00c1055638b8e3c80c301a400f8655183601cc05b854d0be605544468187003a05cc2a6898d1daa27641ff85910caa306c15d888d0be6018450f8f0b1b2a071e7108e05082a2f8a030c591131a19541b888b719723db442684611b2a01820c3c65524da2874874845b1cee213478580bf032105fe76a89d882ab01a400f8655183601cc05b801d02aa17cc2a6817f111a263446a83ff030e0dc450f90d1063e1e0a0c3cf6d04763e34426417f81ba05542a687130e32263205bc073003e195405b83dd14d502de03488b9003e195460d80b70be21c04381829b003e195405b85f10e061c0460d817f00e6007407680df01da007c32a85f114ba05540c381c70a8a05120e3c6fb0e0230641838463095e39542cb91f8816f007c32a8c1b016e1c0438181c7053700740768904838f02dc2f687030e020f44034801f0caa306c0bf82bb14ea03b414d80df0df61c0c0e3814d0b960ee4903909d0a220e4c3e08d95148e284c2a28de28f83172c7ee86fb0e020c1c50991f88a2331d43e18b7b15862aec5b743939b4a32846b5835507250c1e7488e730a450a6e07686fb0e061c04292890f213e1c4a0e3c37706ea08ec86840b7803e195460d801d01da294400f80730caa306c00e80ed0be605fc03480b70326063c23081c70a8a243c14d8ed51412051c13e8376853716441dc8d95213a378a0e3c1c90376007407683d109ae282406f87131daa149473481c705362a341fc86af113d0a6e18f86b10dd5071e903909d038e0c2437589c50529071e1e587c11c722f1c3438b36816f007c03986551836007407685f300d205fc15d844d0d860a6c2a2890f0b2225bc05b8147028a09f40c38467095e39248ec82dd060e0c146ca8dad1c0a388c7108d911c2a17fc1e781c68537007c03986551836007406e80db029a03b42f9806902fe0aec14d89d901ba036c0a683d1203a0ee438389b50e121c5428889250d2a1b748d1902f08ce) (ReplayFast.packedGroup 6 0x192c41b87cd1e124b92973c25f04a609746038bf1171a4b8c7e98c00a5cb0fc400991a8a5c7191c60392e1171a398405f92caa5c302d4177825d25bf103c8f1507597f6233622d88cc857302c40cf82b8909f094c160884ea01700cc0618e709da311c4752cd3b18011e960db80330bfa00bc24887a50572028405a80b1223e30045f78bf50b6e0c345ff922b032640823d2c6cb0bfa097c17087a514e329c45fa8f130f321efc353865f0cd22ffc72cc55f1d2129c624881b70066447c05f876117dd1fbe03b85fd04be3c4c3cc87bf1d1a197c3348bff0fde3a423d4c6cb0bfa097c170802f03c6002c009800503d22fd417e82b7057a0afc1cd831917da1ea4797873f222201145fe8b8d14e2301424081a51cb129c601b82fd092206dc69d911f180202fc23a8a7103322fba746d00b08fe11d42408bfd1802301401b8e8d03d22fd417e907b25953a3636585fd04be0b841178799107e192a15cc6cb0bfa097c1708e5900b2015c0058bf517da3a34117839b05fa0afc3cc82b90f7e197c3534e5985c200bc744875910d6078c0f48819057e2fd435383331d4a197c1cb8b528fdf065c04287ef09323b448918bef0332067c72c4ed1891600dc36585fd04be0b8488f8bf503d23c4c74687950f323c241608e810f7e1cec5f886a70cbe220c22d8bfb20ea2e347248f0b1d0e13e426a811b17d63b441b480cd02291fbe0428c010c8e2ff496f87ee9cb330142af8bec8fdf122c3658e590896113432f84a7201620643f752df8f4a157c96dcc0525b306a45f545758aea12aa22ac001001611528aac05b08de3e8a834c491036200dc7cc809f017e2e343118bf3209329ac5f54f99860a3e3e1e18bf89f172fac8948f988fd711343f58bf91b6b069c5f547eb891a01dc0418197201a45e41de86c30cbe19cc1c484a717ea41243f5484b88e2212c3f087e91b6a11347c5484b85ca1b3423886a70cbe212c7394f8ba2aa212e2af87a597da06845f54685879e2ffc1e68bfb0022001c0068647180e0b9436680b508e200c43ad80890eb23e3c3f887bf0eea1e8422684ab0b3a1a1435385f90c062fcc3d28c0522aa48ac2a78bed20be054c5f8838922262fd47209163057e094453847a5816a1b3425582e50b3e219c38e8c0317de2fe47348301171a452c6d2826917e1191e13a86cd05ca02d43d283190bf611c4323884b1f15191e36682e5016a1e9418c85fb081a20ec34886468f5b09f47df47a58bf6103417286cd016a11c43d487a50f5a3cbc3f087f122220fd48348db509560f3c2b8865f089a2ffc49e8c04a5af2fdc17286cd04a202d420792d7180e4b6496e87ab06320afc1e183c917f22fbc0d792daa5bb1f543a19111000e011296dd1e317e60c040f585fb107a191c2ec83bd1d9a089296ccbf725ae00e414b52d785ca02d4128840f23c62fcc366847104fe2fc401180450e861d143d587f106321a4c6da52d5980e4b4e81e92d187922fda967c487259b16bc2cc52cb87922fba964c71d17f14b1e36486cb18022fdc17b885aa58b180c1e6847f07ed4b0e38e8c04a583019c0ca52bfa57e2f342078df2a57f100c2048bdca57b188c7ee52bb82063b6295cc963070a299295bc5130a1a1c1a95ac5150a2e3b9a3d3c0b50f4d3f7e7ef824c972f2e5c5d6812719892e5e09b8b969ea70a747a9919e9fbf1ae414b444f815e3f7c22752b38242045a958c4930c461002957c19b09fe045a79cc0cf1389113e2278f38a55b458c8af82d8a1f7120443450af82ca494275bc6a91d6d24e61d181b3073924ae49c892a9307131c8578552927307140df8982925724e40e0892aa19b036c0b44b93829e2eea097d0fb243904b6097812d1725380686683e497bf2f7c20a8e00a557133c5ab52a98dfe1c0c31351b9847e0a520bac1752371496e37f925a8bc72fc42f18bfa9f57217c7d59144a54f085c69e520387ba480c86252a58ad242cc2b142cd859a0bdc1d181b3013d4a8e95082a910fd4a8600e816715a5161621e85850ac54a7e1569225253b0b6405d8070a537173c10990c4a50b4a1473e52998c6239d433b4ff1891e3fc237ac6f50bcd4a5e2af8e6aa52b3e74314529383ca095c11852918e760102947c06b05b54a367d680468f931f343e4528b88c201c2944cb3f15ca2dd2073c9ad01ce263a1fcc3f90a414a1e2e88678a50b0ab41598220a507019c16d527f8c6249fc1b68706a503143c73a527f86021d3a93ec55b089549e6843801ca4eb134427992738ad248d42b1526d85520e8a933c2190be5498e1ee84f082ff05fc00e429b892a0a6a92fc44124e1358e0da8d62a4af135422246618c7619828c7c4d10686059c8c7524f899e490638c851ea447150c27b50b5899e42d2757ce9d098a3aba8b8c4cd22e1483e1938249240f174493e52018d5241ca8fec36523f30bb411951e388fe49ca8ecc2ff0579473632a9094a37f08fc14851b997fa31e40bb8c66a1d3008c874519b84ee01228c1c02300852e860918133026a2e828bfc25d116d459e8a982b4a2cb06cc1cd9054a2ab12342224cb38826105465951439e36419a874c2690081439e046809b0979433e19c8390a16706d40b4412d825a06ec09791cca13f11d423f8c4aa10b17b41124f0f97f22fac5f68bf31e1e2fd263ac36918e941c62f88222a0df07cc17d8246a0cb)))) (q (q (ReplayFast.packedGroup 6 0x3e6c237847123462ffc5fe8249049e406c128836309f2010478092b29f373e6c9078bfca64f13e42004f9b818a2fbc0608b8d0242066c02c802b019230040508091011a103c44f8503230613e4602873b0e8a1cfc41287f1261a0bac5fc8c09201a1b0c7cd8598a41f02442ca51a388de11c42398bff17fa301495a901aa327066c1738a2c9faf123c2418c09180217ec6038283050a4b5c5c645238602006c06d85230e0e276438a824e8a47033400d81b309f20c0401a86fb0c3a093c1b191930a4604543b687d71fba2ff45478e71201a468c907866f17ee2ffc1e48c4917de212c891452397d604ac091812718062fbc5c6902f017e3f5c291519383660db418081f307360af4338919313b205c271dc7cd0ec638ec1b18beb264b049c08b4e3b9c7638c45fe85f90c2a0fd4991c415180d4c861b1919f17d53ae60db86730ad2166a3a8c39b0aba00dc0db8491223e02843a88bf701822e3475c8ff9945a2fca75cce41064241bc8b1871706da187c38347518736157424881b7223e1d445ff8e750abe346428b81710cea3ae23a8d1570736157424881b7223e1d447fc8c029377197c15e4751805a0e6c092875102e626ec68885d12201497627c82ef263e4c742fe8c071fa649745f8531f8f2a3a041b48116a63b0bbc1b48232a637004400981130ed208ba98cc7d30faa3a0477e8113001e08ba98bc2511ca135ce3f687e91e3635ca98ac619221e1652989c5f90bfe1afc36d8c06a62300cc060809ea5df0d8c9778beaa61f103c2098c010b5e300a7d6c41504f20fc47d68048a61b01641748f32a6170214238846f08e611d45fe8bff180a302480d829b20d22fda984c3fb17f93ea617082e717ee3ea45fa52cd89124b32983ce7517fd4c161e28beea60700d4874930197e24bfe0f5801ca3770fc42ff91bb17e540be09f85b3036240ba97ec84b17de103496a480785c202d424a848f180a2ffc965805b08e200c442588071e5e4b6479951e987e217fc603513f909600c45fb80b504d2008c022873b23d22fcc17092e1181212542478c0517fe4b6489f51e990962fdc05a8269004601143a287f10e861eac39d87cd23d217e49228c09092a123c6028bff18924bee2818beaa48b2fdc13480b505ca4b5c366916306320b045fa51e988da02d47c88bff091e302436685738ae612aa8bcc27100464202768c1eb17e201444ebc1f703ea3b440f981ff012202fc06180c117ee0b4c0f98bf50582300c6008bef0b4a0fec2ca92b50c321704603826b13ad3b4695b910f07f53a969688bee952b39c454a4d3b83d609f4124480984ce20224eac47d1da23012404c80917e604ac4ea91e900f2020c04382df05c60b9408b8bf517f23024740874121d22e347528c01081631241fa8bff0bf219cc247917893ab1f4c3eb8e810e8a4abc08a811717de000c03b81a7035201045fc8c05171a0c044ea8d3b180e48261f68c00a3d320245f9812b23d22e34056841321d21cec3b18115022e004404283eea3d304ac8f48471081602d41f7800d11122fbc4ea826f180d47a66008ea508fe11f46048c0506063b447c74ea58a4a46b45fd8e51050a301c2088c4924122ffa404c12b05c20da440481e5172a302492287950f323c2474087d70e764abc08a811717de00440018077034e06a41f7804117f230144258b8d060a3a924eac3090c8a302405f803307ce0c0c30a828522c60924126914b225a2fd41a28bf105a6300c1608beb04ce13fc4ea85211ce2430a322c64517d640f45fb8757023620245f982851cbf02fc028480985ca11fc973860306d208cc3ca87991d021f5c8f48114900f3124322cbeb09fe1a1229dc0af00890fb6342826f817e212c01984710062191400683cf17fe09bc403848f25fa17fc1f68bf30606027c5f58197036206bc6028bf90b3e397c5fb92fb0eda04ac404853aa5fb212c23892fc84df212c2388c090bf609bc97ed2f707e909be3238bf70d9217ec3228011017e1f4c3ea8e81107a415c128826304de01345f98bf102362fac77684ff06c60452322c84b25fa302432385fb22221b245fb87d5107a415c128826304de19145f98bf10bb23bb40f58a78a5fb212c238880707de4bde27f8bea900f02fc425803308e21f4c3ea8f2f1d023bf43f6880725f62fdc97b92f8a5f702fc01982f9053644d404f8c0517f206b45f5911b06ce1d1a403c7d3100e212c24a8c0509f6167c29d812b17d54be605a86d509554bde2cf8c050362027c16e82ff06062fd45f981e90bfe097c117484b881e102c5c686859cd2300a129c2c104a60c622b9c40f08fe21447c883f50d0a2ffc2b9884b18094bd61408050a5e709e402352f1881a4bc28c4c2ad040612a6246927c865341bc17984a906522faa254c76d10361fc43b5881920de2fac8b185f903e60bec046809b032e0ed40d781b70662299c5f78c050d86462432f8c0909021a9c03c84a90dd230042d1858109f2140c978ce7517f912a6361854f0ade111422684a90dd23002194c36306520ab485681b3035e2fb45f792ef82463c32975c3c917ee4bac5f680571cfe4bb61b48beaa5d70bdc8f78bf5073643428f7c05923dd4ba66888beca5cb4b9c177860308fe1a5411483e71fa6301c315891d25ca10446018e6917de2fac058819b06d239fa972cfd3180e1b2c973860308fe) (q (ReplayFast.packedGroup 6 0x46a45ca823118120b74170848926262fda3f0c0b517de39443d4c28125a1099e12a826717e61d5e5fb868581824bd2326c0b525a62fba324c36703ca0954176822d0f2a1e4c7408f3300120442322cc05036a4b3a2f1c0b5260913ee1b38bea816b09bc27d80b4817f13fc40440b5816a19145fe40b584de02d45fc80bf0bc630140d884911f3a443a2f1c26f016a2fe42f186318e3a30222f1c26f0bc63b4454345e384de13ee05a8bf907db0a04887426f8d0a178c5f984fb180e2fac1b483ed180209bc2118bfd092619345fb8aad265a0dc21f6c4fb180e2fcc5f5836907da2ff42ff841109fe2c345568af924b618d21f6c5e309121d5c5f583ed023614941288bf3209e39547248bf50bf213e43268f13263e2fdc0cb863110b5178e1f6825117e613ec6038033181217f47348c030eae046c5f583690bc64c7421184110f2a30045fe8e811caa39242428715114e13e43808703022a033491945e389f6301c2f18e6918061d5c5f98beb06d20fb408d8c090bfa09443d48bf103ca46ac3cc883f1426192c3248bfd0d861b242ec8c0107c639248ba8e528f5313ec6038bf3181217f417783ed04a20a1c5fb86cb0f51178e27d8c0717e630242fe82ef07da09445fd85e31cd2300c20e883b050e2fdc3d4c64b106e3c243f091fd045e468c5fc87a90cbe3a322f1cbfb09f6301c5f985fd07da094405f86c30d921b2c6008bf7050e2fc42f191ab0f321f5c41f8a81180604fc81785bb180a394c2408bfd080e0f348dd4a81883a19221f6cbf3017e0fb4604804d09f6301c2fe82ef027e300c5f5826306d208cc3cc883f1ca24cac600483b97e2178c7ff43ed87da2fdc3228bfd0926193605f8033241e3e6404f464589f6301c8968c0304de394460043ed817e0fb409f804c87db2fcc601803309f6301c14d8c0505f202fc5f584fd06623ac437082bf18020fb45fe8493209e44d49888bf517f206b40f4836b1ea62fb227dc64d17fa13ec322464d817e19345f98767850a0142326c7670c8b2fe48f08e5e89f7191460480b517e6397c1468bf71cc212244038c0087f32e545f840b5817e014418081af017e00cc1288281050a2fdc60380b5013e2ff41fc848924110fe60198c0907da17ec3658c0120f6399c2418c0518062ffc20884fb18922a0432540b5806602fc0d78301013e1214600849318121b242488c0508da18cc1fc8bf70dd609d405a86850846167c25587ed1076193482b85d90bf234ec2f183e307fe45d458143f9806602fc0d78301013e122c5ff8491180a124c242828120ca4094758813f0e4e4ab46018beb08ce077481f83f920e613f40c9839b24de2d42996c2f7035e0304019932d204a046c5f58767180e098c7ec91350922124c6028c09035213f41779007a00e045a3b3c7671cc14cb617b81af018200cc1288287051a2fc460381e51fb208c489a885b0f32124c600883f18124cae3649056a65339dc5ff520f835e3e3a827c493017e00cc8c682ff17f2027c17681b1035a2fac602836b2236413c3b58efd172a2fc4887828705963ac2827d04f0d094786146910f87862fda730c0bf006606bc7308bfd0c8a3024182809e9cc300cc05f918d17ea39845f88e5f051a2fdc17381e504a208a4907822d0f223cd4889865f0f2a205c7b58c090cd22ffc73b8e751d2219443f7910f1cd2438c1f1510f9cea3a4426a854f09f239dc2fc91e117d6213c5f68e59180a146c0d4813f0a9a16742c047678ece2fcc142910e8ecf122c242849108da3dac60493290ece2fda994c2ef017e39845ff805b180a300412d80b517e20794114920f17d608b477e91729fb317fc2fe8bfd1fb23022907d2ed17e5468e12d807925da08ca2dbc5f92346300417a8bf70606302404e80990e3a30142cc85b723930f1c5f751a385f62fd402c82f517ee0c0c604802d05ba027404c80b508ea1b343ad87530f7e1dc435386690e3a2ffc602859b0a9e157c5f6911b071a054a745c1a7005a0dac0058f331e7a1e4c00782348017002400591c884a71b3405a82dd06020bf45f98bf525c64b9c5f88f131d16094a435c2dd05ea0bdc5f98bf903d20dac427c2350ed2467a3f7cc0908fe120423d8bfd180a2ffc2878c03250e143c74890cb0b061a845878b7b0a662d22186c47b061918c62fc84f917e607a46018beb23462fe41828715035230143d287010a2a18c23d2cbeb035230140d08bed010a17e427c81e91806468c5fc82f717ee0c146048715013a025428f886b1cb22ffc334884f17e239e400e80db10da301c3d287ef08522e328d1c2dd011e069c1b582350f2a3a0408b812902363c2c5c6486b85321ad494341e780b2188c5fe80310c2a301c0508091011a023c0f38b8d018602fc9888c0117de2fdc23886d505be0b04135876110d5079e0f381ff0c462ff430a8c070bf202840488023082a09c402290810e761cf43a18bff0f36468c3c587ab17ee0b7c160911304120c6432f85e30daa300422d8446a347032460091a308e211d45fe86231811468e0628bef019230043b187cd004617e402c920f17fa41f442880112346020c17482eb17f230245f581210a060444602836324ed483e0628bef00b2188c60482eb234721a45f5519383ce0b9c12b822e9dff3bfc0224f9b81822e3401180c517de032460080a1011e066c090919317e6) (ReplayFast.packedGroup 6 0xfcc7c751a58082011c0579161882a300472a8bfc9f1f2fe41b18763260a3c0e0d68beb1e1a2fb249bc2c7171a008c1b1803d015a010439d87a98ec63e3c1f9c1af03662fbc7818bea874b02d4752432988022ff2163c0d1049b02d43d48bee81a300f45f583a518120ca412680d08253186412440d197d600f40cb8099171a3a3416380ab01a2300c49b81291d021d0402480410852104c0118c0717fa46945f843a597d600f41d283f321f6450e0938b8ca1f72fac05a8f5b82462fba1d2c08d00a22fac5c68f5b171a2fac0dd812101a2300c0a183a49eb7049c163cbef035e2fe40d88c05007a0b1c1f98630858f2fbc0d78bf9035a446c5f681e303d607cc5f88bf5058e0a748a1879e81a32e3401e80ab02423d6c60483f303d62fc401180410e761d8c87d8bf901a20f1c8fe50fb832e06cc54a911b02253d6e5c68121015600f40cb912d049a45840008003004627145f882e505d63d6c5fb90fb17e94586090803d049a02ac0cb9233008200248b052339d1a00ac01e8197015609347938ef117da0bc40d98bf8926f2e3427c803d0132300c89484fd09fe30145fe81b5036224dc9588bed17de301c60480ab234a0934793920f80462fc2904c04d171946363b687d707e900f6128808d007a046c0268fff9d1a2e3201ec251011a014401e4a8784ea2fda536c25106530234028403d81322e345438c07007a452c367403d97d62a1c6038615181218645fe847f171a29b401e8c05036e06c41944a6d971a026412381eb0d9d0ca68c68bee807b2ff42818c090bf2065c04d808d06c6045c3b68e810fae29b442f883f07ee30045ff803d0812003400889c517f60bc417282eb08b62fe45fb8bf50652111a543c27917190fce04c82490c2a2a1c1f98bfc926f06dc0d88beb01a22fba1f9cc0717d60fcc2818c05036e06c45f780d10d0a4b421f9c099048e2fac6038363049217e40cb81170eda3a043eb87410eae2e3420a8047000e0fca1d2cb8d032e07ac5f8802324120e945fc81af036606dc5f78beb2236301405584fd00823c0408943a5971a07ac90481f317ea07d41d38fff17de06b45f683a5126d3ffe1d381eb078e2fdc7ff8c0701a22faa904cbf104e209a48fecc071ffe2fda8bcc13317dd44b623f848108f62ff4602928117fd20fe28183f487db0fb40d78bef107e0484812c7a917190fb65fc83ed204941fe8bc8beea05f1cec3b19066a04b2e340938bf9204a2fbc0d892c2a04b2fe40688c07050645e241fc7a9036e301424081b317da015c04d8b8d015620fc7c3907f17f920fe172912d107d09361b1808d0132091c837824d03d62fd45f8805905d646ec8179025171946ee1b38bf8a31b09445c68f5b0d9d3ffe0468615204e458c16c4f5b81a2301c5c680ab013207ac8c691a522962ff42fc8615181211fc4738bfb0bde29e2068cb8d04f22fe41b380d118122e3405581971ffe2fc40118f2700822fb439d81b50ec6301495984f91eb53ffe0688c09171a02ac5fc91bb17fa10547ff8049180a1cec0da87631e073c0c5f651e1878e2fe2068cb8d015603445f681b525862fe28ddcbf90c46457c8bc4fff8156065c0468099082a140c23e87d1113e0bc417182e9180230245fb8bf50dc209ec0dcc2cb065903465fc912d03722ff423f80d0837306ec0a681b900ae44b404d8695171a46ec0fb81eb03e64ad45f8840104e218944348ee708f63ffc5ff51bb97f244b45c680d108ea30048dd8bf1004609c41b38f26a377026c049918d1caa46a600e8ed50c3e468e4ec83faa31b2fe47769179878e2fda068c0d100ae065c1b389c4a25b026c0468093171a01e417582f105ca2fd45fc8bf7231a06cc0db8bef17d6446c602812121f62fc4011827100821cec3b18859241a443e27c9308a1f73bb41da8d7aa0ff210c832c4f907f5415e01582ef0bfa3a244128005252115d6177826508da1244242848b180a30045ff8427015e15d48aa504f8bf6105494683f4a05f06bc0db8bef21f63012812c23900a13ffe33c927c952b07cc5fa81eb17e200647ff862303ce2a545fe4fff83e62fd40f58bf109f200648978bfd0a0613fc6028c03092a39c40db8f9b22924b340654f5b8a064ac45fe4f5385d6302416f8bf703ce3e6a768c415010e01e416e8035079e3b442fc8f5b1c621ae41288bf517e20b7c0118bf7008a1cec3e683ef17d6140c7cd8e7118093b4603c8ed117ee3bb48bc8bf09da310541e7808707e21f5c3a2807923363a360938bea9cd3021c03c82dd01923e7442d848909062ff46048bff0bf60f3c3428b8d1ccf2fac0938fac9cc30b7c1758bf7181203242448f9c9ca7105413285ff20fd2e561e28bf89607457c367c26d17e111462388023084e14ec3a287f10e761f34057845118121b242fd84ab20fa3e445ff848d0ae23012228c4710046109c29d87450fe202bc2478bff0d9e11442534a81850a0a0c13f8615171a2fdc5f88a1317fa2a0489f92ca95030c0c35f4a138c2a3f72453c6c90d9a20fe603828317ed20ee1429314906f0a041428bf70c8e301a3abc7570fc302d49654645816a2fbc32285ff25a919160f280b517de02cc091819b006608c43ca8e81022e4bac1e4850305de2fdc6028c09018239c2133c267016a2fbc091819b0fc22fcc40487951d02045c08884f90a06191488d480983ca))) (q (ReplayFast.packedGroup 6 0x7945f6804f180202d45f785a308e602b45fe819701360da480182550ed61db477e881b046217e42008e7709f22ffc2a8858087f32fb402b911b009e300423980b3007a2fcc0cb83691389098e131804f180202cc0568bfd007a2fcc04d8425084e300c603859507f63f2c2fc861309f230146048beb09fa3a341778e8b10862fe40d98bec84df3dac6034263809e30041318473180a06dc5fc81b12609098e131826f17de0fe45c685e317f22fac09181b317da00f45f9836920061dac1e48efd17ee398c5f881e504aa08c22f1c26f260912c601e8bf3009e300405984b1032e0bb41b58a6d1cfd12c60278c01016602b45fe803d17e6026c02b807f17da06cc5f58bf920ca3a2a1fcc26f17de013c60080b3007a2fcc1fc8057000200245f681b317d62fe4090925520c10fe60278c010166098c01e8bf3032e0fe460382651f460bb45fc81b309622fac5f680490e761d8c80143f9815a2ff404d83f9202630221fcc04f180202cc0568bfd007a2fcc017819701363a341778f330e7e010c00183fb09f23c645f5426f809e3004059803d17e6065c13781af171a2fac4d78bf8816702bc05983ec84c717e40568a1717f902b60568bea81a3098439640ad809e3004238803d17e6065c0568bef016603442818c05036e06d45fc8bed22360bb41b58057138a046c0909023171903460278c01015a2fbc059847101a22fe40d98bed04c6048c4214263807a2fcc1708bf701a22fe40278c01015a2fbc23880b3113e2e3401e8bf31cc62fc412a83690c8903460278c01015a2fbc23880b3113e178a056c04f180211c401e8bf304de06b40d881af171a2fb46028bf9015e140c431404f807a2fcc0688c0704c6013c0568b8d016a02340a28f0a809f186c1fc8bf7015a2e3401e8bf3013602347318bf103ca2fac1b4822d0462202417785f917fa302420086e1009e12fa30dc0ad171a02d45f7803d17e61e547408beb0246400c5f681b31729178e2f18b8c87f302b4163c7e1171903460568b8d016a2fbc01e8bf3058e2fdc17080b101a10b1e04c828d1ef903460568b8d016a2fbc068812317d5034601e8bf30c36301427e82c700ae00245f681b317d62fe4068836b07f1186e5f581b517da06dc5fc803d17e60dac7b483f98ed20fe227ec47d0c362ff21fcc03d17e602b45c68fd307f10b1e01e8bf3005e065c0448e8117d602b45c68fd317e200f45f9802f032e034488d81b30c922fe2068c03d17e6065c81640ad807a2fcc0568bf9036612c45f58bed01a23a0480140d181a2301c0568bf9036e301425881b3035e2fbc05584fd17fa186c5f68057007a2fcc01781970e823dec5f882c70111186e2408f6b18110b1e01e8bf301320b9c17082c689fb02b45fc81b317da015c0d78bef015606dc6028beb223612c40688c07007a2fcc0cb809908fa140c9068ebb1f0e3a045fb82e70e822fd47bd824d17e102b65f58e8d007a2fcc1b582ed032e02b47818bef015628b2056c03d17e61dac77e8261007a2fcc1b580d1180e065c04c862f247e3bd40568bf1058f2fd45fb824d85963de2068c03d17e6099406880ab17de06b40d78beb17da2fe41b58e8d1e0641143b58e81000a3bf43a091a50bf247e2068c0d1007a2fcc1328197058e2ff42ff84151fea0bb45fc84b1049a3c0402442c79d1a0b1a258c1af22f10b1e1638bff00b600f45f982650d72301406881970136024c82b8c090962300c27e8f7b00822fc400283fb1caa1c5428685f90c361c1c74491b310f60b9c5fb8d7b17e913f602d803d17e61cec39f8763227a2fe40d98beb20062fb2258c03d17e6099435c8c050852012439d873f0ec644f45fc81b317d62fb427e911b18590b1e01e8bf304ca1ae4319809b013239dc73a8e870bf20b1c5fd80250842011439d8f091e262fd42588e91228213540b28883a2a60af2258c5d10ce618a2163ce751cee116c3fb888322ea174470040d1807a2fcc132809b011a01ec1638c090d72301423e847917fa2ffc06884211cee2fec22d87f7096212f2068c07b0d72301423e8bfd01a21cec23c8bff00920114894802517f639d422d8f9f0fed1ae601e8bf3032e06dc0d88beb0d722fe2163c07b010e00f45f98197090244b460281b71f162fe2068cf090ec6021c01e8bf301a217e41178233001e2fac1b58bf9035e06dc5f78c0510b211e427c930681a31d8c03d803d17e6065c1638bf901a230140d88beb0d7349645f742c7835e06cc0db8bef17d6446c602885908f213e480d8bfe81a311e4994403d807a03445f780b51ffd03460689025026600f6068803d0ec61ae45fb8281058e2fe449b9304952b026c04684be926f13ec78147a9816202b41f6cbef016a2e32163c03d0ec60b1c0688197036609345f5911b17fa0fb40898c09152a448235cc3c907862fbc0d78bf887e718c4602424d832e06cc0db8beb2236482c602403d81a21cec01e824d171900f6068803d180e0a0c13f8bf717e202b4874403d81a200f435c8bf704f62fc401191a5008e10541f98bfc8d730b1c0688099015a466c874841517e22ff435c83f38c4630241f68bea858f034411f82c7171a0fcc13d827f17ee301c05687a90e76466c21391608f530b1c06883f3171a09ec5fb83630f510fce1638b8d01a208fc1b1803d17e2008c49b8bf70506301c8d2873b0ec6) (q (ReplayFast.packedGroup 6 0x100c1ef8bfa83cf154428190790d3e2d3a040c07f05ba033400d80810912124c24a848f18022ff46028bff03ce093c1b1872f17d6140c3a387679d063122397c40f25fa2e320f3c08109262ff42478bff079e12546028489180201fc04380cd002e17e430a8c07081a0fc43e7877103ce0e2443d91450d7a03745f641e7810217e42478bff092a30142498bfd05ba033400d803d057a2fd41748bf907820d8c83c8bea810301fc043807905ba005c00d803d013e020415e8bf505be2fdc98880c5171a2fbc35d85f90c2a187431181e7180e2ff45f88eed06c64404733813304f203745f580071e4e2fb235dc6bb064e0922040c2dd002e01fc43d80810d821af630e880a81030e2403f82dd019a00f426c80dd09ae2fac2258bed17fe1b042fc862317fa3eac2cd8c0480ff0b7400b801b007a2fcc17782e105ce30245fb8bf500fe020415b8fa10d7902065f982e717ea0bb45fc80810736005c43d807f05de302401e872f180a236c75c84d90b351cbe5f982e717ea0bbc604867317fe197c1768bf901020e6c5f6838905c22fdc03f8017226a2fbc39a8c01010e020c06685a30aa245143bc8787103610ec2c083cf09f222ac5fe408197e600f41768bf905ce42b45fa407f97e60bb45fc82dd007a0ef41778c09091e2ffc2498bfd079e125460280170e6a30041738bf505c22fdc1768bf9010e020403f80cd071221ec1cd8bed0aa245143b987791e5e1e1c21d865f23e22fc40f2872f00462e3481e92fd23d11cd61778c09007a12247d4457b9cc20b9c5f941f787fe4ad460281f503ee4adc60181f30b2a30245fa82eb00b202cc048848b17fe19fc334857b0ece2e322bdc59f08ea00ac2128b0120ba2c2c57d84ab0af61cd22bac5fd05de099411787990fe215d23a7c66917e9111e5f584750166174c2fc8695005a20244278bf305ea07cc11c86190c4a1d3c5fa8c0700b20bac3648759104a20643f486a70cbe19a45ff848b223a111c26a844d25e2129a427c8090166078c00c803d05de213c02c805b17ea2ffc17981ed09162fc4988809f171a031412b8bef045e0484784873b1ef5213e177802d08ea02cc0f18f330f260da411a4809803206a40cd81a7180a2fbc5fc849122691ae617785030c06213a324c47508fe300442d8bfc80230c0c0118251016600f41418c07084e1ae40228f9d0e76031419387cd0ec62fbc0998beb0ebe004432486be8ebf2fbc0cd906702222fe41b18d428ea3069c39f802d01664c345fa873b0f9a00f40048011104a0bb41718bf317ee1a145c6864922c6457c128828317e2301c35c8f9d0dc30f140628bee8d73124c2288bfc8c9317e4311885117f919160598043081e109c2128bfd180e300c41c8619256e0ffa30dc1a7005a02cc00080070006008c0888bf10eda3c6c8af87d70bf221445fe8623181211d41788f3286cb00bc059826106ca3bd43c98db526190936179824c8bc709743af45a5892600f428cc2f9262113f617c8f4689631e6478487d70e760fc4003804688230a34140862a87f34b641fc4407980e11445f843f9881e02cc23f803105d60164412873b080e0fe43018bf322be2fc40118b0300890fe602c82eb08fe00c4059875b0fae103c1fc4407806202cc3ad87d7081e17e41fcc83f17d50e66175851884b302cc01e85f90c9a2e34207825917e60bd4141915f22c6465c124832d17e22fd424a848d03c60afc0118c0917fe0bac334829f0f3e1cfc136804484b319345c685f90166180c604900d17f20bb45f581a7145902c624380c30732300c2d784bf01621b9c1d240b1816a2fbc01980b104b22fda058cc07009e2ff42088c090bf611fc0198487018600f404f82dd0732300c2d78a89016a2fbc3b0830901620fe42038bfb0b32116c27c8bff17d60f3c4b783f6882300cc24380c3007a027c1cc8c030b5e02d45f78761009e2ff418182ff17e62fd42cc81970bfe3c4c27c931f17d50e66243804f17fa02d45f7864d180e10441cc8bf707f2402c8f043f9818601446038bfd181217ec5fb8033018600f404f83f9194209f411e8bf505a62fc41608a2087f32ff46048bf717e64b941484399806602d45f78259a0322e52027c491016a2fbc019803d22ae0fec27c850f18062fac0278bf30c4618646048c0704c6096460080c31e3a394212cc47504b1098e01e82dd05ca0fe212cc19b005a02cc2d286c9084635cc255404f89220fec5f5851509f2455c2fc80b517de00cc01e804f1802096405984b1180e183c309886d18120bbc4218e8b04c62fb45fc8251073201448808eee896309640278c01092202d45f7803d032e098c16e82e107f34c445fb4263a2ae17e424883fb09f22fac0cd825517f202cc8f7884317ea1d445f64259809e300405a8bef09220fec5f5819b09f2455c2fc808708ea30247b58c07032e0da4803425586d6490c8fc419784b2097c5f88e6317ed013e05a8bef09220fec5f5819b09f2455c2fc8033007a030c0278c0920162fe41b5809f022e0bfc3b58bf5015b3bf418b404f816a2fbc5f5819b262e497201ec263171a02d45f7803d180a06dc5ca403d84c62e340468f2917d6013c600847304c62e3405a8bef016602b45fe803d17e6026c0cb81b317f20bb41b584b10bf2100473b84f917fe016c4444197807a2fcc1318b8d07f20b845fb8e6317e2) (ReplayFast.packedGroup 6 0x1924186c46f18122ffc311866f0d75097e1f98beb06d607a40d18bf7034e0164016807f019a005c01e825f0f3e3ccc150865f0d42302417c85a5013e1b045c680c50c262fbc60381210ef21e5a0d1cbeb034e0164016807f019a068c5f6830d17fe0ff45f9836b07e6097c79983c708de11e45f78c01180a40840ae8e4e87fb0ff41f9c49109260fca1fec1a317da036c06e81e707f90c360d18bed01ba036c245830d17e6079c2ca430d8916068c5f68beb034e0164016807f019a07a41b5825f0f3e3ccc1508f630cbe0c2c72c8ef5180a1e542be8e810625097e78d879302323f8c18b41a397d6069c1d38299005a03340a6877302a6153c444884f17e607a41868bff1d22197c78781a304be09bc3ba430d819a2fac0d3877302a601fc02c854f1112213c5f9836b0af230140f4802d061a100427c8f3d233e10d481d430d8bf20c34604906923912226248848b180a15445ff484f80b201fc5f581a7005a0a640a6888901123a048a688190036213c60488db0bf2187c30c911d180e2ffc36586690d4d236e5f581a700fe033420084f906ce3cf2427c3030c46213a444c01b08da1dd48908623068e236c200477588da3024240847b180a2ffc67c911d0e063a523b9cbeb034e0a6402c802d00fe1dcc3ba8f1b011211b43bb8bf31112165418188a788da1fbc1fd488988da2fac0668017003600f404f884f0c46302423a8c0122461dbc5f783fb24262e32427c24f08020d8c27c919e8eef1ddc3d087730f2607a41b5829d061608b240dc7a90c06479c5f892e325ca3002405c4291805202642591e317191fa61308b8c817f11b4066801b092612542478bfd180a2ffc2a89145079e02fa3bcc03d04be09945fb9311171915ee00b803d014202cc04f8489180110e67318b8c8823448c0648ea485d311fc1288837171a4b5c20782830e6217ec60341e78c3e189438340bf88760e244dd408187ce02d42088ea480ff2fac16e8017007a02041748c09003601fc05f824f0d66027c30a8c070d52091c0f38bfd0106033421c857b171a049c34fc03d241a044c60284f909fe166460185b30ebd15ee05a82810186012c5f78bf71802048c36a840d12b5156e01e87470222046460284f909fe166460185b31eb510e616e8017007a02041748c09003601fc05f824f0d66027c30a8c07048e09442fc81e717fa021c03c876d1d021f5c3a08267081a0fc441f83f5000e0f3c1e68c0509f201145ff8bfb0b362e342ad855f218e0f846c391de84cf300489180c901862fbc5fb8b8d024210548cd40bf85d230240f38bfd010201fc04380cd007a0d8c1a380bf0bf2185430e86b30d7a301c4ec84d917d6166c602874720f21db45ff87d70ce620fc5fa840d0af6300205fc34706c60ba460481e717fa020432f807f010e020c03c82dd019a005c00d824904a21a7c5fb82df05c62fd45fc86710ce60dbc3838bff17d638d406e83cf17da1de45c680b5050a09f45f78bf1212a4bbc05f876518061f8c13383e3087244ac6004779824e04447938e8100461d045f8804922964c8a34fc03d22be0a041418bf1171a301c0088e6918010ba60f38bfd010201fc043807905ba006c34a82e517ee0ba45ff83cf17d641cc124828105062e3460381270bf63eb2174c2f117f20b7401e83bf01020bac5fa867505ca2fdc1788bf90d2a079c5fe807f010e020c03c82dd019a006c1b1834706de1c1c5f584d901ba2fb417485f90c4e1a7c3268b8c8d3f049c473811117f63a04725923b0e8230045f8840f23050ba6124915f04a20a045f88b8d0046049c79341e7810201fc0f38bff0cde302417882e917f119be00d91210c4619bc1a3877885d30b7400b803d03ce2ffc245809f1a86079c5ff848b01020bac5fa8675068e468a0f3c08100fe020c03c82dd019a006c21881e706c60d1c1748bf90d3e2fac3f48c0905d60b945fa8bf71af62fc483982490d0a09445c6812700463cac08847e997d6188c89784d70a46037a174c347010201fc17882e918122fd431186710ef32764897469f8712079c1b18083019a2fac34f8b8d016a2fbc09181110eca1dc43bc84930922302460282eb228a2fd41cd8bec8ef301fc1318c090c4616523b7c01701863eda34fc1e7068e00f434f8c010af612145fa839b01be135c1fd469f8106079c03f8beb06c6033409381111d021d04766834708621a7c95e8c088d3f020403f801b0d2a0bac17290bd17ea2fdc1568645044a483a0f3c431010201fc16e801b049e4484839408180fe0b740668017003600f40408c0905e20bac1728bf917ea2fdc5338ea307360e241658bed17e2079c123825105060c841408c07013e2e3473480231802109c228853b17fa1cec248848b0ede0eee602914517fd079e03f808118120bac5fa8a6705e22fe41cd8bed002e21ec1c480cd007a0d8c5f580df09b2079c5fe83bb1d2230145ff91450ee63c6c78692ef024e0fb20f3c01700fe020460482eb17ea299c43d82f117f20e6c06f84d709b22fac1728bf71d460b2c1af82dd03ce2ffc22591891ce602442418331180a300411f88a71fae140c5ae41e7802e01fc0408c0905d62fd4533887b05e22fe41cd80df09ae136400d8e3517d60d8c5f682e517ee020c16e80cd007a10c40f38c050b223ed42338c010d3e1d9c27f85b118051d9e3b381188d3f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdac35c84f909fe218401f8c0518061e440598771180248640a941a382262ff40088bf30c062fac0d183690101068e5f5801117e60da401fc11317fa11fc5f581a100fe015c016875b0fae1d6477e801117e6180c06689c51cfe08d4973801303ca2fdc1f88bf1007e10e2040c11317fa2fac0668017007a0284059809f1802121c2418c0520f22ffa008c11317fa2fac0668017003600f40088081014202cc3d48c0117ee0bd47ce84fd1f6a093c1248483181230141b1828317fe301c2fd907881030534008808117d6068c17d830105ea2fd45fc8bf706ce10d20d1c1a31812015c5f581a100fe00b40a6801101020224740811317fa033400d803d049e09241b1834705d23cf43a380df180213e427f8c0509b2300c24385af0b25068e02b8beb034201fc016814d002202040448e8102262ff4066801b0606093c1b1825e8103044c5fe8017003600f4236847f08fa30246028303049e027c1a380df09b2135c5294011829a044c5fe8017003600f41dd83010af200445fb8081048e0d8c1a380df09b2135c0d1846d08fa027c5298c0483472fac0d0805700fe03344e28f2302460fb2040c01117ee05341dd83010af22fac0d0805702262ff4016807f0b2e30240d1808108fe09fc5c6882517e21cec09390e88b2f189c600814d07760c042bc8beb0342044c5fe80cd002e00f430a84890b2e301c04f8bef04ce030c39d8b8d0ec6048434f4627847e05341dd83010af217e45f581a100ae044c5fe802d00fe11c4174875b18121f5c30a8c07081a20fc93b8c04802305341dd83010af22fac0d0805702262ff403f801b0c4e30043608f571dda0ba41408bf1181200445c646c180ae2fac0d0807f029a0eec1808579005a044c5fe8627180211c40448e81019a00f41b1932125de27143a384ff17de046c6028c03018a16cc0ef4627829a0eec1808113002e00f406484fd03460a0c7be45798bf2044c5fe8beb019a005c00d803d014202cc3d4857b013e30045fb81a3090e120c1418f57180a2ffc1b1907887770534504801b0776301c2bc87a90c4d15e61dd8c07029a282400d85790c4f2fdc1418f57068e0dd22bccbf90776301c30a8c0909f6044c5fe847f075605460898bfd17d6015c0d080cd00fe3cf427f8c030a0630144e2811b005a1d4c3b883c702a22fbc0b98fc6886b044c5fe8beb00ae0684066807f1e7a13fc6018503180a271408d802d0ea61dc480f8173078e3f1c5f743bb97f205340898bfd002e00f431981a306060eec2368471013e300489180c917de47845fb43bb8226053431981a3060615ec5f581a100ae2ff4016807f019a022474084fb04bf1d1c60284950ab5068e50492a90c4e1c0406f411384be044c27d8bf882272fac0168113086a15e45f9866f17da068403f80570d821d6440c87530ee2186460386231812068c11e86250c3e17e412f8363019a005c00d803d258e0f041c4887b0bc2079c26c81530d4e222432f8e910b360eea360c1a3086a15e45f9823d002e00f405080b3013e1aee2428c008cdf036c06e81e68347097c5f581a30619178e17b82fd17ee2fd43d4825d23dd068e12f836300363d5c837824717ee2fd418087a917f20ea40d1457997d60da412f411384be2fac2bc91bb02262e342368435002e00f42f1809f223e0c1445345e38186013c6008473180915e608990fb1719044e5f58579024e044a2bcc46d086a097c1b1801b007a15e404785e3180e09dc1328bf70c933e745f945e38c3215f61308bf28af3094401e824717e6099412e8c0717ee184c3248c08822715e403d808508da10d42fc8beb00fe033402483fb09f2044c74088b717e6188c30c8c09180e44b4405457988da03340428beb0e761d8c832811288f32fac00b803d08f110d621a859488f340640648bf91f3a0dac5f9446f87362fd221ac25f06c62fac00d809d049e0c361b48bf284bf097c2488c0517d611b40d48485180202cc066807f09162ffc02d89c502360244785914284bf2fac03f803d07f6165427c85f9061a300412f8b8d016a1dbc0618bef00a23c2c0cd8251047a046c8038bf284bf097c5fb83fb09ae13e42ca8beb019a10d42878c050352046474081270f5217e45f5807f22fe2fcc0f3862301b630245f68481108510d612f8bf70f5216542fc83fb09ae3a1c03f8c030a3a44a421a8e810e8245fc5f98619180e10a48cd425f861a30042ca83fb002e00f412f80c909fa3e943f7430d8b2a17e41fd8beb00fe02cc23c8c050a1e300c2bc8b8d08de10d4894842517ee1dac740830d1dfa1d045f98043000a08d22bcc0b5009e04945f7446f87f611e4602850f180601fc21a876b1d0244a477e84250e8211bc22a8bf288f302cc2ca85f907f6135c27c8beb00fe03340d484731e7a015c0058bed17e6036c0f3446f8f52466c6cb8c06861b006c01e825f05ea3e7442d8649061a300222ac25d0bc60014116443597d6033427c850f225204521fec26508aa39fa12fcbeb019a097c17a82f705e62fcc5fc8bf507f6165427c85f906260fce3b4831684bf2fac03f80cd002e00f404f885b262202840628c01171a2fbc090819b02222714740805700021d045f6804301b60374213886d180d068e02c8beb00fe033400d803d034e068c5fb825f17e60bd442d8c0107e63e7498880c5171a2fbc09084fb138a) (ReplayFast.packedGroup 6 0x2fbc04484f909fe164c2d98c028113068c5f780b5171a02242fc8beb005a020417a8bf70f5201fc17d8bf500b20c045fc81a71e663cbc0088bed01ba036c0898bfd0b6e0fd438a84150775068e0408089047a002c60282fb17ea0c0c604805900fe0bd45fb87a917d600b41808bf9034e1d6c3c381511e663c6c04e80cd007a068c78c885903b3046c0298b8c8113002c602808105f62fd41818c0900b201fc17a8bf70f522fac016830117f2069c3ad878702a20274066803d01122fbc1c681a389f2166a0a8c01117da044c5fe854f0abe21945ff408981020bec5fa805900fe0bd45fb87a917d600b41808bf9034e1d6c3c38303181202740058c0500222fb40898bfd011213e427f8c030b66097c7358bff0a9e2192044c0b5171a020417a8bf70f522fac1808bf9034e0bec5fa805906063024047800b180a00445f6811317fa01fc066801b1e7a3c641b1811b2252092c0ec92d702ba393c6004081801630140088bed01ba036c5f5807f019a005c00d803d001a02240408c090d7a054c24a824f013e0d8c79e81a717f2148c1f68a5281030224040800b180a00340898bfd17d6033400d81a3171a227c2078bef02a217e41fa87d30fae3a043a283f3048e0d8c093811487e7044c5fe840f17d60944174c127009105460d18b8d02262ff400b801b0492094496b915f0506101c89940898102002c602800d00222fb40898bfd17d601fc00d84f909fe300c0a8810d011230240d18b8d02422fbc2d9825f17fe016c39b82e90bf20922044cbeb02a20434087800b180a00340898bfd005a01fc0668153092a0224740855a82a302040058c05001a00445f680dd01b62fac03f80cd003605445c680b517de066c0d18c090d7a054c12783631389068e0088bed01ba044c5fe8017003620dc12382492202184460386850c8e2fda0a8c11317fa2fac27f8c0309f202040058c05001a00445f6807f019a006c01e81a302a2066c0d38bef17f216cc2c883ed82ce0ef21ddc7070c22301a133c4952291097e24692968347044c5fe840f001630140088bed007a016c0008bff008612342af84450e8a164c22687f10b3a12920a8c02d138a1d6c3aa83630fae001c12785f910a102060058c05001a00445f6811317fa2fac016807f019a005c00d803d180241ec2438bef013e066c0618b8d0242020427c84ff180616bc2c9854f0abe2ffc02d83cf0ea620943aa87e30e760094011843704ce2fec5f8844d20be301a040c00b180a00445f6811317fa2fac03f80cd1e321f4402d840917fe2fec2af8e4a801b005c01e80a10166027c2438c00801700445f680dd01b6044c5fe8beb0036140c0058bf302a20c040068363049e091c35e8251181202043d48bf71dda0a0c1408bf1180e2e340118127209d02060088bed02a200341b1801b00162fcc180824f01ba036c35e8d1117ea016460485f9048e2fac0d4811317fa140c016807f019a005c78c875b05d21f5c600885f17fe048c6dc8bee801b002c5f9815106022fac0d4811317fa140c0088bed01ba036c03f80cd00361d1c3b687d701023cf402c805b001a2fd45ff83f7073617e4533824f0cea0dbc383408182262ff400d87a90af602045fb81a3181105460058bf302262ff400b801b007a2fe427d8151014202cc3d48c0117ee13f417a8c090102068e2fd85f9180e0a0c124415197f2044c5fe80cd17d613ec3a38f1b00162fcc0d48503005a01fc79e930d17ea0bec0a9863080174bb40a88bf702262ff40d18c090c06097c5f581a90a0601fc066808100163cf212fc11317fa2fac06682f305ee2fd45fc836b07e61d1a0d1c15117ee2fac0d4811317fa140c0088bed00fe033401e82f90af6054c78c8f3d0346046c1b1836b17de2fe406283b702b6075a0a9c01117da006c02c805b17ea054c5ff41a382a22fdc17c857b17d606a40898bfd0a0601fc066838c82a32fac0d4811317fa140c03f80cd0f5205445c680b517de097c60481a3071b048c78c41a38036016402d8bf517fe068c33991d884bf1ea45f581a902262ff4281807f0c064b9c01f41a380222fb41cd91e082a31ea40a84153891e19cc15e8167089505465f5807f017f06a4516403f99ca3eec1fb4011817e00fc604801117e62fac0d0807f007a0be42bd8151262228b45c64151807e30245f581a100ae044c5fe802d00fe11b4247849509121d6c5ff8c0518021f5c1e785030e5e0fba05fcbeb00222fcc1b48bf702a600445f9811317fa2fac00b803d017e2fe40a8846d08e2275404f9123171a214c5f7415197ee1ea401f8c0917d6068402b811317fa01fc066803d1e7a13e428184ff180a300c24a85b10b3102fe0a987a9007e30240088bf317d6068402b811317fa00b403f8017003600f40d1875310c610d40a887710fc613e42818bf50712301405f82bd013e197c3398bff079e10ec2a78a528347044c5fe8beb002e00f42368471013e30040619123171a47fc5f741538f5200fc604801117e605345048beb0342044c5fe807f019a00f404e830505fe2fe45fa836b071a1ddc21a815308fa11c42a78c051802166c7a284d71e8100fe0088bf317d6068402b811317fa01fc301847f0346097c5fb87a9103600fc5c6836b0bc62fe212fc1a3013a044c5fe801117e6180c5f581a1019a00f417982f717ea2fe40f4886b071a)) (q (ReplayFast.packedGroup 6 0x3145f7813322be2fc40568e31021502b68af8bf1015a301c141916302172fd47cd8bea815b2fac05080c91802109c8af8bf104e2012439d8763018a2fbc1b18f9b1e1a2fd45f683c522c607cc5fc83210665022601c8525026e051c4ae40818b9a17d2023c047180e020424c91231d4902065fb8489007a02047cc809f180600cc01b8b8d028e44a45fe8413111d020636c8489097e2fdc2dd92ca80f741245c64047980e1b6424480c900f617e481e86150c262e345f98bfd097a12fc02385b91805011e1308413026e02045fd845b17fe11dc1e783f109621f5c789874517ea011c126920e810347cc5f5407b8912301c36c8e5a80ef1ea45fb80b3180200f401c801310b62ff420a807b00f22fac74680770a0630147da803504f22fcc2ff8369096208ca03bce8d17d61ea45fb80b3180200f401c801310b62ff420a807b00ee01e40408c051f6a121c01a8bf30ef217fc98d931907e102067468beb0f522fdc0598c01007a00e4009885b17fa105403d8089010220fc01a85ff17e5022620a87d30fae3a043a2920d00064bca009cb8d01562fbc3d48bf70166300403d80a1013a0be417a82f318122fcc5fa85fd04ca3c4c3cc87d701122ff420a801309620f3c1e68bff17f6116c89485bb097502265c68beb0f522fdc17a8bf304ca0be460485fd05ee2fe40598c0100ee049c12a84f91c91020601e80a1016630043d48bf709fa302442d809f17fa120c00983cf17fd01fe16d8332802710548884011819213f2006cb8d00f602140438011007a003417c8fb4802300d47fc400d97de2fdc8f08bef171a00445f9846d007a00340098599172201fc9158bff08ee2ff42878c030286438c157407f807a11b42cc84f9024201ec005911b10b23a043a0930280272fbc5c6812108da00f42d784ad096e300c0a1900d0c46188430a8bfd196611dc27f895717fe495c28f401180f602140438a2c801b0c0c1828bf323fe2fe2005c03d002e2fac0898bfd00222fb4005846d08fe11f423b8471181230145ff8c010abe1114727922b17de16bc2568c0306060be4182812517e62fdc5fc80b123fe2e32005c01117da2fac03f80cd002e00f40058c05011202b408c8c0902a6125404f800d1802448c7e180c317de2fdc5c68121242d0036056800b180a04646048153001a02245f5807f019a004c5f7819b0719004e0a880ad023230240a9800b180a0034044808117e6044c5fe8beb005a01fc00b80b50536212c5c68bf71fee004c3ea87d71dfa1d1422a810b0091004e0898bfd01022fcc4258017023230240058c0505362fdc0a880b5171a38542fc8beb00fe00b404480ad001a054c7fb849500222fb462483ef17fe004c2af87eb0889054608c8c0901022fcc0058c05002e09440a88bef016a0a6c5c6825d17ed054605681191812054c0058c05001a02240898bfd17d601fc066819b113e076478c411980163014056800d011200445f6811317fa2fac03f80cd002e00f408c8bf71f8630040a8825103462fbc0cd889f171a4c44060848d009a2ffc08d805b1e31068e0a88251015a002c602801700222fb408c8bf71f863004044808117e601fc0898bfd0c0602d489980c510962e34246903106623ff412b8bff0d861f545f8881905961d3c3534151815a002c602801700222fb408c8bf71f8630040898bfd01022fcc301800d01122fac03f803f03362fbc05a88088233044c5fe808117e6180c0058c05015a00340448beb00fe005c973803f03362fbc05a907b171a4b8460040ad811202045f9811317fa2fac03f8151015a068c60486031d162fe417b82fd17ee2fd497382531e2630043cc87d7228e4b145ff8e4b17f502b604e808901022fcc0058c0502262ff45f580cd00ee02cc3d48c0117ee11e417c82f3023230245fa876b0c0602b20d1c08901022fcc5f5807f019a0c1417f8bf917ea069c1b58fae82a302240408bf3001630140088bed17d601fc066855f17fe016c0a881a318120c145fc81a71f29068e0a8801117da002c602855f17fe153c044808117e6044c5fe8beb00fe180c7458fa717f219a417e8bf482a30274044800b180a2fac066807701661ea46008bf708f20be4179811918122fd43b287e302a102260408bf3001630140898bfd17d600f427c84ff1806022405987a9001a30045fb809d0b5e11e417c82f30b2630245fa8603062e305c0a8408982262ff45f584ff180613e40408bf30016301403f80170112066c5f780b504ce2e3460481a320f63004425826123c5068e04e914881132fac0408bf306d2044c5fe8beb09fe300c27c800b180a01fc0668089034630240a982671eb627120d1c08901022fcc0058c0500222fb40898bfd17d600b403f80cd002e180c0d18f33138a39fc797879302364b9c11a8bf7002607947e183f117e230042078e931719068e0058c0500222fb400b803d00b62ffc246855f14a6027a044c00b180a00445f6803d013a022402d8bff0abe166a044c08917ee023c0408bf317d600b403f80cd1e6627143c9811b0346302417f8bf51dea094412e92088347044c5fe807f0c064b9c119408981022fcc0898bfd17d600b403f82f905e630245fa860300b23be418b4081801630140898bfd17d600b403f803d0102027417d830105ea0c0c5fa8bf917ee302402c81a70f521d6c3c381510346) (q (ReplayFast.packedGroup 6 0x2fe0178b8d016b0bbc13080b1805e2e3405992de815b00bc3f4404597fa004c0088045013a02c46034045813a025c603802f171a00f4128828905062fc45f98023008a30248d587991e121f5c39d804f18023ed42418152809f103c29d4045805e2e340118047092a300460292fb20f9004e0088c07005e2e340098bf3009e09441448bf1004602d45fe86030c0a180460480470db626d460082bf0166103c2388259008a14ec602873b0e7a1f343e3878b040e0d4405f848f17fe016c1e78c490e56140428186f9015a034a05fc60318120be498940b58bf202d40178b8d00262fcc05990110922124c6028c0905de02fc5f540ad8d06154421d404f80262fcc2fc8011180e013c604860317fa02b405ace55180102b60088c07015a0bcc058c6e5066102b60598011180e013c604801317e6180c5fe85f91cee2ffc23d805b05de2fd40f4859522ae40c460282bf07321e848b98bea809f1b6c027404584ae0794011853b04121e343a140138bf20044603828305ea457c8b1801318021b9c16c832c802717e40088c070506458c5fa803d0026302417a9197016a2ff40178b8d1072103c1fc8c05091a19f45ff8669005e2e348af8bf1050609b44f6401385064ab48134011805e2e3401e80130bf202c40228bf3006a02b48af8bf1016a2ff42fd8c090022067205ac2f5005e2e3408986ba808b004c01e85fd0bfe30245fe82f91291004e009802f171a00dc5fe841511d2004c01b80350c66496c4f0804480ef4a4c0118efe808b004c01b8035005e2e345fe841517e6234c5f54013805e2e3413c8045181218cc0178b8d007a02d403b8bf30c560bbc0cb8fa5013e2fd400982f700b23c4c5fc87931e121cec0cc804917d644a40d3836b225a0ff20ccc02f171a10a46018fcb225a44f46024077816a0114604803d1f3a11b40cc8bfd0346300424184871cd22ffc602802f171a016c20a92d900ee1cc20d1c00b0166068c980419985ea002c01e885b180239ec1218446816b00bc5c6803d03322fcc05682f522be2fc405a81a317fa216c0898c00834b3b9c12441a3805e2e34011908117fe120c0cec451180106660228c09005e2e3401e82ef032e027c009859517fa11fc085419785de00bc5c6803d013a11b405a810b17fa216c248848b180230145ff86c9084e45542ba81a5035607a45f68bf917ea0e6c6bd81e517e1042e20a872c816b00bc03b8b8c808b00f417c8045013d02c60178b8d04ca09c45f9915f17e1011601e8011180200bc5c6848f17fe124c5fe8f910fae1d143ea8efd1e5e016c24a8c0508da109c05982f901622fcc05a810b008902d60178b8d0016008c98040b1805e2e3401e913d1ca63cfc5fc402f805e2ff43268c07016a2fbc3ab8bf30bfe02c4047809101420304061877917ee30041708471081a1d847fa404f85f20cc2017c02f181216941d2402f805e1934603804f0bf217f45f9819717e234ec0478050832f1934603804f0bf62ff42fe8bf30bf200bc058808f13ae09220a8c2c10631013e0278c01005e3942027c04f17fa1934603864717ee0304058404f809e0244058c02f00a1013e3268c07009e2a1c027864d180e00f40608f9d032e2fca027c03d009e2fcc3f08bf701823e72027c04f180a4b24240864d180e02d45f7803d05722fdc17b9310809f19346038263016a2fbc01e804f010a06740cc8bf917da4b1c538404f874a098c019803d01823e949888bf505ee2fe478987911e6a07a405a8bef07560a8435091ef0386013a017c0b517de00cc01e87e117ee030401780b31802004460481a3090a216c17b831f097e2fe438e8c05016216bc0a841a38fc22fdc01e80b517de068c98882f71729068e5fe82510fc22fdc1438bf105022fcc01e864d180e00cc01780b31802004460485fd23561e643eb8483090e054e5ff8c050287217c5f5402f8fc22fdc1438bf105022fcc0f280c104a2193460380b517de00cc01e8153262211b401780830e6a0bbc17682e7180230245fc8bf50b4a050c24a8fd917fa2ffc602840d079e168c1f887d30faa205c77e823106c64bec2c0855125d100be3268c07007a1f845fb8153262211b41408bf304a202d45f78033005e302400885a5092a30045fe8c05081a17fc0cf8ff4805f1934603803d0fc22fdc0a9931108da0a045f9802f050e2fc412880b517de17f48d5879303461d8479941a3980e2fcc2fe869500b624745ff848b0c55054e3f08bf705022fcc128864d180e02d45f782dd05f20bdc1798c0917f22fd42fe819d23de11d4240912d180230140588151826a300a0a1c48f0a3104de23884031fb504a65fe8bf302522fc409b8c0925c20b1a094c2e1006202cc23692e31812123c24a8bff180a016c1e7872f025104de1708309091e2ffc24a8c050e5e016c059846d100e2e34011913f1b4a067c5f741339812123c5ff8495180a1cbc1e7805b006202cc23681f317ea0b7c094d2d91e663cbc97d83ee82332fdc36a87a90926122c6048bff023207ac0f98bf117ea09ac8294119801639ea089c089180a11cc059915f17e2008c05684931812044c603842704e21b24022873b0e8a1d8c3f884ab0b3e300c1ff84f90a1a144c5f58ee70352093c1b1932482270a0c0fb8128811340cc6018425011102b601e80ad1f39042e13c826d180e2fc430a915e815b) (ReplayFast.packedGroup 6 0x69c00380a106ce01da009cbf9007e2fcc009800b00b22fd40f9858d000d01de0888f0121d1016e0038c012246032483f401397d6069c0178b8d06c6004c7918bf6808701dc4128f33138a1cec3c98003001e010c11a840f0bf2016a03bc007019230045f580a1005e2e3402c800917ea044491d8e8117f61d04482403f84520dc2009c6e1000f001c5fe80770026124496d40138026001c984401380262fcc01e800717fa00dc01f8bf9223e2fd403d807717d606a460285150a1e1e9404f407b800e016e2ca8bfc8023066c5f74007800e021403b400797d6001c009830c800f01dc02d8c01005e2e3400887a900262fcc170825d00f6042c0238c090e5a10245fd82330f321efc00380b112ca2ffc24188cd0156197c81540b1821a2faa003c01317e6016c600807b005e2e34008825d05c208cc784873b0f321f5c03b87a90e5a104c6018041000e1d841fb8bef09f22fac0d48c05090e452203dc6030bfe011c60440778022004c5f9802f00f5016e1f3801100262fcc170802f171a09743d4803d25c204a4207847118121cb42fc85ff180e016c5fa82ff013e2fac03b887d005620947998da51fee1cec3c980050092043c1164077834e02c45fc405b80262fcc0178b8d0022097417084710f52103c39685ff180e17e49708c0900b62fe403b8beb016306a460286d7201901de0098bf303d20164238802f171a103c00882e104ba1ea401588251e663fdc39d8793009208b40878bea80b7004c5f981e900b211c40178b8d00220b8412e87a9005636d47998793045a0dac5f5401380260c045fc803f87860042009c035002200bc5c6803d0026300478f8bff00b62ff4139803e80b7004c6008035007a3eda01fc013180200d401e803f1f62301201fc013180200440178b8d007e10542098c07008e300c60492d905ca11dc02d87a9005e2e340158f331e5e050c17287a9005e2e340158cbb0e7600f42fc914b17e243a408d8ef322f100fe23b805b0026300401a80110f5200bc5c6803f180e011c60482e525b21cc46d285f90046452c5f8403f80221ea40178b8d007a027c2448c090bf61b2c96e883d0c95004e01a8011061200bc5c6803d0026301c13b8427013e00fc08c8bfd0c8e30240998495091e093c6028bff06c64b645f585030ece312400187d70e8a013a01fc02f171a301c21380110daa09dc24c8309001600fc5fe86230dd627bc11c8e7a807f17e4236802f171a109c00886d50f5200f43238c09092a123c6028bff1f223cbc3eb87ed0e8a4be4433919b0b3a2fbc08d81de80270044184802f171a004c5fe803f0bf2185460492d705ca1b3403b82730f5200bc5c6804f000e0094011885117f62fc43ea85ef03d61eac11082bf063101de3668471005e2e3420787a90e761d143e687f10ae500fe0098bfd00220c240178b8d007a452c5f8802304d2013c3a187ab248a00fc1248133232d00fe0098bfd00220c248a58bf1005e2e341348023009e1d0c3d5924518121ea454086c3008a00fc5fa404585be054201fc03500220c240178b8d007a3284968913f17dd004e008802f171a18640448c0508e6284c60481f705ca093c1b192d91cee2ffc02d8f2317d500460178b8d17ee0044603803f008a30040098bf305ea18640894013805e2e34130804518022fdc01f8037002600bc5c6803d00ee2fc40598bf51e261e4479a80b1013e0be417b8c0917f211d41b240b183d202c45fb803f013a122c2498bff18123ddc1cc40b3816201146008bf7007e00dc0088c07005e2e3401e8fa502a648ec24586c317f62ffc012841b089d01de0228c0117ee00fc01b8013005e2e3401e8076816301146008bf7007e00dc0098011180e00bc5c6803d04a20a241418bf117e601de03b873b1e12464c8d58bf51812124c7d24077805e2e340598e8d1ef501165fb803f006e004c0088c07005e2e3401e80470dce12146048fa5097e2fd41758f9d17e607a40228251051208bc5f88f0900461cec91685bf17dd011601e8011180e00fc2428f9d17e600dc7d28bf503d21b9c0238c0900260cc419582f7057e2fe402287911e6a0e6414e8bff17da39dc60492871cb24b0a022c02f017e2e3201fc011180e01dc373803f17e60a0c828403f8022301c03b86e7008a2ff40178b8d007e2ffc0558bfb08122ff40088c07008a01dc373803f17fe02ac5fd83cd008e302405680b48157116c25e403f97fa004403b8047181211fc60386e7008a004c0178b8d079e00fc0558bef01620fc43e780b51e6a0944198832b05e60afc5fa81e9073102d623f89251ad607a45f8824d17e902c60178b8d082612fc2dd8c02807f004403b804718120bbc5fe847f180e1b9c0228013005e2e34056872d082612fc601930f0b7630145f7819f25f600fa03bc04517fa004c0088c07005e2e3401e8c010166103c23880b517fe3e4479787ed01a22fd47ce8bf300ee1b0c36d84a7181244ac17780b12476095c5f840d1816a2ffc5fe8c01008a00f43248013005e2e347c887d51dfa02fe1308f12816b300405a80be80ef004c0178b8d05e60cbc19882cb04a22fac5f8836900ed02fe022803d1f3a2fcc5fe8013017e302406885a117e90346238802f171a103c05982e701a1054e17981b8816b011401e8f9d17e630045fe8011180e00bc5c686db016a3022069c2f31139)))) (q (q (ReplayFast.packedGroup 6 0x413433e40258b9a00ac040918b03da0b3c01241538e221ffc417915c82a321bc0a1c7b5101a1bdc1c8413382d205bc0da85628253114c6764121803629d41f1411981b20072089c5890b821214290410f843a4602086c0d502d5042e05c807081a31c5411f83770e0a1c0c88040c98ade27d205fcb170d2628c205ac5a9150a154a059c56f229e1552056c67d05b2123c3f24007800e19040568b8481632ab41be8a60815b17643208d408157175401540a3855a0b62044c34315d5021635481e080ff1ab480a407d8fce0d7a03dc33b0c6901de246913080b715bc5bb405986863b8202bc6fd0e0a0dd2027c3eb0c19012695f841b17a9011e01a92fe808b2e845cb4043899e498a020c53f219500fe076910a807b06dc2cc403b855a19f2017c01d0baa0acc015c4410cf90096037808f017a130415b401388c611a4008c0bd00dd003e6ca871e801b0864747400b81aa36b2004c3ad0bd5001e58480a31621001635b86bf091e19f2001c43f20e500065f58011237600441b1800d17e600245f5802f171a00145f781210002001c050800b00063bb45f880231ea601045fa873b03e61d8c007911b0ebd000e0088363001a2fcc5f5802f171a00145f781210002021c00380a117ee032c17282df000630245fa8bfd008e38c476886330bf218845ff88e7236e41d2008c00d17e62fac0178b8d000a2fbc0908001000e0284005801117ee032c17282df05c6000c6048bf517f22ff402381f3082a466c007873b1f2e2fb2008c00d17e600045f580070116002c0088bf51ea64c02008c01117f200345f9800917d600bc5c6800517de048400380a1001607cc0078bed1e4e008c5f8827b05963632008c007019230040068bf300122fac0178b8d000a2fbc0908001010e020c05082f10c363024020873b0ea2476a007d13925820cca006c0050002002c17682e717f22fd40068bed032a44e2006cbeb06d200041738bf5000e022c39a8c0105c22fdc004802f171a00145f781210142400c7938e81004a008c3a08bfb17e2012491d8427180d00260178b8d0afa00bc5c680b10d9d00160008007005e2e340628bf705c22fcc0028269016500160008007018a2fdc16f8bf505ca30241708bf3010e020c5f5802f171a000c5fe80050e7638ec27c92f70a06300c1338c04800b001c891802f171a03145fb800317fa103c5f580a105d1000e00082df17ea0b9460482e117e6021c0418beb000e0284048802f171a002c3118401024e13e49818e3b0e7500065f58007014200bc5c68001010a000c002912280072fbc0048bf70006001c1e38d4317f10026000808517d6001c050802f171a03246008005800a3fe2001c00100062ff40428beb000e0284048808f005e2e341b1800917e6003423a8c09001e03145f781210f2e1de4137400f80020d8c0048bf3001a11cc602849900062ff40428beb000e0284045802f171a2fdc065825d26161e5c2879128801b2fac003802f171a300489180c917de214c5fb4009800e00142088c00800b000c5fe802f171a11cc23a8c051812188c044400397d6001c017847108fe11f46009123181200346024001800e022c0178b8d001600145f9800104da4c02000cbeb005e2e340938beb00120044004803f0e861eac39d879b17d606845f6800f000a2fcc000800317ee001c89180b117e2004c5fa81f300fd004e00380a12226011432f86c30d9a445c6044009801e00145f98001000e02840178b8d005602d4778400197d6001c050808f005e2e3401e805900ae01f4000800917ea2fb4020839b0e761d8c7f48110800b2fac056800517e20794009873b1e120da41164013800a2fc40178b8d004602b45f580070142049c0204005805e2e345f5812700262fdc056800f17d6001c047802f171a00f401d8005034206a40cd8bed180a2fbc891803f0e763c240218bfd25c2302493b8363077a3bd42374043800e2fac0cd8bef035230140d08bed015a0244045800b20d600740f18e79045e145c7f0403f800e2fac0cd8bef224606a460280a1005e2e34024884b084a2ff47e58c02800b004c5fb80ad17d6001c0508091005e2e3401588251e663bc475d873b0f26001427c8049045e0fac2fc832880772fac00380a1005e2e3402c805700fa2fd45f692150f2d004e5f58007014200bc5c680c517de066c516400397d6001c0628bef0336032460080a1012200bc5c6802b104a3bc439d800300923c64207910e801f2fac00380a1012200bc5c6802b17f2069c0078bf7019203146008bef0242004c5f9836b0c5e099481b8c0700862fc2009cbeb005e2e34003800f17ee03145f7812100262fe40508eed17e2008c01d886900820024817403b805e2e347768bf10046001c5f580c517de04840648c01034e028401582511eae41bc0fa8bf5261a1cfc322400f802600bc5c6800f04d2097403b8bf103d62fca007c007014200bc5c6802b17d62fe40d3803f1e661e4c78d88250e7602440558bf306d618bc73f845500f6016c2fc803b001e013c189932717f902ae0178b8d015602d601180b397e202c60f580070116002c00e40ab97d62fe40d3802f171a00ac00380a11e4a00fe003808b001601645fa803f17e207b400e407b86d608b203bc007011e00bc5c6825104ba091c5f9403f97f200bc5c68beb024e00bc5c6800917d6) (q (ReplayFast.packedGroup 6 0x23c69d805303d6091c27e86110e2e397c29285188af7398c66d827d1cbe15ea2c0c1eb048e13f430887170afb397c28c457b879233222bcc2bf04fa01440478d3b00a607ac12383631cc6397c7c99287079e0fdc2bc82eb05ca348c6188d9f20ee04f464445798aea0b7c6d78c351a4a04f483b8c8c8aeb37346218d33027a41dc64d43f79cc60fda1e7c27d00a2023c69d861103d6091c38b85f900a6046c06180911cc600cc1e783f787ee333416f8cda87ef398c17582e519950f3e043808306c613fc08b876d0fae0fdc1fa83cf08163b5428a844b1c260bac6d545738ae6370c1758d9a8ae70b7c1728da8897b12f408b456d8336069c69c455d9be21164628455b829e296a2a8d1dd02fd0c561858315148114ee71a84f480630f340184523987e34bc83b8c968a3f2ad41bf89fa806300c423f8f308a3312040a245178e2e0cec1ba45158e0e144e26c801c8a1f2af41bf8a0088a7088c2e590708253114c0948c0f08b233f2286d0771925140e36a850184ea281a27ec1eb1c0613ee78a82228623281c18889da89db335483b8c3c897b11fc8c64125824a13fc8c644bb87d614a46ea44b78b9a12c61b58208895713b473744a784323a3c2e68b4685cf012c0ea80ca853f26041c28a9c83d307a4173829e894b1754155867889270ab416b448f842e0d82243c4d901bd12162ea91a0871b0e34736424780a2023c123448386d2339a240c03324f111f626a851c88f73b3476c83b888f328e423bc689148111ce1dc887b128d11be86680930fcd11b619d8ed90e0e13b41f1445583d6088c01a906f1db2007407b83e288a32c14297895c889f25b457c853916a9111e2ae923509e510ee0378466887301b452e4437886a2c7c3498a38886b1a443478a28882714a474f88b90855104615585d51141101e93187012189100629684cd0ada3ee21fec34701bd0fe634a91d687e71c2c2b7872287e33b2487243efa34201021f6ced5003a17548ca43c78b2a435a1e0ce4b0ced0c5e40a88130f7a21d418b43bb98ca318c1e38c60874b261c18a89d087330eac0a78ee30ef638e43d9831687230a9c33d438da2ae47721b5c6b520e50d9671190ce86bf03a44c1433580ae0c0413440e79daa039a196c20b0039039e38c8efb1dd103962678e5681c70cb407380e501c629ba196c967126a03a44a7432994ae0e144aa431f95a22a2a18cc3ab062f49ec926431395c22a72186cbaf131d0c0e50082fb87062a4a17ac0b721fe230a12fc25f21f1036e06d92a485d341742c182e885070a0c53382d285df0c6c190809e84cf099c4de81bf12e90bb64bb81c112650ba626a851a85c738c4127830313610b7610c8c7085972b3484c82c7875632e2160c97b070a2a4a15cc6ff0e0a220a12bc4cd0aee14120fcc3b11e9d07d629f8e751c9222ac1ff83fb0122124415c833f03f20d1438186ff03ea231c85281ef0cfe095c292854305820b745398703115639d433f83fb0922392419a83e705962f6416342dd8e0619fc8528e0d16dd0b0675088d900e5095e2a18b6716f62c143418b751d4223643288b1916fa27fc02884331c56363c6b8825717b50ae629f8e7511561c0c33b82b90a7e150c16042cba14a2d541658ea105c50b0673a83fb0922429404e88ab1c920cd41f3803705823a8443d8ed50fce0af453982dd05c71a0c5ad42dd8a4a13345ec82c715ce36545ba83ab0b8e3b3a163c4cd0ada1414400880d10ae38bc333866b1b610b0673a83fb09224294724852507ce0b1c16584cd0ada0b045928b0f11461c344e042cb96a22be458a8d9514690b062b684cd0e1a0b04282880510ea1c8c87c83ab155e0d0c56542c79cea0fec24890a50a4a0f9c5bd8b551b2a2c6438682c1899a1b1c8b842b98a7e0fec73a8491214a2bf429f83fb1cea1244852854316ce14fc73a83fb092200dc45582c707fe0b0490090a505962dbc04e887b1daa0ae415e8adf156e0ec46ee86691b450b2e43d8ed505722b7c55b83b11bc90b0673a83fb092242944558e4905822dbc5b884a10d32387a163c53f07f639d424890a50a863652160c7030ced0ae604d809d10f63b541e042b78a5224b2092c125255d0a863868a7e853b176433641f183e242120c5c53f249d042e0c5810a817b02f4945429b891a3592143c34706ed09de1a28d2084e732746708f811b0109c673a8e4908cd02e605c921e80f3049c1b482611e4e01e4804426f88be0f82136c39b011a023c6fd909b01aa4b02135c55f1ce509a637e92528093012495f8413081610145e54049809209a420f841717a509a66f48425179101260248dea84cf0714498426581fa0102131c5710b4d097e87f80b684bb15bc2d342598fae04da12ac24303f9094e2a18ec2849b131c8b789190aa9092e0d9816c847b1c342628505100a211a11ac5c50c6e181a024c0491bfd08ce07484e882fb03a40be4231953a0df4562422f845e2e2434e8b8a845f1a6434d8b86845b086446c90951f7a23f2113c65524cd0886220927309b2040a104c67d0cee0bfc35f420789a214f42c1851b20b907de15981fc83cb0cdc1ab41a586ea0ddc18081a483c706cc1df41d9867646620e1c343218506e626a90b883573c4481a41a39f7e40d20d0c5272209067e2e186ed22f619e20cec02b0e02431a0ccc3ab1e9d065e7ba822682d3) (ReplayFast.packedGroup 6 0x410f861508a622b4123861d057e00b41b18e5f0052009c0188c5319fe41dc6ab4031857e0d8c01883c909d900c669686d10a01009e10f82bf00a60d8c02880a1011a023c7318e5f1f2600c402a8cc71852009c04180650e963c6c3d183bd1a7d020e2268e008063087c15f805306c6398c72f8f930062015620685030222334a018c363006241dc1e48c4080630f2466c402983d609f47c98e6300a2023c69d8001043e18544568053005a397c018814d010600a409e805519020f2464c402983d609f4123805300520142041c0510186398c72f8053022e31ec1e48c9480ab06342068175074a324a018c1eb04fa0144061808f1a76000430a82470e2e1874016803100660074383848101ba0152018c051143e014c0468e631cbe3e4c01840639c0a385c2068e2080ab319c635840d18d100c6053813d07760654866402d83d609f412380510a4a014c014c08f1a761c5c000861d0af9000613e805300021494028808f1a7600cc2c0400184fa014c7318e5f0062000409e8dc107923532000c11d0062029413e8f9303d6091c0298e6300a2023c69d8717006613f430880a90106046c1b180c30142397c53c8c190052308c6288c3b0002066c84f86cd019e24a44e24029823a00c4052808304fa01440478d3b0066014c0f5824709fa184438b811b06c6028472f8055005231e46a880cf08ea27140d381a91a6e04946a74029823a00c4052802d04fa3e4c0f5824700a6398c028808f1a761c5c01984fd0c2202a4041811b06c602840cd80631952328c649847508b200a43c782bf0586021c6454063833601540678063138a11d42ae411d8062029413e8051011e34ec019805303d6091c27e861106c6030c7318e5f1f2636fc6258dff1a9604f46529077057e0b0c0438da6806309f4028808f1a7600cc02981eb048e13f47c98e5f1cc6030c38b8611015200c408e8c3d0792309208ec27d00a2023c69d803300a607ac12384fd1cbe398c05080c306c61c5c30880830152029401881170236015408e8c7b1ab2033c23f89c5035215b46aa812586da14540bf8a52823b015413e8053023607ac123836300a2030c0508e6303360f246e38c9508fe3ce208bc13d1b8a0f246a940a983d617bc236822280630294041827d00a2023c69d805303d6091c2fc80a11cc6397c7c980310152045c20181370fa63a0408e813d0792309a08ec36314f2000460c811d18561b345884117815207ac13e8f93048e014c72f8e6300a202840478d3b0bf2020c052803107923082054c1eb04fa3e4c12380531cbe398c02880a1011e34ec2fc8083014a00c4238803309fa184438b811b06c601540548117027a0f2463b80cf138a069c0d48d351a8e0db493f850b0a2a294a08bc3c91a8902a609b81290f9e17643a48fbf057e4162018c0a9027a37346978c3f1b7a066c02a8403006102a608d836314f217640548001183a30e412c811c815311c402a81291a5232440cd8f38814b00cc13e8051011e34ec02981eb048e13f42fc80c31cc6397c7c980a5022e32f46058cd519ae04f453c8c5d0bde05ec66880a9210604da08bc03304fa01440478d3b00a607ac12384fd014a17e40618f93022e04f453c85d90bde04946808c1319e604a622c802908060f3409b87c907b5049613e80510186397c09283c919850496052827d00a2023c69d803300a607ac12384fd022e04f453c85ef1832397c36681251622100c65f83c519b90496019827d00a2023c69d805303d6091c27e813d14f217bc60c86110e2e030c0488f9306da1454235844502522c9a08bc27d1cbe0f2466240a59cc6334c13e8e5f07923302041c27d00a2023c69d803300a607ac12384fd0c220d8c7318e5f1f26020c2b98087057e1464052811105ca31447048d5120ee04f465441119b8234ac61d813d0a19029667d82e519a5020e13e8051011e34ec019805303d6091c27e8611010602941fb8087806607ac13e824700a2023c69d87171eda0cec28a80531dbe023472080870e0e38dc1cf40a5806607ac13e8051011e34ec029824709fa184438b80831eda0cec28a8edf0f5a17bc08d80c3011a398c72f8f930a2e49fc71b808713620f3c05282eb05ca34346188d9d1a4636640bb8f8901510296052813d1db102966e682df1b5d021e13e805103d6091c0478d3b0e2e12046c64083810e020c019827d00a2023c69d805303d6091c27e85f902360d8c0618e631cbe3e4c15f80a505e2049408b83f50792357c09e8a79190617bc0678d490222096612c876c87eb386c6ac8c55027a41dc6574117810e020c08d836309fe045c3b687d707ea46b42058df90bde13ea092cdc71a6615d4205812485e30294019827d00a2023c69d805303d6091c27e8579010617e408d83630186398c17282f109fe12f420584051b7617bc22a42f185ca0294019827d00a2023c69d805303d6091c27e82bf0c221c5c1b18e631cbe3e4c178857b0902148a2bdc27d00a207ac019808f1a76014c12384fd0c221c5c1b68515018602447c9813d14f20d742f7846b088a19dc351888085e30b941788c371a4e36cc83b813d191d029615f80830af60bc4172851904fa01440478d3b0066014c0f5824709fa184438b811b1cc6397c7c98cd7199e32f4605813d24fe31740bf8e35004e05ec2a2859d01491466019827d00a2))) (q (ReplayFast.packedGroup 6 0x115600b926888a7005c2a84451802e1452227c0170a2505fe00b817e885b005c24243ef802e0fba1f6c01707d90cb600b832c85df005c177440b802e4682073c01701cd101600b8472821f005c087407d802e01f203bc01700ed048600b81208233005c08c43f7802e48c2068c01701a10fd600b85e880ff005c03f43e7802e3c7a1edc0171dd10b3600b82cc87b3005c95143cf802e44021e6c01725410eee00b90a8876f005c2f043a9802e21fa1d2c0171e290e5600b89508703005c546436d802e286a120c01704810da600b924a86af005c6d041d9802e0762199c0170fcd0c2600b84ac85e3005c76a42eb802e21ea172c01715a50b7e00b8a74858b005c4d042c3802e3e9213ec017223d09ce00b8fa084b3005c850424f802e39c2126c0171f85091e00b8fb48473005c72e4229802e391a04fc017013d07d600b8e3483d704a484b41df96222bcc09b81df1609079e82a856683bf127c6f941a980da29440c984310ab101862e88060834f01b416c419b80da064a0c6c0170b9a110433e82b30a26005c22085cd0cfa0acc0b492a0830b005c86381650882130425a8f8d00fe0ac433d4169802e431c0b38441073605a20c1c2ad0f0200ea0bdc4951f8905d685c925f0e02110401591650acd04de57a83d91611007600b801c805f005c1f090c702ce00ba094c01720990496077811d802e2ca208bc0171fd9044e033849281d7114422740cf873605b2054c0171429029600b806d05b243ac18e83252216064c57184af221a10fc246843d012e23c486e8202812f006c15490ee812b031417983308127090c636408b92ba0e045564079869e02c201bc5c90cc100d610e8caa806715ac90d40238ade0932010c4c522f900661d681a0802f008401180170032025c04a80930116235c475837f117a00dc1db88df0752045c08984150812103c054807900660fac483853f0a820f8c7c189110caa34f468484bf03ba34e2019c0350066246c3298651201e0504067827280f300d408e8cdc806f0cf473e87c1043622fc34889168043005c00c8093011600dc01a803304d22f9c6bb8ac71da63b34475890712360fac0108549113603fc0eb88b3037e2ea40938cc08043006400b8ed3158e246c01a826917ce35dc4838ecd01c20dc41d3833b1d82029447f8129026e1fca00bc019006a005c1348be71aee2b1c7698021006e00cc475889b120e246c29883eb17aa049c67b40219d9a03848e18709006a0dc41d38ac704d22f9c6bb80370066052476081bb11d6241c48d88ff07d613142948bd51b1633dc01084e4802f00cc01180170291008e46b83811135005e0dd80eb003202540498033002e051c0e880e101fa008c892856b0b0605ac1df92511166242c1cc88de8047008c07080eb0032025404588d711d6241c45988ff06fe131429488bd09ca1f043f987fd117e1ecc3c2818300f2086c48b83e30e4e0f5c19791ed1b7901e646b8095012639f41db88df075238cc1628d688047006404a8093006e00d4019833d20c60d641db88d711d6241c47f88df0a520ea46878d6909762f146c18ce3004601e2075c01900662404049808b0066077c022889a803323440198019070a226c0a481bb028e03841c188bd006a0e541b883a704d2005c76980eb14c6074448d810709e204941e88035006621bc43b88290f5e1f141e58309052a0a3c31981ff0bde0d5c37a8916826f38e4092c7271676249a010c7f30ffa38e43e28723079615fc5354019806a0e541b883a717ce09a447580190a4a3b4c531834306ee1c2438c802111a20e1444d891b120e150c1f588ff024a04a43f98e390ffe1c8c89b82570ad61a5434e890b1246425c2b283330cf104a6262852509c9049601980e101d205040e888b2822f00dc01a8116823b0da46be411798ea337a089c03500662ed41b48b988223048c5d340cf812e022c7e440a9806a120c6c240a58126022c01990f703ba2cdc0a4408785660e8a041c2ad217e0e843818343036e3c8484b4065845e379a02dc6770cfa0bfc8b3405585fa0ae201cc3dd240900c61a390c2805b173c0f585f28053005c7f78ed8804f20ec0008033004e1a14014802d07fe165447b809d049e048429f80410272044c394402d805220ec0008033005a00c40488051047238d40f38e35234207d42794031805a18941fd84cf0a7e00c4078922680531a1441d80010066014c7268f0b1fa20244743859507f6187c11c848100623f2c0144031a19600b2014c59507f6007426b861f0c463a1c01880290cf2178416d8e40806319bc2b2402da3be0f8a014c595030a477c1f04027804e3c2c019802700a208dc11f91a7068e0ffc140817f0b86135c41d88f70b2a455c1e883e7000208a401c8999216a149409e854107c60f7c06f9095061e0534014802d006201543ed87f500b61a045a0405ba43a2db202ac42d09422de2018cb4316d6016c457402d805a2df45a58a4316e100b631d842f0fb61f643fa882f0c12182c34b86ef09c62d22014caf515fa290c5824027806602442ca83fb0486187c0bf4001806607ac13e8051048e023c0488d3b235207ac13e805300663c5413e9119006607ac13e824700a2023c69d80010c3a398c061861508a6204438b821f1f26009c1a184930a2a0f7c5238466804f07ac13e8f931cc60144061808f1a76) (q (ReplayFast.packedGroup 6 0x77c058441f880a285c70541df824e107c19380a6824f1dbc0938289014d04b63b582af0a9a0d8410d83e303be076c1b0821b0ed608341f184b9025a0abc2a6849d0ba21db4334847b024e185c024447b9e16398c6a18766825b0abc2a68ecd08f604b40048762825b04b43b7ce63014d1db6199875a893b12e400386571c323574682812309391dae1b08769841a19b23b3c0eb0a96029a3b2c3b901d6152c02280090ec919be04c808d065d0bb61dc81db001234fc17686890d8d0d861b0866f202d1d962c889691bc51d8e25c80b10a9a0abc24e8dde8cdf0d6c33783608ec32dec2b88b608ebf133405a448d891a19ea2c6c58d149d1cee42e85648cff1a4c590461f8c3e1a3434586891449187e30f8a370d262c7230fc68f0d22289a219c68d0d222e1212dcd9304b6372a214c685042219fa093c3e308310446093811088471c041d2854d0c350a3e1478359041a1d64307861f05290a3e14b8619051d107e7fd91fb0a4110762198a048833107c20c8429083a108c5e545118a2237bc8fa873a88071d7c20184090836374a3afcdd1177e103c6e7475b8ba21d66115801c8eaf39dc7ee90bc8e8b111410444258ba24aaa20fc419084a107c20b8be0884b2f442128df6884324ec29c89fe83bf12e40ef44198e8a108420c841b17c910865ee84211c3113ee354920109f6481a030c6a900c11d562e785f488072f042018bc28ea7357439ac1231a0912763a98977093a257a088cbab0222048c5cf8b9c81d71cd40754753893612844b04005800a19e23a8cbcf24422f5a3a7c2ff05691d2e4998689125d1d263a38e7b1cb51d1e09486788e8b37f46f9842717991d0e16783a28e832d846398b488e7f086c80b90d287f70fec024473d9cf60fea093c1270e7a2e6a088c11117351cf620d840919e91cee6f791ea8a6324ec29889fa8e6f2d8c2bb8b708e6b1cd429c852d12d91cd64bc853116a910ce4f9843313f91cc610e872fa02e0d8223ec7190a8211f2396c3bb05e2465223fc0fb08fd1cae0ae801c8b6f480c2db90c4835345bc90e80e103511c760e792c08dff14fc82046f99122003410c86f7864623f432a8e448deb09cc941809e8ddf007c3944623801a195431146ed9f2640f416d46e181f61b8420546e7a5361b960fa92628dc30d2415486db874624e4086457b86460cb42bd46d984520b7a23fc1d12216150c23f46d586660d72368c21d0d0903fe1ab80fe812b43ac04a81a68d9f39cc10146cda406431407a83ba81ff422407f905a8d930c8c36446cb941e1a3455546c985aa0b6c7188f66821f074c0874125867a04920b0c34b02c111d62e5838c872f03fc23a40e58a7a039212bc70d04ad024e2e98092819f06cc0674055872e0152056c0ad0cf100de388803686af0d5c342426784ce1a0c363cb35125e07144dc46c1842e123c3e0833f0d82405a35ec2db0d7a0b62360c1a721d61af618d82bc8d770c6c1484117822e0d821d2c33307491ae634a8a6883530f440d443a5874a006c08e4125824a3b32353c1b31e411636486858c8d47059435185670e0a358a351c1650ad108e619e82391d991a867ef82948d3f059c5a9469982ce292a34bc685041a19fa342c33306b519fe19980a906b9078e73e867f03c63a6233fc33d1cfa422c1ce4675995608541d2462386460b7410c862305b519be19f80f682c3058406f466d866603dc1ae466b86960072314c3f70c5119a684381028ccf0e040ca46618b96231a326c4d70c35192e13b86308c93134c1074647a12a18ac107c20f0039191660d801c8c5f07d431746418b96076481a4047808e09a2318c5cb0b01043e07b810e8c5f102c183462b8b9a45a2311c0bd0c45189e62b8d1702ee356a312d16323ee19e2311c07101764992310c3b506e1187681f83708c371c648ac4615838221020a3c145028e012c3ce4613927a080a304c7f71db9181e03882d68bd31c0c37d85e88c0b18cc16f460181de08a22ffc6fb034917ae0a38e5f028917a61bb8375005a46c22f1c5a908d517862f886fb0b8f1c0c38081a48b770f7401c85f10b6f173c20545b38a7e010a2d7c02d0c6916a625a84af013d1696048809b03b9168e84381468b433aac8b4459f864648922cdc1bb149d164e1d585928b33138421d4597a2a60b522c9c1c1149d16364628b6483f707ec33d44e1811a13822c1c4d10e0d16060fa83ce8afb2cbc437457b85520b522bcc3b3076a027a2bac1f50ab915b62e9856c8ae716640da85688adb1c042aec40b09e5156622785628aa30f8c231453b847e1c5c8e0452381aa05ba07bc0f7003914660ae84868a2f0eac28ac571149d144e19d8ed9047308e41ad450d87c64752281c33d06b63a6476684f781aa040a237c33d217e056c0f54151876201a42b7814f02a102c65568b0909ee140c582850d01622b244d2837f13e21a3c341869115e62c3c5118323042e1f0416d870508de01748638e3d029e2bf2286c0b116122ab4045837f13e24a9c285c6911445140e39384f68a0314f4820447d8b0611f227ec06d032113ee8378e1089ef2c24276c689162112f635986b5013d12ee1f08016895b152c87144859e76120e10883a48903023c73241d78122026c0eb447f87c213da23ac06d0326056c86e8211003911ce14c8c1088db01b48a84459836629f200bc0170a75) (ReplayFast.packedGroup 6 0xcbe268864a85272364328861b047e269c14980c1065d1aa61f58c4c8d2f18ac3964489a1da437c205854a83ef08dc0fb43c18e8a075c2c485c109120f02339c7270cb511261ff8449092d19b615485808c3719448df4255868a095230bc4cf0a7e1c6438945fb899e14f430d45e9a34e49022d0c5e90be508261e88e2883cf11048eb803b0412125404d81e6815b0ab40564445855612947e686b308890246220809123ad16567b090f28a773f3c0ca452f93e61a4c4ed40619cea01821b2c3b1029e0d9218ac2ab01590c4618a831087770eec22841e99dea3cdc0f4451b9cee3f7433d4423927627ec29789fe87f7261c4f9805f13b509ee2e89298844310fc04f421b80124a12106c37f155906fe73c904a82eb2b9c56c852715b9040e0818b82824b0dfc56040ff801203fa091c8f3116904461ad82110cd9040e5c38639140900a63608a290d162902004c0290a760022014c00921563a1481a820d020605fc088802902522562088c009206a08340818e850b4204440049035041a0cf4081817f1db23a14855873101ee01ec2fd84f701ce09ec13f83a3073e3a9c1da84330b521baa08ec30908cd040e34b8009022242ac81a8ed9067a040c74c80d50239040e088812500121d2c3988727215640d41068ed901ee243c742810303b6151c27b80d9218e16446ca8d031ab61b1c091851a824f0ab436d41118d2e002408881270d5219ca093c00902220fec85585fb084640d2088c009215604442ca821b12b104461fd874b001242ac39881110b2a086c393890f0c2e038411081db0a8e16446ca8d5b078a06fc29b8175024d1d2e00490ab0d5210ca39fc68316911cd6868903f0321166637d86fd0b32159210bcb2d168a0fac57a4137842e04da398c00921563a1421b42c996be2d142938b788503000414082c88e5f18dc5bc428f85560a3a36ac4450cf51b2650c8989029e28c2360c6930d1a2c9a35fc1190a391aa674280088d432974008806f1a32118a339d035041a16862d0801c8cd31b7423344238d2e083476c8103025a108a125c24b06e1108e76c817f0bfa2a3c2d884228c3f01fc33c4617841a3b64077c0ef003917ee19d90d500f617ec11d80ef09ae037c09290d08bf701ec11b85fa8acb434427585648c1f13ac86145fd81b2186a2fdc12902fd166618282fd0cf1165681a80088123082404884890875163624a82088a233d2c2888e328a371a444a24511853205340ce41bf837e07144df45039cee455c852449d82ba04a2247c39d12720efa23cce771fba19da219c43308f1022e045893488f7058c06f4465a00a1662204c7bb08d1019635b909d00c904d6227856482571d4c0958135198d0f0e1e183c5174a34ac2048d28884f02748b540098d2e002220fc873167510662fe85fb1afd029e053833f1709024604780910d7d0cbe17c832e880719cc15d43d5809607540a443d397be109c5f48bd6874b14a459f4361845e1adc32b80071bcd0cfe344868f164d0a3e94e82d480cb195c0038064842f085c1478b3e85db19f43a78676851f0f4c1eb8b1e842f0f541eb8b1283f7288c3438b0e80130e9400441758d221b1c2c68972824f24fc4a190fd1281029e3458689163d022e0e089788013022c0048f0b1fa2030c1fd872f042e086c05341178d262c52053c7270c3e0f8c235400980120cf47668e7d04361f040458127022e040c06a8e99128e0e7c6b18f05035e170405380450e4e14ac0d790e702ea1d2c4b88626824f002419e8ecd1cfa086c10687c10116045c081854901aa3a644a3875b0e4e02643378126822f002476682ed1cf900261fd811700121b52093c6570d4100261fd873f07f60f8c04581270b7e022c3938008814f3b2c7368521023a08ac72a40098772029c1fd80450012049c045861f0966040c03780d901aa1d2c623852b0b6a146c2344127814e02c4024841907f6022c39386570c1e185c33440a787f6029c08bc48f042e405a053c08b0b7a029c088c35d0682045a053c3fb0e7e403c05883fb0a92029c04585b9022211ac2318d1f051e39da053c08b0e4e187a045c0a7042e07ec3e0833d024e0cfc04586c10e622c6a0fdc1fb014f022c1fd850307f6022c20183b903b60d8478580c1055e029a1b0c1db008a0d82201c54d07f71da43424361928a1a1c4bf42ed841a03da045c08b042e123c1769016867f085c36486530f850bb604581fb8f820cfc33641279e163f4406082da81171dac0fd854d06c2022c199835d0206036406a90c704360f8c0ed82af024e16441768947011a3c14785804512d2189c49a42ed855e153408180d503b602c43b28fd10939049e157854d0666086c106875b083e0e7c058812d024e3934371851083f70d8410d876b07c6022c199835d0a9a040c06a80d903b607ec4a3808d0136358c54a8f051e161194022851b07f625720fdc76b055e0d84106821b01160ccc1ae854d0206036406a90c703b607ec3b6847b0ec907ee0ed80070cae357439a82ec82230ee42018111001104b62ca8fdd1cee02740fd408b86c2086c106876b07c604b4199801d06ba035404582af0a9a01d40ed849d128e023404d87f71e160fea24ec3b9024e39340228009188e24d20efc653240e174490086a924d504b61b0821b0ed6153409682af041a076c199801d06ba1d6c06a841f073e))))) (q (q (q (ReplayFast.packedGroup 6 0xcdc3a7416186461c5c11f8653050e0cb4148413984161042066c4f50e0a134c1968411002d028637d851880ff17644ac807f031e11248da84771b2a10b4050840b068600242ec81f70ed610c434889891466288c5178a31038214b43af40a180fe03c423b843508b2063c00482cb003a09a4078801d046e10b422480a109e20dc450f806f08d61b8c374862c814308dc0048523236a36542c885d909de13840f6876b0cf2117c36f86d7052a04e434889891466288c517852d0c4d01fe2ec8959031e11dc066834300fe1bf438084d303ea02240fb816b1d3501fe21a8459019a0d0c0c78449236a11dc6ca84f30a4a01fc37d8375074e1a444c48a33038214dc527407f86860ffc6ca859100121764383870902f2028411281ed046e19e4310807f073a012c1d3814103761a445278a3281430d0c361844d023609440fb8d6d190e00740b0816f0142012c19384b51762359c6ba9229081e11c47c2417980121a442ee8a0b1466288c5178a3114760d44200416f8c3e01fc15882210ced033623b8435031e002416580cd027f09a40fa40cd80120bc422491b51b2a164422684dd0236176427985190df61c240b78237044a00741a38c87019a3d0c09f8c2f02f234720b7c525049600740b784e103da19e434a8691131228cc51881c1019113866ca85911a161a4436442cb8d2226245058a33146228640a783550595092e12583fc89770dcc2ca8ed7246d11de2688435089246d42ec8187830e1bec4ac81b5a172475c01590c709c206d422a418785e20ddc11b823b003a463c0c344598bb210ca224c5d90e2e08fc39486531d6e25621f0c71308150c6e38984cf0a7e19342f442bd951629ec0cc8a5683e3134439d418f83e2063c09ec0fb22160724036878b0e520c8c60884b304820b1409e831b0cce0af42d49184831f07c40c7820b01f6005c1e3c5d907c1063e0f880fb1d8a176423b85911b2a1574394832305aa11241e384b3052e07d4761813f031e116419188ba88b34344698444986460b5407d8ec5097611646ed82a50dc61b5c22486f488b3299c22c908c8d5b29ec52d8a8288ef03ec2ec879883e311dc07d85d9086e3b143488a2f00122b3c2198a0b1466288c3d0857107fe28ec2e283eb03e216445188ca706a610020f8d0df09a207c4356447781f6176421b8ec50d2228bc004855d08ee288c5058a3307fe28ec51885c508020fac1a88353190912763978b0488ef17643d1849d08ed09a611b82688a331e94383449d81f60bc428c801d046e3b143d084d1093a1bec356876f1dae0dc23b7c2f11d7a007411b81fd1dee0dc2356d1d7218e42e435586ad02b2138404f449d89a23b1424e87070ede175a3d4d0b9088216323d2c5d50f250fb626790c702ba0fb2314c717047e194c31446f380f6068e00481a289c720a43fa84e309d21bcc8e94713868a1c4a13bc27723691e8e0bd829c80c3018490047a18e2e08fc32988d5050e0fda3cfc6531d6d1e7638b82f106e9030e7c98051018611aa35dd0c3077b039c1de44b3846e082c1484277899e09dc1f741818552060218dc23b06360a52173c4b300d60c841734395982200c411d8d1a80630c8c875820b072a0c8c875820b00da1cd4018801c878f08ec35d43bd877a13ac04d83c68c2f42d40c584910a7e185c59181b106e200040a4479b87c637f23ccc3e121bd1e560ad801c8f27061c00e823b050d044619d81108c371964178861a8c231a0c44040d986761c5c95d89e101b2184438347918d1e2372307c60f151d1e3e3c587290dc614323c6c0990c421cd41b8478b80da03ec88581c90a760c8c0528c11041609fc120908c88b303ec22c83708e3b03ec38e42b981320ae41bb44bb8dae129425d4787897a09ea3c0c2ad0e8a21e23bdc07f0ef3129400e455d847e0bc44f04283846e0a142688283003a102c03583fd0f3a05021a3c1f50aba007420583fd028216948a481ad217205b20c3c1f5003a0d1c078818707f91dde105840b02820dc4240903e8eeb0ef402b45858b0a027a26fc7f50f5e20a42f389a306a6137c42b4773868a1dbe11b8376832f01b48758429032d12760bd844109a242dc02d849d0e75072e004910d087e04140e5876e820b01b4082910a8ee30aac0d3476f84b20bbc3b6c2a718211dae11281ed1fcd1da60ad83a28b1b163433b413d827a04fc885417ba1921c040bd47679d7a00720bdc44123ae497c0af86a302f51d9622092748ec7053c44346039bae180c6c2472d8a22475c3de86950e5902ee156922501460bac1d4842701751b762e28b8087230bac849430f888213541878f7f217206d436e846700d6027c03f83908dbb1b741c885a88ea70ab4247474f8b8a1002017c02f03091d2e03f867a8203152c08084f28e8b110401d81830e0205a235ac2ad03c21ad4247421b8436481a36dcecd04360cf436d47318862411a396c87715a91c4e11b8634851f0a3c00e46c781a246d22fec63521861b1c18082370bfa13ac8d385208d8f18d48618145060240fa360c5d1079d1ace1d38a9e8ca31a2411845d381320bf430f42558ba609521b6c21d06d9129e16e84a6896f0f742f042cd813a12da141c27f0505098e386826284db09b4067422d8caa08b205dc0bb059903ce07a812880fb03cc03e464b855a425c49c84bd0009186e0c586190c69) (ReplayFast.packedGroup 6 0x5405c831f03fa15c40ee888d01d6152c34783eb25720ffc3418e05035a03cc2c841fd94f60e144b640f389a212b43b280f3036907764be8385152d02e600a8009017208840d9c683035b3c1c54d4179928a0e14505410b982a259a05cc009002a01fe344829e802b005439380150bb2042c05c807f067e0b9c0bc817d86860ab48498939076615e4184843f0aa105e62ec8c7e82170054393810a822b14a40d6410b89da045408580150bb200240bc854118fe04fc38285fc82f30f5c0bc84c50e1a3a7c34487f3153a2bc436e8b8882f31a245b1410b80fe042a08ac0150e4e0454276416d8d122a7208ac5d918fe01fc08583d7047e034438b827b0d2a1a245788b6307563a7c386866482171a245a540b9802a02be393845880972a743468a0a80670f5c0c740318afa0a8200ac729009602bc38c807f001217640198323002a29845828031026e04b44d281c101d21a0c2ef8b0f061e2bf42b7839915920d0c2cf8a4509260224093827f00d6077464040318e52012c00a8b05001229840198323015e00c409689a5038203a43418b0f061e2bf4263856f181a0e6402e8493159100c63478af2802b01fc394804b006602bc00483d70172171431b8683002a2a2c5bd870b0d1e2c64096830f137e1e24074816d09cd005639480af009600cc34183d7001214cc347801515362994018898f03820c3c54183f12439005605c8729009602bc019807f07ae171431b86830a661c2c347832301a20054096810b046604544e7410b8ff220ac08585e6822b48741198114825b0c8c1ca411580620c3c4db410b864607fc1a8835521d60b5416d84e9053201743f987fd0f661e141c78b3d139e167c4cd401589c621bc40f84f9023617641b183e511de23b400a85e7105a1fec90e8b17232215ac55f8722802b07fc1aa801505b6317c668810b079232fa05cc0af07ae1ca4025803301a200245bc8a970a661a0c3478b87164200c44e581c104661ff43fa8785103e05f405b90e5029a15ac87a8b6c8067012c06880af00660f5c28540338a1608dc14a86370b8a1c6400485d90a661a444ac8a0b09c61c2c43780330686430c1d383f30e4602e45184033943204b419b83ab22fa00cc39140af80fe1ca459c8af50096176408a8179026e08140688b45015e1c2c3418723169221d40188823135a02dc0e084170b5505e603f87290096045459c800914de2bd43618251040a0afc0688b450b8a18dc38586830d1e2d245898031135a0704057872310de21dc43a88290f6a1f1441185e7079616ac0ff835104021e9c2cf838f15b104561d381c31c3902be2b5856f23222cc2018c3230eda00c2025c07f0012243c02580af07ae29845828af90e1a177c2f285db03f902be03f87290096176409b820516722bd4596890f0a8a15c438680af168a18dc1f58271135a1a0c0e082c9169102be03f8282809701fc394820b059617642a2890f0646012c00481b30b8a04545458b05093a2d5427184c50e1a0fac3ed880110623abc217842b0a1208d4305857f015e1a9451641158e5201fc10582cb121e045457c81791d39045603f872904160b2c2ec8545121e0c8c02581b30b8a002431b86830d1e063c58a8a7b16c2138c29b881f05a626cc11980b70ff21fec2b58d95105642e4261811485a7243c2a2878f0f3506ce4878b79161a2d7c15b8e9d10ea1fd440f81b28097046c12885f90e2e08fc32991b9050e012c31486af0d62027c1f186211b1236f4678837105c240248688d1485972ce457a8b2d121e15142ec85710e1a0a0c5a2863707d61a0c3478b49162609c44d681c10593293c1d38e1d05630d0c849427180da1e3c1388e068507088439f420b8e52082c567822105060a563488a32850708dc2858691031e28ba11bc6911475088638b823f0f3d082e03f82058d2228aa0fec4df03ef207c437816e83672d7c164816e835b1314388917c831f14cc38583eb0ae23aba0bcc7f30fea38e440f816f8ae22afc7a7416d8ff21fec415811482c30e340bf413f871a26649208e770b19016e220805a822b179c1a88854817315ac8c84015840a08041a8917d0992132c00a8114816714cc26285711db502865458cad14dd01fe03f872700fe11642a182f10aea04e438985d90aba1adc11780070cae0ffc7078e250d06341c27f8b6080ff01fc39480a1016602e48da80f1031e04fc066816c827f0bc406684d1003a082c11b84bb0df607f41b882a30ac902e6078840b065a0bc420840b3814203c41fb83e10e52194c46a40a1814204fc27a40a1814201fc39481610636063c05c80cd0036134c1fe918f0aea0534292868316f6273c5b08b6f0382133405940cd8af6007205cc729014202e403f81610636063c066816d8d062dec58789cf16c22dbc0b78aee819b0bc403f8323031e17648718525019a12cc2eb85830e121a0c3b08b7b139e164c57740cd850603341458776819b13441b885651dae0bf4852845f05a5028605c807f0e52058418d8323031e176406682f102d602842c88d95027200740fa879307fa092c0b6836f035a34c20b7c1c10a5a13340a780b282d70e4415690bf092606cc035826f0e95028626880a1036902e6460807f0e52058418d818f00120c8c1e390df02d60d0c15683a3092602e491e814082d71a3c58a8b1914ca2bcc5658b21162e)) (q (ReplayFast.packedGroup 6 0x2952120c18b002a0a7c0bc91af0482149429c82af02ee1a4c4b14241802a46bc32a8c1b003e23ec2b781790d261a1c95c81ad048208842a680e3021200743268591196109060bb83dd0a9614d40264237865e456a011c7f5101a008a102c40b002d071654989c7167e0e14762897a81131c5c044829283171b0c3944177880e1924931416f8d2a05b62e691d6827314cc059412ba052049c1ef40b38e1615c415b80b310ea200c3918821157d049e2e69095036a13641074111874e0972081c875100620840b740af89ae0ef41ed4089847e0a1c10740618b9a0bc42c1404d8c56007200ac089002a144c057804c802b013439380150d120652026c08900c2144c044833b009a018481a821102061d6c00a816c8207022409c804c81171a0c502404d81120184289804d0112018481a82111db2038419d801513c2000407b8547152207c4045827904ea2ee41688b8f0152076c27b8bad008a2e8c0bb8934811702240308ed9206a084402680f70a8e2a4405481db01b204ac0458d5c809b02240308ed901c20054026810301fa07c431c8b5f16f2050c5a2410381123b64070833b002a07140818ee503e1040e0e289fb13fe17640c58127046e1a0c081404d81120184289808900c240d41088ed90e520444054801501123b6407081f11522151c81a82110676044c37d86fd0bb213dc02690bf074647c48b1865904b5013600a81f11522151c2ec86830d1e082c02682670f962d844248b7a809b0054312820506e216446ca8a1f1b2201341308be282230224088806084170e1c4b141c58c72082a0d9c1b313b5018604485d90de602240e28edf0e5201841208ecd01c21a4411a42418d2226245198a2f14562d6450c40619dbe176476082410e2e0182120c691131228cc5178a190756070429b8571149e14b45114235946628bc0a18a2a82db1a0c0b6420b870e25f20f8c9ff13ee050c4fd41c5802a071434881b2838b1a444ed41b3870e2512093c92b13fe049c21189fb0a2e27a20caca07070e26020b6c97f070e2812044c19502da022439380150d122b820cac7270113005404481f1038a278a0c5c9870c72272a044c1f104160054394808903160d0c0ca86110686430c5228085055a42fc8e78eeb02be09fa0cac611217e424c0a6815f074e1ab20c5c0150c220054044818b041608d4394418b83e2005452b83ab0112082c3be8729036617643478a6500da062c0ca8610831729ec537814311920682044c01503e21ca4105898f03160d0c12086110686430c52283010e320224042828284831df453d8611046f0ab484988f5074e21dc7a7418b802a184400a877d03e2090452b898f04161ca40c58a6f052a08dc5414295875615bc3b1814f062d062e00a877d03e2090452b83ab131e082c39481b30bb242d40c5853f0c36111c2488295061e0dea14aca831646053c689424194ae0eac4c781c114f60af43868571034221bc5278a6f101a1a0c347852519d62a6c5328765150507c60f880150c2107c6120801504161ca40f88343010a0ab485f9093029a057c1d38a9914b63d7452291cf1dd609fe2ea81a71d5107c6120801504161ca40f882358f2201b41ed8a1f0e6a0c048f285d283e3090400a877d0e5206cc7ae870d070627a411a8337075621bc3da8cb9071e053414c92071406171442b84c5099a27dc4fe80fb233a07c20cac06d01f61c740ca80a5039249843bd4241802a1ca4105877d048218441a180150efe021415690930f722b6c13f8a450507473c775801b0f024a7a13fd093074e0ab47ae8f4f04e323d443b4241802a184400a877f04161df439482410d1e23741388f5d061e0e0c4f489f713fa0704074856f073109c61c189e913ee0eac9234241802a06cc394820b0efa1a3c46e8241061e185c02086ff07de10b418a4241802a1dfc7ae83830ae21c344f4823503820eac4378a4f101a1494675876513f908de18787908417082c3488a0a846b06644f4420b802a1a441c189da80c301844ac4205888206d490087030bfd080651580e9131107163218a608367005444b41aba3aa44341e88431110905ae39c87f2828743f41e28848827300540d541278e161c344fc411386ea46c41bb410b881212e2079c3430646124c84990bf055a019c1da80f30c3d04061a19093217e0ecc079864b0642044a079c15b025103ae0a78a82817314dc391407f868a04e2019c833006d005600a803300121c9c03f4033802a02e40758033068600240d980090216077418f86910d1e05e495c90bf21261d140a683a711f60fcc7aa88868067002400a81b3002a02e4075803300120774004870b063e223403f868f25721a440bc830f028623ea019c00903ba042c18f81fd00662232075c0f306861ca4004801501d6267c34792b90366002426785d90baa00bc348824102f20c8c093816b002d03ae00a8009063e07f42b880b903ba1ca4079888d01d6152c10083eb0d1e006c3b9857b25720ffc37e8e0502021e8c2c840f3801200540d98729002a002405c81dd111a1a3c95c870b01e60c7c10288fb0d22050e2b7800906520eac391886f10ea1ed40a18823029e0c3410581c50a724392105c009129e2514800832308e5081626790b9218e0fb42c790cd0d7508060fe81dd111a0fac2a580eb063e0b140ed830d07fe07046a640f38012) (q (ReplayFast.packedGroup 6 0x15740578023006e02fc044c7130a82058201bc0af016a022402580bf018e008c05a803716c62c445c48b4b0e1a0fac262852901260744014884507fe032439b8eaf0a0a0f444029029010221d41458289078602e2064c3ff019e1adc1178d5107920f146e18dd90cde0bdc7b283431699024e5b18b4b0a5213145c48c5b09ca00a442287f301261ffc39b91ca806f00dc3468a3a806f00dc3468a2e806f1a345118a2b0a520fac07180290d36288c31d83eb145614a406481d107fe033c01b40e394623d2412b8f5115fd00de34d83eb0d6e28fc6a88037078a107a067c5cd088200ac3d4858d059a49c413482b4819328ac262820109ca21143f980931e92054a063c0230e4e008c05a80bf0a8605dc01440bf853e1a340bc4061802a018205ac0230e4e10ca057c7270045016e2a480e30a56042402d40938b9a024202dc22f0d6e32d201cca070d1a276a011c0390046446201cc023160a00e4057809300b6008c0fd40398046298405780231446223400a8b090caa2be400f89a5016a07dc34987f515e600e464f8af4816b14940a3890e815f008c511868d1621024e0118015161101861d3890914a9016e32a864680af110495240398b76152c0bb40238046062c5be80390efa00545ba8a330caa306c0bf85cd13bd00e6011818b16fa00545ba805700721df4519801516ea1954343869316f6049c58c40578e2e193c08b80ae8073008c5aa818b16fa2de41f5877d0b22365400a8b75003e0ffc18f80390a8a243c70240398caa306c4df8a33007201d458c805f189d008e030802304a2062c00a80c715262a7402b84d50126018401180c703162a7402b84d50e32282c00a8a9304a20694349834314ca016c7b7405794160054549801f131e094453d852d0e1a15c40578a970c7e018c0e08881149e17341d38057036a240a057c7170c9e2364796866080c71c34031409391b23dc444a4063918621cc48a4061804609440308063003e031c5058a83131e15bc0498a6f1126131c05f8719015e0a540e085c714ae02d43438343148a10c444091cf03e619f205fc893150615bc4c78a0b04a216442a28687061607044408dc91ab617348e28eb08127024c05f889681272a0c00f898f14f614b438681c10206032454b86950c9e024c31840c78706008a057cc1911b20bc42f785af043d018e00a82fb00450096074802480c3062c01182510625009685887628047062c00a8023004a2a4c4f18a9d0caa282c030812b14b10186505869314ca049c52c40258046062c00a8061140e276c500801f004a018c38c84d50d2627cc0578343147a22548e740af93b6016c3438a0480b7173402d4063930e27dc07481f0804b062c5038023002a280400f89db0d2627cc1ee80251edd018601180cf00c2018c06380d10256195460d8719015e0d0c5a98167077502be057816f8caa1912095c5cd06d1031e067806301a2211426a85cd0f5200a2031c0cf0316031c32a88e100c5045e11f866080c7033c0c580c7003e05bc03181170686195460d869f0039045e32a812720520f4433f8117031e1a4c58940638caa0ffc60d801f02560aec6b08545121e15c40c3849900c6213476b8f4305020dc20c3c57104c6387434391bd170d04ae32a812a82df080411a41559c8619c42018fc0818f2d8c0148b4b056e21d4150816f1089018601180cf09a2018411b853f0d2e031c32a8c1b05e2007444a850301ce1a7c30740c783160a7a030c023019e0554014818700c215c408b8a2e80c323e4268865518360074178840b08f6121c8c788950a0647340308a1d0b32110c2af83710476000404f8261018e05020c3c1790d264ae20aac3dd0a6a1222067c015019e2cfc0aa8b5b12b213540c38343218605a421b418781a2096a0aac14306a6131438682b710ea215415085c3086e0fe44ac40cf802a46bc13b84d1030e10da011c18b0046278c5058a9d15060054549801f019e14944498539028e253a067c0151526007c4c781c10caa439440f87f5019e29bc343921d15360f4481440cf802a2a4c00f898f0382439440e8e390ade195460d81f5003a0bc4067862b153605544618a96819f00545498a7b0206225454b4023831600540118a0713b628044fe801f130e225c067856f016e1a4c40f89f30fea070c4fb80e922dd070e1ee85b3183227ec0818a02819f14cc29689f713f602fe30b88d92369008e0c58241004602fc29285330a5a033c00f8147121e034423a864d041e0e4a0a3c655183600740fa840b028e0ff2067cb4b0d8e2d8a05fc7290caa306c0678a31017e1a1c01c8b6f003a08843158d950385033e2b780cf0caa306c00f82f1003a05540e183db0c560e9c4e181c70d0e273c5c381c104cf1c2c52741c78ade262451d8a3f03820d7c38586630191070e32a85910a8a0ffc29b81c3038e12642d383a711620dc40008392819f195460d801f03ea102c01c801d07fa23e48e682210c561d5c5db8591019e0dc400081410b4a3c5c130c3d31af1070e2c8854507fe018a01cc40b0071008e00a8b69004614b494486c716b5008e00a856f03162e140e189c712b208845bf845d02062d6c0e2825b0686430c1d38a4f0e4606ec011886e84b71c4c057801c8207449c4028102838700542b780b712b2208440e8221100638e45bf845d224e1c8c5ad83a70386) (ReplayFast.packedGroup 6 0x1df4011807f0036084c94d860500c501fe0138007017e446444b877d0a6e02e42dd840b11ba126c2d0801d05e201fc05b80de80ff02d403f40b9804e001c29b8023122602fc88c877d0c66033c46e849b00c617bc06880b9003a037e44b918f06e2044453b40d1804e001c3be9119017e244c31980cf00c617bc0fa8897016a0074078848902820004125406391ba43c42b888a300c6208444087dd04120202067c89707ba0812064c01d210e17aa063c681110102fe88c877d0a5a43c2044c719011102f634588dc8173458c1248fb3011e181a05bd16323620e7205ac48104921872026c04d07d10226178811280ff05045518001143e0dc2030c007112d01762e582f10eb1016e2e58717050e168c00086ed23bd01560e9801c809b1d44207841b1bd900ce2e782130be9009e00380150605001e0138727004e00cc00f8033004e001c011801516ea0b040968123004e005400382c10e262c24011812d163e126c0b981c515ca03440798a5508ba169c12e856b0ece2da2019c023004e0c8c00380330432003411382dd0caa0b6c2e780bd11ee00743758a8f092a08b2019c01516ea271c54982c1000e2c240198b1f04ee2cfc944813701d2471c30a4033802a009c0118007058203445bf8b7503822a4c8da8b3f251203a40078b69061e46445c1856b05e9003e00790e4804f008c3948027000e0154019804d053d00ce006854103a211d40199266809b001c0118055009a02fa02ac729000e005405c82c0804f008c013800d000e1ca40268089018d009e003872900460054160854101a21c4c1ea83ef0c9a009c0538c7f039a05f402a813e809b01fc0264055866a1dd2019c71302920514146828b050a046416a863506e204fc02a4027820e0512007cec922dd001e00387270046001c19180330432089c16e865511fa473416d87010e06173c1488a67003a22c41da839b01be003c070805d07a207f45aa891f01e226cc596873b038206f4606400f8066001c011822705ba0c8c10c91cd0caa0a4447e8a6711620e6c1da8297004e003c00f8622801f0b741e882270e020c8c10c82db0caa00341ee84610e761bac34a800e8067001c00a802316ea2d6c386857100661c5c11f8653044201841438b09170614b447983f7149e098c12281c1093239d488689c6806700540118b5b05822dfc584801516ea15c4386852d02722cfc0198123163e126c13183a705622952019c01516ea04f44e381c1016e293c40e83a714aa38e41c888c31705001e01980230e52001c006821900b62a7405a80cf17122e2c2e48b6316962c4411786b7098a0fac38880e30bee0ffc31980c881c70fac1e883ff024e0452067c4a707a200345b18b11169614a45c483eb0e223abc2b58737019e0f7a064c1270eb9016e02d803301c6008c003800d0432046c128836301921a045b040c98d6e08bc29b81010bea17dc2e183ff0c660324081899107d613146b7875d06a23782080c22f0a6e0f4408086810e81049e1a88d6e8203032408081038d022e1a080c63b07d626442628e9d047a104c3fc87f30afe128c3ef88351c721ffc217804f167614241d78796807f074401f405b8046001c25383d10b9a038c006821900b62cb453d8b5f0d162c54081811715ba3ab41d5886f0f6a1fd480084e7053203a458389b280b7008c0038219094e038c006825106c6016c345810115e614a45894101824e425431983d10b9a040c08b8100824f2c342948b448203197c15f81010a5229845648ead075621bc3da87f52002139c14c80e9160e2692080c69b0a6e085c5378ad91c3a3ab443788710f6a20cc80081e90c19016e0118033000e0864071800d023609441b1868b024e29945798b131642131402d8acb02024a7a093c00d0a6e129c1e885cd0432046c0818117024e2c345a28a9715da3a7c1d583370fe61ccc71c87b31d6a067a093c2190b9a129c08b83d104a20d8c0938e9d0fe638e457f856b0aee033c57e8adf00b62a0a093ca6f15ea016c56c41178e8a02b2081c4c30f5206f2071c0070e5200cc01180b581c602d403940e380fe18ba067c07f089e42e2064c681161d003e2c885370a8a243c6ca800f1c0a21bc5978216800f029c064803300461ca4036801516122d6c23f83a505ce046c12880070e2e08fc3c6878718fd032601980230e520b9c08d82510192033c63f801500462d6c3868717047e0a1c58483a505ce05f413d86951c7e0dc402b83a70e4221bc3fa8a93138e2cfc0de80e909c9033e00a8b0916b60e94003c015170a2dfc34d8b5b16120fac00386570046033c0be86b707fe383a067c01506c62a4c59f8ae9098a016a064c02300661ca42a1857500fe31fa02dc3eb0d3618ec3868ead075621bc43887b5100620cc16390010a123f5402740338066016a063c29f017f1a040d6405ba5721a2c14f40338e5202fc011800d043222340ee829f00660ffc34d86cd0a56152402d86b71c120fac0fe405b839616fc0824033817e008c4468033001a016c00681dd053e1a6c10c85cd094e079c056830d03fa0ca45c988fa80670a7c011800d03ba08641ee90c5094e1c0c37d8375074e2cec43881fd006606b205fc015058102e60688088816b150c0bb40af81f60f749114093a3be0bc431a82430c32114a01bc1070bd5008e01b80230e361c9c3468312806f)))) (q (q (ReplayFast.packedGroup 6 0x56c619874300f902fe15482b3053902d60038df5016a002450140bd854a0b5a05cc167003902de0978068816b001c09240b38ea6424c182846e815b001c28740a993e2001c10640998012014a049c33d091d00ce19e80328123001c22b4089932603a45594081800e2ccc53d40798a9e1642013c02700c329840038078804f001c013806101021a2455440818da2001c365802786fe018401380090d1a1b444e9402786fe0024013403b8b9a1d14156909700760ea41758ff1217e24e435a8e370d8101860038061155501fe2e68cef055a0204056802b253d0186030837d14bd018600489ef000e0dfc555405f8426007202cc0071121015e1d589e880a7001c884404d9c720fca024c007131900c60f68225001248e2001c04d1422000c0c6805e8007013402c8ab900922b14001844124022b040308abd02da3f340aa8053003600c402b4061809a1a44508405f8d222af2026c049158a000c4c98059157211049008ac10e8a0c3c84e8ab5038215c413381a10a4a1d94559400382e60124562801f00060134508405980b2012636180610092017a030c061158900c626884d515662ad42b88527054200c443a83d11046429c260407b83ce0242031c689158901863448abc80bf1a34508404f8ba2193c27d4045a17e1c0c01d4003932601b40228197230e1b7c393843108822ae455b80030ade2ad4716881310ea06647a786b3154d01164c9806d00120c8c524849318222a9c14c909d20021c9c00187bd15722ad443b8198800701b455c830f156e15bc02f8009064629248758493182207fc553909d05320a9c02783370f6e1ef402287250f6221dc34a81e5178e000c070866680bf27940cb86df094a017c0d384290445017e25282ad1af60294054838314910136348804c808b0114884405d9f9a0b345de405b8d86167439440598e4e2b12029c6950d3a05b4561404d803e2af2024c6c30da222440248ac30d860132027ccb92002053c14c8c11132501363408ac4809300342e6802b23ae11040f382a720864432022c009131900fe04c808d066100de004906f091e0c048474033891e0bdc847402793d61a244f74015818a0cc2003c033004e001c3208027000e005403d8513034500ce0138719000e0cec1bb8009206a3bac86a40278066001c013804901de0cec472402780661c5c01b85cb000e0cec02489e10486009c2288895095617c2013c007067600cc02489e1006e090c07b835701b1005600a80070012009a019c007008a3b7c019801f000e011476f8ee50a56001c00480451dbe00cc01f8ee506220cac2a480530cb62ee46e583ff0c7a10546e04045806e001c0278049001200fc022804d0c0201d4295854903660ffc02c805b041501360038037009e012410a80f6808b001c01b8049009e085402e803f01de0384004854900a60114393804c80bb002407e86e5096e19cc2a5405b870e25744b6897d126a0fac02f8c4c80b327c450189fb07f614c4354404583e2076c4a6804512f2050c4b6404d83661a340ca403f843a40d201bc0370092038401f87270099013e81a8006809b00545ad8b3f02862dd2024ced9000d00fe0038033007e144c003403f802a28e43468b84806f001c19d8ebf0067002400a802794020e1c4bd402398fa139a003c023004e0184003803303a200dc2a0847d0292209c7c980c1011a064416b805904da430a01bc02700c2001c0118033002a0c0c00f831321e200dc03180bd0b961c5c0e8806d007e0644024834302be4842024c1d1011100de003802700c2005418180230066007c18991191226196c02e863b0bc2428c1e8804e8067001c03080270066008c00a8303006e15042e587170126084c2f586bf076e039c27583da8067009c393800721e2446401b8063214614a40198015000e0c0c2e580230be20f440e9870d0e2e0bc42288a7706ea15dc90e83a702d500ce0038313017a008c03f802700c2001c88c803700c6005418180490066016c05981070186052a019c015004e001c18180370b96008c03f8343223243c41898717016a00cc22880c3009a29da05ac015000e0c0c2e580230bde045c063404983aa16fc2de805100b602cc019873d009102ce2e587170bde0324154825480ff00dc03f80b2809b15dc2dc85b108c639d402640b3802a0184003830300c602262e582f10f3a0f3c50f88e5089e39bc551407f80c2009c0038037002a0c0c2de85cb0e2e0bc447280c880c700540138061000e0c0c2e587170046150c19786e70c5e084c1a2824304aa11143368373057242b201bc02700c2001c03185410bf6193401b406380c61c9c0134063800e018c8518913223243c400a83030626196c2f083d10c76013e294804e80c700540138061000e0c0c011872700bb196c0e9862e809f1a6c26283eb0e223a7475784130ff21fcc2bf84a30fbe20d471c87ff085e013c59d89af0a11009e01386ef00fe018c013872900462364109805c80ff001c013877d2232018c44b8277214614cc489870b0e32171c01180890036084c0e9810706d20f6c3768a77074e05042b7859a80c7001c013872921e21df405f8063214601fc38b8c190c9e172c1e885710e1a00c435c8eae80ff001c8789119017e018c48990a301661df2031c0270e52008c03188d90b96084c2c04063800e009c48980bf2232) (q (ReplayFast.packedGroup 6 0x3c411582e90781017e02f828e8107019429e804300e71c9c03940658e4e041410385010a7a0194137845b0106389c4d54083840e45d42808007099e020c38a85d1084a03e484383b706660d32041c501020a019422d826f0a7a040c1039175000e39dc32b85210b16043404180b1109a037c02483ef01ea398c18a4065820a45d429e810301ca01ac03285890b16027c06184b106d6037e37d85d5085a03dc06f40c3800e040c082820722ea0394032858b021a14f420282e50b1201ac04f909d06c2030c2b6804881871c548ba84cf210e0fd408082ef0cba030a032c1050a02118429e8103040e45d400384cf0b82148428e81071cda1c540eb84270dc211e403240e5820a119c2da80e4820b041402480fd021300dc34780cc820f1484743851c820b010402440cd819a2a4a081cec50091040600384cf0e2a4aac1a681ef0b2d03e673c85d5062903ae0758a5681eb3dcc16d40f38baa0aac74b40ef803a0bac93640ed9a86181a073c987038227fa071c181023d038663f8073002a211206fc0df0212455c267851c81bf474408440af8dce02bc1ee90ed0d41009e36185710e1a0eac0e08a4f0a5a009a06cc00713250146028861281a7001c28f40d1800e22a2066c00718dd026e06b809a8197001c36240c7800e229205ec007203902e62bc82b081171fd440680c68113001c5524077863a02f2017c0c9069e00240178a0680df001c03b806f13cd01de0048a4d06fa2a82037c37f154101560e8804880a30004367403d8112292201bc00711c500be1bf8002800300dc01780010e4e01dc22080cb030a1a8c26a8464806f004c01780010e4e00f2009c02f00021c9c03b80070026110405c801d006e08a43aa4037806e1b8c028846a806f00dc028c33d00de023c0f14037867a00dc004846b096a1ba402880091766022a01ec077007a004a018c265009100be01884d107ba00bc0008958806301540188001017205bc1f1405580aa0acc2278169079900c601883e28173006c34c4031806200040c682eb0172048434f82de81730bac000818d1d32059c05c403d8e4e000401e82028063000439380770dc6033421d808f000e01640498e7d0bde00c2066c7270002110401e82031cfa17bc4ac403d888210f4135803d09aa163c220826b05d626a438c8946807b00f417240cb88820154159855881731b6402c4055833a02ac05c40018196000435180cd04e60b5402a8167065a032c00080df00d61a8c066809f15b6224400086a3019a0154139816701b10336000809d0d46001c1df83d88197000402a816701a1022e0458a0080ab15a4382926d089d000621e80cd00020c8c13981b7215e0162000c001019a157c02a8e9b0039015606882d48003015422080cd095210f42af801b06960f346b183a304fa09cc152806b096a0b6c2f18727080a034c01e83690e32032c2f681bf0002298a069c7270696358c00d83cd080a076c763918f1fca0da202ac0cd087a157c86c84fd036209cc8758c111d360a9400e85a901ea0152066c0d324e2159c2b1870507b24594066831d000e123a066c567119e033406c805881bf1a8c2339187017a16a2069c8cf0e8a080c21e80d302ca09cc06cc3d9003a0e6c10882d481a71d14101833d119e0e8c068c2a90039018e10c800d000e1bda001c00701a2254c5248003157a0ccc1ae860106b5000e0038a4901a2254c3488a11000608e45534003800e018c00380d3000e03644c984851566000c3938ab88007001c14a8003156d036600380f921ee3b341a080d908da000e00186831585036600380d38d1e2aba068c11b0091033e0018ab6813312f40f0404981320122064c0070461031e26381a8818b034c01940c3811e0be494a40bf8ae61642052c34b217e01ba04dc359020d02360468778812f057c15680c2812b01b4619801d042202fc0d3408d82ba1364863407782f6047a02ac0150a1900fe62d8a9c802b01dc00a910b09fa035402f801f002a442c27e80d500aa43ac36682df011a40f400e82a9007d023687582f3002a13f488580d505be1b34046801f00aa01b40af8159110613542b0903d221a047457b8009020a15140a4408d803e005488584fd01aa1bf437d8077012a43ac16f82f3011a056404b843d05de196c1e786d11121025e886824d0ac5023600f8077002a13f488580d5012a007415490eb05be40f43668055007f05c4046809b007e44ec004910d018a04142dc8148812b005488584fd01aa017a03bc015221613f406a805f034d015602f877100390056377801500da16fc5839185054e096200ac06d019207240e780cf00aa119c03b8193012a084c10c805f02b605740638995013a304400f8014812b01b40c98467034e43ac05282c3012a10f404b87950d7901de00f80c90276073c03680cf00aa119c8ea80ed00be069c00e82a300ee072487582c30916148421e843107ba07446db80070462018455288a5010212844cb40cf81f2436a02ac055000e033a02ac0c9003e01b402a80ed0a75033e06481d1003e12640e781c9037601b406781a721d61b34179824707ce042c1e88061154a115c80e85ad103e1fd474f921d010241b445240cf80da17bc02f8feb0871032600f80490012087404a40c78e56112a062c4bf221900ee677803a8187020c93740c1a4c21b7c0f5407d867a) (ReplayFast.packedGroup 6 0x4053408b81da037c091407d80fa1ca2042c0c1011501f60a6807d01e62c6404283ad1576296c07140f381be1a3c05640ed80fa1ca206fccef01bd038e58a81031625037e0708155196d01f6000839101c6037c03e801c81bf00041c880e301be03b4335810c81db0054075c3e314a1037e0008391072e052205fc0bf0269036e09d84f281b302bc1768087026a006c85940d7800601d2055c6ab015642f2062c00302410186206806081870fac03040c18a660182059c54f09b5021e2b48086815f110404340ab8886021a054c163010d02960b380868143057c043409d89b2021a04cc4d5010d02362a180ae81070024503405d943a0172034c09d0961012e12980488087172c38b813880774a6c3178048804f01ec0b9808d00860324025868b0d12299405685cd0076009c04180690111010e046807b0132282c3488693015a299439380890166010c12f80a4808701840448525112614b40218a7a81330284532868f01310286393808d00f602240598007149243e443787b5012a295c2888082812b00041c8408d828602844e4407b931e023404a807b02850256046868301550236064804b0d161a245328015015901ee4c780c1015a1a443478a0b14ca1c9c08c809500da02340448a5718b2021c059807b14de02a4024407b80da022c26388cb00f60e047f940c1803e263a055c01f0159020e04380830192295c39380c10111028634386831416026608880ac8107295c2a786c30d161a244e4804b14ca02b401380150112263c07583ab0ab629ec0328a6f01063d3421890bd0d2a035c05240838756205440987bd10ea42ec92682990de20264390407b8aaa205440987bd10ea0c62034c44100f60dac03440278096032434480ad0076295c00a898f0b9a0284013808714f61104055807b089e3dfc06d8082816715ac2b78571010e06e453d40a1814a1a040a1859d0a9e1c3c0598cef002a295c53280f30762127c12e852501860b1405040c38e1e02cc00a8a65093e1a040a18cef14ae0ec412e859d0206224a059c98f0166054452b40c182a20292059c0b30d02050a059c6c30d1202b401d868b14c902960038a48812f0d3c048409381d22122042c007155d020e26a8b5680ef0df406c4071801227ca034c0ab018a0072022c1c1131100ce348800b8256282a000c0010016053c083810e801700040ac800b021600cc04280b3006a02b404a802b002e01dc24980930e99005e015845f003a005c06a80a480670c9488a400b800e056400087271a86002c02c8e7d010601c2005c32311fa181c05681050066025c3478b150e8e021c58c869500890006005800100d204240838ad680d3002c000815c80670d2c3b4400b8002056419e800b043a02b401980c3000e03040a9403382b20004003803301d900060ac8001000601a2000c159000202b447e805880030184000808702b21c9c0a38143240e02d431b85c501be024408581ff0bce20b43fd898b0111042e085808501750576088812282b300d405682ad02a50556083836d0221054e3418142829f05140a1414b86fa2a9a0a4c143028f04440a2c6830159050e0038ac300060df4502800915350506064804b027f1a34095413d8736440a09dc4d1010d04e61a18706811b01b4046401380261b6a09bc56b018f06e404340b987fe39d49004085810a0ab405c80c70a3610fc35584af092d02ae15580aa818b110422780c5023a01ac2c241358ac6021a097c68f006d027e04f8a06825b0d3c093c0ad0d12049a095c00716e5049e39380c881df3d7c86740cd8a520182022c4cd05422eec437814d101a1cc402240ad815a002406640c785620ab405c824f091900b601682e2818b161c0b1813481830ab41ce848f084e0c1436a4095812a030204cc6950d3603ba043c0c70012000c4fe4071801242441568d43018a181a015c5d500360acc1a4808700561b4a034c009000e279419e83a3029a423c1d38033091e350c16b830500d201c4393846f21c227fc4fe841d013101a600380330012279484783a7067a1c9c0008c1113fe27f44c3827100d1002e19e83a31272437416a82d9064a0624005800100e1049687b80488243001c029411f87ae018208dc3670a0d022e2b7808a81830ab40604119863a1db2054c0fb0ccd00d608380350221018603080090151045e0838034810f0d240434113a07238b459540cf819e2b0a03ac05900a71c9c00489e5075a014c00f810713e2039c4ed811313fa045c1dc89e90d0e28142e6872d06f20fec03a8c450c12307a08bc1070026045a089c009130e0eb44ff856f02a2044c4f488991d82108208bc0090a5d014e004867500a504560d78ce8821f043c0884113816a27fc07382668223001c37c410d80020a6c10141078da2041a085c325251d041e32a80588203106430140f98012024207bc141009103d60bb87270caa16ec2a540efa50e02d2072c4830d0903161dc8d430189000e1bf83830005037e1eb809081af1c3c4e640c1802a30440d383230181022e04581ab103e429a03fc21900fd023604684410cd1030e0af807d01dd02662ab8f5500d1019e033806d012e055c0ad82ad244a0264079874881670ab40c180450d4e19ea058c4d309a203cc00e409f80120322041c33d01650196081853d0a0245d403280430e4e020c2e6805f01ae))) (q (ReplayFast.packedGroup 6 0x40194009800a00a40018081000e0e2484e8009001a156c03b4009800e0e2484e8003015a0024002813b00920c1c0788017000602b4008812e80130014014808101123d3c43787b50d1e009c01b8cb9029a0052001c0050052001c5ec80490006002476080fd01a627a402b80190276036c3c1852501ce14544ff4019800a00a44fd855b130d0056002813b010e00460578152801b133452b898f149215dc1b24005801a0014001800f005e00d4056868f00e1003e001800f0d2601c2007c00300fa276a002c01d004e00540028389000e4274008800f015a1a0c0a18089012202f400c811f00ee08cc01292470fe6033c0408e3922da031a00ec01501ca012200ac011000a007400780ad0d06050c3488a2b245e28cc08f8015240202d42e2870b003e008c010917d145e130c06380870ad605340038389141a28440778bc680470ce4033401f8e16131c2b7921d22fa22bc3f9838b009900562188885015d001600e8727001e02b43488015145648bc50c8a33023e001451784c51d3a15c43f980071c721ffc508811b1e9d005600380148033021403680af22ed00560008ad900de030400780ad023e1a0c0a1909d154e02dc057801501d6266a00ac00115b201bc0608aa7001e02b408f909d016e1a0c0a18015026e097a00ac00115ba1c3456c806f02ea25ac0e08a4f0126212484e89dd004d003e007801d003e0d3c088400f800e003c002801f002a008c00c81430d0e04aa011c00f000a00741dc909d003e00543938003004600ac2e68757016a01d41c9865501f228740168101086244dc437880d133a0342015c1df009d008e0a186870045007e00e80270012001c015801e804728ac50c8a33052a262200fc027022e00240a18687008d00662e68022802b0054377872700320d3c0a0401986ae009a007c00f02861a1c0088031003204440054019803e001c08b8a11145628bc5198045003100c6007800d00622bc400681430d0e00045204031801a003c00881430d0e29045b186d1001a03845be8b4b007e441c3f980071c7207e4562401d801a00ba008c00d0e4e00ba007c00d0b9a003c0188b4b16c6131400e80390bea15dc01e8695130a21bc4068553086211a4231801100b900f6006800f00622d2c5b1801d0aee1c342e686770862044c4078813100621d439183a7075643e45788ac506860e7c01e8043016a030c0668256807b03740594039801a003c0188b4b16c600741e880cd1d3a1fcc75980390862222a01cc00d00622d8c1e88b4b019a3a743f98e39001e007485e8695130900762e680af007242f433e80cd07a21c3434a8e9d0fe638e438f87210ad604d404e801d05660eac5784039815e42f42e6867d05fe17d40208469177a004602a801080631734393890f0a8a00c40048655156205bc07c83d101720224028803d0071014639380af0156027405f403d924201e44a580611c4100e649080791c0900c6003802b809e035a007c5cd001e041c2f9821d0221003e00686d10191003602d86c3001a003c0a0868906ae02b2007c689015a0054031400d8d1a0034095800e8047026406c400f8d8600c4013400d8d1202b400686d1004d0036007800d01a1003e1a7807a801b1a24056800f0d02050c36180970056131c00380cb00ee427400684a701d202d41e88022805717340578069217a19f4155802b003a02740548135023a01ac22a402b810e027400e40178266021a009ca57000e052a000c00f015a054c04a80070072350c000800f00260ab405680170c0e00ac175801d217e03547668650802f005c00080131eb202ea00bc0390002004c00b82ad0146124c08a8ce905ee24e4924809b01ed00e61c88012802f0bac1568753212624e40478ce9060a181c24980170cf5004e63f800f801e4304013400f869e04441a7807f02861a04041400580aa00e4393800700a628440028693155d00160148013069e001c01c8053007a264c55c81c100b20014559816f0262135c00780cf014a197c0288086800b0014508405386fa004a01cc0390106004a020c0af08c500e609f8013804e004c018c009000600e2009c027067a00c400980410435004e01880270026173473e81d90006014a009c031004e004c21b40318286009c19e8031028a010646c85cb045608a2018c027018a2562014c049006200a429f90cb04ca03c41968058805300a403280490dfe0104056803107de054c155842d05b2117c33e4031806200a401980ac80cb0414014c0290a7e0122014d0cb009203c4014820f01fa0162014c029009214fc07e847507260162014c0290b6e0122014c72900ca00a2041c34f019101fe03f805880f71a2c01b40638006018c038c071006d018e00181730d1e1a2c0568063003e020a031c68f015a1a2c349807b00b20324031812a80ab028400380550d1a2b141bf809e8143007c045c00500ab000402a807d8012002a033c0071421015600080478006276a002c69101590006000872700aa055c0ad807d027a022c0a1806701420ecc0948005008e1b02050cf2103d5022e06f814480fb000439380df00fa424c63f407d8002037c045406780ce028a02ac00100aa064400080df00fa022e19e812680fb037c00083a3059e0d6c093400181da037c05688c100fa028415683a100021ca203ec0df00fa03b404582ad0742) (q (ReplayFast.packedGroup 2 0x40038005001201cc003c003000200d439440038006001a004c08d0091001e0008005001e00a40a080f500b1000e00180ff000900060008007004e0ccc0924007800a000402480fb0116001c84e8029015a0d3c0968081002602247a7886f0f6a1a3c65c8037029a1a440cd800a8003000c05680090026) (ReplayFast.packedGroup 1 0x700060014004800b000202c402540018016001400080030012001c024862f0036017a005c0050002000c01d80068013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39394 : (runProg 6 (evenMask 217) (s39394,get4 s39394 0) p39394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h60 h63 h64 h66 h69 h75 h94 h97 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s39394 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3718,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z873,(R (R Z5181 u60 60) u124 124),Z873,Z873⟩,⟨(R Z1817 u97 97),Z6896,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2629,Z7824,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z312 7),Z3939,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1002,Z5393,Z1002,Z1002⟩,⟨(R u7 Z1997 7),Z7080,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 (R u54 Z2774 54) 62)⟩,⟨⟨(R Z487 u66 66),Z4594,(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u71 Z1172 71),(R Z5689 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2200,(R Z7286 u75 75),Z2200,Z2200⟩,(R u121 Z2961 121)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4901 u60 60) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5857,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2423,Z7600,Z2423,Z2423⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z913 u66 66),(R Z5253 u100 100),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1834,Z6938,Z1834,Z1834⟩,⟨Z2657,Z7849,Z2657,Z2657⟩⟩,⟨⟨Z334,(R Z4074 u100 100),Z334,Z334⟩,⟨Z1049,Z5424,Z1049,Z1049⟩,⟨Z2047,Z7144,Z2047,Z2047⟩,(R u63 Z2839 63)⟩,⟨⟨Z551,(R (R Z4713 u60 60) u124 124),Z551,Z551⟩,⟨Z1220,(R (R Z5745 u60 60) u124 124),Z1220,Z1220⟩,⟨(R Z2240 u75 75),Z7419,(R Z2240 u75 75),(R Z2240 u75 75)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z716 7),(R Z4997 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6760 u75 75),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2461,Z7656,Z2461,Z2461⟩,Z3524⟩⟩,⟨⟨⟨Z162,Z3803,Z162,Z162⟩,⟨Z954,(R (R Z5310 u60 60) u124 124),Z954,Z954⟩,⟨Z1905,Z6990,Z1905,Z1905⟩,Z2678⟩,⟨⟨(R u71 Z366 71),Z4259,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1077,(R (R Z5501 u60 60) u124 124),Z1077,Z1077⟩,⟨(R Z2082 u100 100),(R Z7195 u75 75),(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R Z2877 u127 127)⟩,⟨⟨(R (R Z593 u75 75) u92 92),Z4775,(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨(R u121 Z1271 121),Z5779,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2275,Z7460,Z2275,Z2275⟩,Z3355⟩,⟨⟨(R u32 Z774 32),Z5042,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R Z1605 u127 127),Z6849,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2502 u110 110),Z7714,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3614⟩⟩,⟨⟨⟨Z268,Z3854,Z268,Z268⟩,⟨(R u28 Z978 28),(R (R (R Z5361 u60 60) u100 100) u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1963,Z7053,Z1963,Z1963⟩,(R u54 Z2720 54)⟩,⟨⟨Z440,(R (R Z4415 u60 60) u124 124),Z440,Z440⟩,⟨(R u7 Z1135 7),Z5566,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2151,(R Z7260 u75 75),Z2151,Z2151⟩,Z2914⟩,⟨⟨Z637,Z4856,Z637,Z637⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z5812 u60 60) u124 124),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2339,Z7487,Z2339,Z2339⟩,Z3415⟩,⟨⟨(R Z810 u96 96),Z5084,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),Z6876,(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩,⟨(R u54 Z2573 54),Z7790,(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3732,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z887,(R Z5196 u100 100),Z887,Z887⟩,⟨Z1822,Z6900,Z1822,Z1822⟩,⟨Z2636,Z7829,Z2636,Z2636⟩⟩,⟨⟨(R u7 Z317 7),Z3974,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1009,Z5399,Z1009,Z1009⟩,⟨(R u71 Z2013 71),Z7107,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 (R u54 Z2783 54) 62)⟩,⟨⟨(R Z492 u66 66),Z4635,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨Z1182,(R (R (R Z5696 u60 60) u100 100) u124 124),Z1182,Z1182⟩,⟨Z2213,Z7300,Z2213,Z2213⟩,Z3018⟩,⟨⟨Z683,(R (R Z4935 u60 60) u124 124),Z683,Z683⟩,⟨Z1447,(R (R Z5866 u60 60) u124 124),Z1447,Z1447⟩,⟨Z2432,Z7608,Z2432,Z2432⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3776,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z917,(R (R Z5266 u60 60) u124 124),Z917,Z917⟩,⟨Z1838,Z6944,Z1838,Z1838⟩,Z2661⟩,⟨⟨(R u7 Z338 7),Z4098,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1054,(R Z5448 u100 100),Z1054,Z1054⟩,⟨Z2054,Z7157,Z2054,Z2054⟩,Z2852⟩,⟨⟨Z555,(R (R Z4723 u60 60) u124 124),Z555,Z555⟩,⟨(R Z1229 u96 96),Z5757,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2244,Z7436,Z2244,Z2244⟩,(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128)⟩,⟨⟨(R u7 Z723 7),Z5015,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u32 Z1554 32),Z6786,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7672,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3547⟩⟩,⟨⟨⟨Z166,Z3818,Z166,Z166⟩,⟨Z966,(R (R Z5325 u60 60) u124 124),Z966,Z966⟩,⟨(R (R Z1922 u69 69) u97 97),Z7008,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R Z2690 u60 60)⟩,⟨⟨(R u71 Z370 71),Z4290,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1088,(R (R (R Z5530 u60 60) u100 100) u124 124),Z1088,Z1088⟩,⟨(R u57 Z2091 57),(R Z7201 u75 75),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z2884⟩,⟨⟨(R (R Z597 u75 75) u92 92),Z4789,(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨(R u121 Z1279 121),(R (R Z5784 u60 60) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2292 u100 100) u124 124),Z7467,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3373⟩,⟨⟨Z785,Z5048,Z785,Z785⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6856,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u57 Z2518 57),Z7727,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3632⟩⟩,⟨⟨⟨Z288,Z3875,Z288,Z288⟩,⟨Z982,Z5377,Z982,Z982⟩,⟨(R (R Z1975 u110 110) u118 118),Z7063,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2735⟩,⟨⟨Z459,(R Z4494 u100 100),Z459,Z459⟩,⟨(R u7 Z1143 7),(R (R Z5575 u60 60) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7264 u75 75),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u128 Z2924 128)⟩,⟨⟨(R Z646 u69 69),Z4868,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u28 Z1349 28),(R (R Z5826 u60 60) u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7535,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3427⟩,⟨⟨(R u1 Z823 1),(R (R Z5113 u60 60) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1771,Z6881,Z1771,Z1771⟩,⟨Z2589,Z7798,Z2589,Z2589⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3738,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z895,(R (R Z5220 u60 60) u124 124),Z895,Z895⟩,⟨Z1826,(R Z6912 u75 75),Z1826,Z1826⟩,⟨Z2643,Z7834,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z322 71),Z4010,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1018 u92 92),Z5405,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u71 Z2021 71),Z7120,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u62 (R u54 Z2790 54) 62)⟩,⟨⟨Z514,(R (R Z4666 u60 60) u124 124),Z514,Z514⟩,⟨(R u32 Z1197 32),(R (R (R Z5705 u60 60) u100 100) u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2221,Z7367,Z2221,Z2221⟩,(R u57 Z3032 57)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4959,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6731 u75 75),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2448 u127 127),Z7627,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3786,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z941,(R (R Z5290 u60 60) u124 124),Z941,Z941⟩,⟨Z1871,Z6971,Z1871,Z1871⟩,Z2665⟩,⟨⟨(R u7 Z342 7),Z4111,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1064,Z5466,Z1064,Z1064⟩,⟨Z2070,Z7167,Z2070,Z2070⟩,Z2858⟩,⟨⟨(R u28 Z562 28),Z4747,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1233 u96 96),(R (R Z5766 u60 60) u124 124),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2251,Z7441,Z2251,Z2251⟩,Z3322⟩,⟨⟨(R u71 Z740 71),Z5026,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u63 Z1566 63),Z6803,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u128 Z2486 128),Z7686,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3566⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3825,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z970,Z5335,Z970,Z970⟩,⟨(R u54 Z1927 54),Z7021,(R u54 Z1927 54),(R u54 Z1927 54)⟩,Z2696⟩,⟨⟨(R u1 Z398 1),(R (R Z4306 u60 60) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1114,Z5545,Z1114,Z1114⟩,⟨(R u121 Z2115 121),(R Z7240 u75 75),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u54 Z2891 54)⟩,⟨⟨Z620,Z4799,Z620,Z620⟩,⟨(R u28 Z1290 28),(R (R Z5794 u60 60) u124 124),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2310,Z7473,Z2310,Z2310⟩,Z3382⟩,⟨⟨Z797,(R (R Z5054 u60 60) u124 124),Z797,Z797⟩,⟨Z1712,Z6861,Z1712,Z1712⟩,⟨(R u121 Z2544 121),Z7771,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3645⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3883,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z986,Z5382,Z986,Z986⟩,⟨(R u7 Z1984 7),Z7070,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2758⟩,⟨⟨Z470,Z4561,Z470,Z470⟩,⟨(R u7 Z1149 7),(R (R Z5584 u60 60) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7268 u75 75),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u57 Z2941 57)⟩,⟨⟨(R Z651 u69 69),(R (R Z4881 u60 60) u124 124),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z1388 u75 75) u92 92),(R (R Z5835 u60 60) u124 124),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R u63 Z2407 63),Z7552,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3443⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5136 u60 60) u100 100) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,Z6887,Z1788,Z1788⟩,⟨(R (R Z2607 u118 118) u122 122),Z7802,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z903,(R (R Z5233 u60 60) u124 124),Z903,Z903⟩,⟨Z1830,Z6929,Z1830,Z1830⟩,⟨Z2649,Z7844,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z330 71),Z4030,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1023,Z5412,Z1023,Z1023⟩,⟨Z2030,Z7126,Z2030,Z2030⟩,(R u63 Z2827 63)⟩,⟨⟨Z519,Z4698,Z519,Z519⟩,⟨Z1205,(R (R Z5736 u60 60) u124 124),Z1205,Z1205⟩,⟨Z2236,Z7402,Z2236,Z2236⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z707 7),Z4976,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1485,(R Z6755 u75 75),Z1485,Z1485⟩,⟨(R Z2452 u127 127),Z7635,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3506⟩⟩,⟨⟨⟨Z141,Z3794,Z141,Z141⟩,⟨Z947,(R (R Z5301 u60 60) u124 124),Z947,Z947⟩,⟨Z1894,Z6984,Z1894,Z1894⟩,Z2670⟩,⟨⟨(R u71 Z362 71),(R Z4142 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1073 u69 69),(R (R Z5492 u60 60) u124 124),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R Z2077 u100 100),(R Z7179 u75 75),(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R Z2873 u127 127)⟩,⟨⟨Z583,Z4761,Z583,Z583⟩,⟨(R u57 Z1248 57),(R (R Z5772 u60 60) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2260,Z7456,Z2260,Z2260⟩,Z3341⟩,⟨⟨(R Z754 u75 75),Z5036,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R (R Z1601 u96 96) u127 127),Z6835,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u128 Z2497 128),Z7704,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3594⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3837,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z974,(R Z5355 u100 100),Z974,Z974⟩,⟨Z1937,Z7033,Z1937,Z1937⟩,(R (R Z2716 u100 100) u124 124)⟩,⟨⟨(R u65 Z422 65),Z4383,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5549 u60 60) u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2128 121),(R Z7246 u75 75),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z2910⟩,⟨⟨Z629,(R Z4842 u100 100),Z629,Z629⟩,⟨Z1322,Z5804,Z1322,Z1322⟩,⟨(R (R Z2320 u46 46) u61 61),Z7482,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3388⟩,⟨⟨Z806,Z5069,Z806,Z806⟩,⟨Z1729,Z6867,Z1729,Z1729⟩,⟨Z2560,Z7781,Z2560,Z2560⟩,Z3652⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3899,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z990 28),Z5387,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1992 7),Z7075,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z478,Z4575,Z478,Z478⟩,⟨(R u71 Z1165 71),(R (R (R Z5678 u60 60) u100 100) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2189,(R Z7275 u75 75),Z2189,Z2189⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z657,(R (R Z4887 u60 60) u124 124),Z657,Z657⟩,⟨(R (R Z1392 u75 75) u92 92),(R (R Z5845 u60 60) u124 124),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R u63 Z2415 63),Z7563,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3449⟩,⟨⟨(R u65 Z854 65),Z5160,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1808,Z6892,Z1808,Z1808⟩,⟨Z2613,Z7811,Z2613,Z2613⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z879,(R (R Z5185 u60 60) u124 124),Z879,Z879⟩,⟨Z1819,Z6897,Z1819,Z1819⟩,⟨Z2632,Z7825,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z314 7),Z3947,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1003,(R (R Z5395 u60 60) u124 124),Z1003,Z1003⟩,⟨(R u71 Z2007 71),Z7081,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u62 (R u54 Z2777 54) 62)⟩,⟨⟨(R Z488 u66 66),Z4606,(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u71 Z1174 71),(R Z5690 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2207,(R Z7287 u75 75),Z2207,Z2207⟩,(R u121 Z2962 121)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4914,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u32 (R u28 Z1405 28) 32),(R (R Z5858 u60 60) u124 124),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2428,Z7601,Z2428,Z2428⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z914 u66 66),(R (R (R Z5256 u60 60) u100 100) u124 124),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1835,Z6939,Z1835,Z1835⟩,⟨Z2658,Z7850,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z335 7),Z4082,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1050,Z5425,Z1050,Z1050⟩,⟨Z2049,Z7145,Z2049,Z2049⟩,(R u63 Z2840 63)⟩,⟨⟨(R u28 Z552 28),(R (R Z4714 u60 60) u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1221,Z5747,Z1221,Z1221⟩,⟨(R Z2241 u75 75),Z7423,(R Z2241 u75 75),(R Z2241 u75 75)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z719 7),(R Z4998 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6775,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2463,Z7657,Z2463,Z2463⟩,Z3525⟩⟩,⟨⟨⟨Z163,Z3805,Z163,Z163⟩,⟨Z958,Z5317,Z958,Z958⟩,⟨Z1911,Z6991,Z1911,Z1911⟩,Z2682⟩,⟨⟨(R u71 Z367 71),(R Z4266 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1079,(R (R Z5504 u60 60) u124 124),Z1079,Z1079⟩,⟨Z2083,(R Z7197 u75 75),Z2083,Z2083⟩,Z2878⟩,⟨⟨(R Z594 u75 75),Z4777,(R Z594 u75 75),(R Z594 u75 75)⟩,⟨(R u121 Z1274 121),Z5780,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2281,Z7463,Z2281,Z2281⟩,Z3357⟩,⟨⟨(R u32 Z775 32),Z5043,(R u32 Z775 32),(R u32 Z775 32)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6851,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2507,Z7717,Z2507,Z2507⟩,Z3615⟩⟩,⟨⟨⟨Z269,Z3861,Z269,Z269⟩,⟨(R u28 Z979 28),Z5367,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7057,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u54 Z2722 54)⟩,⟨⟨Z452,(R Z4474 u100 100),Z452,Z452⟩,⟨(R u7 Z1137 7),Z5567,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7261 u75 75),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u128 Z2921 128)⟩,⟨⟨Z638,(R (R Z4857 u60 60) u124 124),Z638,Z638⟩,⟨Z1341,(R (R Z5814 u60 60) u124 124),Z1341,Z1341⟩,⟨(R (R Z2342 u110 110) u125 125),Z7508,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3422⟩,⟨⟨Z811,(R (R Z5086 u60 60) u124 124),Z811,Z811⟩,⟨(R (R (R Z1762 u66 66) u97 97) u100 100),Z6878,(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R (R Z1762 u66 66) u97 97) u100 100)⟩,⟨Z2576,Z7791,Z2576,Z2576⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3733,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z891,(R (R Z5206 u60 60) u124 124),Z891,Z891⟩,⟨Z1823,(R Z6906 u75 75),Z1823,Z1823⟩,⟨Z2637,Z7830,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z319 71),Z3978,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1012,(R (R Z5401 u60 60) u124 124),Z1012,Z1012⟩,⟨(R u71 Z2016 71),Z7111,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 (R u54 Z2786 54) 62)⟩,⟨⟨Z499,(R (R Z4642 u60 60) u124 124),Z499,Z499⟩,⟨(R u32 Z1193 32),(R Z5698 u100 100),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2216,Z7317,Z2216,Z2216⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z689,Z4946,Z689,Z689⟩,⟨Z1459,(R (R Z5869 u60 60) u124 124),Z1459,Z1459⟩,⟨Z2434,Z7614,Z2434,Z2434⟩,Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3780,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,(R (R Z5275 u60 60) u124 124),Z926,Z926⟩,⟨Z1839,Z6945,Z1839,Z1839⟩,Z2662⟩,⟨⟨(R u7 Z339 7),Z4106,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1056,(R Z5451 u100 100),Z1056,Z1056⟩,⟨Z2055,Z7163,Z2055,Z2055⟩,Z2854⟩,⟨⟨(R u28 Z556 28),Z4733,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1230 u96 96),Z5758,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2246,Z7437,Z2246,Z2246⟩,Z3317⟩,⟨⟨(R u7 Z725 7),Z5017,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z6788,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7673,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3550⟩⟩,⟨⟨⟨Z184,Z3821,Z184,Z184⟩,⟨Z967,Z5330,Z967,Z967⟩,⟨(R (R Z1923 u69 69) u97 97),Z7017,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R Z2691 u60 60)⟩,⟨⟨Z386,Z4298,Z386,Z386⟩,⟨Z1103,(R (R Z5540 u60 60) u124 124),Z1103,Z1103⟩,⟨(R u57 Z2093 57),(R Z7227 u75 75),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z2885⟩,⟨⟨(R Z598 u92 92),Z4792,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u121 Z1280 121),(R (R Z5786 u60 60) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2293 u100 100) u124 124),Z7469,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3375⟩,⟨⟨Z788,(R (R Z5049 u60 60) u124 124),Z788,Z788⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6858,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u121 Z2535 121),Z7728,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3633⟩⟩,⟨⟨⟨Z289,Z3880,Z289,Z289⟩,⟨Z983,Z5378,Z983,Z983⟩,⟨(R (R Z1976 u110 110) u118 118),Z7066,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2738⟩,⟨⟨Z462,(R (R (R Z4506 u60 60) u100 100) u124 124),Z462,Z462⟩,⟨(R u7 Z1145 7),Z5578,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2164,(R Z7265 u75 75),Z2164,Z2164⟩,(R Z2927 u118 118)⟩,⟨⟨(R Z647 u69 69),Z4869,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1358,Z5829,Z1358,Z1358⟩,⟨Z2401,Z7538,Z2401,Z2401⟩,Z3428⟩,⟨⟨(R u65 Z840 65),(R Z5132 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,(R Z6884 u75 75),Z1773,Z1773⟩,⟨Z2590,Z7799,Z2590,Z2590⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3739,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z897,(R Z5223 u100 100),Z897,Z897⟩,⟨Z1827,(R Z6916 u75 75),Z1827,Z1827⟩,⟨Z2645,Z7836,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z327 71),Z4014,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1020 u92 92),(R (R Z5406 u60 60) u124 124),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u71 Z2022 71),Z7121,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u62 (R u54 Z2792 54) 62)⟩,⟨⟨Z515,Z4678,Z515,Z515⟩,⟨Z1198,(R (R Z5715 u60 60) u124 124),Z1198,Z1198⟩,⟨Z2223,Z7368,Z2223,Z2223⟩,(R u57 Z3034 57)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4964 u60 60) u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6733,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2449,Z7628,Z2449,Z2449⟩,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3787,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z942,(R (R Z5296 u60 60) u124 124),Z942,Z942⟩,⟨Z1879,Z6978,Z1879,Z1879⟩,Z2666⟩,⟨⟨(R u7 Z343 7),(R (R Z4114 u60 60) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1067,(R (R Z5471 u60 60) u124 124),Z1067,Z1067⟩,⟨Z2071,Z7168,Z2071,Z2071⟩,Z2863⟩,⟨⟨(R u28 Z563 28),Z4748,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1234 u96 96),Z5768,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2253,Z7443,Z2253,Z2253⟩,Z3323⟩,⟨⟨(R u71 Z745 71),(R (R Z5027 u60 60) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1590,Z6807,Z1590,Z1590⟩,⟨Z2487,Z7701,Z2487,Z2487⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z3830,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨Z971,Z5336,Z971,Z971⟩,⟨Z1928,Z7029,Z1928,Z1928⟩,Z2699⟩,⟨⟨Z410,(R Z4322 u100 100),Z410,Z410⟩,⟨(R Z1123 u94 94),Z5546,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2119 121),(R Z7241 u75 75),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u54 Z2894 54)⟩,⟨⟨Z625,(R (R Z4811 u60 60) u124 124),Z625,Z625⟩,⟨(R u28 Z1291 28),Z5796,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7479,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3384⟩,⟨⟨Z799,(R Z5061 u100 100),Z799,Z799⟩,⟨Z1723,Z6864,Z1723,Z1723⟩,⟨(R u121 Z2548 121),Z7777,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3647⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3884,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u28 Z987 28),Z5383,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1986 7),Z7071,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2761⟩,⟨⟨Z472,Z4563,Z472,Z472⟩,⟨(R u71 Z1158 71),(R (R (R Z5661 u60 60) u100 100) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7271 u75 75),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u57 Z2945 57)⟩,⟨⟨Z652,Z4883,Z652,Z652⟩,⟨(R Z1389 u92 92),Z5838,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2408,Z7557,Z2408,Z2408⟩,Z3445⟩,⟨⟨(R u65 Z849 65),(R (R Z5146 u60 60) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1789,Z6888,Z1789,Z1789⟩,⟨(R (R Z2608 u118 118) u122 122),Z7808,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3757,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z905,(R Z5248 u100 100),Z905,Z905⟩,⟨Z1831,Z6931,Z1831,Z1831⟩,⟨Z2651,Z7845,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4042 u60 60) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1032,(R (R Z5413 u60 60) u124 124),Z1032,Z1032⟩,⟨Z2041,Z7127,Z2041,Z2041⟩,(R u63 Z2830 63)⟩,⟨⟨Z546,(R (R Z4702 u60 60) u124 124),Z546,Z546⟩,⟨Z1209,Z5739,Z1209,Z1209⟩,⟨(R Z2237 u75 75),Z7407,(R Z2237 u75 75),(R Z2237 u75 75)⟩,(R (R Z3069 u124 124) u127 127)⟩,⟨⟨(R u7 Z710 7),(R (R Z4977 u60 60) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1487,(R Z6756 u75 75),Z1487,Z1487⟩,⟨(R Z2453 u127 127),Z7636,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3517⟩⟩,⟨⟨⟨Z156,Z3795,Z156,Z156⟩,⟨Z948,(R (R Z5305 u60 60) u124 124),Z948,Z948⟩,⟨Z1897,Z6985,Z1897,Z1897⟩,Z2672⟩,⟨⟨(R u71 Z363 71),Z4170,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1074 u69 69),Z5496,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z2078 u100 100),(R Z7185 u75 75),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z2874⟩,⟨⟨Z585,(R (R Z4766 u60 60) u124 124),Z585,Z585⟩,⟨(R u121 Z1265 121),Z5775,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2267 u60 60),Z7457,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3351⟩,⟨⟨Z758,Z5037,Z758,Z758⟩,⟨(R (R Z1602 u96 96) u127 127),Z6836,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2498,Z7707,Z2498,Z2498⟩,Z3595⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3839,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z975 28),(R Z5356 u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1951,(R Z7038 u75 75),Z1951,Z1951⟩,(R (R Z2717 u100 100) u124 124)⟩,⟨⟨(R u65 Z430 65),Z4407,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5556,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2131 u97 97),(R Z7247 u75 75),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z2911⟩,⟨⟨Z631,(R Z4846 u100 100),Z631,Z631⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z5805 u60 60) u124 124),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2332,Z7483,Z2332,Z2332⟩,Z3390⟩,⟨⟨(R Z807 u96 96),(R (R Z5071 u60 60) u124 124),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1735,Z6869,Z1735,Z1735⟩,⟨(R u54 Z2566 54),Z7783,(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3653⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3911,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z997,(R (R Z5388 u60 60) u124 124),Z997,Z997⟩,⟨(R u7 Z1993 7),Z7077,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z479,Z4578,Z479,Z479⟩,⟨(R u71 Z1167 71),(R Z5683 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2194,(R Z7277 u75 75),Z2194,Z2194⟩,(R u121 Z2955 121)⟩,⟨⟨Z663,(R (R Z4892 u60 60) u124 124),Z663,Z663⟩,⟨(R Z1393 u75 75),(R (R Z5848 u60 60) u124 124),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u63 Z2417 63),Z7586,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3451⟩,⟨⟨(R u65 Z856 65),(R (R Z5163 u60 60) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1813 u97 97) u100 100),Z6893,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2619,Z7812,Z2619,Z2619⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3722,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z884,(R (R Z5188 u60 60) u124 124),Z884,Z884⟩,⟨Z1820,Z6898,Z1820,Z1820⟩,⟨Z2633,Z7827,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z315 7),Z3951,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1006,Z5397,Z1006,Z1006⟩,⟨(R u71 Z2010 71),Z7088,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u62 (R u54 Z2780 54) 62)⟩,⟨⟨(R Z490 u66 66),Z4610,(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R u71 Z1175 71),(R (R (R Z5691 u60 60) u100 100) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2210,(R Z7288 u75 75),Z2210,Z2210⟩,(R u121 Z2963 121)⟩,⟨⟨Z679,Z4917,Z679,Z679⟩,⟨(R u32 (R u28 Z1406 28) 32),(R (R Z5860 u60 60) u124 124),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2429,Z7603,Z2429,Z2429⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z915 u66 66),Z5262,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1836,Z6941,Z1836,Z1836⟩,⟨Z2659,Z7851,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z336 7),Z4083,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1051,Z5428,Z1051,Z1051⟩,⟨Z2052,Z7153,Z2052,Z2052⟩,(R u63 Z2843 63)⟩,⟨⟨Z553,(R (R Z4715 u60 60) u124 124),Z553,Z553⟩,⟨Z1224,(R (R Z5748 u60 60) u124 124),Z1224,Z1224⟩,⟨Z2242,Z7433,Z2242,Z2242⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5000 u60 60) u100 100) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1499 u125 125),Z6782,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2472,Z7659,Z2472,Z2472⟩,Z3545⟩⟩,⟨⟨⟨Z164,Z3806,Z164,Z164⟩,⟨Z961,Z5320,Z961,Z961⟩,⟨(R (R Z1919 u69 69) u97 97),Z7004,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R Z2687 u60 60)⟩,⟨⟨(R u71 Z368 71),Z4274,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1082,(R (R Z5506 u60 60) u124 124),Z1082,Z1082⟩,⟨(R u57 Z2086 57),(R Z7198 u75 75),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u54 Z2879 54)⟩,⟨⟨(R (R Z595 u75 75) u92 92),(R (R Z4782 u60 60) u124 124),(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨(R u121 Z1276 121),(R (R Z5781 u60 60) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2289 u100 100) u124 124),Z7464,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3359⟩,⟨⟨(R u32 Z777 32),Z5044,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6852,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R u57 Z2509 57),Z7723,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3619⟩⟩,⟨⟨⟨Z270,Z3866,Z270,Z270⟩,⟨Z980,(R (R Z5371 u60 60) u124 124),Z980,Z980⟩,⟨(R Z1973 u118 118),Z7059,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u54 Z2723 54)⟩,⟨⟨Z453,(R Z4478 u100 100),Z453,Z453⟩,⟨(R u7 Z1139 7),Z5568,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7262 u75 75),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u128 Z2922 128)⟩,⟨⟨Z641,Z4864,Z641,Z641⟩,⟨(R u28 Z1346 28),Z5817,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7518,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3424⟩,⟨⟨(R u1 Z814 1),(R (R Z5100 u60 60) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1764 u66 66) u100 100),Z6879,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨(R u54 Z2579 54),Z7795,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3735,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z892,Z5208,Z892,Z892⟩,⟨Z1824,(R Z6909 u75 75),Z1824,Z1824⟩,⟨Z2638,Z7831,Z2638,Z2638⟩⟩,⟨⟨(R u71 Z320 71),Z3986,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1015,Z5403,Z1015,Z1015⟩,⟨(R u71 Z2018 71),Z7117,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u62 (R u54 Z2787 54) 62)⟩,⟨⟨Z500,Z4650,Z500,Z500⟩,⟨Z1194,(R (R (R Z5700 u60 60) u100 100) u124 124),Z1194,Z1194⟩,⟨Z2217,Z7332,Z2217,Z2217⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R Z699 u94 94),Z4948,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1461,Z6713,Z1461,Z1461⟩,⟨Z2438,Z7615,Z2438,Z2438⟩,Z3495⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3782,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z938,Z5277,Z938,Z938⟩,⟨Z1840,Z6955,Z1840,Z1840⟩,Z2663⟩,⟨⟨(R u7 Z340 7),Z4107,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1058,(R (R (R Z5452 u60 60) u100 100) u124 124),Z1058,Z1058⟩,⟨Z2058,Z7164,Z2058,Z2058⟩,Z2855⟩,⟨⟨(R u28 Z558 28),(R Z4739 u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1231,(R (R Z5759 u60 60) u124 124),Z1231,Z1231⟩,⟨Z2247,Z7439,Z2247,Z2247⟩,Z3318⟩,⟨⟨(R u71 Z733 71),(R (R Z5019 u60 60) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z6789,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7682,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3551⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3823,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z968,Z5333,Z968,Z968⟩,⟨Z1924,Z7018,Z1924,Z1924⟩,(R Z2692 u60 60)⟩,⟨⟨Z387,Z4299,Z387,Z387⟩,⟨Z1105,Z5542,Z1105,Z1105⟩,⟨(R u57 Z2095 57),(R Z7237 u75 75),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2888⟩,⟨⟨Z599,Z4795,Z599,Z599⟩,⟨Z1282,Z5790,Z1282,Z1282⟩,⟨(R (R Z2294 u100 100) u124 124),Z7470,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3376⟩,⟨⟨Z791,Z5051,Z791,Z791⟩,⟨(R u1 Z1663 1),Z6859,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2538 121),Z7729,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3642⟩⟩,⟨⟨⟨Z293,Z3881,Z293,Z293⟩,⟨(R u28 Z984 28),Z5379,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1977,Z7068,Z1977,Z1977⟩,(R Z2745 u61 61)⟩,⟨⟨Z467,(R (R Z4545 u60 60) u124 124),Z467,Z467⟩,⟨(R u7 Z1146 7),(R (R Z5579 u60 60) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2171,(R Z7266 u75 75),Z2171,Z2171⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z649 u69 69),(R (R Z4874 u60 60) u124 124),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1378,(R (R Z5830 u60 60) u124 124),Z1378,Z1378⟩,⟨Z2402,Z7549,Z2402,Z2402⟩,Z3430⟩,⟨⟨(R u65 Z843 65),(R Z5134 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1779,Z6885,Z1779,Z1779⟩,⟨Z2596,Z7800,Z2596,Z2596⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z899,Z5230,Z899,Z899⟩,⟨Z1828,Z6923,Z1828,Z1828⟩,⟨Z2646,Z7837,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z328 71),Z4018,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1021 u92 92),Z5409,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u71 Z2023 71),Z7123,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2825⟩,⟨⟨Z517,Z4682,Z517,Z517⟩,⟨(R u32 Z1200 32),(R (R Z5723 u60 60) u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2226,Z7373,Z2226,Z2226⟩,(R u121 Z3058 121)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4972,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6744,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2450 u127 127),Z7629,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3789,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,Z5299,Z943,Z943⟩,⟨Z1885,Z6981,Z1885,Z1885⟩,Z2667⟩,⟨⟨(R u7 Z344 7),(R (R Z4115 u60 60) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1070 u69 69),(R (R Z5479 u60 60) u124 124),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2072,Z7169,Z2072,Z2072⟩,Z2864⟩,⟨⟨(R u28 Z565 28),(R (R Z4749 u60 60) u124 124),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1235,Z5769,Z1235,Z1235⟩,⟨Z2255,Z7453,Z2255,Z2255⟩,Z3326⟩,⟨⟨(R u71 Z746 71),Z5030,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1591,Z6809,Z1591,Z1591⟩,⟨(R u128 Z2488 128),Z7702,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3833,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z972 28),Z5337,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1931,Z7030,Z1931,Z1931⟩,Z2705⟩,⟨⟨(R u65 Z418 65),Z4330,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5547,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2121 121),(R Z7243 u75 75),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z2897⟩,⟨⟨Z626,(R (R Z4824 u60 60) u124 124),Z626,Z626⟩,⟨(R u28 Z1302 28),(R (R Z5800 u60 60) u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7480,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3385⟩,⟨⟨Z802,Z5064,Z802,Z802⟩,⟨Z1724,Z6865,Z1724,Z1724⟩,⟨(R u121 Z2551 121),Z7778,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3649⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3885,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u28 Z988 28),Z5384,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1987 7),Z7073,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2764⟩,⟨⟨Z473,Z4566,Z473,Z473⟩,⟨(R u71 Z1161 71),(R (R (R Z5670 u60 60) u100 100) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7273 u75 75),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u57 Z2946 57)⟩,⟨⟨Z653,Z4885,Z653,Z653⟩,⟨(R (R Z1390 u75 75) u92 92),(R (R Z5841 u60 60) u124 124),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R u63 Z2411 63),Z7558,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3446⟩,⟨⟨(R u65 Z851 65),Z5153,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,Z6889,Z1790,Z1790⟩,⟨(R (R Z2611 u118 118) u122 122),Z7809,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z3758,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨Z908,(R Z5249 u100 100),Z908,Z908⟩,⟨Z1832,Z6935,Z1832,Z1832⟩,⟨Z2652,Z7846,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z332 71),Z4058,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1044,(R (R Z5415 u60 60) u124 124),Z1044,Z1044⟩,⟨Z2042,Z7140,Z2042,Z2042⟩,(R u63 Z2836 63)⟩,⟨⟨Z547,(R (R Z4703 u60 60) u124 124),Z547,Z547⟩,⟨Z1212,Z5740,Z1212,Z1212⟩,⟨(R Z2238 u75 75),Z7408,(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u7 Z713 7),(R Z4994 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6757 u75 75),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2454,Z7638,Z2454,Z2454⟩,Z3519⟩⟩,⟨⟨⟨Z160,Z3799,Z160,Z160⟩,⟨Z950,Z5307,Z950,Z950⟩,⟨Z1899,Z6987,Z1899,Z1899⟩,Z2673⟩,⟨⟨(R u71 Z364 71),(R (R Z4182 u60 60) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1075 u69 69),(R (R Z5497 u60 60) u124 124),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R Z2079 u100 100),(R Z7191 u75 75),(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R Z2875 u127 127)⟩,⟨⟨Z587,Z4768,Z587,Z587⟩,⟨(R u121 Z1268 121),Z5776,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2269,Z7458,Z2269,Z2269⟩,Z3352⟩,⟨⟨(R u32 Z761 32),Z5038,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R (R Z1603 u96 96) u127 127),Z6837,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u128 Z2499 128),Z7708,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3596⟩⟩,⟨⟨⟨Z247,Z3840,Z247,Z247⟩,⟨Z976,(R Z5359 u100 100),Z976,Z976⟩,⟨Z1954,(R Z7042 u75 75),Z1954,Z1954⟩,(R (R Z2718 u100 100) u124 124)⟩,⟨⟨(R u65 Z431 65),Z4411,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1129,(R (R Z5557 u60 60) u124 124),Z1129,Z1129⟩,⟨Z2136,(R Z7257 u75 75),Z2136,Z2136⟩,(R u128 Z2912 128)⟩,⟨⟨Z632,(R (R (R Z4847 u60 60) u100 100) u124 124),Z632,Z632⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5808,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2334,Z7484,Z2334,Z2334⟩,Z3410⟩,⟨⟨(R Z808 u96 96),(R Z5076 u100 100),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1755,Z6874,Z1755,Z1755⟩,⟨(R u54 Z2567 54),Z7784,(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3654⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z3927 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z999,Z5390,Z999,Z999⟩,⟨(R u7 Z1995 7),Z7078,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z482,Z4579,Z482,Z482⟩,⟨(R u71 Z1169 71),(R (R (R Z5685 u60 60) u100 100) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2196,(R Z7278 u75 75),Z2196,Z2196⟩,(R u121 Z2956 121)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4896 u60 60) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R (R Z5850 u60 60) u124 124),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u63 Z2418 63),Z7597,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3452⟩,⟨⟨Z859,(R (R Z5170 u60 60) u124 124),Z859,Z859⟩,⟨(R (R Z1814 u97 97) u100 100),Z6894,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2620,Z7813,Z2620,Z2620⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3729,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z885,(R (R Z5190 u60 60) u124 124),Z885,Z885⟩,⟨Z1821,Z6899,Z1821,Z1821⟩,⟨Z2634,Z7828,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z316 7),Z3959,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1008,Z5398,Z1008,Z1008⟩,⟨(R u71 Z2012 71),Z7092,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u62 (R u54 Z2781 54) 62)⟩,⟨⟨(R Z491 u66 66),(R (R Z4614 u60 60) u124 124),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨Z1177,(R Z5693 u100 100),Z1177,Z1177⟩,⟨Z2212,(R Z7292 u75 75),Z2212,Z2212⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z680,(R (R Z4919 u60 60) u124 124),Z680,Z680⟩,⟨(R u32 (R u28 Z1411 28) 32),(R (R Z5864 u60 60) u124 124),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2431,Z7604,Z2431,Z2431⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z916 u66 66),Z5265,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1837,Z6942,Z1837,Z1837⟩,⟨Z2660,Z7852,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z337 7),Z4093,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1053,(R (R Z5429 u60 60) u124 124),Z1053,Z1053⟩,⟨Z2053,Z7155,Z2053,Z2053⟩,Z2848⟩,⟨⟨(R u28 Z554 28),(R (R Z4722 u60 60) u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1227,(R (R Z5750 u60 60) u124 124),Z1227,Z1227⟩,⟨Z2243,Z7435,Z2243,Z2243⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨(R u7 Z722 7),(R (R Z5010 u60 60) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1553,Z6785,Z1553,Z1553⟩,⟨(R (R Z2475 u46 46) u64 64),Z7668,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3546⟩⟩,⟨⟨⟨Z165,Z3808,Z165,Z165⟩,⟨Z964,Z5321,Z964,Z964⟩,⟨(R (R Z1920 u69 69) u97 97),Z7005,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2689⟩,⟨⟨(R u71 Z369 71),Z4287,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u54 Z1083 54),(R Z5522 u100 100),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u57 Z2089 57),(R Z7200 u75 75),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u54 Z2882 54)⟩,⟨⟨(R (R Z596 u75 75) u92 92),(R Z4787 u100 100),(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨(R u121 Z1277 121),Z5783,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2291 u124 124),Z7465,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3372⟩,⟨⟨Z780,(R (R Z5045 u60 60) u124 124),Z780,Z780⟩,⟨(R u32 Z1614 32),Z6854,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 Z2512 57),Z7726,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3620⟩⟩,⟨⟨⟨Z287,Z3868,Z287,Z287⟩,⟨(R u28 Z981 28),Z5376,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7061,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2731⟩,⟨⟨Z456,(R Z4486 u100 100),Z456,Z456⟩,⟨(R u7 Z1141 7),(R (R Z5570 u60 60) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7263 u75 75),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z2923⟩,⟨⟨Z644,(R (R Z4866 u60 60) u124 124),Z644,Z644⟩,⟨(R u28 Z1347 28),(R (R Z5821 u60 60) u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7519,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3425⟩,⟨⟨(R u1 Z817 1),Z5108,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,Z6880,Z1765,Z1765⟩,⟨(R Z2584 u58 58),Z7796,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3737,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z894,(R Z5210 u100 100),Z894,Z894⟩,⟨Z1825,(R Z6911 u75 75),Z1825,Z1825⟩,⟨Z2642,Z7832,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z321 71),(R Z4002 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1017 u92 92),Z5404,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u71 Z2019 71),Z7119,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 (R u54 Z2789 54) 62)⟩,⟨⟨Z503,Z4658,Z503,Z503⟩,⟨Z1195,(R (R (R Z5703 u60 60) u100 100) u124 124),Z1195,Z1195⟩,⟨Z2220,Z7366,Z2220,Z2220⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4950 u60 60) u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6727,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2440,Z7618,Z2440,Z2440⟩,Z3498⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3784,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z940,(R (R Z5283 u60 60) u124 124),Z940,Z940⟩,⟨Z1842,Z6956,Z1842,Z1842⟩,Z2664⟩,⟨⟨(R u7 Z341 7),Z4110,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1060,(R (R Z5462 u60 60) u124 124),Z1060,Z1060⟩,⟨Z2059,Z7166,Z2059,Z2059⟩,Z2857⟩,⟨⟨(R u28 Z560 28),Z4745,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1232 u96 96),Z5762,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2249,Z7440,Z2249,Z2249⟩,Z3321⟩,⟨⟨(R u71 Z739 71),Z5023,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u63 (R u32 Z1562 32) 63),Z6790,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,⟨Z2485,Z7684,Z2485,Z2485⟩,Z3564⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3824,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z969,Z5334,Z969,Z969⟩,⟨Z1925,Z7019,Z1925,Z1925⟩,Z2693⟩,⟨⟨(R u1 Z389 1),Z4303,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1108,Z5544,Z1108,Z1108⟩,⟨(R u121 Z2112 121),(R Z7239 u75 75),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u54 Z2890 54)⟩,⟨⟨Z609,(R (R Z4797 u60 60) u124 124),Z609,Z609⟩,⟨Z1288,Z5792,Z1288,Z1288⟩,⟨Z2295,Z7471,Z2295,Z2295⟩,Z3378⟩,⟨⟨Z795,(R (R Z5052 u60 60) u124 124),Z795,Z795⟩,⟨(R u1 Z1672 1),Z6860,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),Z7769,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3882,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u28 Z985 28),(R (R Z5380 u60 60) u124 124),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1981 7),Z7069,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2757⟩,⟨⟨Z469,(R (R Z4547 u60 60) u124 124),Z469,Z469⟩,⟨(R u7 Z1148 7),(R (R Z5582 u60 60) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2177,(R Z7267 u75 75),Z2177,Z2177⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z650 u69 69),Z4876,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1385,(R (R Z5833 u60 60) u124 124),Z1385,Z1385⟩,⟨(R u63 Z2404 63),Z7551,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3441⟩,⟨⟨(R u65 Z845 65),(R Z5135 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,Z6886,Z1787,Z1787⟩,⟨Z2602,Z7801,Z2602,Z2602⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3754,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z901,Z5231,Z901,Z901⟩,⟨Z1829,Z6925,Z1829,Z1829⟩,⟨Z2647,Z7843,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z329 71),Z4022,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1022 u92 92),(R (R Z5410 u60 60) u124 124),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2024,Z7124,Z2024,Z2024⟩,Z2826⟩,⟨⟨Z518,(R (R Z4686 u60 60) u124 124),Z518,Z518⟩,⟨Z1201,(R (R Z5730 u60 60) u124 124),Z1201,Z1201⟩,⟨Z2232,Z7392,Z2232,Z2232⟩,(R u121 Z3059 121)⟩,⟨⟨Z705,Z4973,Z705,Z705⟩,⟨Z1484,(R Z6749 u75 75),Z1484,Z1484⟩,⟨(R Z2451 u127 127),Z7630,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3793,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z945,Z5300,Z945,Z945⟩,⟨Z1893,Z6983,Z1893,Z1893⟩,Z2669⟩,⟨⟨(R u71 Z361 71),Z4126,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1072 u69 69),(R (R Z5486 u60 60) u124 124),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2076,Z7171,Z2076,Z2076⟩,(R Z2872 u127 127)⟩,⟨⟨(R u28 Z566 28),Z4754,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u57 Z1242 57),Z5770,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2257,Z7454,Z2257,Z2257⟩,Z3328⟩,⟨⟨(R u71 Z751 71),(R (R Z5034 u60 60) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1600 u96 96),Z6816,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2489,Z7703,Z2489,Z2489⟩,Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3835,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z973,(R (R Z5338 u60 60) u124 124),Z973,Z973⟩,⟨(R u54 Z1936 54),Z7031,(R u54 Z1936 54),(R u54 Z1936 54)⟩,(R (R Z2713 u100 100) u124 124)⟩,⟨⟨(R u65 Z421 65),(R (R Z4362 u60 60) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5548,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2125 121),(R Z7244 u75 75),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u128 Z2909 128)⟩,⟨⟨Z628,(R Z4840 u100 100),Z628,Z628⟩,⟨(R (R Z1313 u30 30) u58 58),Z5802,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7481,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3386⟩,⟨⟨(R Z805 u96 96),Z5066,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1726,Z6866,Z1726,Z1726⟩,⟨(R Z2556 u97 97),Z7780,(R Z2556 u97 97),(R Z2556 u97 97)⟩,Z3651⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3886,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z989,Z5386,Z989,Z989⟩,⟨(R u7 Z1990 7),Z7074,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨Z476,Z4574,Z476,Z476⟩,⟨(R u71 Z1163 71),(R Z5674 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z7274 u75 75),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R u57 Z2947 57)⟩,⟨⟨Z654,Z4886,Z654,Z654⟩,⟨(R (R Z1391 u75 75) u92 92),Z5844,(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R u63 Z2413 63),Z7561,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3447⟩,⟨⟨(R u65 Z853 65),(R (R Z5155 u60 60) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,Z6890,Z1791,Z1791⟩,⟨(R (R Z2612 u118 118) u122 122),Z7810,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3759,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z911 u66 66),(R Z5250 u100 100),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1833,Z6937,Z1833,Z1833⟩,⟨Z2655,Z7847,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4059,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1046,Z5423,Z1046,Z1046⟩,⟨Z2044,Z7143,Z2044,Z2044⟩,Z2838⟩,⟨⟨(R u28 Z549 28),Z4710,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1215,(R (R Z5741 u60 60) u124 124),Z1215,Z1215⟩,⟨(R Z2239 u75 75),Z7414,(R Z2239 u75 75),(R Z2239 u75 75)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z714 7),(R Z4996 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6759 u75 75),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2459,Z7639,Z2459,Z2459⟩,Z3521⟩⟩,⟨⟨⟨Z161,Z3800,Z161,Z161⟩,⟨Z952,(R (R Z5308 u60 60) u124 124),Z952,Z952⟩,⟨Z1900,Z6988,Z1900,Z1900⟩,Z2676⟩,⟨⟨(R u71 Z365 71),(R (R Z4246 u60 60) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1076,Z5500,Z1076,Z1076⟩,⟨(R Z2081 u100 100),(R Z7194 u75 75),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R Z2876 u127 127)⟩,⟨⟨Z590,Z4774,Z590,Z590⟩,⟨(R u121 Z1270 121),(R (R Z5777 u60 60) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2272,Z7459,Z2272,Z2272⟩,Z3353⟩,⟨⟨(R u32 Z770 32),(R (R Z5040 u60 60) u124 124),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R (R Z1604 u96 96) u127 127),Z6848,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u128 Z2500 128),Z7713,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3613⟩⟩,⟨⟨⟨Z267,Z3841,Z267,Z267⟩,⟨Z977,(R Z5360 u100 100),Z977,Z977⟩,⟨Z1957,(R Z7045 u75 75),Z1957,Z1957⟩,Z2719⟩,⟨⟨(R Z436 u75 75),(R (R Z4414 u60 60) u124 124),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u7 Z1132 7),(R (R Z5564 u60 60) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2145,(R Z7258 u75 75),Z2145,Z2145⟩,(R u128 Z2913 128)⟩,⟨⟨Z635,Z4852,Z635,Z635⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5809 u60 60) u124 124),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2336,Z7485,Z2336,Z2336⟩,Z3412⟩,⟨⟨(R Z809 u96 96),Z5083,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),Z6875,(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩,⟨(R u54 Z2572 54),Z7787,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3656⟩⟩,⟨⟨⟨(R u7 Z309 7),Z3935,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1000,Z5391,Z1000,Z1000⟩,⟨(R u7 Z1996 7),Z7079,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z2771 u125 125)⟩,⟨⟨Z485,(R (R Z4582 u60 60) u124 124),Z485,Z485⟩,⟨(R u71 Z1171 71),(R Z5687 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2198,(R Z7285 u75 75),Z2198,Z2198⟩,(R u121 Z2957 121)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4899 u60 60) u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R (R Z5855 u60 60) u124 124),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u63 Z2420 63),Z7598,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3454⟩,⟨⟨Z864,(R (R Z5176 u60 60) u124 124),Z864,Z864⟩,⟨(R (R Z1815 u97 97) u100 100),Z6895,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2623,Z7823,Z2623,Z2623⟩,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39394 ok39394)
