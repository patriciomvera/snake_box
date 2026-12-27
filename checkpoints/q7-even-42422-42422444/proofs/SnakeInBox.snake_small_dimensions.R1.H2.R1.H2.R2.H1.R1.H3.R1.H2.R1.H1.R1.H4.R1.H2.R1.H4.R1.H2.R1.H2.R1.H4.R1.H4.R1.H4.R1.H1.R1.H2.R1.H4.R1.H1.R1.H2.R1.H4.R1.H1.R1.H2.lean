import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s44072 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1153058410315284696) (lf 8560181047596826542106) (lf 90117)) (node (lf 12819112095) (lf 954848888546885643) (lf 12819112095) (lf 12819112095)) (node (lf 4228341815) (lf 8264952078723155656732) (lf 4228341815) (lf 4228341815)) (node (lf 15101272279) (lf 1103500665357533196) (lf 15101272279) (lf 15101272279))) (node (node (lf 1269899) (lf 3490077) (lf 8560289140584953397286) (lf 1269899)) (node (lf 1035923583015338118) (lf 1116991671687872523) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638077639) (lf 8264979109117012951084) (lf 15638077639) (lf 15638077639)) (node (lf 15504007363) (lf 8560009900915381501960) (lf 15504007363) (lf 15504007363))) (node (node (lf 11879456905) (lf 3490133) (lf 11879456905) (lf 11879456905)) (node (lf 130303739125901) (lf 1035945571368353878) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062963875027648652) (lf 8634085131775761973300) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 131407546245347) (lf 8559964867118130970636) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 2214797335) (lf 3383707) (lf 2214797335) (lf 2214797335)) (node (lf 134152566751380) (lf 963869282075574296) (lf 134152566751380) (lf 134152566751380)) (node (lf 51133264076883) (lf 8486457149184428113996) (lf 51133264076883) (lf 51133264076883)) (node (lf 132507192107185) (lf 8781650059574266019860) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 1335431) (lf 1720439936224313406) (lf 8560181050895361425440) (lf 1335431)) (node (lf 123705863954589) (lf 810742500255236140) (lf 123705863954589) (lf 123705863954589)) (node (lf 17181425824) (lf 8264979100320919928860) (lf 17181425824) (lf 17181425824)) (node (lf 122059885199514) (lf 1103486372645683226) (lf 122059885199514) (lf 122059885199514))) (node (node (lf 112711552835717) (lf 3457325) (lf 7969903274725300846660) (lf 112711552835717)) (node (lf 303113) (lf 1035927979182309430) (lf 303113) (lf 303113)) (node (lf 972891882010476680) (lf 8486466138791496826924) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 57731273252903) (lf 8560036922513145774088) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403111059) (lf 3539297) (lf 10403111059) (lf 10403111059)) (node (lf 7449468971) (lf 1080987063388209163) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 7896125297933001785398) (lf 13893198023) (lf 13893198023)) (node (lf 925805) (lf 8560027917512914272268) (lf 925805) (lf 925805))) (node (node (lf 85231410240267290920763402) (lf 94560952975371) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135802505322663) (lf 954865381221548056) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098997070630109380) (lf 8265105231896812109908) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9445818463007429755056) (lf 6272640665065582018582) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 4630618117) (lf 3178761) (lf 8560036937906308562980) (lf 4630618117)) (node (lf 15235063971) (lf 1035922481624170540) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 8265105201110486532124) (lf 1613893) (lf 1613893)) (node (lf 14967038111) (lf 7231754255613330292744) (lf 14967038111) (lf 14967038111))) (node (node (lf 647215) (lf 3522875) (lf 8781695136252470034526) (lf 647215)) (node (lf 129204361732267) (lf 1053944574500093963) (lf 129204361732267) (lf 129204361732267)) (node (lf 129206509461699) (lf 7822239241346715402292) (lf 129206509461699) (lf 129206509461699)) (node (lf 135805726941351) (lf 8781541966586139164680) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 99516339626117) (lf 3539307) (lf 99516339626117) (lf 99516339626117)) (node (lf 11216124826914795126800) (lf 1117021359509012586) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027448525) (lf 9150548930943806783542) (lf 14027448525) (lf 14027448525)) (node (lf 7584211047) (lf 8781541968785162420236) (lf 7584211047) (lf 7584211047))) (node (node (lf 15944730714125) (lf 116557292929048) (lf 15944730714125) (lf 15944730714125)) (node (lf 991285) (lf 1053958868151468056) (lf 991285) (lf 991285)) (node (lf 119311441748167) (lf 8634085150467459645526) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859763) (lf 8560145016600784257046) (lf 1859763) (lf 1859763)))) (node (node (node (lf 188423) (lf 3227925) (lf 8560081975002093977638) (lf 188423)) (node (lf 99517413499013) (lf 963869285364187188) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736550504384708614) (lf 7822230229749414133804) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 123710025179297) (lf 6493929528659879837704) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 7600842271574581133446) (lf 3342667) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 33538124898341) (lf 1008922873824018516) (lf 33538124898341) (lf 33538124898341)) (node (lf 100344827885064449117683724) (lf 8486421107193269551156) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8121098345) (lf 7231790286609372577804) (lf 8121098345) (lf 8121098345))) (node (node (lf 84023517546404981246148614) (lf 3375481) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550840499) (lf 1116978477548142616) (lf 12550840499) (lf 12550840499)) (node (lf 8855446076609906966672) (lf 8486457139288823463994) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8855513644349823500462) (lf 6272613642368306118676) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 87971467575436) (lf 131948911722507) (lf 87971467575436) (lf 87971467575436)) (node (lf 105015911276715) (lf 1117021358502264856) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777753) (lf 9150666053121420951658) (lf 1777753) (lf 1777753)) (node (lf 7986667575) (lf 6051252716781923729434) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 286731) (lf 892989) (lf 8191291202118238208026) (lf 286731)) (node (lf 14966579355) (lf 1035913685262712860) (lf 14966579355) (lf 14966579355)) (node (lf 12819325103) (lf 9150395794262824747036) (lf 12819325103) (lf 12819325103)) (node (lf 136904298930389) (lf 1103473178103300116) (lf 136904298930389) (lf 136904298930389))) (node (node (lf 42334217707533) (lf 3244321) (lf 8191237167718802685994) (lf 42334217707533)) (node (lf 3288653861) (lf 918834388870463542) (lf 3288653861) (lf 3288653861)) (node (lf 15637995657) (lf 8265060173910305767468) (lf 15637995657) (lf 15637995657)) (node (lf 1053968771877191842) (lf 7231862342004387381256) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 14027202705) (lf 3424599) (lf 14027202705) (lf 14027202705)) (node (lf 792728653582860428) (lf 1080981567373705302) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376005711) (lf 8855473082258443518004) (lf 6376005711) (lf 6376005711)) (node (lf 131407411765419) (lf 7305604284502109274124) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5972893719) (lf 3506559) (lf 5972893719) (lf 5972893719)) (node (lf 4228309043) (lf 1080962874132037656) (lf 4228309043) (lf 4228309043)) (node (lf 51133264076869) (lf 8265105227498765598796) (lf 51133264076869) (lf 51133264076869)) (node (lf 132507057856721) (lf 6051252714582900473878) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1597579) (lf 17248952545) (lf 8781587015776552484896) (lf 1597579)) (node (lf 15100813469) (lf 837764098019508268) (lf 15100813469) (lf 15100813469)) (node (lf 4765294659) (lf 9150422815860589019164) (lf 4765294659) (lf 4765294659)) (node (lf 6241820749) (lf 1103489671985922086) (lf 6241820749) (lf 6241820749))) (node (node (lf 7527046280383705464964) (lf 3375413) (lf 7674755370644922777670) (lf 7527046280383705464964)) (node (lf 860209) (lf 1080963975187660854) (lf 860209) (lf 860209)) (node (lf 1044953874766004360) (lf 8486511174787770613804) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 108203214782563847118798918) (lf 8560054936911655288840) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14161240211) (lf 3457381) (lf 14161240211) (lf 14161240211)) (node (lf 11879702699) (lf 1117015862219309152) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 8855355989767643299894) (lf 16040714439) (lf 16040714439)) (node (lf 892973) (lf 7453250294686092181516) (lf 892973) (lf 892973))) (node (node (lf 10671595675) (lf 98959536357387) (lf 10671595675) (lf 10671595675)) (node (lf 1107989974220161190) (lf 1080966172666970136) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1098997070629994644) (lf 9150548947436481200212) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 811091) (lf 7305658333195195957270) (lf 811091) (lf 811091)))) (node (node (node (lf 10000343173) (lf 3178765) (lf 8191120070829955956772) (lf 10000343173)) (node (lf 12013887651) (lf 1116987274648551468) (lf 12013887651) (lf 12013887651)) (node (lf 13758931139) (lf 8486511165991677591580) (lf 13758931139) (lf 13758931139)) (node (lf 53332690051153) (lf 8559919828922833928200) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 1302673) (lf 3350935) (lf 1302673) (lf 1302673)) (node (lf 102816082649251) (lf 1116994971229945914) (lf 102816082649251) (lf 102816082649251)) (node (lf 1679437) (lf 8633895980591412068404) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266394278) (lf 8191327221019652587528) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 810733704834072708) (lf 3375473) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11879686289) (lf 1117024658312331376) (lf 11879686289) (lf 11879686289)) (node (lf 16174948559) (lf 9150593966940080570422) (lf 16174948559) (lf 16174948559)) (node (lf 7449960551) (lf 8560262104693537964044) (lf 7449960551) (lf 7449960551))) (node (node (lf 33537050976269) (lf 117653515730955) (lf 33537050976269) (lf 33537050976269)) (node (lf 1531963) (lf 1035945568885194776) (lf 1531963) (lf 1531963)) (node (lf 135804250415303) (lf 9150621006130030886998) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007253) (lf 8560172038198548529174) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1237127) (lf 3277079) (lf 8191210143922015158310) (lf 1237127)) (node (lf 98967120789636) (lf 1008905279020367883) (lf 98967120789636) (lf 98967120789636)) (node (lf 14430036163) (lf 8633886968994110799916) (lf 14430036163) (lf 14430036163)) (node (lf 1153045214564909264) (lf 7969669054559328321544) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 5435957261) (lf 3457357) (lf 5435957261) (lf 5435957261)) (node (lf 26941055082509) (lf 1053958870097805396) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 7896161325630509187124) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803303) (lf 7969660049559096819724) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 118209782145171) (lf 3473785) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282388643) (lf 918828887084204056) (lf 12282388643) (lf 12282388643)) (node (lf 5704933395) (lf 8855401027962940342330) (lf 5704933395) (lf 5704933395)) (node (lf 1974385) (lf 6493992585651732906004) (lf 1974385) (lf 1974385))) (node (node (lf 2214846491) (lf 136347495104523) (lf 2214846491) (lf 2214846491)) (node (lf 104466155454634) (lf 6862963500321660567580) (lf 104466155454634) (lf 104466155454634)) (node (lf 66526963769431) (lf 1103473177297993736) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781975) (lf 8781370839695903424538) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 548899) (lf 2105581) (lf 8560036935707285307424) (lf 548899)) (node (lf 1318945) (lf 1053928084040663068) (lf 1318945) (lf 1318945)) (node (lf 105015911309471) (lf 7896026204447548293148) (lf 105015911309471) (lf 105015911309471)) (node (lf 14967005387) (lf 1103490770289606676) (lf 14967005387) (lf 14967005387))) (node (node (lf 81000833945388945089052676) (lf 3260711) (lf 8560145030894435418160) (lf 81000833945388945089052676)) (node (lf 3288653833) (lf 963870384875814966) (lf 3288653833) (lf 3288653833)) (node (lf 15638143173) (lf 9150503889449974857772) (lf 15638143173) (lf 15638143173)) (node (lf 1603340847951921220) (lf 8781388844198808289288) (lf 1603340847951921220) (lf 1603340847951921220))) (node (node (lf 1812111379) (lf 3318163) (lf 1812111379) (lf 1812111379)) (node (lf 1062946280693858444) (lf 1117010363385823243) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731147) (lf 9150666023434607001652) (lf 7449731147) (lf 7449731147)) (node (lf 1071986469458493610) (lf 6125039685380314759180) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5972893717) (lf 98965106622475) (lf 5972893717) (lf 5972893717)) (node (lf 3691307031) (lf 954863182198259736) (lf 3691307031) (lf 3691307031)) (node (lf 12544200349672429731908) (lf 8855446073854818779212) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 141303419314353) (lf 8560009908611962896406) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 7158066364012550996100) (lf 3227907) (lf 8781695102167609573408) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 954857688331354156) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 8633995046589074866204) (lf 13356277955) (lf 13356277955)) (node (lf 6510338135) (lf 1103509465208782916) (lf 6510338135) (lf 6510338135))) (node (node (lf 253969) (lf 3506485) (lf 8560262136579375169606) (lf 253969)) (node (lf 32438613270563) (lf 1116992772206690358) (lf 32438613270563) (lf 32438613270563)) (node (lf 99740291179273090748661770) (lf 8634112148975479734316) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805726957799) (lf 8781442887394336833544) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 29139004497941) (lf 3408231) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745452199) (lf 1080990363466727526) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192783) (lf 8486457137089800208438) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906726061) (lf 8560054939110678544396) (lf 15906726061) (lf 15906726061))) (node (node (lf 10671579283) (lf 100064886702104) (lf 10671579283) (lf 10671579283)) (node (lf 9076653868811560468630) (lf 1008918473160097816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232775720983) (lf 9150593983432754987092) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023669) (lf 8781397859094644441110) (lf 2023669) (lf 2023669)))) (node (node (node (lf 11074117765) (lf 3162383) (lf 8191237164420267802660) (lf 11074117765)) (node (lf 303139) (lf 819754097556504628) (lf 303139) (lf 303139)) (node (lf 13758931077) (lf 8634112140179386712092) (lf 13758931077) (lf 13758931077)) (node (lf 53332555735073) (lf 6051198663690790535176) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 1433739) (lf 3211591) (lf 1433739) (lf 1433739)) (node (lf 8633859947400709554314) (lf 1035940071326973963) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51132458688525) (lf 7822257255745224917044) (lf 51132458688525) (lf 51132458688525)) (node (lf 9076870067985174806694) (lf 5534689831825006821388) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7822230220957683957892) (lf 3482023) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1080961229026328720) (lf 837755296490422296) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14027432081) (lf 8855491097756464660534) (lf 14027432081) (lf 14027432081)) (node (lf 132507192090831) (lf 7674521155976508391444) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 85837127663780156267462668) (lf 123154631229464) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 34638576115739) (lf 1035951066443415576) (lf 34638576115739) (lf 34638576115739)) (node (lf 122609976533143) (lf 8855473106447699329120) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147495) (lf 7674755344256643710998) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 9739988966106397196292) (lf 3244315) (lf 7453376409769309945894) (lf 9739988966106397196292)) (node (lf 6912598055) (lf 1053941275965161479) (lf 6912598055) (lf 6912598055)) (node (lf 15503909063) (lf 7822239236948668891180) (lf 15503909063) (lf 15503909063)) (node (lf 1153045214162190496) (lf 5903651732698609958920) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 3288604689) (lf 3211601) (lf 3288604689) (lf 3288604689)) (node (lf 90673421238059478307651596) (lf 1080980468130512980) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 112713566560397) (lf 8855392017465150701620) (lf 112713566560397) (lf 112713566560397)) (node (lf 136355549880550) (lf 6051207673089068548108) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 963870385950048390) (lf 3375485) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1482805) (lf 1035922479140667416) (lf 1482805) (lf 1482805)) (node (lf 14295916739) (lf 8855446063959214129210) (lf 14295916739) (lf 14295916739)) (node (lf 62129856716849) (lf 8191093040436098662420) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2080595991) (lf 810733703893778460) (lf 2080595991) (lf 2080595991)) (node (lf 855786745484361882) (lf 8486276978811053899804) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332287332377) (lf 1103463281961631756) (lf 53332287332377) (lf 53332287332377)) (node (lf 2039929) (lf 7453250302382673575962) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1204357) (lf 210014640652382) (lf 7453277327278972731424) (lf 1204357)) (node (lf 10625473221738958618640) (lf 1116978477548142603) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 17248542881) (lf 8855256896282189807644) (lf 17248542881) (lf 17248542881)) (node (lf 14899888330) (lf 1103509461987557396) (lf 14899888330) (lf 14899888330))) (node (node (lf 112710479126669) (lf 3309867) (lf 8560199074089963962416) (lf 112710479126669)) (node (lf 7046750217) (lf 1008906378532012043) (lf 7046750217) (lf 7046750217)) (node (lf 14564335753) (lf 8634031084182186917932) (lf 14564335753) (lf 14564335753)) (node (lf 1603340847951675428) (lf 7453232278088559411208) (lf 1603340847951675428) (lf 1603340847951675428))) (node (node (lf 10134659219) (lf 3440993) (lf 10134659219) (lf 10134659219)) (node (lf 4228259887) (lf 1035951068926492768) (lf 4228259887) (lf 4228259887)) (node (lf 14027448523) (lf 8633913996089433210934) (lf 14027448523) (lf 14027448523)) (node (lf 7584194667) (lf 8560009903114404757516) (lf 7584194667) (lf 7584194667))) (node (node (lf 5972893705) (lf 85770966892568) (lf 5972893705) (lf 5972893705)) (node (lf 105015642841255) (lf 1053942375476805656) (lf 105015642841255) (lf 105015642841255)) (node (lf 12544200349672429617172) (lf 9150621000632472748108) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 9445818464107210014896) (lf 6493992586751244533782) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 7305658340891777351716) (lf 2483101701)) (node (lf 3422904355) (lf 1008900880973791243) (lf 3422904355) (lf 3422904355)) (node (lf 13624729795) (lf 8486457122796149047324) (lf 13624729795) (lf 13624729795)) (node (lf 15101321375) (lf 6051162634893771505672) (lf 15101321375) (lf 15101321375))) (node (node (lf 385035) (lf 3391803) (lf 8560262142076933308496) (lf 385035)) (node (lf 90068884532267570048622602) (lf 954865384912748602) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13758980291) (lf 9150638997438796218412) (lf 13758980291) (lf 13758980291)) (node (lf 131407143526599) (lf 7453367386077380771848) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 83417800140907063963435012) (lf 3391851) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452263) (lf 1117019160754192486) (lf 16040452263) (lf 16040452263)) (node (lf 12396644407632502292496) (lf 8265105215404137693238) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1080994218401956012) (lf 7969849200743446724620) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1286173) (lf 102263909990424) (lf 1286173) (lf 1286173)) (node (lf 450585) (lf 1117004865827602456) (lf 450585) (lf 450585)) (node (lf 103367511432038939215151174) (lf 8855491114249139077204) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023651) (lf 8560081966206000955414) (lf 2023651) (lf 2023651)))) (node (node (node (lf 13221798021) (lf 3293455) (lf 7010528451209908797478) (lf 13221798021)) (node (lf 434213) (lf 918833285130780683) (lf 434213) (lf 434213)) (node (lf 1630279) (lf 9150666010240467468316) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600452128) (lf 7969660047360073564168) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 1695879) (lf 3342663) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 1080976070084001868) (lf 1417261) (lf 1417261)) (node (lf 51132727140365) (lf 8855274923874838855732) (lf 51132727140365) (lf 51132727140365)) (node (lf 860263) (lf 6124985642184786214924) (lf 860263) (lf 860263))) (node (node (lf 47832447000599) (lf 3424627) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959873587) (lf 1008892084880637976) (lf 3959873587) (lf 3959873587)) (node (lf 16175079633) (lf 8265060181606887161914) (lf 16175079633) (lf 16175079633)) (node (lf 131407411994831) (lf 6125012668180596998164) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 86322065875085) (lf 128651921014808) (lf 86322065875085) (lf 86322065875085)) (node (lf 11584834534455804051482) (lf 1053968763756265496) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9076798002144061571222) (lf 9150666047623862812768) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974935) (lf 8191327228716233981974) (lf 974935) (lf 974935)))) (node (node (node (lf 221195) (lf 3375389) (lf 7969930279830390702118) (lf 221195)) (node (lf 127005338427555) (lf 1080962875676033076) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564253893) (lf 8633895976193365557292) (lf 14564253893) (lf 14564253893)) (node (lf 811075) (lf 6051252706886319079432) (lf 811075) (lf 811075))) (node (node (lf 10805715085) (lf 3375445) (lf 10805715085) (lf 10805715085)) (node (lf 97318390292621) (lf 1008923973335646294) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062963875027697860) (lf 8634040095779488186420) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13355938164705535475786) (lf 7231799293808627335180) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 13745439023113) (lf 3473789) (lf 13745439023113) (lf 13745439023113)) (node (lf 33538661720085) (lf 819754091852234776) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134419) (lf 8855491099955487916090) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992432) (lf 7969786154746709934100) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 6375596055) (lf 819740903416971292) (lf 6375596055) (lf 6375596055)) (node (lf 4094074925) (lf 6862999529118679597084) (lf 4094074925) (lf 4094074925)) (node (lf 12691900407449987498008) (lf 1103475376589717516) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 141303956299993) (lf 7674638252865355120666) (lf 141303956299993) (lf 141303956299993)))))) (node (node (node (node (node (lf 155653) (lf 1121531563521933528) (lf 8781541976481743814682) (lf 155653)) (node (lf 14966595743) (lf 954848892238331932) (lf 14966595743) (lf 14966595743)) (node (lf 4228341791) (lf 8486313007608072929308) (lf 4228341791) (lf 4228341791)) (node (lf 136904298930391) (lf 1103503963892465676) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 1400971) (lf 3522845) (lf 8781650069469870669862) (lf 1400971)) (node (lf 1035927981061849222) (lf 1116991672963498036) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027382921) (lf 8486340038001930223660) (lf 14027382921) (lf 14027382921)) (node (lf 15504007331) (lf 6125057697579801018376) (lf 15504007331) (lf 15504007331))) (node (node (lf 14026940553) (lf 3539285) (lf 14026940553) (lf 14026940553)) (node (lf 97318390243469) (lf 1053959969609433174) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 8855446060660679245876) (lf 1695823) (lf 1695823)) (node (lf 130307900137643) (lf 6051225687487578062860) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 48930482233367) (lf 3408255) (lf 48930482233367) (lf 48930482233367)) (node (lf 1098977826827436180) (lf 1008905279020367896) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48933972369477) (lf 8634031101774372962380) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507192074449) (lf 7674539171474529533974) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1597575) (lf 17249018097) (lf 8781541979780278698016) (lf 1597575)) (node (lf 15100813471) (lf 819749693805658123) (lf 15100813471) (lf 15100813471)) (node (lf 140750240481440) (lf 8486340029205837201436) (lf 140750240481440) (lf 140750240481440)) (node (lf 6510321749) (lf 1103492969715548186) (lf 6510321749) (lf 6510321749))) (node (node (lf 112711552966797) (lf 3506477) (lf 8781560013969997512772) (lf 112711552966797)) (node (lf 860197) (lf 1053942377423388726) (lf 860197) (lf 860197)) (node (lf 1044949476048404616) (lf 8634040091381441675308) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 56631493189671) (lf 8781397851398063046664) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 12013723795) (lf 3375461) (lf 12013723795) (lf 12013723795)) (node (lf 4228243495) (lf 1080987065200279648) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 8265060179407863906358) (lf 14966972619) (lf 14966972619)) (node (lf 7584194637) (lf 7969741114352389636108) (lf 7584194637) (lf 7584194637))) (node (node (lf 10404098780955983101962) (lf 94567328481304) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 135802505322647) (lf 963872580610506776) (lf 135802505322647) (lf 135802505322647)) (node (lf 1098997070630109332) (lf 8486466160781729382484) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 974947) (lf 6494001593950499291158) (lf 974947) (lf 974947)))) (node (node (node (lf 4630683653) (lf 3227913) (lf 7231889378995314442276) (lf 4630683653)) (node (lf 11476983971) (lf 1053936877918584843) (lf 11476983971) (lf 11476983971)) (node (lf 5704884293) (lf 8486466129995403804700) (lf 5704884293) (lf 5704884293)) (node (lf 1008928926440472734) (lf 7305541231908302716936) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 81605370723245044590002182) (lf 3162431) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102815948431523) (lf 1053944576715079738) (lf 102815948431523) (lf 102815948431523)) (node (lf 15772278987) (lf 7896026217641687826484) (lf 15772278987) (lf 15772278987)) (node (lf 131407143297191) (lf 7674755336560062316552) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 117108525670533) (lf 3285391) (lf 117108525670533) (lf 117108525670533)) (node (lf 11879702701) (lf 1117021358502264843) (lf 11879702701) (lf 11879702701)) (node (lf 123709085573325) (lf 8486511180285328752694) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856897071) (lf 8781559983183671934988) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 33537051025421) (lf 116553869885451) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120606745) (lf 1080980466318344216) (lf 8120606745) (lf 8120606745)) (node (lf 119311441748119) (lf 9150593984532266614870) (lf 119311441748119) (lf 119311441748119)) (node (lf 1728691) (lf 8781505945485701529622) (lf 1728691) (lf 1728691)))) (node (node (node (lf 319495) (lf 3162391) (lf 8781442903887011250214) (lf 319495)) (node (lf 810742502000967812) (lf 963869282075574283) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12027736550504854511622) (lf 7896017206044386557996) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 141302345490641) (lf 7305586267904576503816) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1187857) (lf 3375437) (lf 1187857) (lf 1187857)) (node (lf 24741897609229) (lf 1008922871206674443) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947084) (lf 8633995059783214399540) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 925801) (lf 7305577262904345001996) (lf 925801) (lf 925801))) (node (node (lf 84023517546408279848181766) (lf 3408249) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12148170915) (lf 810742494416699416) (lf 12148170915) (lf 12148170915)) (node (lf 1728595) (lf 8634031091878768312378) (lf 1728595) (lf 1728595)) (node (lf 1080995317913600174) (lf 7969714097152671875092) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 86321998758028) (lf 131950724382744) (lf 86321998758028) (lf 86321998758028)) (node (lf 105015911276699) (lf 1117024657037197336) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287348821) (lf 1103458883646619656) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130791) (lf 6125039693076896153626) (lf 16712130791) (lf 16712130791))))) (node (node (node (node (lf 548875) (lf 761917) (lf 8560226083593100328986) (lf 548875)) (node (lf 12819095703) (lf 1035913683047514123) (lf 12819095703) (lf 12819095703)) (node (lf 12819325087) (lf 6863008536317934354460) (lf 12819325087) (lf 12819325087)) (node (lf 16711885013) (lf 1103475377126588436) (lf 16711885013) (lf 16711885013))) (node (node (lf 42333143932933) (lf 3277089) (lf 8560199070791429079082) (lf 42333143932933)) (node (lf 319525) (lf 954863185621057590) (lf 319525) (lf 319525)) (node (lf 14564335813) (lf 8486421102795223040044) (lf 14564335813) (lf 14564335813)) (node (lf 7315726405) (lf 7674584199774221926408) (lf 7315726405) (lf 7315726405))) (node (node (lf 7674638256168252833928) (lf 3490135) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1062946280693907620) (lf 1080981565829988363) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449747535) (lf 9150620987438333214772) (lf 7449747535) (lf 7449747535)) (node (lf 129207851638955) (lf 7453178237092054122508) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 2214797333) (lf 3539327) (lf 2214797333) (lf 2214797333)) (node (lf 3691405335) (lf 1116991671687872536) (lf 3691405335) (lf 3691405335)) (node (lf 51133264076821) (lf 8486466156383682871372) (lf 51133264076821) (lf 51133264076821)) (node (lf 132507057856689) (lf 6125039690877872898070) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1335443) (lf 2105585) (lf 8191327234213792120864) (lf 1335443)) (node (lf 15100813457) (lf 918828887084204043) (lf 15100813457) (lf 15100813457)) (node (lf 5033730115) (lf 7822338307344378200092) (lf 5033730115) (lf 5033730115)) (node (lf 6241820701) (lf 1103509463195516966) (lf 6241820701) (lf 6241820701))) (node (node (lf 7527046286980976582794) (lf 3391797) (lf 8781560015069509140550) (lf 7527046286980976582794)) (node (lf 7046832137) (lf 1080963973643681803) (lf 7046832137) (lf 7046832137)) (node (lf 1663051) (lf 8634085127377715462188) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798886) (lf 7453277314084833198088) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7748434236364146507923) (lf 3506533) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702695) (lf 1053968765702455398) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 9150503894947532996662) (lf 16040845519) (lf 16040845519)) (node (lf 7315497005) (lf 7674611223571009454092) (lf 7315497005) (lf 7315497005))) (node (node (lf 102814874558611) (lf 98965375057944) (lf 102814874558611) (lf 102814874558611)) (node (lf 1107989974220161174) (lf 1116994970222805016) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1761367) (lf 8486511196778003169364) (lf 1761367) (lf 1761367)) (node (lf 811059) (lf 7969741119849947774998) (lf 811059) (lf 811059)))) (node (node (node (lf 11074084997) (lf 3244301) (lf 7453277329477995986980) (lf 11074084997)) (node (lf 15235113123) (lf 1116987273641295883) (lf 15235113123) (lf 15235113123)) (node (lf 14295802051) (lf 8634085118581622439964) (lf 14295802051) (lf 14295802051)) (node (lf 53332690018385) (lf 5534689829625983565832) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1433745) (lf 3547567) (lf 1433745) (lf 1433745)) (node (lf 129204361715875) (lf 1116994970222805003) (lf 129204361715875) (lf 129204361715875)) (node (lf 44535388921925) (lf 8855256909476329340980) (lf 44535388921925) (lf 44535388921925)) (node (lf 8781695141208057757862) (lf 8560262102494514708488) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 954848892909928580) (lf 3408241) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16174686381) (lf 774704900767711256) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353743) (lf 8634112154473037873206) (lf 132506252353743) (lf 132506252353743)) (node (lf 7449960495) (lf 5903633724897170210836) (lf 7449960495) (lf 7449960495))) (node (node (lf 85837127537679366701088780) (lf 117657073008664) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 34638710399027) (lf 1053959967663112216) (lf 34638710399027) (lf 34638710399027)) (node (lf 122609976631495) (lf 8855491115348650704982) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007221) (lf 7674737329858134196246) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1368199) (lf 3293463) (lf 8560145025396877279270) (lf 1368199)) (node (lf 810742502000967812) (lf 1008905281906409524) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15503777987) (lf 9150395803058917769260) (lf 15503777987) (lf 15503777987)) (node (lf 1013431976446263456) (lf 8191029983444245594120) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 2214731785) (lf 3490125) (lf 2214731785) (lf 2214731785)) (node (lf 33538124849165) (lf 1053958868151468043) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323595) (lf 8265096207105371308084) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175145191) (lf 8191020978444014092300) (lf 16175145191) (lf 16175145191))) (node (node (lf 118209782210711) (lf 3506553) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282388627) (lf 954857684640038936) (lf 12282388627) (lf 12282388627)) (node (lf 5839151123) (lf 9150548933142830039098) (lf 5839151123) (lf 5839151123)) (node (lf 62129856946281) (lf 7305649324896429572116) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2214846487) (lf 136348770959384) (lf 2214846487) (lf 2214846487)) (node (lf 104466155454618) (lf 7527046286976412385308) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332287348761) (lf 1103486371437723656) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577781943) (lf 6272631660065350516762) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2007277) (lf 7969759139746015428640) (lf 77978150488493595035746308)) (node (lf 53328528793629) (lf 1080949681536499740) (lf 53328528793629) (lf 53328528793629)) (node (lf 860289795624386718) (lf 8264961085922410414108) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14967005339) (lf 1103496267847827476) (lf 14967005339) (lf 14967005339))) (node (node (lf 81000834017446539126980612) (lf 3309863) (lf 7674728336952530599984) (lf 81000834017446539126980612)) (node (lf 7046832167) (lf 963870381587218443) (lf 7046832167) (lf 7046832167)) (node (lf 14564237449) (lf 7896161321232462676012) (lf 14564237449) (lf 14564237449)) (node (lf 1603340847951921188) (lf 6272640657369000624136) (lf 1603340847951921188) (lf 1603340847951921188))) (node (node (lf 1812127763) (lf 3342687) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 1117010364661170262) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 7527109351664846848054) (lf 6375989319) (lf 6375989319)) (node (lf 1062978719843958954) (lf 6272613637970259607564) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 2214797321) (lf 100064886702087) (lf 2214797321) (lf 2214797321)) (node (lf 7986405399) (lf 963870381587218456) (lf 7986405399) (lf 7986405399)) (node (lf 12544200349672429731860) (lf 9150593979034708475980) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 132506789224625) (lf 8781370837496880168982) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1089541) (lf 3260675) (lf 6494001601647080685604) (lf 1089541)) (node (lf 2885984291) (lf 963864884028997643) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 9150503880653881835548) (lf 13624713411) (lf 13624713411)) (node (lf 12913153249393488019486) (lf 5460866824533992112136) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 385041) (lf 3522869) (lf 8560289158177139441734) (lf 385041)) (node (lf 58827831877675) (lf 1116992771199516683) (lf 58827831877675) (lf 58827831877675)) (node (lf 12175328513094792527882) (lf 8855473077860397006892) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407277777095) (lf 7453340364479616499720) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 46731190542357) (lf 3424615) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226795) (lf 1080990361923141643) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192781) (lf 8634031089679745056822) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177933) (lf 8781415867995595816972) (lf 16175177933) (lf 16175177933))) (node (node (lf 12550660251) (lf 102258473893895) (lf 12550660251) (lf 12550660251)) (node (lf 450613) (lf 1035940071326973976) (lf 450613) (lf 450613)) (node (lf 48934106488855) (lf 8634112170965712289876) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007267) (lf 6494019608349008805910) (lf 2007267) (lf 2007267)))) (node (node (node (lf 13221601413) (lf 3211535) (lf 7969930278730879074340) (lf 13221601413)) (node (lf 3557072931) (lf 837768490630152203) (lf 3557072931) (lf 3557072931)) (node (lf 14295801989) (lf 9150620974244193681436) (lf 14295801989) (lf 14295801989)) (node (lf 53332287299617) (lf 6124985639985762959368) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1695883) (lf 3227975) (lf 1695883) (lf 1695883)) (node (lf 8633913991695816810634) (lf 1035940073810214988) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 51132727140421) (lf 8264979113515059462196) (lf 51132727140421) (lf 51132727140421)) (node (lf 1908841) (lf 5682263784414951669772) (lf 1908841) (lf 1908841))) (node (node (lf 954862087519248516) (lf 3506545) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1466419) (lf 918820090991050776) (lf 1466419) (lf 1466419)) (node (lf 132506252353741) (lf 9150639002936354357302) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192090799) (lf 7969669061156398088212) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 85837127663781805736230924) (lf 126452897726488) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 34638576050203) (lf 1053965465221333016) (lf 34638576050203) (lf 34638576050203)) (node (lf 135804653068439) (lf 9150621011627589025888) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147479) (lf 8560199059796312801302) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 79174032212100) (lf 3277083) (lf 8191246172719034187814) (lf 79174032212100)) (node (lf 6912663591) (lf 1053941277911760948) (lf 6912663591) (lf 6912663591)) (node (lf 127008023044291) (lf 7896026213243641315372) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859683) (lf 6125012661583527231496) (lf 1859683) (lf 1859683))) (node (node (lf 5436088337) (lf 3244369) (lf 5436088337) (lf 5436088337)) (node (lf 90673421238057828838834188) (lf 1117009264881107028) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886871693) (lf 9150539922645040398388) (lf 130305886871693) (lf 130305886871693)) (node (lf 1925227) (lf 6124994649384040972300) (lf 1925227) (lf 1925227))) (node (node (lf 963870386419851398) (lf 3391869) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4094074917) (lf 1053936877918584856) (lf 4094074917) (lf 4094074917)) (node (lf 14295916691) (lf 9150593969139103825978) (lf 14295916691) (lf 14295916691)) (node (lf 62129722695761) (lf 8560027921910960783380) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 4228112411) (lf 810733698323546123) (lf 4228112411) (lf 4228112411)) (node (lf 4094124085) (lf 8633850931400998748188) (lf 4094124085) (lf 4094124085)) (node (lf 66526426865689) (lf 1103464381473275916) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121032793) (lf 7674611231267590848538) (lf 8121032793) (lf 8121032793))))) (node (node (node (node (lf 1335429) (lf 210014640652350) (lf 7674638256163890004000) (lf 1335429)) (node (lf 87046200935750735069642768) (lf 1116978478823964700) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 17248428193) (lf 9150404801462079504412) (lf 17248428193) (lf 17248428193)) (node (lf 14899888282) (lf 1103512760522489876) (lf 14899888282) (lf 14899888282))) (node (node (lf 112711552868493) (lf 3375405) (lf 8560262124484747264048) (lf 112711552868493)) (node (lf 401445) (lf 1008906381418037302) (lf 401445) (lf 401445)) (node (lf 15638077577) (lf 8855392013067104190508) (lf 15638077577) (lf 15638077577)) (node (lf 1892455) (lf 7674593206973476683784) (lf 1892455) (lf 1892455))) (node (node (lf 10403094675) (lf 3473761) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 1053965467167572064) (lf 7449485359) (lf 7449485359)) (node (lf 14027448519) (lf 8855274924974350483510) (lf 14027448519) (lf 14027448519)) (node (lf 893035) (lf 6272631652368769122316) (lf 893035) (lf 893035))) (node (node (lf 1269787) (lf 85763786211339) (lf 1269787) (lf 1269787)) (node (lf 105015642841239) (lf 1080963973643681816) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311307530389) (lf 8855491109851092566092) (lf 119311307530389) (lf 119311307530389)) (node (lf 8892402629997261095088) (lf 7010501420816051503126) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 7674593222366639472676) (lf 4630585349)) (node (lf 11208532131) (lf 1008900883859898412) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 8634031075386093895708) (lf 14161633475) (lf 14161633475)) (node (lf 123710025162959) (lf 6124949611188743929864) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 385031) (lf 3440955) (lf 8560289163674697580624) (lf 385031)) (node (lf 90068884532267569981440010) (lf 963872584167505978) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129206375243971) (lf 9150666019036560490540) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407143526567) (lf 7674728314962298044424) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 99516339626131) (lf 3441003) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040583343) (lf 1080992562489983082) (lf 16040583343) (lf 16040583343)) (node (lf 12396716465226540220432) (lf 8486466144289054965814) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1957999) (lf 8560172032700990390284) (lf 1957999) (lf 1957999))) (node (node (lf 18143888236565) (lf 112159246352408) (lf 18143888236565) (lf 18143888236565)) (node (lf 991287) (lf 963886874261880856) (lf 991287) (lf 991287)) (node (lf 103367511432038939215151126) (lf 9150639019429028773972) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023635) (lf 8781442895090918227990) (lf 2023635) (lf 2023635)))) (node (node (node (lf 7231862348606289805445) (lf 3326223) (lf 8560054953404329705510) (lf 7231862348606289805445)) (node (lf 303109) (lf 954862086109429812) (lf 303109) (lf 303109)) (node (lf 56630687883331) (lf 6715425585324827770924) (lf 56630687883331) (lf 56630687883331)) (node (lf 12986944728738332016672) (lf 5903633718300100444168) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1433759) (lf 3162443) (lf 1433759) (lf 1433759)) (node (lf 26941055131685) (lf 1117004865827602443) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132458639373) (lf 9150422829054728552500) (lf 51132458639373) (lf 51132458639373)) (node (lf 66528037642343) (lf 6272559594774731063308) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 47830836371475) (lf 3473779) (lf 47830836371475) (lf 47830836371475)) (node (lf 3959840803) (lf 1035913683047514136) (lf 3959840803) (lf 3959840803)) (node (lf 15101206673) (lf 8486421110491804434490) (lf 15101206673) (lf 15101206673)) (node (lf 131407411994799) (lf 6272586620770541846548) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 88521223348365) (lf 128649974185995) (lf 88521223348365) (lf 88521223348365)) (node (lf 11584834534455803985946) (lf 1080990361923141656) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 9076770979996205891734) (lf 8855491124144743727206) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 974903) (lf 8560262110191096102934) (lf 974903) (lf 974903)))) (node (node (node (lf 352267) (lf 3391773) (lf 8191291208715307974694) (lf 352267)) (node (lf 127005875298467) (lf 1080962874132037643) (lf 127005875298467) (lf 127005875298467)) (node (lf 15637995717) (lf 8855256905078282829868) (lf 15637995717) (lf 15637995717)) (node (lf 7181492323) (lf 6125039683181291503624) (lf 7181492323) (lf 7181492323))) (node (node (lf 11879456909) (lf 3391829) (lf 11879456909) (lf 11879456909)) (node (lf 130304007577771) (lf 1008923973604081750) (lf 130304007577771) (lf 130304007577771)) (node (lf 936861435992506508) (lf 8855401024664405458996) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13355938164705535475754) (lf 7453160222693544607756) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1677910037) (lf 3506557) (lf 1677910037) (lf 1677910037)) (node (lf 11363464594523139899412) (lf 837768490630152216) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1728707) (lf 9150639005135377612858) (lf 1728707) (lf 1728707)) (node (lf 13577312604388730732592) (lf 7969876226739257507860) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 6375858207) (lf 837755296490422283) (lf 6375858207) (lf 6375858207)) (node (lf 4094074909) (lf 7527082315773431414812) (lf 4094074909) (lf 4094074909)) (node (lf 123709622509781) (lf 1103486371706159116) (lf 123709622509781) (lf 123709622509781)) (node (lf 136905775456473) (lf 7969876230037792391194) (lf 136905775456473) (lf 136905775456473)))))) (node (node (node (node (node (lf 548869) (lf 1153058410180968664) (lf 7674755346455666966554) (lf 548869)) (node (lf 10671579287) (lf 963856091224653852) (lf 10671579287) (lf 10671579287)) (node (lf 11732412989545260630046) (lf 8633886960198017777692) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 16711885015) (lf 1103509461450686476) (lf 16711885015) (lf 16711885015))) (node (node (lf 1663115) (lf 3178785) (lf 8781695105466144456742) (lf 1663115)) (node (lf 1035927981531652230) (lf 837769590141796363) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15638143175) (lf 9150422824656682041388) (lf 15638143175) (lf 15638143175)) (node (lf 15772442819) (lf 6272631650169745866760) (lf 15772442819) (lf 15772442819))) (node (node (lf 11879587985) (lf 3359063) (lf 11879587985) (lf 11879587985)) (node (lf 130304007577765) (lf 1053959967663112203) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465227) (lf 9150593965840568942644) (lf 5436465227) (lf 5436465227)) (node (lf 131407411962059) (lf 6125012663782550487052) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1677910025) (lf 3441023) (lf 1677910025) (lf 1677910025)) (node (lf 134152566636692) (lf 1035926877187244056) (lf 134152566636692) (lf 134152566636692)) (node (lf 51132995625029) (lf 8855392030659290234956) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507192074417) (lf 8559982887014198624278) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1204363) (lf 17249018081) (lf 8781559994178788212768) (lf 1204363)) (node (lf 10805813393) (lf 819749699509993516) (lf 10805813393) (lf 10805813393)) (node (lf 17181311136) (lf 8633913981795782049820) (lf 17181311136) (lf 17181311136)) (node (lf 6510321741) (lf 1103475378200330276) (lf 6510321741) (lf 6510321741))) (node (node (lf 6346382602072256233604) (lf 3522861) (lf 8560262135479863541828) (lf 6346382602072256233604)) (node (lf 7046733833) (lf 1053942375476805643) (lf 7046733833) (lf 7046733833)) (node (lf 1044953874094915720) (lf 8855401020266358947884) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 61029808136231) (lf 6494019600652427411464) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14161207443) (lf 3391845) (lf 14161207443) (lf 14161207443)) (node (lf 7449468967) (lf 1117015861950873696) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 8486421108292781178934) (lf 16040714443) (lf 16040714443)) (node (lf 7584194605) (lf 8560036924712169029644) (lf 7584194605) (lf 7584194605))) (node (node (lf 10404224882845061103626) (lf 98959536357383) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 135801968320663) (lf 1008908577555300376) (lf 135801968320663) (lf 135801968320663)) (node (lf 9002984002601856041108) (lf 8634040113371674230868) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974931) (lf 7010510428015306260502) (lf 974931) (lf 974931)))) (node (node (node (lf 4630814725) (lf 3260681) (lf 7453250307880231714852) (lf 4630814725)) (node (lf 12013854883) (lf 1053936880133685292) (lf 12013854883) (lf 12013854883)) (node (lf 5704818693) (lf 8634040082585348653084) (lf 5704818693) (lf 5704818693)) (node (lf 1843297) (lf 7453115184498247565320) (lf 1843297) (lf 1843297))) (node (node (lf 1187979) (lf 3277119) (lf 1187979) (lf 1187979)) (node (lf 129204227498147) (lf 1080966172666970123) (lf 129204227498147) (lf 129204227498147)) (node (lf 15772246211) (lf 8264961099116549947444) (lf 15772246211) (lf 15772246211)) (node (lf 135805189808295) (lf 8560199052099731406856) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 117110136348821) (lf 3309935) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030849709) (lf 1117021359777448042) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178595533) (lf 8634085132875273601078) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584211023) (lf 8191291194421656813580) (lf 7584211023) (lf 7584211023))) (node (node (lf 18143888187405) (lf 116557561364504) (lf 18143888187405) (lf 18143888187405)) (node (lf 991257) (lf 1117009263874179096) (lf 991257) (lf 991257)) (node (lf 122610110881991) (lf 8634112172065223917654) (lf 122610110881991) (lf 122610110881991)) (node (lf 1108019663920054450) (lf 7453367393773962166294) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 581639) (lf 3211543) (lf 7305766428382346068006) (lf 581639)) (node (lf 98967590576290) (lf 963869285632622644) (lf 98967590576290) (lf 98967590576290)) (node (lf 98531217821735768159698950) (lf 8264952087519248678956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025113761) (lf 7453160220494521352200) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1140957193) (lf 3391821) (lf 1140957193) (lf 1140957193)) (node (lf 33538124898317) (lf 1035944471588290644) (lf 33538124898317) (lf 33538124898317)) (node (lf 100344827939107644646129676) (lf 8855355988668131672116) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 991337) (lf 7453151215494289850380) (lf 991337) (lf 991337))) (node (node (lf 84023517546408279781031942) (lf 3424633) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170899) (lf 819749693805658136) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 8855392020763685584954) (lf 5839167571) (lf 5839167571)) (node (lf 1080995317645164718) (lf 6125057704176870785044) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 87971467526284) (lf 136347495104519) (lf 87971467526284) (lf 87971467526284)) (node (lf 105015911211163) (lf 6641602571436743295004) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426882133) (lf 1103463281693196296) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130775) (lf 6272613645666841002010) (lf 16712130775) (lf 16712130775))))) (node (node (node (node (lf 286739) (lf 208914457788476) (lf 8560262112390119358490) (lf 286739)) (node (lf 14966579351) (lf 1053928083772227612) (lf 14966579351) (lf 14966579351)) (node (lf 12819292335) (lf 7527091322972686172188) (lf 12819292335) (lf 12819292335)) (node (lf 16711950553) (lf 1103486372243030036) (lf 16711950553) (lf 16711950553))) (node (node (lf 42334217805837) (lf 3211559) (lf 8191291210914331230250) (lf 42334217805837)) (node (lf 2617548809) (lf 954863182198259723) (lf 2617548809) (lf 2617548809)) (node (lf 15638077637) (lf 8633995055385167888428) (lf 15638077637) (lf 15638077637)) (node (lf 7046996005) (lf 8191093033839028895752) (lf 7046996005) (lf 7046996005))) (node (node (lf 1204243) (lf 3342681) (lf 1204243) (lf 1204243)) (node (lf 1062946280693907596) (lf 1080981567642140758) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5302214727) (lf 8855491096656953032756) (lf 5302214727) (lf 5302214727)) (node (lf 1071986469458690250) (lf 8781343810401557757964) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1677893641) (lf 9059893259) (lf 1677893641) (lf 1677893641)) (node (lf 4228309031) (lf 837769590141796376) (lf 4228309031) (lf 4228309031)) (node (lf 48933972254741) (lf 8486511192379956658252) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057660081) (lf 7969714098252183502870) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1597587) (lf 2105569) (lf 8560262115688654241824) (lf 1597587)) (node (lf 1008894837821505680) (lf 954857688062918700) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5033746499) (lf 8265060165114212745244) (lf 5033746499) (lf 5033746499)) (node (lf 6241755165) (lf 1103509463866605616) (lf 6241755165) (lf 6241755165))) (node (node (lf 7527046286980775231620) (lf 3424565) (lf 8191291226307494019142) (lf 7527046286980775231620)) (node (lf 860169) (lf 1080963975456096310) (lf 860169) (lf 860169)) (node (lf 58829174317131) (lf 8855446056262632734764) (lf 58829174317131) (lf 58829174317131)) (node (lf 131407277777123) (lf 7969786148149640167432) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1220629) (lf 3539301) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 1053968763756265483) (lf 12819243183) (lf 12819243183)) (node (lf 8781650092566125297862) (lf 7896161326730020814902) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177963) (lf 7969759128750899150860) (lf 16175177963) (lf 16175177963))) (node (node (lf 10537361555) (lf 100064618266648) (lf 10537361555) (lf 10537361555)) (node (lf 1107986125593821334) (lf 954875276826345496) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 48934106587207) (lf 8634085149367948017748) (lf 48934106587207) (lf 48934106587207)) (node (lf 679987) (lf 8191102048734865047574) (lf 679987) (lf 679987)))) (node (node (node (lf 13221568645) (lf 3260685) (lf 7674638258362913259556) (lf 13221568645)) (node (lf 8338730055520019054755) (lf 1116987274916986924) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289283) (lf 8855446047466539712540) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690018337) (lf 5682263782215928414216) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1695889) (lf 3227973) (lf 1695889) (lf 1695889)) (node (lf 129205167022243) (lf 1116994971498381370) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388921869) (lf 9150404814656219037748) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076843046387410583718) (lf 8560289124092278980616) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 954862087519248530) (lf 3441009) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 132503030833297) (lf 810733698323546136) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101206733) (lf 8855473083357955145782) (lf 15101206733) (lf 15101206733)) (node (lf 110620845065368920025317422) (lf 6051207677487115059220) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 85837127663781805736280084) (lf 123154362794008) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 34638710399019) (lf 1080981565829988376) (lf 34638710399019) (lf 34638710399019)) (node (lf 122609976631447) (lf 9150639020528540401750) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023543) (lf 8191246163922941165590) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1630343) (lf 3326231) (lf 8781505954281794551846) (lf 1630343)) (node (lf 98967590576260) (lf 1035926879402246196) (lf 98967590576260) (lf 98967590576260)) (node (lf 14430101703) (lf 6863008545114027376684) (lf 14430101703) (lf 14430101703)) (node (lf 1153045214564909216) (lf 8559964864919107715080) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 3288473609) (lf 3539277) (lf 3288473609) (lf 3288473609)) (node (lf 90673421238059478307651620) (lf 1053958870366240852) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724082829) (lf 8486457135990288580660) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712016103) (lf 8559955859918876213260) (lf 16712016103) (lf 16712016103))) (node (node (lf 819742003734659206) (lf 3187075) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12550824099) (lf 963864884028997656) (lf 12550824099) (lf 12550824099)) (node (lf 14430150867) (lf 8486511182484352008250) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946257) (lf 7674584206371291693076) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 4228128799) (lf 774704900767711243) (lf 4228128799) (lf 4228128799)) (node (lf 104466155389082) (lf 7822194192156302082076) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526426882073) (lf 1103500665089097736) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577650871) (lf 8560036932408750424090) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1106053) (lf 17181868268) (lf 8191120068630932701216) (lf 1106053)) (node (lf 53328528777241) (lf 1080949679992307723) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819243169) (lf 8486322014807327686684) (lf 12819243169) (lf 12819243169)) (node (lf 14966939803) (lf 1103500665894404116) (lf 14966939803) (lf 14966939803))) (node (node (lf 112709673787525) (lf 3195179) (lf 8560181059691454447664) (lf 112709673787525)) (node (lf 319497) (lf 963870385144250422) (lf 319497) (lf 319497)) (node (lf 15637979273) (lf 8265096202707324796972) (lf 15637979273) (lf 15637979273)) (node (lf 1603338648525766692) (lf 6494001586253917896712) (lf 1603338648525766692) (lf 1603338648525766692))) (node (node (lf 3422740499) (lf 3375457) (lf 3422740499) (lf 3422740499)) (node (lf 3288719403) (lf 1035951068658057312) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 7822257256844736544822) (lf 7449731143) (lf 7449731143)) (node (lf 1071985919098699946) (lf 6493974566855176880140) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 48930482233353) (lf 126452897726475) (lf 48930482233353) (lf 48930482233353)) (node (lf 30239992635415) (lf 1008906378532012056) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544182333624451366932) (lf 8634112166567665778764) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 141303419117745) (lf 6125057705276382412822) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 872488965) (lf 3293443) (lf 7010510435711887654948) (lf 872488965)) (node (lf 2886000675) (lf 963864887586111532) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 7896161312436369653788) (lf 14161584323) (lf 14161584323)) (node (lf 15101321431) (lf 5682227753418909384712) (lf 15101321431) (lf 15101321431))) (node (node (lf 647185) (lf 3309881) (lf 8781650087062056714310) (lf 647185)) (node (lf 90067113590792198824411146) (lf 1116992772475125814) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893214411) (lf 9150620983040286703660) (lf 13893214411) (lf 13893214411)) (node (lf 131407277777063) (lf 8560145008904202862600) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 46732801155093) (lf 3457383) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452267) (lf 1080990363735162982) (lf 16040452267) (lf 16040452267)) (node (lf 62127843418129) (lf 8855392018564662329398) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175177901) (lf 7674638245168773726220) (lf 16175177901) (lf 16175177901))) (node (node (lf 12550627475) (lf 102263641554968) (lf 12550627475) (lf 12550627475)) (node (lf 3691421721) (lf 1053954470104891416) (lf 3691421721) (lf 3691421721)) (node (lf 52232641470535) (lf 8855473099850629562452) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007251) (lf 7010528442413815775254) (lf 2007251) (lf 2007251)))) (node (node (node (lf 11074183301) (lf 3244303) (lf 8560262117887677497380) (lf 11074183301)) (node (lf 3557138469) (lf 837768496066019380) (lf 3557138469) (lf 3557138469)) (node (lf 117111747289221) (lf 8855491083462813499420) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944728738600517712) (lf 7305577260705321746440) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1302663) (lf 3260743) (lf 1302663) (lf 1302663)) (node (lf 8633913990596238000266) (lf 1053954470104891403) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928820162629) (lf 8486340042399976734772) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584161895) (lf 5903624713299868942348) (lf 7584161895) (lf 7584161895))) (node (node (lf 1237015) (lf 3359091) (lf 1237015) (lf 1237015)) (node (lf 3691421747) (lf 954848888546885656) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556881) (lf 9150666024534118629430) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192058063) (lf 8559964871516177481748) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 88521223397525) (lf 126450682494987) (lf 88521223397525) (lf 88521223397525)) (node (lf 32439015923739) (lf 1080987063388209176) (lf 32439015923739) (lf 32439015923739)) (node (lf 9076798002144061571270) (lf 8855491120846208843872) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147447) (lf 8191291199919214952470) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1138699) (lf 3293467) (lf 8560199068592405823526) (lf 1138699)) (node (lf 88859811120685952352403462) (lf 1053941275965161483) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466157489704943750) (lf 8264961094718503436332) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 843875) (lf 7305604282303086018568) (lf 843875) (lf 843875))) (node (node (lf 5436219409) (lf 3293521) (lf 5436219409) (lf 5436219409)) (node (lf 90673421238059478307602444) (lf 1117009263874179083) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306155323533) (lf 8265105214304626065460) (lf 130306155323533) (lf 130306155323533)) (node (lf 59930564976683) (lf 6272568601973985820684) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 7896026205551422750854) (lf 3416479) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074901) (lf 1080958476085461016) (lf 4094074901) (lf 4094074901)) (node (lf 1761491) (lf 8634112156672061128762) (lf 1761491) (lf 1761491)) (node (lf 62129454063665) (lf 7969741118750436147220) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6375596059) (lf 810733704162213916) (lf 6375596059) (lf 6375596059)) (node (lf 4094124077) (lf 9150359765465805717532) (lf 4094124077) (lf 4094124077)) (node (lf 66526963769369) (lf 1103466580496564236) (lf 66526963769369) (lf 66526963769369)) (node (lf 1693419988264484952) (lf 8191120065332397817882) (lf 1693419988264484952) (lf 1693419988264484952))))) (node (node (node (node (lf 1597573) (lf 210014640521278) (lf 8560081971703559094304) (lf 1597573)) (node (lf 10625756950164884619280) (lf 810742499986800684) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12752126112) (lf 7822257242551085383708) (lf 12752126112) (lf 12752126112)) (node (lf 14899822746) (lf 1103486372377247766) (lf 14899822746) (lf 14899822746))) (node (node (lf 95118293049477) (lf 3391789) (lf 7674737355146901635140) (lf 95118293049477)) (node (lf 3288637449) (lf 1035927978913873974) (lf 3288637449) (lf 3288637449)) (node (lf 15638143113) (lf 9150539918246993887276) (lf 15638143113) (lf 15638143113)) (node (lf 61029942616135) (lf 7969741112153366380552) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 12013707411) (lf 3490145) (lf 12013707411) (lf 12013707411)) (node (lf 3154468903) (lf 1053965465221333003) (lf 3154468903) (lf 3154468903)) (node (lf 14966989007) (lf 9150422830154240180278) (lf 14966989007) (lf 14966989007)) (node (lf 7315742797) (lf 7453223273088327909388) (lf 7315742797) (lf 7315742797))) (node (node (lf 32437673631771) (lf 85771235328024) (lf 32437673631771) (lf 32437673631771)) (node (lf 100617327796375) (lf 1116992771199516696) (lf 100617327796375) (lf 100617327796375)) (node (lf 117112149942421) (lf 9150639015030982262860) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445818464107209818288) (lf 7231862349700968775702) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 7969741127546529169444) (lf 1409392645)) (node (lf 11476967587) (lf 1035922479140667399) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 8855392004271011168284) (lf 15235375299) (lf 15235375299)) (node (lf 123710025162911) (lf 6272523563778688778248) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 385055) (lf 3473723) (lf 8781650092559614853200) (lf 385055)) (node (lf 96218878664867) (lf 1035930175722176523) (lf 96218878664867) (lf 96218878664867)) (node (lf 15772262603) (lf 6863008549512073887796) (lf 15772262603) (lf 15772262603)) (node (lf 127008828350631) (lf 7674737322161552801800) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 117108525670547) (lf 3457387) (lf 117108525670547) (lf 117108525670547)) (node (lf 1450033) (lf 1080992560946429963) (lf 1450033) (lf 1450033)) (node (lf 12396716473473078771728) (lf 8634040096878999814198) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129856929895) (lf 7674737324360576057356) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 18143888236557) (lf 112155286503435) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120623129) (lf 1008922871206674456) (lf 8120623129) (lf 8120623129)) (node (lf 103367511405016791359471638) (lf 9150666041026793046100) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023603) (lf 7969849206241004863510) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1105927) (lf 3424531) (lf 7453277330577507614758) (lf 1105927)) (node (lf 3557138469) (lf 954862082686615563) (lf 3557138469) (lf 3557138469)) (node (lf 12027664488512300269574) (lf 6862999537914772619308) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 12986944727638820388896) (lf 6051207670890045292552) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 1695903) (lf 3195211) (lf 1695903) (lf 1695903)) (node (lf 33538393350187) (lf 1117004867103031372) (lf 33538393350187) (lf 33538393350187)) (node (lf 100344827939109294114947140) (lf 7822338320538517733428) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584161895) (lf 6493920523659648335884) (lf 7584161895) (lf 7584161895))) (node (node (lf 84022336846697872777953286) (lf 3506547) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959840787) (lf 1053928081825431576) (lf 3959840787) (lf 3959840787)) (node (lf 16174948497) (lf 9150503897146556252218) (lf 16174948497) (lf 16174948497)) (node (lf 1080995317913796814) (lf 6051252713483388846100) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 720662262378037388) (lf 128652189450264) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11584825526706189451290) (lf 1117019159478976536) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 9076798002144061472918) (lf 9150639029324633423974) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798679) (lf 8560289131788860375062) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 614411) (lf 3440925) (lf 8560226090190170095654) (lf 614411)) (node (lf 127005875364007) (lf 1080962875944468532) (lf 127005875364007) (lf 127005875364007)) (node (lf 13356277897) (lf 9150404810258172526636) (lf 13356277897) (lf 13356277897)) (node (lf 6913024067) (lf 7969714090555602108424) (lf 6913024067) (lf 6913024067))) (node (node (lf 14026940557) (lf 3424597) (lf 14026940557) (lf 14026940557)) (node (lf 95119232770189) (lf 1035945571099918422) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062963875027697804) (lf 9150548929844295155764) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13355938164705535279146) (lf 7674521151578461880332) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 48929945346069) (lf 3539325) (lf 48929945346069) (lf 48929945346069)) (node (lf 99517816152213) (lf 918833285130780696) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728659) (lf 9150666026733141884986) (lf 1728659) (lf 1728659)) (node (lf 132507192107241) (lf 7674755343157132083220) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10805829787) (lf 837755301926486044) (lf 10805829787) (lf 10805829787)) (node (lf 4094009373) (lf 7822230220953321111580) (lf 4094009373) (lf 4094009373)) (node (lf 14564384981) (lf 1103490769752735756) (lf 14564384981) (lf 14564384981)) (node (lf 9445854497302812360920) (lf 7674737332057157451802) (lf 9445854497302812360920) (lf 9445854497302812360920)))))) (node (node (node (node (node (lf 155659) (lf 893021) (lf 8781559990880253329434) (lf 155659)) (node (lf 12819095707) (lf 1008892087498440732) (lf 12819095707) (lf 12819095707)) (node (lf 12819325111) (lf 8855247889082935050268) (lf 12819325111) (lf 12819325111)) (node (lf 15101272277) (lf 1103472078591655956) (lf 15101272277) (lf 15101272277))) (node (node (lf 1155085) (lf 3211553) (lf 8781505956480817807402) (lf 1155085)) (node (lf 8486322024707295297670) (lf 837769595577647158) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564253833) (lf 7822338316140471222316) (lf 14564253833) (lf 14564253833)) (node (lf 15772442787) (lf 6493992579054663139336) (lf 15772442787) (lf 15772442787))) (node (node (lf 14027071633) (lf 3408215) (lf 14027071633) (lf 14027071633)) (node (lf 130304007577741) (lf 1053959969877868630) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 8634112153373526245428) (lf 5436465223) (lf 5436465223)) (node (lf 131407411962027) (lf 6272586616372495335436) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 48929945346057) (lf 3473791) (lf 48929945346057) (lf 48929945346057)) (node (lf 1499191) (lf 1053941275965161496) (lf 1499191) (lf 1499191)) (node (lf 46734814781461) (lf 9150539935839179931724) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303419363505) (lf 8781343815899115896854) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 1335435) (lf 2105593) (lf 8560226086891635212320) (lf 1335435)) (node (lf 123705863938193) (lf 837764092583575563) (lf 123705863938193) (lf 123705863938193)) (node (lf 1597507) (lf 8855274910680699322396) (lf 1597507) (lf 1597507)) (node (lf 6510321693) (lf 1103509463061299236) (lf 6510321693) (lf 6510321693))) (node (node (lf 7526974222789667537028) (lf 3309873) (lf 8781695121958818873412) (lf 7526974222789667537028)) (node (lf 401417) (lf 1053942377691824182) (lf 401417) (lf 401417)) (node (lf 1044953874766020744) (lf 9150548925446248644652) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 65427854647335) (lf 7010528434717234380808) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 12013756563) (lf 3424613) (lf 12013756563) (lf 12013756563)) (node (lf 7449600047) (lf 1117015860944044043) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 8633995060882726027318) (lf 14966972615) (lf 14966972615)) (node (lf 893005) (lf 7231889365801174908940) (lf 893005) (lf 893005))) (node (node (lf 102815008792731) (lf 98965106622488) (lf 102815008792731) (lf 102815008792731)) (node (lf 855784546461073558) (lf 1035930175722176536) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1098995421161226388) (lf 8855401042256591503444) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 974899) (lf 7231871356900223533078) (lf 974899) (lf 974899)))) (node (node (node (lf 9463472261) (lf 3326217) (lf 7674611236765148987428) (lf 9463472261)) (node (lf 15235080355) (lf 1080958476085461003) (lf 15235080355) (lf 15235080355)) (node (lf 11953868503918561476612) (lf 9150548916650155622428) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 53332690051161) (lf 7674476113383164837896) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 1187975) (lf 3309887) (lf 1187975) (lf 1187975)) (node (lf 129205167038635) (lf 1080966174479351866) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634004080183119200394) (lf 8486322028001467220020) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9076870068535266394310) (lf 8191291192222633558024) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 117110136283269) (lf 3342703) (lf 117110136283269) (lf 117110136283269)) (node (lf 16174686383) (lf 1117024657037197323) (lf 16174686383) (lf 16174686383)) (node (lf 15101206735) (lf 8855446061760190873654) (lf 15101206735) (lf 15101206735)) (node (lf 7584210991) (lf 8560226075896518934540) (lf 7584210991) (lf 7584210991))) (node (node (lf 33537319477269) (lf 117656804573208) (lf 33537319477269) (lf 33537319477269)) (node (lf 1405189058061565976) (lf 1008923970718318616) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 122610110881943) (lf 8855473100950141190230) (lf 122610110881943) (lf 122610110881943)) (node (lf 2040053) (lf 7674728322658879438870) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1122439) (lf 3227927) (lf 7969849215037097885734) (lf 1122439)) (node (lf 94569074278532) (lf 1008905281637974068) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893165251) (lf 8486313016404165951532) (lf 13893165251) (lf 13893165251)) (node (lf 141302345375905) (lf 7674521149379438624776) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 2214731789) (lf 3440973) (lf 2214731789) (lf 2214731789)) (node (lf 33538393350181) (lf 1035944469373550603) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939109294114897932) (lf 9150503893848021368884) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8121098345) (lf 7674512144379207122956) (lf 8121098345) (lf 8121098345))) (node (node (lf 100615985488019) (lf 3449251) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550856883) (lf 837764092583575576) (lf 12550856883) (lf 12550856883)) (node (lf 5704933443) (lf 9150539925943575281722) (lf 5704933443) (lf 5704933443)) (node (lf 1076488969238724782) (lf 6272631656766815633428) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1302559) (lf 136348502523928) (lf 1302559) (lf 1302559)) (node (lf 102816351084699) (lf 6715389547731715719196) (lf 102816351084699) (lf 102816351084699)) (node (lf 48934106603545) (lf 1103464381204840456) (lf 48934106603545) (lf 48934106603545)) (node (lf 16712130743) (lf 8560009910810986151962) (lf 16712130743) (lf 16712130743))))) (node (node (node (node (lf 548883) (lf 2105589) (lf 6125057710773940551712) (lf 548883)) (node (lf 14966841503) (lf 1053928081825431563) (lf 14966841503) (lf 14966841503)) (node (lf 12819292319) (lf 7822239228152575868956) (lf 12819292319) (lf 12819292319)) (node (lf 1117015867454570708) (lf 1103489670777962516) (lf 1117015867454570708) (lf 1117015867454570708))) (node (node (lf 80999653353768227677749252) (lf 3227943) (lf 8560262121186212380714) (lf 80999653353768227677749252)) (node (lf 401447) (lf 954863185889493046) (lf 401447) (lf 401447)) (node (lf 14027366537) (lf 8855355984270085161004) (lf 14027366537) (lf 14027366537)) (node (lf 7315431461) (lf 8560027915313891016712) (lf 7315431461) (lf 7315431461))) (node (node (lf 1543675923) (lf 3277151) (lf 1543675923) (lf 1543675923)) (node (lf 1062944631225090188) (lf 1117010364392734806) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989323) (lf 9150639001836842729524) (lf 6375989323) (lf 6375989323)) (node (lf 1071986469458690218) (lf 6051252709085342334988) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 48929945329673) (lf 85770966892555) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228309015) (lf 918834384642424856) (lf 4228309015) (lf 4228309015)) (node (lf 51132995510293) (lf 8634085144969901506636) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303419314385) (lf 8191075027137100775446) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 1597603) (lf 3195139) (lf 8560289137286418513952) (lf 1597603)) (node (lf 1335331) (lf 954857684640038923) (lf 1335331) (lf 1335331)) (node (lf 6644359235) (lf 8486421093999130017820) (lf 6644359235) (lf 6644359235)) (node (lf 1826911) (lf 1103490773510832196) (lf 1826911) (lf 1826911))) (node (node (lf 139275) (lf 3473717) (lf 8560226107782356140102) (lf 139275)) (node (lf 1400875) (lf 1116992771199516679) (lf 1400875) (lf 1400875)) (node (lf 12175202411205714526218) (lf 9150593961442522431532) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 128108608643239) (lf 8560081958509419560968) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 46731190509587) (lf 3359079) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040468655) (lf 1053968765970890854) (lf 16040468655) (lf 16040468655)) (node (lf 1712209) (lf 8265096208204882935862) (lf 1712209) (lf 1712209)) (node (lf 15906726093) (lf 8191120057635816423436) (lf 15906726093) (lf 15906726093))) (node (node (lf 12550643867) (lf 100059182202891) (lf 12550643867) (lf 12550643867)) (node (lf 1107989974220062870) (lf 963882476215304216) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 52232775721031) (lf 8855446078252865290324) (lf 52232775721031) (lf 52232775721031)) (node (lf 1666396739890462770) (lf 8560036930209727168534) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 10000375941) (lf 3326221) (lf 7969786163542802956324) (lf 10000375941)) (node (lf 1351717) (lf 819754097288069172) (lf 1351717) (lf 1351717)) (node (lf 14295867589) (lf 9150593952646429409308) (lf 14295867589) (lf 14295867589)) (node (lf 53332689952801) (lf 5903624711100845686792) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1302667) (lf 3162439) (lf 1302667) (lf 1302667)) (node (lf 6862972516324592599178) (lf 1008918473160097803) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 42336231399437) (lf 7527109350565335220276) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266164902) (lf 8781695088973470040072) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 954862087049461892) (lf 3457393) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16174686353) (lf 819740897712504856) (lf 16174686353) (lf 16174686353)) (node (lf 16174948557) (lf 9150620988537844842550) (lf 16174948557) (lf 16174948557)) (node (lf 132507192090855) (lf 6124994653782087483412) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 85837127663781805736280076) (lf 123151744958475) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064422427) (lf 1117010363385823256) (lf 33539064422427) (lf 33539064422427)) (node (lf 135804653068487) (lf 8634112177562782056544) (lf 135804653068487) (lf 135804653068487)) (node (lf 991351) (lf 8560181045397803286550) (lf 991351) (lf 991351)))) (node (node (node (lf 1122313) (lf 3195163) (lf 7674728331454972461094) (lf 1122313)) (node (lf 1368103) (lf 1035926877187244043) (lf 1368103) (lf 1368103)) (node (lf 15503843527) (lf 7527091331768779194412) (lf 15503843527) (lf 15503843527)) (node (lf 1153045214564843680) (lf 8781325793804024987656) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 5435957257) (lf 3178833) (lf 5435957257) (lf 5435957257)) (node (lf 90673421184014633310388236) (lf 1080980466318344203) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130305886871749) (lf 8634031088580233429044) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712081641) (lf 8781316788803793485836) (lf 16712081641) (lf 16712081641))) (node (node (lf 963857191810515078) (lf 3219847) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12550824083) (lf 1008900880973791256) (lf 12550824083) (lf 12550824083)) (node (lf 1745107) (lf 8634085135074296856634) (lf 1745107) (lf 1745107)) (node (lf 62129856913489) (lf 7969732111551181389844) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6375612447) (lf 774704907143184412) (lf 6375612447) (lf 6375612447)) (node (lf 102816283967642) (lf 8264916049926136627228) (lf 102816283967642) (lf 102816283967642)) (node (lf 66526963769429) (lf 1103509461182251016) (lf 66526963769429) (lf 66526963769429)) (node (lf 1117028512710705334) (lf 7231889373497756303386) (lf 1117028512710705334) (lf 1117028512710705334))))) (node (node (node (node (lf 1138821) (lf 7449862207) (lf 7231916398394055458848) (lf 1138821)) (node (lf 53328528777233) (lf 1116978478555529244) (lf 53328528777233) (lf 53328528777233)) (node (lf 17248542897) (lf 8633895967397272535068) (lf 17248542897) (lf 17248542897)) (node (lf 14161633435) (lf 1103503964429336596) (lf 14161633435) (lf 14161633435))) (node (node (lf 95118293082253) (lf 3260715) (lf 7674755358550294872112) (lf 95118293082253)) (node (lf 860199) (lf 1008906381149601846) (lf 860199) (lf 860199)) (node (lf 15638143185) (lf 8486457131592242069548) (lf 15638143185) (lf 15638143185)) (node (lf 1603340847549022244) (lf 7010510420318724866056) (lf 1603340847549022244) (lf 1603340847549022244))) (node (node (lf 82814444134824463330082835) (lf 3408225) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288719399) (lf 1035951066443415563) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 8264979114614571089974) (lf 7449862223) (lf 7449862223)) (node (lf 1941613) (lf 7969714092754625363980) (lf 1941613) (lf 1941613))) (node (node (lf 5972959257) (lf 128651921014795) (lf 5972959257) (lf 5972959257)) (node (lf 34638307581975) (lf 1035927976698888216) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544200348022960848916) (lf 8855473095452583051340) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9445818464107210014928) (lf 6272631657866327261206) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 7231871364596804927524) (lf 1409359877)) (node (lf 3422871587) (lf 1008900883591462956) (lf 3422871587) (lf 3422871587)) (node (lf 15235326147) (lf 8265096193911231774748) (lf 15235326147) (lf 15235326147)) (node (lf 15101321423) (lf 5903588682303826657288) (lf 15101321423) (lf 15101321423))) (node (node (lf 253963) (lf 3359035) (lf 8781695125257353756746) (lf 253963)) (node (lf 90068884478223274941366282) (lf 954865381221548043) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206509478091) (lf 8855491092258906521644) (lf 129206509478091) (lf 129206509478091)) (node (lf 128108608413863) (lf 8781505937789120135176) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 46732801187861) (lf 3359083) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226791) (lf 1117019159478976523) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192721) (lf 9150539923744552026166) (lf 62128917192721) (lf 62128917192721)) (node (lf 15906480301) (lf 7231979437793722482700) (lf 15906480301) (lf 15906480301))) (node (node (lf 6862900449933387776138) (lf 102258473893899) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120623157) (lf 1080976068271767576) (lf 8120623157) (lf 8120623157)) (node (lf 52232641372183) (lf 9150621005030519259220) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007219) (lf 8560054944608236683286) (lf 2007219) (lf 2007219)))) (node (node (node (lf 13221666949) (lf 3260687) (lf 6494019617145101828134) (lf 13221666949)) (node (lf 368677) (lf 918833289090400308) (lf 368677) (lf 368677)) (node (lf 954875284410613892) (lf 9150638988642703196188) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 12986944728738600517664) (lf 7674512142180183867400) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 1433735) (lf 3293511) (lf 1433735) (lf 1433735)) (node (lf 8633913991695749628042) (lf 1080976068271767563) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388872717) (lf 8633913994989921583156) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121032807) (lf 6051198665889813790732) (lf 8121032807) (lf 8121032807))) (node (node (lf 47830836387863) (lf 3391859) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959857203) (lf 963856087935844376) (lf 3959857203) (lf 3959857203)) (node (lf 132505178579089) (lf 7822338323837052616762) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192058031) (lf 6051225691885624573972) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 88521223397517) (lf 126453166161944) (lf 88521223397517) (lf 88521223397517)) (node (lf 11584834534455804051498) (lf 1117015860944044056) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 8191327264458147414166) (lf 9150639026026098540640) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974951) (lf 8560226081394077073430) (lf 974951) (lf 974951)))) (node (node (node (lf 106507) (lf 3326235) (lf 8781559997477323096102) (lf 106507)) (node (lf 100617059360931) (lf 1053941278180196404) (lf 100617059360931) (lf 100617059360931)) (node (lf 14027382981) (lf 8486322023603420708908) (lf 14027382981) (lf 14027382981)) (node (lf 876643) (lf 8191047997842755108872) (lf 876643) (lf 876643))) (node (node (lf 9731940489) (lf 3342673) (lf 9731940489) (lf 9731940489)) (node (lf 97318390292645) (lf 1117009265149542484) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 8486466143189543338036) (lf 130305886822541) (lf 130305886822541)) (node (lf 61030076604459) (lf 6493929530858903093260) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 18143619768341) (lf 3441021) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557072917) (lf 1116987273641295896) (lf 3557072917) (lf 3557072917)) (node (lf 14430134467) (lf 9150620990736868098106) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510992464) (lf 8560036929110215540756) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 4228112407) (lf 819740903148535836) (lf 4228112407) (lf 4228112407)) (node (lf 4094124061) (lf 6715425576528734748700) (lf 4094124061) (lf 4094124061)) (node (lf 12691792317210438565912) (lf 1103473177566429196) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 141303956300009) (lf 8560054946807259938842) (lf 141303956300009) (lf 141303956300009))))) (node (node (node (node (lf 1204359) (lf 210014103650366) (lf 8781442900588476366880) (lf 1204359)) (node (lf 10805829789) (lf 810742494416699403) (lf 10805829789) (lf 10805829789)) (node (lf 17181425840) (lf 7896044218846057807900) (lf 17181425840) (lf 17181425840)) (node (lf 14094516378) (lf 1103475377529241626) (lf 14094516378) (lf 14094516378))) (node (node (lf 112710479093893) (lf 3440941) (lf 8781541999571487998020) (lf 112710479093893)) (node (lf 7046832165) (lf 1035927976698888203) (lf 7046832165) (lf 7046832165)) (node (lf 1044953874766020804) (lf 8265105209906579554348) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 61029942616103) (lf 8191102041038283653128) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14161191059) (lf 3514795) (lf 14161191059) (lf 14161191059)) (node (lf 4228243499) (lf 1080987064931844192) (lf 4228243499) (lf 4228243499)) (node (lf 16040730831) (lf 7822338321638029361206) (lf 16040730831) (lf 16040730831)) (node (lf 7315742765) (lf 7674584201973245181964) (lf 7315742765) (lf 7315742765))) (node (node (lf 32437539397651) (lf 94567060045848) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015642742935) (lf 918836583665713176) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311307415701) (lf 9150666036628746534988) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445818464106941382832) (lf 8560027923010472411158) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 8191102056431446442020) (lf 2483134469)) (node (lf 12013838499) (lf 1035922479140667403) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 9150539909450900865052) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14967038159) (lf 6493884492663606050824) (lf 14967038159) (lf 14967038159))) (node (node (lf 647199) (lf 3506491) (lf 8781695132953935151192) (lf 647199)) (node (lf 102816082665643) (lf 1035930178205564986) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893198019) (lf 7527091336166825705524) (lf 13893198019) (lf 13893198019)) (node (lf 135805726941383) (lf 8191246156226359771144) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 117110136283283) (lf 3506539) (lf 117110136283283) (lf 117110136283283)) (node (lf 7583703085) (lf 1080992562758418538) (lf 7583703085) (lf 7583703085)) (node (lf 12396716473473078755344) (lf 8855401025763917086774) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7584211051) (lf 8560181039900245147660) (lf 7584211051) (lf 7584211051))) (node (node (lf 33537319477275) (lf 112159514787864) (lf 33537319477275) (lf 33537319477275)) (node (lf 434201) (lf 1035944469373550616) (lf 434201) (lf 434201)) (node (lf 103367511432038389123694614) (lf 8486511197877514797142) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1859795) (lf 8191210135125922136086) (lf 1859795) (lf 1859795)))) (node (node (node (lf 73735) (lf 3195157) (lf 7969786164642314584102) (lf 73735)) (node (lf 99517413499043) (lf 954862086377865268) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027736546106338197510) (lf 7527082324569524437036) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 123710025179345) (lf 6124994647185017716744) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1695919) (lf 3244363) (lf 1695919) (lf 1695919)) (node (lf 26941055131661) (lf 963886877818667092) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344237589254090412032012) (lf 8265060178308352278580) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8121032807) (lf 7010429357724455305228) (lf 8121032807) (lf 8121032807))) (node (node (lf 84023517438318590189256710) (lf 3252619) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282405043) (lf 1080949679992307736) (lf 12282405043) (lf 12282405043)) (node (lf 132506252353681) (lf 8265096210403906191418) (lf 132506252353681) (lf 132506252353681)) (node (lf 1080995317913796782) (lf 6125039689778361270292) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 87971467575444) (lf 131950455947288) (lf 87971467575444) (lf 87971467575444)) (node (lf 11584834533905444192282) (lf 1080992560946429976) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9076798001593970114710) (lf 9150666050922397696102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798647) (lf 8781695096670051434518) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1155211) (lf 3473693) (lf 8191327237512327004198) (lf 1155211)) (node (lf 819750800901554310) (lf 1116991672695062580) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14564335815) (lf 7822257251347178405932) (lf 14564335815) (lf 14564335815)) (node (lf 15772475619) (lf 8191075019440519381000) (lf 15772475619) (lf 15772475619))) (node (node (lf 10805715081) (lf 3473749) (lf 10805715081) (lf 10805715081)) (node (lf 130303739125925) (lf 1035945568885194763) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062962225558880396) (lf 8486511179185817124916) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13355929156955920744490) (lf 7969669056758351577100) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 18143619768329) (lf 3359103) (lf 18143619768329) (lf 18143619768329)) (node (lf 134152566751396) (lf 954862082686615576) (lf 134152566751396) (lf 134152566751396)) (node (lf 1744981) (lf 8265096220299510841420) (lf 1744981) (lf 1744981)) (node (lf 132507192107217) (lf 8560262109091584475156) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10805829783) (lf 954848891969896476) (lf 10805829783) (lf 10805829783)) (node (lf 1564735) (lf 7896017197248293535772) (lf 1564735) (lf 1564735)) (node (lf 136903762043093) (lf 1103496267310956556) (lf 136903762043093) (lf 136903762043093)) (node (lf 1153058410315284712) (lf 8191246166121964421146) (lf 1153058410315284712) (lf 1153058410315284712)))))))
set_option maxRecDepth 524288 in
private def p44072 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c8e7525984061984116447580da11d292bc64324ab15d430f48c79222231a755c28f052a3aaa470c8c911c1494e025910aa4a3153c27c524f821e05dc0ae524d805a115a925c081041248f2924c1ff01c1491e11d8266912b11c42ed42b9912a0ae2922c8950575490e0cb821ca4831f6c86d5227866a1d9a42bc063244d030e42b80c2a47f042428d80e0a47b042491dc51d01c121264248092a46f1564338486782da0064039485580be030c02f885512be219c91b815ca4731dc429d5237870e09fa91ac07b239148ce46788409073017c03e8839235d48c68f8821ca45f10b4905522d8c5a436a915c109245123764b788dca453020c19480e0a44f0e3413a5225869a0382911c1050459467e061919f02bd48861cf8412a43f1804338521d81f6486e035832b01c1485e0f98079242d4866322853ca42f044c1cb91c8a42b15440705213806a024a8d7c50500be46ba908c05f08bd2146061885112da23bc29d407180be0014038485b90b6030a907c6eb0d8d483602f817f02bd482e37b84b2a1c7193c8715209908623ca903c83908c5481642880c2a4070844211495792ea255c3d7520180be01c28ffc05f007601c28fec64f0a7923164a188c4a327004c0619193105d22664888898a3f70cbc3b351f980d208342e3816e919b257c4665195847a0c3246cc8c911b1212642480c290a7214c06141a187a6030c8ca81a0a1c7030c29e90e310a147de02f80e5011e01c48fac843109545c60359170856b01ec15a51f3930622e64ba88b8a3e3468444451ef91ee232442751b980fe03ec18191b8a3db47b40988135187547b65e0813716b947ae1088420a3d3226400989111069479e195827ea3cb20344b1897512e5478e06480d5235120f641e8900a2e30cac8b85111a222195a4b2c96712c9216642c80c2a3c3242c48f898891f725d447d51df8452108a8eec5fd029d476e3ec8631103947661038412a3af45e421251d586b210041ec517981f245e24bfc98112fe4582039c0ff00e5474e28f80e0a3a30adc44ac0c3232622528e7c0f700e5473611a86a504e9223e4af888e9087257c42151cb82fe08628e4c0610186467c0b248b7930222da8e3c0dd082547161d68412a1b71ebc40690db12a9470e8df881ca38345848dfc80d21b625fa41fc83f12fe20728ded0cb124546ee34991898f5e462449151b980a202928dbc96f112946d61148424909321444b68848a3672fc412e8c0290732364061883910b546c642a80c291af030c22f885511a7257c46948939126244446b51af885a117a8d6c42d0b6e11928d5c113233920de41b80c2a353012403951a7810a469628c80e0a347467c061519da33a030a8d0c95f10cd467e433895f10a9467642b910102b9229e0618771106f21641a0c341106e229a8cdc74918cd45e603f81db22f1218e4b68862a2f7030c8bd884090e7250c439519983e205728cbc06700e521be4b7886e919f25b4467519590de464e4b78852a32303c48c7c219231b030c8bd8884a317104c1968424912304640b6486990d2250c448488790c625b4420485f843204e4443896f10bd46264c0895484db020c1365187906e224a8c2c2290cdd460e19b83aca3031be48bfc983127325d449c517d9126030c41b885884db0ccc169426584ca006c136517b92da21428bcc04f014945de06491758196104a8b9c06b066e45c611d827ea2df01ac19b823b0501253e3bc883b9076253a8b6c7cf1036433686687f4a2d71f2422785a0a1eb43d445b48018f9217fc4005169848a091c3e251678f8e182c37687fc907b20f44b55165842210928b1c627042a195a8b0c7cf103922ae4ba88aaa2bf1f2c1af8380a297203432c914b12e545763f39144a2771f1c411913aa2b708fc01851598cae159448c915791fa164a8aac05104cd454e3ed881ca2a31bbc3cb514f8caa453647d914b92ea245a87ac981115122b640690f5115945262978796a28f1f943029145904e450e3e3880092b325643d751418aae1e7289fc87d11fb259c47e513d8f8e1ba43f187fea2771ba43fe51398f8e1bbc3fe5137845219c289ac5b9226723e4482c981120944c61f583ed06da0b42897c967115944b61a7834701c144ae3be8814a25300ac0168688a24f026411381e0a24b092c19a82d0a247089404c81e0a2431f842f581590b75447e3d98814a23b0ccc167511b86620b4288cc72f222f12f427c511590321ddc4bf89811291444e32a911192ca259c48c510f87d60fbc041823d06660b42886c5d10b9604aa885c067020201ca884c37d023a05221bfc7cb06fd20164128804a20f05240158268918725b44615105819a0374116510391aa44064a18868a1ff0d841bf50fd81a6036401850fb8e4243e634c90f7901a249c87ac96712ed08fe11f82410f8943ce29580e0a1e3209c40250ef8fc6200a876c0ff03fe08b2875c119029543a63068804a1cf1f1c40250e5919e438e4b688ee8bbb0cbc3b245d78bba1eec2eb46678cce2052331c663102943864168814a1bf11dc2eb50dd8f6a205286dc98112e1436612182cea1af258c492c9751249435617690d3901a22844a88978a1a31ed4867c7371029151e2a3855b01c143364b090cb930225fa864c7bf0f761b34363833904fd431e2b88573006143161218331050d430e391862509b9) (q (ReplayFast.packedGroup 6 0x1972988c1af157948962b78618868b0d1491242278f622052110c22704420382987c3b7153d4b7e38b92dea61b04dc0e8530b914a0bca984c6e10fe94c1e3038668a60b0d2c212530387ba4c0645b8878a5ff0b1c38752fd92ba0d5c45b83dca5f747943fa52f9858e0fa297bc3fd07f628fc53792f5858e4bce1b083e8a5e30d5c1ee52ef8c1644e2976c72f25d74ba459652e180fa01dc97052e980fa01ec96e52e78e2e01f403b807b10161894313862315a2282c57387370e5e28fc59686770dfe250445282f3049e097453792e5828a0e12971c96512754b8629984e2a5bf01f403d872d165a4b7633b86fe9e670fcc53783f7141606b42ba807b033618bc30c8f330fda2a7c1ac840107bd3cce3e5807d00ee01ec0cd808125ba0f7c40b84010dfa2a7c596835f0f8a0e04382870b03b23cca96ec7cb132a01f403d87ab06a61bfc3e28b2d087a1a1c018838100aa0dfa8ecc33307ca476296dc07900fa01dc31681cb09c623a443f52d980fe03e407052d7a246038403f81e0a5ab1aac49a885ca5a7080c083923a8a1f01842db850f22060592968c7cb04d14b3e33f870ca59b0c64965c859118e1012964c03b08be48ce9199200a58f011c05352c58c7e4b0e2ba8618a583081409081b6a57f1cdc27f52bd80b2099c132802f028a115a937c0cd019649bc95dc67f0ec54ae63b7869d0e994ade1968351082e4a3295ac12706c206da959c1f7072e0572958c5750c6a1862957c11b03fa07540db52ad84ca099c1b18380a55706dc0948618a4c31a1c93046b98d721afc3e252a98d121f12953c39724c9068603d831f0341491603d831f07a64912952c35f06fd4a8e1a892a19056108294fc52708e94a76456837a812300d426b920123ea024294dc20d02d94a6620d8814a52f1cbc38952958032465a924c32f0f0a0d423cac0692491086610c8889108648023c6c7950f1a2052949c6750d2d4a4620580e0909b0e04134408f909a023a947c32d041e48f2946c733102921861078860a517105c40a52898296054c08e837ea50f1d943b192858cfe1c4a941c5fd0ada45aa940c6530a7149fe214845ca4fb1d44070527b8022117a879c52b24dd218619d90f28273023c09c8861109549e633f86cca4ef1cb4389527586ae0f5a419c4d701211e3e88088328f131e3c3c48814a4e708fc13351f18c9a16c410d91f102bd49c62db8164a4df0cec3b2526d90221092935c43108e949a62d5869b08e9499e350925f8852117a92ec51b08e9493e2ac87a0a47f153c3d0522f8e42247a90bc72f1029484e87b8696909b21344458218a4231cc41864437820e08b221ac437086a1f12906c57b0c3d482e41190e6a40b106440a51fd81fe01248cb51f792e6473648e8654a35b23ac4b951a98096465a8ccc17f2331441e02781db24bd0ebe0b787ed07510e9e1d387bd075d224e449845e90ab01ac42a484980ee212241cc50d107143a628491fca18701f4905498180fa48ba4bec323242d25ee03291cc8a1f143c8d6497980ee47da4bbc82b227925d602a910692e307ac927496f80da48fa4b6c1eb2419259e283921092bf01dc90949598f8e43a2049c07701250ade03d82b6834701e40d141a580f20692230c06508c1117e032845e811f01dc04744b180fa12c222ec06508b91196032846488c70194231427580c609d20b2c06102c9057e030815e82c301840b0416380c2058a0aec06102b912be03e84ae812301dc04849518a66430a15dc07b057512ce03e84b2928f1f1c92e494580d246a24a1c96712b1045e4b381169267259c499490992ce2422493c967124d247e4ba897091cb25d4472489d92ea227243dc97510f520c64af883090c3257c43048db92da4812465c96d11b5230646588c09167232c45948a591962292441c8cb1105247648f891c9217247c4854901923e2402475c91f11d5220648f8880927b254449e493592a224d2474c95111d124a64a88928906b260441a4937930224da497c981125d2326464894692272324489490d9192243247bc8c911ed24464888944916b244445a490f9286243a445c943111520be4b7882e901b25f4406497392f620324b8c973101925764b8880c92b725e4406495592ee20323d7c95d0f5d21764ad87ae906b25543d7411790ba045a009c835002520ce4198012906320c4009482f905e004a932c3d303e60c7c2025199822601848cc51e780d6479a039c06700e5459e3f1916690031f9440051258106449288dc08322354476041911ca273208c89c48058f8e2012877c7c721dd442602a9108a1e31f1c87840ad80fe02b2054c07f01510e0e3e5838284ff01ac13f44c7810a131a143c06b050d0a0e0358282850301ac140428580d60a1216bc08305ad0b3e04182ce85a3020c16842d381060b4a86cc08321b10b5604182d48ffb1f1c3fe45a38f92168a0b6c06902d905ce034817282eb01a40ba40a780fe029a052c07f014902ae03f80aa82e301a40b8416f80d205ba2d4c7c90b5116963e485a48b431f242d045a78f92169a1c0c7cb07010e163e583848fff1f1c3ff48038f8e200a0dbc081036d44ee3f1913aa1ff1f2c87f50c580d64312931c1ff112301a444852618d0a00c2450c9511141497e07c807f014e029492d822ca4bb18143f287fc90cf01a40ff8866a4b720b486751cf808e) (ReplayFast.packedGroup 6 0x158c850822109aa2b9c3148ad10c462c5c403812d2652258c47d89390b2a4ba42208b2d2657153488c5329a61e428411084d515ce18a45688623162e1f3c3fa86e1166620a439990dca61f428411084d515ce18ac505862915a2188c58b880710161f3c99088b912720f6c9748abd165a4bde0d792a1897a187a850c4d515ce17cc4ea44d584424ca45058627162e15bc26a8f2d8c0e168226ac2212652282c316844f15a1088603e8077044213549508b331c434b7c3998735127e24f45688a3f11d64bdc4ad44d5a142088426a8b17025a4c3c870932b157a265403a807900ee1f2c53783fb07f2282c51f8f2d035e388430d8df50816102431b809701c14cae1f98a6f264f20b4991c7cb10294c4616383eea61f25cc440807900ee25740e888b714160f6c55e8f2d035e4704317861aa5430884096807900fa01dc03d92a112ba256c4b9893711d2220426f81d1165a282c3978ad109ca110c9948ae6a5432044850822109aa2c5c3e7807d00f64a84475930f165a1cfc26f893b127a24e44b289871296206431786e10eee1fd429785e10cd14c3e03e80770e5e1cc45688a3f25ef13941fe83f90886282c537814515cd4a8640887cf132a01d403e807b12d624fc26f8b2d0e6228fc37083f507fa0fe43fa8abd141629bc2f081af04520d84338861b07d64a3c21250a189aa2c5c09687cf0ac61ed42b7857515ce2bfc2f2859311fe240449e896b0fea20b440a92df0dc22cca26fc73f0df9088626a8b17025a1f3c03c807710121c5c11085630f6a15bc2ba8ae715fe17942c988f91206240486588b7110625ac0e887f514160f6c55e8f2d103620543b588291665088626a8b17025a088426f86189e7320a440a44df8e361c9c79c42218e2e202431a8aff04422af4416881500f201ec3e587c914de2b9c1ab85e50aca0f742c988fd1175088631787cf0442260c40e83ff0c6e18e438b899500ea137c1f5861507d21ca451f82c7057e2cb4070871d0e322b4459985531ff7026c27e4f3995a212f45964f2d87fe06bc1f587b721c1088631b8639101201e403b887b1172074450583db157a06bc11043db80f201ec1ed83ff0d1720b411484208443265403a84df07d60fbc19980e10442449c0f08ad1012e1cac51f44df86c20d9c9878a6e89ab04b43e784df15ce17bc79c8917123223ec4b285990fea1a2c26f8ae70bde04b479c891711f6164c2b28aff0b3211043d4893911ca1354796899500ea01f403b807b123e138c37f8ad1165a12f488c872f0c32187c96284ff01fa082408d81d901c206dc505840925ed3ce609684d509be2b9c2f78f2d00fa01dc03d86550c5e3ce44b1887b1172239447d89390b261ea43d68ffb1012138c37f8ad1165a404e25e86189ff701e403b807b03a20f749888a0a9e73137c9918ae69e6724dc4714f2d8ac615d42c98aff11f618c479144df8ade137a791c9170ca9137e26f932914163c5e10a89d490ff06bc30d44df89aa04b403c80771e5a01f403b887f110623a4490865d0bc245ac2d08ad10882137a26ac4d50bea275226ac4d515ce1f3c78b87f512c625ac48e8f33264e3c8a799c4d515ce21ec096807900ee193c796c1cb1e474ca45054f1789aa2b9c3e4899500ea01dc03d8f33214218bc318864f15fe3fec2b7861b0c32015c2cf8433023600c48098f2d1e2e09241258243255e1f1479183e50fda3ce454f9263072e3bfa809c11b0866015c0ec84f1014e032406680f9036e131c16690129ff701e403e85fd1ff5428626a8ae7025a01e403b93291416428499381cb122a432c95050a190f2220c865892121414ca60a28a6f07862752993d16313a9428695086569ff742847fd86170b413cce26a8ae708824c9426a8ae70bfa2bfc31889d51e660f0c5379163028a282a799c44109aa2b9c79993258ade1682799c9152196245c43d84d515ce04b403c80770bfa275457f83c30c6229bc0a292a10396282a26ac52f025a01f403d85ef09aa245c47d89390b2616643d4844108862b4488c8b2d0e361bfa26ac12d0bde1f3c03c807d00ee01ec799864f09aa282c99285930f521b943fa896312c221ec49c90cb03a2207440483f707fe1bfc55e92f716594c963e788f91202432c4b592a10fe913562f7852f025a1f3c03c807d00f6135455e93250fea258c45c88fb1272164c2cc87a90f5a11041ee880907ea0fcc37f8a3f14de2cb43e591190e622054568882b0a662cca992c64f0bde4c944c192a0a64b14bc03c807d00f622e447d89390b2616643d487ad0882110c1ee8ad11012446437f8b2c89ab193c10885ef025a1f3c0d781e1009e13543fa92a1130623ec49c85930b321ea42b193250c3d4a8610887cf103220743b783ff25422cca992c07d00f6110c56884bd01462cb451f871f0dfd135609687cf132a01d403e807b12c6258447d89392196164c2cc881d0ac61ea41ff861f07d604741b68031098a12e45968ad109aa1bfa799c5ef025a01e403b807b0cae18bc3188aff0aea3ccc991896310f622e447d81d10b26282c3d683dd26234c4430d53238bde1f3c98f4f338c622bfc2f787cf1e664c864b1931f8dca1fd2799c8090aea18bc096807900ee21ec45c89390396282c30d81af1e662af298ec82b10294c6e29993198e46138a98bc1430b4d4c5649b895ca627079428082110a5e))) (q (ReplayFast.packedGroup 6 0x47d6042808124a9257e01a920123ea257a9eaca8f0bde2a6a9e9c83b12b5455e8ab8954a7a34d442c853cf959a0eec54353cd819e00940b653cb8662090c14053c9910e05729e3c32b276d4f1602980a8a7871c7c159895d116e0f5a9e0c80f277f092412587c4a77b1f1412583eea777245c32b53b980f60c5442c53b784760a029dac643019215829d9c6610c854ec63528462a75f044c8cf53ad81da03bc82653ab81f60be405453a9840e0f940db53a78fae206a9d2c1052747080407053a1820a4e7e10180e0a7370ca417b823d059d41860169373218e052a757d39b1d5e0a54830539d81fe46a29cdc2a9051e0a9c75053998e422cca4bfc97f12c14e260349388a72f15d443f53958cee1a5a9c9d37d01c202041f75391899a132c770538f8ef24e3641d8968a46748cc22e538b9dd2061c768538980da175a9c3c10701f23b9a9c2c055029d4e0e3618286a70324744b9537f81de14148cf537d81060ccc070537b8e5e1c3a9bcc10f02263b4a27ac4f501521cd42b0519f80c2467a9bbc05900614dd611982e305694dce34087eb0f894dc606680cb0ec54dbe1a4873701360c329b6c31504660b6c15b536b840a04840ba51a383d6468c0b1536987ca44729b3c32b06a14d8637d83ff055e0fa2843c2b30e7e421a9acc40706ce0fa29abc0a303c94d3637186e51a214bb61968412a2b3456421252eb8dba1de296fd0cb103147ae405863113aa3c5c8ddc3ff23d5456694786709e2f202c2f19158966f0e3c7d54b338cea1a4a596c5650bc6164a58bc425060a205257fc6ab15cf24bc49149d58aca275255ec67523752a7e40585e30c6229be8ed8a3f8cae282e48e898893ab178c8ed859311fa26124cac44b006121ee41187fe87b715d430d4153823606da0a6c15300320532110c07700f2088459b83db14164d3443d8941127a220c4c389d507fa0fec1fb8a3f14de2af4413836121fe0e0409681cb0422108421283ff080e0c141a58a9f132a2ccc3ed8b2d15a31cfc40d49d590f6275449f487b90f60f6c505880907fa4d5c51f873125d521ee43d89d595a24d34440807707b6282c03c81cf03a2275478b8b1695a3220403c807707b6282c9a681d1025a2b449a48ae693ab0f6c5058221166e182496f8ae690f74d34976935910f62b9c1108b3713aa4d849b3882315fd4d9e11090e7166d4d861108b370dde2bfe3908b3295a34d341ed8a0b00f201dc0e8812d026e4d8453787bd07012756404934d07b6282c1108b3700f201dc2f08ad1162e180c4ea8aff026615940e8913f0b252b46404934d07b6282c03c807715a2074496fc13313a938861ff91da95a30f6c5058f17110624842f0934d04424b7c59b487ba69a0f6c5058221166e01e403b936710122b442f086090bfe2c5c57f89d50c6208548b181cf10f6245a568d367269a1c9c7108ad1089e16a29b3d2ed269a4d664b99357932a4baa9a6c3db1416088459b862b0c5a189c5738ad1162e1824906499587b6282c4ca807507fa0fec1fb8a3f14de2af41b082c707020dfc1f7805504be046c0188685098a1c4a976c3db14161c5c9768ad125d218b459689730e620ff451f52e78e4e4cea710c7211c422cca1edc221166e1f1c1ed934ea5bf195c302863115fd48362b7916a87b71c5c96f8b3304422cdc03c807d00f648343988737165a2b4426f873f128224fc46088eb269a202c9738629162e2b9c1ed86090ade2af42d081af08964d9c30d8637098d4d361108b3700fa01dc97084e5162e11042218ae7266b1834992520da66a265403a8a3f269a0fe41fa8a6f157a04ec0a081af06c243fc1f7823d221e1c0c9068030a69b28fc38b9335025a088459b934d25da2b449ab88a5101a4b9c3148b1715ce18242b781450b4229bc2209358a6af28fc4088717266a01e403b807b05e60bc4127825d067a29bc1bf8425083e43fc1b181db03aa4474783534d90221c5c03b807b128224f4452895b05e24b9c19e91b5162d4b7e99a8221166e1f1c03b807b1046388440a880b100e1cd496f8733147e250456888a50c520bcc9ab8ae6a66b088459b9335269a2c5c3118ae70c164d229a6d33504422cdc412936915ce18a4568860d0a9a44da99ac221166e1f1c99a8b331046205438b8735269a4b7a99ac221166e1f1c99a934f904e205299ac717266a4dac58b92e1269e2b429b5d3350e2e088459b807d00ee4da4573934f26762b429b4c60d26914cd638b807d00f6238c474893709be2cb43989335147d4d9e7f89007066a1d7a710c221166e1f1c03e80771046205438b8e20a6cb1cb440a536381fa15829b0c221228a2cda9afc69126bb249c49d535b904620529acc72900ee01ec12e82f3113e44bc493837b0f561a5a9abc25d028a29ba9aac95b10761dea9a9c0fd01514d464808972a69f1c5c39b92ed269b28fc49e9335a66a256a9a5c7e522854d262b785a2a68f12f495853458e364ba29a1c44f0b4d4d060d7933f86c20fba99ec8fb124a1a443d48590a677110c27244df8e32137a99cc56f0b4d4cde1b08382a627028c989533587f20fd45378abd26670d841c046fd8e3e257449b86fca6631fb42ef532f8fda0eaa996c56d0b4948de4149236844308841e083bb14de457c54f53298c5e2062987c8fd0b2142864ad893d0dfd16562b685a289ab24dc44d4221a61e) (q (ReplayFast.packedGroup 6 0x110c8374abb84e61f7c03f8083061e093c9cc8923125e1aac39e83b913b92ab613987df010a01fc04187310e260c3c3888673049e1cec3558931124a4e6253ec82727d202140418aad166a0d6413987df14fa19d43988fb50e22450c39d86050c164b54586856515e129f69f48b35104e01fc0418b3f0cf64f7455d892316661a441278259061e29f439b837f15b21ef422191430c162bc255dcb35167e19ec3ef8273125e2ae63a486aa948b004c9f486f1148a0eec5434a9b924e253251ac08501061cec39e8a35154d2a1e1e289b0948b2844068802704fe26e4067808301022ce455a827320b63fb41e9841320d528d639887109423004c9f486d3142228d41588a450dce1b7459c4a45966a1b7c5a44a3594221b4c068802704fe26e400993e9279a034c0678a45155a2cd436f8b49104e1f944ac8b0d08262c8c3218a34948b1b9c50880d1004e09fc36989b9279a034c06880cf0dba2ce45508827128e256458084130c862c6451ac6311535284600993e9146a1f8c5084a358da6004c9f482b114231b8c5a483bb155926e654383b91371264e3f182b1904e1ffa0eec0351091004e00993cf00262a1c4138993056207743ff86ef0dda284455f4a318dee418a508cac7145203440628017004e0d44133833f04ae09cc81949fd871e40d20eec7e503b927be04081e092e323e448285ba8563209c54380850102280c9ea89fd15760ac43048ab915da26e2158c82727aa2aec4c98a87279a034c06880cf22861f8c7da8abf0ece104c5618749056205644dc42b19f860e347d8401380260ac44168a0312e24f544c98a11146a27bc8a18fb515be29124f7c9ef010a02043048a3113462bb62b2812f27e12b7e37993cd01a6034406787e314821d9c209874908023f0c1c8906c942320b44c98a03279a0344067808315da40dc50882b30826100456f4aed905a10047ce82b315da40de9ef8fb581a6034404280830f721f8c9ed4aeda7aa02140408b071356187430f8aed0c5e158c9f889dc9f3b264c9e680d1019e020c2098ade9e6f18ac09993f295bf41641c88fb492e30ac4501801312e2034c06880cf0106293450d8adf1ec22d24a0084130ec6421c5a24adf95ba023456e80d1019e01fc014801713562bdc22b84130886100479b42b193560ac2532c25d05d90ac64b882b1149a0fd4594801306b22bdc3118a651f3a40dc5a4872527862b7c5a253c3810a020c39787130ce619fc86d87df167140de532808500fe1ccc7e3c54f09f93e76042808115f7158c30f4adf8c464f0a532d3cd12e2004c158899315ba2bdc5268029002e009c22b82670886095c53242b1904e500c1584a659f3a0e4481b49cb84ae1a62158c013104e3f1ca0582b114ca1f1c51a8afb15be0fd4a0c89cb0c4601fc040940f2829272e2f889caa8331c5c40a4a65904e01fc040880103c605144e583b514c90ac68fa82b0a82f1bbc3ff5321888643ea834c67521b53f1ea0590689df33f1c77e84cb1df13f1e26684cf1f8d41a600985ab13264f3406980d1019e104c3218a9a9f7f1f8c3ff4a9b88022a567df839120d1297e4138420944b10b48c949f982b23e3c0c98e6a9327034445ac02704fd0f1e29991f68563077441387ff01a2033c06286ef045a0d4421241dd81a6033c04280810f76190c310401392e202140408a2526422a6c4d58a8f23ea2a54009812f8c5e1872009c72907ea188c4b989011326021403f80750102178c2b29415042216442c98043025a07744fc8215026e04bc0e281bb14be3c2c1e382b1085622d40095415a702195aa01c60526954c864b8932115694f7e3069142a7ab180c9a55321904e034c06880cf010a0204958861d0c3e104c3dd9143276610824b8c08501024f7c1fa932127aa0eec39489f9153626ac547862b2562187430f8a950c5e158c3dd87bf0fa61794a01895d123e242c86589630b7220643fa84590d3a1cec36986c715411e3e3c78970a7870d6420093c2a827432c40d5401810a01fc3979400a10f100484354118f5250361c2812d0b2d4f5650193d515354f6648085908f5f24043d753d5877a2742990d3df26420eec32283f50e5227e49ec93d5151e188c4b9891d00fe0204a06940f84220782a06c6230cae502e3179409810a020430e53d980fe02040f1814527b14c8699083bb13562a3a9edc7130e2a1cb43b25321a7be189c2f794031202005c9ed93210f4a164c09692ad07094c862f7862707ea1ca448f9320a80f247c4b194058f9e1fd2a01c3f50e5225ca7b0c7331ec150062a684fca7ff24a445753e980fe020c1a593e8940701fc0408a02a7fb04b40f148958fd222529fdc1371c0d4fe62fd8594a7ef3d740de8ed6a7eb203444181d09ec3021403f855309f93d6e33b869294bf020c7ad8a5f037a07047b04a5f9eb601fc0418edb03763c4a501c22903c127d637186929357021404093ec933b26744fa89ab026e27124fac1330262297a4cec99d13ea04d450153f38aca179c2c953f18c561f840ac85e7026616ec8998592a7df22cc48153ed8ade187a9f5c6ad0f894fa639a830ca7cf24f445e494f929e256a7f2c95b12521a427adc07f010602047838fe5038a3d6a9f2c93d0df54f8e8df881aa7870fd49e153e18dc21a4a9efc3bb14494f76390871b167d4f6e1dd93d9878229429ebc9010b25) (ReplayFast.packedGroup 6 0xffc42748cd877e299a427c3bf14b6188c54f94149097182c0be444782fa182c572844702fa1b4c2f086050dde1bb4a2894531662159439083b9153a1f74147828b2732248c4928905129616e43528778888f05f4302817d15ca1784035806900ce1bbc2238e5f02f606041dc8a9715222a2c5548f170c4620ce3909414888f05f4572849100d6209c2f0865b00da01a400f801501de50f40c28fa91f4e141c0c68193007610a47a78f8b0296076c0dc8ef310664c8c26b884b109e1c5c46988cd11ee117422385391e2e188ca0a4ae5904e05f432d852f00da019ca2286050c16128c220817d0bc201a43ff87cd0fc6513ca2590b5136a2b9435081851fb92b9654e8ae5162a2bf4311856502b244ca4dac06900ce39ac76683911369512e036806900ce3afc0c28fcca8931f94158417da89205f2860c5650b2105f60be806b00ce3b2483fc29520fd05f6036806b02fa4b24413914326964304a2487e3138e420c584944d0b6641ca964c7e7287540e61348e8c82fb45740be87e50fc640e4860908282fb457441387fd02fa5154376944b031e5142598caa904e62cc295dc4292591063e3f29456830f036406a806d00d24aec321417d8da601b4034801f002a40e42ed94570ac6053c0be91390dda51620bec06b00d2019c0be8e5f031e3d3a0bec06b00ce061c0be8e52a8b326b44d389df13a60d5439082590cea2ccc3ef9188a07301b40358069002a0084134945928b6269c12c8f950b6640e2a2dc015004209a403580690bd62a5c533815904b23e52a2cc015004209a4035806900ce271c53082591d06061c7ca545780da01a42b685daa8ab1bb484194410be2514e572827315155146548827315f9513e06c80d50fca190aa26c06b00d23eb4a2582990dda3f72a25d0830bd6510654b82731629420ea2089ac961301b403480671d9239ac2d98ebe8cb7196c036806b00d2019ca2485d716123b247358e9f1d7e0e442d9915d15212c2632d91450cb6512487887e300d201b42eb80d901ae01ac3778765052a41fc8398fad210616cc57e87411611512606c80d500da01a432187e5257715d42ed50c1a182036406a8069030a06647ec88272696190a860c0d901aa01a403388272696190c76481891cd542f60c48e5aa1673d2c859818b2177060472550b380d23d2c03390ad9cb605ec7274f4b832606340c28f4aa0f709d4434816493f301a40338e6b030239fa4dac6a11539196e4fc8823136a182c06a80d90c0a190c85a90bd0bc21f1c03694452576196c83d90ad0efe205232dc0d501b2190c03480670cb527e64da80d501b2181432190bd0c16178403480672166511495d865b953a2c545728afd13f21594108865aa16b01ac03480671d3e06147d650b381b2035c036806b0d361d94856908120e61a7484150ada15a42cc34f90b4a15b1a8435290c0a0f701b403590bb215a1a8483d50bd80d2019c24b8fd5030a3b1a4dac0d901ae03544da94490d361bbc30284970eca277c3218741217951264da86ed13a5511e96f8914a577036406b806d00d61f8c3ff86cd0d9e208c95d4a9580da01ac0348fcd072241ca4dac5e101b2035c06a89cd288a26b441382b10f761ef43f28643136a0ffc20991531312247432a862710fe26624dac0d5018e01ac0348a95080226d41f58421035e08b2a22c7e70561196e32d9443a86e4482a20c27313a5493689f924ca87f095c12c8a1ca26716ec8998590a87b50f41dc83b3134d50f64d683bf149d50ee035806906be0eb2a1cc06b28720a9c1509032a87301ac0338e9505363a0aa1bc905122950d68cb801b04fd01c642288d500e21172a19c2d706ce0faaa18c5a1029d50be28284cb095e111c46688dea85b19fc38a542b8d6e4edaa14c7590cfe1b1a910c3372441509e06680cb0ecd463e0f6918ea84b45a413f542381f2075c0525421887a1f12a0fc31d04e9507602b84570b3e129a3cdc79b10221e7aa0dc1f702c9503e25a92c4a817180433493890a8d4f3e11585550cdd4f0e2928705087a131a942c4ab0c3949764ad893d0df149364cc89c1026e269a89fd13f13e204d44ff513f826604c452d508780d205bc01280e0a0df01ac140802701c141b65b2808d169d294604683fd14a141963e887f4a0c715b482cc7ed0f8940de252925d095140d6305916a9f8719dc3484fb59022477a7d2c20126f93e7637c917f10312cfe34987a90b25161e3d485870d2d275631189d4966b07840ef804f01512c8e25e84fe95e323ac4954aed8fda175256fc7210e7e19dc9af86f895b30d9409f8382955b18948d6895095131cf433d86f894fb1cdc051830c94a3074c89f8596948b00649264a3580a602b2508c08501064a124dcc013137228445228a7d104e2ab45508a350cea1c8403f808327321a441278259061e294439b837f15121ef422191430c162a3a51ac013137228445228a7d155a1c845508a35104e24944a580d1019e104c563c41f15770cf43bc4aad955a0ee44eb4aad84e6004c4dc8a11148a29f4068802704fe2ab4563867515752b1e00993e901a603443b089b91422291453e802704fe4f3406780290fca11d42098ac70ff610047d2906d20ca419c39e85b3160d2b1e041808120b63fb41e9906a95772ab413988270562450c24884970c1a182c55d8737077226fc4e889c50a66)))) (q (q (ReplayFast.packedGroup 6 0x2b5e98a84de8dfb1c5c03b807b0dfa3c2c51587330e5e2cf452392e904ba0fe456ad30b128128ae785871700ee01ec56b8a2b0e5a09741fc8ad505e613549744f0b8e6a1cdc56b46fd8e2e3c2c37e87310e6e2b5497486771276249c4fa4f0b8e2e01dc03d825d14f70fe452ed0d305e51bf6408871714561cbc52192e90cee24ec49e892711fa297452586e10df929a61b383a894bb29645178a5d128e28cc4d08a63826a4fca4fac25913e9297636982590d2529662b79034943f0cf421246fd92b60dcc34944e18dfa138453d92eb0e2e0cfc50f87310e6e29d452c86e325d219dc31486251276297453489270c0e15bc7d484410b411bf62708a7b25d61c5c37e8a590e6e1cbc50f8a7525d219dc49d89371f7e249c34982e712b91bf637e84e114f64bac38b807d00ee138c471893725d229d43988f0a8dfb138453d871700fa01dc37e8a590a6629a453188e92912139237ed2eb09c229ec3b887750e2e01f403d87370e5e287c53a92e90cee1bf449d82e7124e1a4a531c98712d24bac2708a7b0ee21dd4297881114c53c2e19f8a1e94c73c2c33485e10c1a18045408a630fa61fd2785c62f0c6a298c3ec88188f3f17f42d044e18e2e1cb453a92e9127e23ac03e80770e66296427084e5291229a439a8a1f00f62504452948d0d1a0bcc1fe89f307ea294c2218a5d08822474975833d102215bc0d785a10c36178431791650cad1386a4686d30e2e1cb453a92e9127e23ac4a088a50e66296439a8a1f25d60cf4408807d00ee01ec405862d0c52189417989f314ba29a434684e10a5e1e7c2b787330e5a1cd4408807900fa01dc30392370cd216849a481d50a56112c8bc84c71e15523638b872d14ea4ba449d89270cee1ccc52c8fa90882110c52e948d0c4a521c534548d8e6a287c38b872d14ea4ba449d89270cee1a4c97582e726294bae38b807700f64bac53d87350e5a287c53a9485a5d2250445294849f7f1b4c40886d50dc208847df8a80a91311042218a5d290f181c99252eb90221c5ca448a8125d629d4398872f290e287c52c889f04ae1b8c4938b330d32523411052eba91624e44a594891502204438b92eb04421f8c39f87790da61ffa975d48b1272252c38b873d25d55236221916714b9522e03e807b09bd521e38b807700f6521aa44d4890dce1c5c03e807700f61f3c26f8a750e621cbc50f8a5904ae0bbc44f8965124e1fd446685e10882110c9928a5ca9131b9c38b807700f6250449c88a512961de439f8a75290f1cc450f948584ae0bbaa41c94b0ef1520636c82570e522ccaa3fc32b050951f6015801904d151ee11d8282a8f31c8434854778f821b32a3ac7c3075951ce1b083ea88c310a4230547181fa02aa3b0c525066a1c243b0541f846a507aa37c443272951b6390871b0e4e366aa35c3fb07fa31aa725cf4b1cd205ec72c41918322392aa34c3ef05ee443aa33c13713a951966db84431b31518e54d8778a8c3194c29e52c781ee4b1aa2fcbeb08862fb2a2ec2f728b708f413354598ade186aa2ac20902a5514e3e2843528a31a0c01850cd8f9e433440c544f8c4617bc97d544d90561e727c0ce171f0220544158762a89710ac26584aea7730fbc209511b8486446a9d7c6b505094e06397868509761c32899c25704b22f9285ac829166142ce0428069074a0e748b487c5087a00c23afc6cb0d8e0e943f481748ebb1d7406f875ea1070b1c1854aff8cea4e643a08afea0f31ee43d987bf22d2413e1958280a07b014c05250399cb206147a94fdd8bce17ac2f68db09f531c9c34845d7939a01b403485e30bde271c4f385d70c5e05f27d3c0d901ae1df43b14f8ba7021972766c1eb01e2467a15ac2b511324ee2761c1c5011f039c0474e718b6e057a729c07b046a20ba726d389161d391e3a086a89c6f1f0c71ac7bd0bbd20f641e859096631cd440a4afd830607ac10e4ae5803e00543e587c9029d2aa676184cf1c8d2a7646a88d3220246c4003815e952b19dc38d869294df1efc3dc85da9397237444647938cea1a42367c6cf051a0a7483c879320bd1b3e81e905305221e4c82746cb8d9e1ee436549bb8f9e20624dac4bd0e19267e39b80a30a01263606c8023088d213e0f893ae8e871d0c7278e33037a39323a1c7431c6e07047384743838a06ec71a465b84ba1ca434c44478e661cb4263417d82fa182c22388270cb651143ff87e3289e26b454a874300d60a5415690808e8701ac03389b51d3d196e223882702fa196c4278742919b1ca44e5484f825a1b4c2f087c70c0a1bbc37689c7139a27044e989df0aca188c2998593137623fc40a89290e6e4e6412b899e8e871b4c223817d0bc201ac03388cd0c0a1bbc37689c7139a27044e989df0aca188c33a87210b2623fc49493990d2201143a1884f1ca5233646680370e87111c14a89c1139a05f432d8623131a03bc36985e100ba181437786ed2402271c4ef89d31082159415085310cea1f749cc892312562414497891d0b761aac32b874303d6236a466c17d01b2035403580670c0a1bb442786431d3d213e22380d901aa019c00a802121060a2c96486432071111e0be8605088d212e03480672165111e22392c9109601a40be806b074e178406c80d50c86233442789f9877e2982427c01f002a053c4fc821107fe213c4038a6e93f301a47a589f8909f) (q (ReplayFast.packedGroup 6 0x4c1401882bd01c24c2e0fe841ca60b29cc53c84df104e24ec974ca7f12ca17bc98552e18bde178c67e52b9a752107a927d22115ad491648e893ea47f335c1fb8c04a44330241fb8cda95af344456b8d0ea3e317bc2f88b8aa24b1c8438d8d0ca1d31c6c5394a518c56294286cc1ef23e106860f981a0a18707cc9224aff8daa2bfa723c7d71c8d01c60778070a11b10aca1750898a3a4ed2287c1f90a1d420e28a92b8907303bc41c50798e3651ba831c7312105394e0318e52a0930caca1a504383ea069280ac7c920c53fd628a93b09fe70cb49d24ff18aca4fc27f7c20327653fae39192e09f7f20a49274fb58e6648fa048c0e901213cc607990e89e4f144486149818a1a26024bdc32112f525e601a89789e370164a2e4f098a0a512a596c32b275d2b8e4159304959f07fc0b74a898e364e5253dc20b2441291e38c8a88948704049b34a2b8daa4e624f6c339270527863118b2c92b320944ac49db87e6276a4d0c6af20f1063e2ff818e8f1320949ea47038e0e449227ac33121b1134e0e5880b09c2204438b807900ee01ec39a872d0e66192431686510e0613d478384d3098e146413286151e123c6a269c4f50e6a1cb4399871709c2072c40586490c5a1944381881300ee01ec017801d086609ac7938f1b09a63cac3c4868d1e6113d639a872d0e661c5c27081cb1016192431686510e0601e403d84f50a46131c30a801d08663fbc9a984d31fe51c0e78583011342148c2638615005e10f421c89e08ca301dc03d8a0f148627b2324c7330ed228aa27ac7350e5a1ccc18081cb09c2204403c807b04b213d40668519278a02ac05480510e063fac824904703ae1924337865089eb204427081cb0e6a1cb43998259060201ec263857b005e007421984f50c363ed49a994232086411c33784d30c922b3a328cacf0c522b8a27ac07b00f23fd400e843326a6508c844908d0cde40542698651159d0c0627a8f0b0151072e180872d039613843988a4704ba29ea7dac05104d529ee03b871700f629ec5234f2f844a108a789c4c70ade10cc2d34f0980ee01ec79580791e0e3cbc1bb8edb03aa3c4c337864f04ba28e24d0c07900ee446c7da80df0a4a148416882d3049606bc30d8f051e1a3c243dd89a09f6b131c017843b10fe0b52785c01b003a2bbe16880df098d290e974825d15a928ce0d7861c945f06bc511c61b0f860fba4edc07900f64bc2381c04f26711bf6408930689eb032c06682d1005e131a180c1cb09c21bf438b807d00ee01ec27a87030602097417988a311d61394220844315d615bc2d0860b13b527d6295833501c11c0e27081cb0e05278603c807722360b5416880cb06660cd405483eb1e1a3c2478287bd13431a9436882208e0713d4381499b92b601dc03d88a125b51c0e38b931525d113d61fc83010dfa1c5c03e807709ea4ba449f88eb09ca11042218a2f0ade16844d0860b0786292a27ac6fd0e2e01f403b873525d224fc47584e50882110c577856f0b42278430583c3168d0c0659e87351485072e27086fd00f201f403d89f5039618bc3818a2311c623a4865891b14660fe44cd948d148606bc7858fbf0a66196410881e10602025c04e8ff11fe6148c27a4f0b8c5e18d41148b0503c21f64183881d07fe3ed2519ca2311d2523a513c5330ca9288e4fa807900fa1bf4408871700ee4b842718fbf0a5e522433882110452266c5078a01901a220c0e747038396138450087310c5e27d41f983f91336289c78588e311d2432c48d81af146628bc2b7861f0e064d641f68a2307fe454a519c9f50dfa1324408948b29263efc29986550bc617bc519934b1495524e40882290ce246b60f080fd16693c2e39886fd0e2e01f403b84e52926110c5174a018e2e46b439884e1039618bc4fa86fd10221c5c03e807725c213942718fbf0a5e524c50082290ce21784221860d145e2bd478594918dc24332500c7171022138437e807700fa13944fa92e11f7e138c29794930e6213240a694950ce208ac05594910886280409889c2a92b110c30689c307862bd2a49c07d00ee1c5c37e84e5088227d497094871f7d52364749492a91327d4a4641cb89c227d437e871703963efc97088e311d2432ca449493035e4e5c30d861d0f860fac1f783ff0e06476c58254938e2e5254a498731158152561f9895aa927523c1f983f9144d523e38b895aa91327d438b895b13370fec1fc8a0f0e6227b20e5c4e113ea1bf4408871700f201f403b948f0cd219b42978211020e08a427188ed1106266ca4481cb141e0fec0e741cb80fa01dc38b86fd0a5e138c47688a5110601e403d8731269204b40e589ed07f24b6e12e82f29337132427087170afe053496d87310156524409a81371335524603e807700f63b6c3818ee4a5b7283c8f692daa91f27d4303948b2911523630689daa917178437e871700fa01dc22184e511ce23a449388fd0b3216442c3837912b5522637e88110e2e01e403e807700f62bac3988a2f07f2097417988a3110223ac271852f0cde084411481cf1401276e5a183c313b53efe37e871700fa01dc03d8b1d0e6228e41fc825d05e6228c47584e50882110c571856f0b423efc59383c3139d4c2e370940493eb522c49d89270e2e19dc4fa52eb835e51627dfc60d0886182c5714f0b80fa01dc03d90d305e21dc44ad88e909c5) (ReplayFast.packedGroup 6 0x6d425a84b9055e021425588271c962a2c9d88a069c970f046eb4de5855e02142558a671a02522438d86770dfe24ec49383491056209c1888d031a0a093c9f0405d82f2017404284b51bfe4ea425582af0336523453c930318434c2c6b78deb1ba929e61f983fb184103a66eb83b71a8901760bc82af0956205402e8ceb186e4ec46d6405d87ca05e425a808509920b6407484e914f2066c00a805d00ce01ac0368a67140e51bc6fd81371bc903a616183e5036a05e443e84b9010a132416c850101d21144018468f80c2468a074c19b002a0174033806b14ce281ca378dfb026e03a20bcc87d0d1e05e262ac6a1219920f662a8c5718a2311431886db0e824332347c689010a12d46ff93a9107a12ac0cd82af0a9e50d489f92c103360abc725868f24420fcc1fd8827184e4ed46145221855e4c2a347c68f184b0fcc1fd8c248d1f066c6f48137104e4c142f7868f25fa35e437094068d1f1c846bc835707ba22ec89788fd06f61a3c2cc4e4ba24a392c41393f1244217bc8f2ce4d0cee1b849d986fe9c9b301c1fb8cd89c97335c91f880d11820f741ac83a71991276697190648d1320f425a82af010a12ac34493f514f11fe69ae86928fef137c38c93148d1320f44ec854f05860f941f384e90c2e12d425c82af010a12ac2a8948900ce01ac03686890fee1f343fc8e4b26160fec50b8a130dc250ba725c5e10bde178c72647f9a7322d0459d8a0d0bde1b843fa83fb23c91fde0358069076250f2344c80f1c961a243e287f70ff212924ecc83d096a0abc04284ab13b229e62a8948893b343a453986770dfe20ac413893b25d229e241ec4ab13b220f40cd82af105650d6a1a8c1d28b920f64ec84b50a0212e441e548b87762de29c1c9630fe920f630b883c9bd330946f58c54907b1104255882b104e37a43e6883d27060fcc1fd8c27184a30a43708adea707209c415819b055e4c2c1e093059af64e9497e51cd8422107241ec827105611041579125249e17bc9a693050fea1ea441e4de99c0637ec042880f09564f048e682d71bd20ca4018947d0621276628084b9055e06d416189d9270550be3fa92e309bd27660d982c307ca06d428084b50972021425584511bf627640184a09a61628324ecc441055e20ac4138de9285e27641fd8a13141a282436a8ade93b3522c20d884b26162762a45c0c7045a1072a17ca7314da29e453f86d715bd508e9858ceea70702142558451284537a6036806b00d2019c220882b272a1b2c369849104d20c4420d8de913be2b7c4ec4e4b90461bb49ca86ca82f305e4725530f866a1e62981c34b083d392e04284b51bfe4ea472551cda77e0b5c34480d70f8a049c018513f84860cc416b4e4b9bfe107c19482d70042384e91481fd0841383e24086d10de1380e00d801905ae036c0db4dff8196032416b802b036d37f61db8d329bf7046c0a84df7876e305a6f9c5e9177537ae39092fc9bd317c47254de7a7063ed26f1cc3f076e303a0bcc87d0c2e12d425c82af010a0b640da83e707ca0b0c40a81791517522401881dd8aa2114428041798f621f1c25584c9002a01a4035806d02a20ec42ef81790a5e13a40ee8a8b00da01ac033805d0f8e378c6f28137142e0edc4fb4de59c2e38347078e091c2237940fd80410646144c07288489bc701ac0348dfb1be237cc6fb8137072e27da0eeca5b21d24b845398a610cee1bfc31891cd127d05e6036806b00d2019c02e87c709921404220930302f203a489f81dd026e2a2e57983b715150776035806900ce25e44fb8deb1bd20e5c6f340e99c2e384c7068e091bca142407481fb064607720bccdfb1bc637c46fe8dff1c0637cc6fb81fb02f203bc289810f0b6e0c8c8cf53038f8e296c87492e114e6298433b86ff0aca4c3c49d487d833612d425c82af010a12ac04384ed0142026c43e946f29125234a459303285e308438d8920a91b334c60090a11a01522e60e8d5f1b5a1c6c97e5303989635bc1fd9302a9130afc0d980e0a8df2c6c5338a0715c250be38d93ae90fb0be443e942f03360abc255943528de3074415945da8ba1c6ca444c1d87e60fec60e548992ba4bf449b84df1ac951be042841f27530ccc9d48207003e0382a2ecdb91ac6512e3908920a86b2ff46688cef21431c6c33b83f7214150be1578085095606d4161942380624fd657489ff14b64ec61fd930b8e364fc2982d24f0bde1f3c3fa89631272247c37f923ea5731d24684487d85f2021c0cd82af09564c1495c802b003e06d409081b105ae4df419a8331289a21f498593af083e209c9d883a707e64f5661483b718154ec697e895d184e24dc26f530ba75e3094490c3f325f921f638d944d083a084420f8827274a4f542f78809026e4c3443e88791106259447e88b71242164c32e87a50f5a1fd41ee87731af14ae69d492b910564ec498581b6a7e319dc85053d58e4231529d8c19b055e021425582bf036603849cc882727624ebc5098a17276b1b8426f85ef27674b8ca025303826e0d5c98181d0a76328349d7c3fb026e4fd29d2c7211bc14e6638d872116754e5619a8762a7071e749a9c3350dd61d9a982c2f9010e066c15784ab260a007c0da81b126fa107c4159125104e493c2f787cf083a08449a9934d0fea258c9b3c93925b94d4e602923f14014c1617c82af010a12ac9d492b91056))) (q (ReplayFast.packedGroup 6 0x46c0a4546fa8de046c9a1546f889e05242d35467905a08a42a6866ea8bb00b400e814ea86b1bb4365542f803a09a29f8c57700614f862cc859106ee161a96ec71b25b94f5649b8948a76b14bc4cf523f892219a2612cc25247d4ece3f485d4a7531f942ea539985161aaa9b3c59726bb2404495535b8db641929a7c6d328094c563a086db22d94c4e3708778a60b0ffc40d530386a60faa97ec93925e3252c3bb52e98fae1d0440c52b994561de414486aa9093019442451e5a3ca36e2927c7410dda341a922c7e30d8d47963a08db2a1d31cfc3a48dd09f031cfc3a48db49c971cfc95c4e358af21f12716c3bb198935d633b8d750d21383e08c83ac9c0715e40b493309bf70afc0708fa503fe38d41f544199052307c40a8fa5083130863e3935a983f20a433747af90564c0a20cc7b707d5017602e8179883238b43d780a3096a12e415780850956376c8748e030452089410f81792452392c18882bd1f02066c0d68c1f1bf601647078c2126160fcc5d083c31acd30866ed841f23ca30841f98d7307862e928f6c3f325e14796985880907e619dc8f292450dfd479698985ef0be22eaa7c0c0a30c363e048684e0f9bb60abc0cd83c11af60fcc9824e039c5a028c9ab8c1f03c105e66ed87af010a12d4051841921d238b425c82af095605e47018f81035a06a460f8e0f1c9633c46758cf3057a0ca426f8dfb06222dfc49f80590bea24749894f819f02078a707cddb1c5a028c25a84b9010a06b460f8e0ea1d338b41998e4b040e087c0f04e2d8042035c16b4e0f81460abc04284ab26ae106c188823d1bf601648928e0f1a0a38ae1e28b829c1f47c49899367122d05e625a93951bb644fc05184b9055e021425590dd102a447c30d87b70f6205e40d681a91c960af41948dfb0622012c02c934d133e383c7168def052238aa7c0c1e10c36106c2be93850621307e0d681a91c960af41948c1f1bf5392e16b80e1047a386e1a483109c07376c6ffcd0f1bd70f145c34ddb8f8e4d3a20cc0a3035e078430d87c321a210641f54c1f80aa0c423d7c7af010a12e425a8c1d014606b40d48c1f05ae37ec194831100b2372e2a7899e9aeb4d7437f4c1f804208f41a28310983b06bc3d7c61b07631ed498e405d855e12ac02e861b07b61ed40ee87af263a307c60e82af0956438440a8827261636ec6dc8da51b5a17a41d84c1f99a22ff46778cf107ee1fda3d7c05d03ba186c3da83db09561ebc6ba931d055e2054870882726160fcc1fd8a79183e309c61485e30c6235e639f94909aeb4c7415784ab21c220544139125291a493c97091e5261528163778fb48f5f01740ee861b0afa1efc3dd87b50ac60f6c50290dd21c21eba41ec90112d650123d7cc251056209c25a9395227e35d43d786d10d92120423d85008f5f372c3ec883d026e376c48089731bd64e943708d7906ae1eba41ecc4b0bc620f26bacdcb096a4e5489f84b9010a02840a88dfb057a35d436486d31bd624048f68dda9bd725ac4b993a50bca50126bacdcb23da1f646ba83570f5e376c480896b12e637ac9d24ddb93c2164c2f28dd68f5f37546ed89e10cea1eba6bacd6f1af235d431887411f01372e6e58dc11b9a17bc1d84dfb85ae035c0184b1b82aa16ea581c54d15af18343344a0989221402502c7b5247e0abc40a882b104e2b5a0eec61b0afa1f0c3da83db07d6205450490e103b927de39f916c83bb0ffc16182bf055e12ac41589f707f6077461d8c37187a2c0c61a41dd87f60ffc0ee8a07140a49344ea41dd896a12e404281dd00612c0e8ed917f09bd0776050840b03b927de25a84b9010a12ac98583ff160627dc01841dd83ba4e4a4fbc0a10816106420b89f727252c0e58d8ae9141a519c5814a098c361ed440a87c307d60b0c15f857d14112b5e255912528462b5c48f89632616343467c87cf1bd717949844de9930e476a509d1db19f1282625c84b5010a102c20c8417142600545044de589be1cfc59dc93d130e206a509c1510062212c4d34a0981c202844fbc31100961544085405d80ba0e26416838887631b84390940687130e244fb8e031bf612ac157819b258244fc25a8de5010a37fc9d4939521c21edc3d883b10f8e28241f983fb27a928269858de91412284c09b8deb1ac5284e70b8e0d102e386a504cd791aa236e420081371c190d36063809b069a00c24fbc3e5102a1ec41f383890c2e12d4157808509564f3ca44801500d201ac0368dfb0762177c70e93950f8e4fd450483fb141a284c50b8a0513ee19dc26f87cf0aca0d54595c9431275282603587b30f6201b4368930b14122cec59581370e82386a70ec5530696379a709c741274d37966ff85530cde07f40db802b003e0b5c91483350f390e2604284b5071237fc9d48617055e12ac87087b702f2384c20f487d869651321c4c617096a12e41578085095606d41f383e5058620540bc94890062155404d866f0a02041472541798f621f1c034806b00da29cc53f90e914b60ec42ef86770f9e293c53086ff0aca24ec4a1838b0712387202ec4b5055e0214255887d02f2017454592c11bfe44fc9d48de514f220ac41392e90fee37641db83a71a8d4ba66eb83b7074e35126f2c4ab055e334c6008d0107ee20ac3fb8d02984320ac6104a8b896a2a2c6f2434d8aae0d348d1c5011c9701641884a8b8586) (q (ReplayFast.packedGroup 6 0x2a2e5708bfa940f01744ff8f0b06022a2c5038e1127c22b8461d53e1855e12ac41592d117da0fe49854e1180ba27fc785830115c22ff2503ca8b00ba0abc9f083fb1c22281a9f0c4ab00ba0abc5458aee940f32646c18e1d04ba281a577cc6107fa508a545c05d055e12ac4158a8b25a22bbca2f8c571c3a30145f98c3107f20974221897312b643e448089290da64f842f090f0a8bf20ac968945f25ba4c2c49d83f9124e2faca53d13320f152264939078a8bf1c6c5fd8be508864b7449d893f124e23ac83c84e505d64c2a577c82b25a22a2c02e911b055e37042558aef1c3a30145f98c3107f20974221880d12e643e445288eb0da60bb426e833d0a5e1e82968c1af165720543da861a95df0abc2558b2b15dd4a761db8be6965720543da87b10f66186c0d7871b26164b741fc893b28be249c7e186d30dae1b345f84aef855e1c6c40a87b50f621ecc30d81af1aea1b4c36b86cd18052a2e02e89ff1e160abc0dc815115de2cac70883fb1bb62a2a910cc8d1a4e097470bc3552539384615784ab2761382629280e0965712ac20c84ab2616376ca354aef90560abc2558aef1656387409b8301223637047044e0d86ce101c1f54e0987f60f2440a87b51c22382470b8df10c362034032851300ee066c1f28883039a38341db81ef01ce0c8c9654e1d8e521c9c6464b2b87f64882577caef083331a41fe841895df2bbc1fe930a95df1c6c62f844325ba24ec49386e51f852b860d7814f03c52b5656a92dc951732e46ce825d0e56281e0468a5c93ff00ac0168aee883331a4671872b0823110c1a6c08d12e623ac27241dd98d2338c395808d1401017696881dd25a212d425c805d115a021415f82c3183a0d3450384110c4e27fc070948908162a2a208ca0725a2021445684b905860d3425a8419082220a470e441998422bcc6d894890aa61062208c2bf055e12d404284ab15c233ac6d687cf01c25224545861b0822158c69783550cee2cac96e4a07a5a2021402e88ad09720b0c1a684b5183a188c315882b263a1ed430d94891c3a281a61bcc2d1afe30ac3128c369aff189c3168d7e985b18a4311862b18594b46a538085058620ac1a5931d14ae1ed4263861b004600741f29489084603e49688310a96330fc3168d86a95f360c3168c3aa7ff4ffc1bd54ad8dae41920e4c5190cd1017602e81c9294f20ac1a58a5706160c342638051005e09a2a52c19b275d528e07e80a6a7eb14bc3698796a44f3ea486b9404a40724042cc4dfba0f237de57884e4988b338461ac74902f1295e28c85250f3922b62be81b50c350726415834b188a12ac157805d183a22b49fa81c9069620ac61a8dbb14ae37f261ac34b10560afc1578dc1183a0214255930b25ba0fec49e8c3f130e1f3ca508c390dd63efc3d08799186e14642ae873b098e0384a4488190876102c31884231bf630d2456c34b105622b4622c9770dde489a456c1c9069620ac157805d183a12aca5288ad18ae295c6fb49978bc21794a518c44915b017460e834b039212ac6e082af10565294a56872708860fec09b8a57115a265c6a9835512e60dec4759202932f110c39383fb026e0edca5389731a9624042cc85970bc2265c2b193b2a95b20ac6ce8a57076e349aa52d30b0e364b741fd893b127e249c47594a5295730cc52b949f876e303252bc407083d0726157805d0956527c0e48a571bb633ca52bc4ab055e33bc96e893d130e296c1a5882b057e370404287cf294233b43758fbf0f421e6467585190aba1cec26380e12912206421d840b0c62108c6fd8ce88393202402e8dc1183a295c6028ce30392376c68754a98a32131a0e4c44314e6202425587cf294e341c0e485e10bca33e4a51c575276507261a5882b095607244b194a30fe9072640488e511f60722a53c34b105619d436b8691124624ac20f90cb11d60ffc26e93a70a5e1cec43e4a5786960abc25592dd127624fc49388eb14ae529622190792407139412780870621295e25582af25ba24f44c3834b10560afc52b8ce7294225dc6704a5789564b7449e8987127e247441594a119c2295c41580850dd63efc3d08cdf0a5e14642ae85ef01c219742059202a9431d24a5054a38da61e84571841f0a32041c7d254a1a74e0ffc20f52278f421e6428c9226a93f0d2c41594232616338c221872712e623ac26e84e50a5e021c3d083110da6093c87c549d8dd24912a4dc82329331bbc87349978bc2265c41485590cd14d469a885989aeb2fec2218d74839316640e484e4a6031fa4363525d86ce4dca8d1c6312829370621c8521098d2a2e30d8a0f8f860faa4cbc5ef0bca4c2c6e04991893e0134253405d80ba07724c7c6e50d1319dc38d8389a1ee1a4a0eec4b5010a4c741a5936f0f6a1edc185830d0c360fa405081b308120384010826882f319dc38d925c80bb05e402e81dd0d120abc25583888d1301e403b8c2514ea283c5758ac1261a4c044ed438987124c2c1fd83f313f50e264f9930b07ee294a0eec68907120772344c1dd00ba2644276868907ca12d415780850956263ca4481070212108a344c1dd0d122a2a4c8c1dd036a12d425c82c300ba0abc04284ab131e00c4a4480a10692468a4c7c99713224ec44c754978fc61b42a4ac085218e16842d18433027a00c2a49ca0b0ca9524622a9316a91f24ec4938fc2a91b) (ReplayFast.packedGroup 6 0x1b4c8998692a9434d6420394bca69f19dc38d8a890d26110436985010f2e1e84043873b067a1be426a82f4a29319dc38d8de7924624a449b89690df21cec9a78796943b137402e8a1d1bce04dc1fd862b294252e4a55882b04ba1ca48a48e179c2e354aa55cc2119715286a5c83b707862e628a8c409272530ae98e93cf0f6e088c89680e1289a10246154de780ba137450e83fb0c5612ac6f3871b02f2256c39d893d10564542a2fc5530cdd45468a8825d28be1a228a8d1510e3637f4a554de780ba137450e813707f618ac255882b1bce1c6c0bc895512b61cec89788fd127a0edc9f091811bfa31da982d12d0849379e02e94b895c3021c2804a1d896a021450e8c6907fa1ca45708cc90fb618ac48f898314e6153c415931d0f6a1edc30d81b3225a1e746f3873b260a0fa2570c7290c560ff44aa892712ca20aca508d0f0fce52045708d06a94329cca5086eb1f6a38340d9912ca943341ca5685f3170d2876a5c882b143930ae19a83e8943b18ac2558a1d1856530c0bc4a1d8cee1c6c31584b5010a12aca6283fd102a28743da861b036644b4a6486f9127a261ca508c670dd63ed2a64c73b1bfa466aa62c71b095605e44aa873b12ca37f4a6285e10bde378ca63c5530cd15316a5683bb198d530e39d8dfd0e7645443a48d0aa9831fa423885d4a97b446c53454b9a6b2101c98e911b0f6229a26fec54f1bf945462a79150a8bf1b4c2a787969bfb1bac3cb4de38e9233fa6bfc4e515e21a5a616c52f0e761e5a4ffc60d227113764ff8a2f1afe13746168bfd26b2376c6f14d7f89ba27fc6168d7f105218b466e8dfd2292361a6fed359297d30b651786290c562fec5178c2d105218ac3148dfd186645263e388149bfb18ac3149359293d13764ff8a2f00ba13746fe8bfd17da12ac61d871f07f2256c49e9181187225544938dc10cee09740bc86930e761b4c3728c3f1046517a6fec05d09ba452464c8d83011a33bc4ff84ab04ba1cac1fc880d12e6229447582f509c60cf42978dfd1b76208c37787a09bfb4d646fe4a6598c2384467683fd14c9452626e89ff00ba4522a11c9270d261b4c158524180a202b28a4c4ab1b82490438d914907f620344ad88a5127a4604a11882b26b209740bc86890e761b4c3cb87990a320cf426382f5005e02348f386cb1b0152ce27182f50a5e52caa11cdc10956327464b817910461f8c374873b0f2e508c36351498e36318466e8cf307fa02340bc882312e61cec3a488eb19da138c3749148a4831c6c92083fb101a25cc45288eb297a4d64a5f808d09c614bca5c54bf876e347aa5cc25d02f21a2417a873b297152f69ac94bb876e31c2a5cc6d329670cf43cd52418e36318466e83fd011a05e44b9873b0e9223ac67684e30a5e1bac6bac82b0f2d13764ff8a2f1b82017426e8d75248230c45f983f90e5609744cbc443132e315c4b989551202249c34b87a90cea164462885e12275265e4b9895521f2240449386d70d2e31443d489970b2152968c08c2ea48301744ff8a2f09ba35d425594b31aea12aca5b83f910564d64a10871b07f2255449394a5181a19dc12e858706aa4902a5bcc2117e952ce51794b307f24d64a10949ea96728bc9ac929c9aeb2f942558c051aea37de6108c089aeb2feca1086e517f6110c33b871d1aea3ea41728df6a843110c38e897312aa4c2c475892709ca0b8c83c44dd80ba27fc26e94b31b8212aca5c8e1d026e0fec6e084ab296e32329d4c43b2841323670e8c8d1972110c4b989010b32165c2f085630aca4ea465154b99c3a04dc1fd94b5296f104470e9359244152d670e813707f632342218973076e240463c85990b2e17842f2856315da328aa59c4ab083152ae8c08cb4a7eb32446cc871f14cb256c49e918089bb29944ff805d09b92b5e2ac8ad691db04dc1fd84e511ce23b447e88830b2e4c342b1920f8336186a26ed20f09ba0fec38d813710564fd4a52c71b12b624f44b98901101a22cc6e084ab230209740bc868906f61cec36987ad06aa1e5c2c985190bc2131c873843d1b3234ac3f586c689bb0fec415871b0956137438d895b127a37042558c9102f2460439d8c8b0dd2517ea4e8797284710f4a54520f87f61c6c40688b3026e25cc48084ab27c2483a9faca23011a52929f0c25d0d120dec3d687f30b25483e1fd871b076e20ac9ac8c6f09bb110c26e51818cf61d2437c4e118e3e1c7462f44dd8cee25cc4aa817911d6249c39d84dd27ea3ea2532ca6500ba30ac38d84ab12e623ac6108ce718d6110c04684e498573084a354ae18dd21ffa532c9ff1b820174255882b102a1edc53283e8951715643cb4a658cee0ffc3d987b10e362a2c2218a6507fa1f3c57084dd0a5e30ac8c0881a985720ac39d87490f2e1bac6334ae1940e239a545cc5f07fa31140bc873b241d2996221867712aa281e49386e51f5127fe02e84ab055e281c5328a8b1c220c046158c3a860327fc785830115c130ae403880b17da30ac12e92dd1276250449388a51512136c1794a8b900e202c0dc862d1afe52bc6438cdd0cee4b7412e893b1282249c452869305da1b4c19e8fbe94cb281c61086290c4618ac9f08a6518622a2c6c753e19866364c545c1af10522caa532c4ab055e01741808f0b13fe281c314862b25ba25044528a8b100e202c3f8882b25a252ac5f5833d14c9))))) (q (q (q (ReplayFast.packedGroup 6 0x361c6158d1f076a2eb24cbc3fb0e661cd440884ab190e3274316913d15dd1d2e269825300ba0fec399898d0e6a204c38b84ab0e9609744cb81798c5a02344ad81790d122284474873b0da652ca4cbc8ad04ba52fc2559359140e0abc6c092dd0dae23b649d892716651d2e39a873307f612ac643862d02f22bbc39d86eb141a52ea269c05d0e6a1ccc18082531b821c5c2558c6119ba33bc5fe83fd0c5a02342698cf319de1ccc66e8dc10e2e12ac4ad817911d21cec3a484e509c633b4220852f0dd21e6c3658a0d0946159e080904889a7318466e808d0c5a0ff43e78a65123e256c4b188e909ca138c220852f0dd6127c20cc5e1263d10461aa8d2a84a701743998dc10e6a1c5c255830104a610446028bf3186209741fc8629132d1046399873510221c5c3158419026e0fec269825d0822256c4b9895512522404897837b0f561eb434985930da617843f990e71b3910461fd862b0821134e1fd81370c5652d464644198c561062129c4ab13e2094c1fc8a2d04a627c402e87350e660c042698733115a2044255874b0ace44f461945678956204c39a898d0e66159c3a5c7330e2e30bc61a94a48acf281ca4f44d393e2094c02e873310221c5c255825d026e18ac1fc930b12e6255434482af1102240489786d314464f841bd819b0f5a0d4c3d381cd0b260fa410885e107fe439c33691c30c9a364a129c9f100ba1cd4399830104a6134c02e87351022159c89e8bf48ad3480c495456780ba1cd4409898d0e6622b4503929c89a7134c02e89f10e2e0fec314895b1252096483c44d380ba1cd4399830113e2094c4c68813102222b45038c6f076e44f4648425389a61cd438b84ab183a094c5f891811276249ca534253888618a439a8717079212ac09b83fb11da022c221862902f2256c98589730e961d244948901147a41e42cb825326ea159c2b491e898570d9c9ac84070fce446c1d44c1d8e661cd46458beb0e9218ac1fd817893e3017439a873306021c5c25589f1183a18a4221942105d64b7417282e11bf50bae2218629127624fc49388eb20f20bac2724c1d89563074399881117f618ac1fe898f227a339a4c7c257131d307638b8c2b183a300c8c08c359276249ca404c2b8e662fec31583fd1889307631483fd2841281e3f580851c1a4d6430b8f0b277e497401849f180ba1cd439984ab18be27c422187db14b61bac503899318d5281e02e873509561c5c3998c5f0cee0e1c2218c1d0e761be4503893a983b1cd439986770dd637044c686cb2236288c30b81b3183a1e6c28c84c7087a1b1c3de83e90aba454260ec7350e66317c2218813068e50943f486e518c617949134a5b8e6a19dc3998c5f10221c5c8cd8c670df224ec49e8927130e3ea436986d718d6296c4a38c6518c62ba6318881886030c045174ad78fce0ea252dc81115ad28b6314942093e31ccc39a88130956317c62d844306ce27c43f586eb141a14949e184c708761f12506c7331b821cd4365911b26b127c639a86770e66317c38b919b18ce1be449d89270db23ea226ec6231825017650689f109ba01742558a2d0aa620a433492d10bc22fb461d8bfd07f21c7c12e8677269e248c494893712d2460437c8c390e761e5c36986e9280a30fa516cc21095627c45068a2d183a0f0461f4a2d99de2ff467581af272e28bc30d8ce9055e1f0c96e83eb127a0ffc6f44a0d93e2137425a805d141a20a458188290aa619a42f08c1f010a296c1fd8a2d04ba30d45748c2a986b20a42a9808509561c7c33b934f124624a449b89690df21cec3cb879d0da6501457994c2945b154c60f8829145a30aa52dc553183e20a452d8c2a941b30845064aef986a325a506c05d09ba27c457783fb141a189c6d8931d0f6252841db8d2e941b12d404284ab192637dc8fd8a0d1b7547ee8fd8dad0bea2f028fdc25d0fe61a226fbcdf7295636ea6fbc4b5010a12ac1e08a0d95e60974985817910561a24157873b141a288a649cc99193a324c38d8dfc95df12ac02e84dd13e212d40428c6114b633bc67583fd263a189c57787b50f6e05e4157861b07d21cec0d98409225a03842ab944c9927178464c8c9d192a05e42f487491926325c2ba94c09bcf47ec3d04a1d8fd60eb2504c57515d927c650e84dd00ba27c46f38553105219a49688df7296e0fe412e94ad0e5220a42a984ab0cee4d3c491892d126e229437c873b0f2e1e7419e82f5010e28226f3c9f1143a137402e8de710564b44a56cc2118ad379e60e84b51bee52dc1fc825d184202142558a17189e20ac98e86230f6a05e4344861b0e76283636981b3225a1e624f8ca1d09ba12d402e808513e2379ca5685531052307c9688a0d185552b660e8c4b17e6188c2f783f929571ca46fec6e5280d379e4f88a1d09ba01746fe8553105219a496885e1295619dc38d88290aa612aca5c929d04ba379c9a74dfd93e2287426e805d183a37f4a55c3f9263a1ec4a50929c9bfb37f42f985ef16b137f625594b91bfa188c8a4c3b7182537f6415871b12b625540bc892912ca1ceca568dfd04ba45226fecdfd17e145262a7934e93e328744f88c1d180927c650e84dd096a0174a558553105219a460f85e125a220a404284ab13e24524a61c223225952ae41592d1096a021425589f118024c742f787b50c3606cc896854f229319dc38d91490f42) (q (ReplayFast.packedGroup 6 0x548e9ae8698985b110c6165521803600aca7341df83be0784027814eaa3f0ce4a12551d8aca25c2a8dc0cd0c8554660d79506aa2f27546535515aa021952a21d4430ca9544e4a68778aa2305dc32b550f97a630ac1dc8d44947b245c4c18a3caa1b0cfc3bc550b8aee1f12a84c4ab088213e2a83c3612a0b443c87f54e7829e539a51ec7d90c6228f2a81c63125d1540648e8952a9ff014c0f14d918c523642a7ec23b0d9953ee312862319b953e639f87db103153de48f8983103153d629184c6a9e718bc51954f18a5e18bc32a54ef877632faa5fc7e9297d53b623884a6a9d708f4a5754e988e24c02a5fc4710d99384670894bf18d1539e0ef81e301f202a2a72c73f0eed538e2e687c4a27b0ffc89e54e18fb6206a86fd26321bd4ff606793fca9bf147425a84f8a9bb01749fe805d29b7148c32154d9a96a0fa2164c021049a0b2407054d78aae13f2a6ac081004e2faaa69c3b716c953467068407034e52e60b783a694d729ac53394b8a99f19ec39e86faa99b05141c054cba9962e0c2f68cf4a99717d42f48b80a9930eec66554c5867a1072a61c32901f60d42a5fc72b19c552f61f583ed010652d2a5dc08101060fb2a5cd4b5006252de0d58beaa96b0db41b78030a967020403f81e2a6ff01f49bf54af86520b42a56c2af07d9529e21f8030a94b0fa438187c4878f18941e343b595620ed44f3549f8866131a4ddc73f137552662b6879ea35701848d5546fa92620629b0c67b0e924d849d354538c6217a4a4989ba94d3101c53454218e821b6c3bb53fd81b6083c89853f58c6217a486653e1876a2f5a913c367244d4f6620393590fda52f296fc95512b644bc450837b05e6021c9fe5221825a47ee10881dea3371bb44c951498dda43ba65bc92307fe504a5f9c03106da514a5dac25d21f12d76318916289c7101c210430192ba1f5c3a0863125bd07763908729196d073602780a480bb01743e484e300ba15bc30d819b25d60c043e484ab17e6208c8fd8b311856376c38b81cd170e30146808f0b18d208541fe81dc839b073460b83b516b907369ec862707f615bc4b9888111d62ed48a4919b16e608540e64bb587f62ed40989220a7b335141da8bd2a3f72fcc52c805ca33704c45b94bf380ba15bc30d819b25d60c043e484ab23f64c7438b873517e630146718f0b18d20ff48cd4bf38f924c7439a92eb27b20fec1fc8bf2a7b315bc30d87c9263a1cd438b819b25d612ac1e08d9d18ae32e4889919aa7671ca45f9430180ba0c04411860b29314dd61da8b70a6bf18c4622534fa25e4a763d5837aa4bb0fe45fa5227a97a0fa28f4c7eb0d061f1289ed11b07d11b5e33b91810dae4d7a532cbeb0f7a1b44532911b066e0fb25ffc1d90b4d2fae1f783eb06660b42503c7c913b31ccc98e44118f820fa2180c05d0f9212ac2b792eb0c36066c98e87170e6a1ccc18084111812339c635946b0c5a466a208c30100ba15bc3e4931d0e661cd438b92eb095610445fa83f904ba19dc476911312aa4c2c4c782af06aa4d6460d48ed8f92138e94e931c88230c0402e856f0f924c7439a871709560fec47686770822255498582af26b231f41aa8259131d104602e8301115a1f2498e87170e6a1ccc47683fb131a12ac12e84e30cee15bc3e484ab12aa4fd44c78a070821263e897892706f6459434b48ed8f924c7439992eb253a444a180c05d0ade1f2498e87331b821cd438b92eb09562fac1e0898f17ca23b4601929d18022764372830093b317842f493b317fd23b689988ec931f0f044c7805d0f924c7439a8733095615bc4ec898d115a281c52dc3bb18b527663e7873514b6319c220913d13b1263e5f583fd131d45261fe91e889c70fec4ad867702f2023412e86d309c52fae02e87c9263a1ccc9758beb253a3c2a5f5c05d0f924c7494e922700ba1f2498e8733131a1cd438b88ad25d612ac5f58a07293e18948a44beb97d618945f7925d18912fae6178beb24bb0974476522780ba1f2498e8733131a1cd438b88ad244e15bc92e529d8ab21bf292ecf2d0866131c28c86fca44f189c3168c8904ba1f2425588ed1b1a281c1db8d2291db1b5c4769180a3f701742b792eb23f6186a901c7e90f89466e4b9808d110223ac8cd51fb8e66113ca37854f0b4e013c28051e9811a466e27281d122cb110409685a6a2a334143138c08a27b17842d05113a22630cc3128c4ea22718b43138d92a09346046e94f0b9e16337c3168c009e1718943138bfa9bf715bc02c80550b4d37de3a4918122fe4e9a6f4c6ef10f5324e15f8a7c86031c6c180940690fb1cd443e4c8da2265012645c6f922fe26ea4ecc71b23021b5c4ec4c45a30245fc4cb4c358e52247a616cfc3183b4f644954aef829e0792532c27f0da128f640c8c2d0ca928361fc825d088643e24f8c72708864f424cbc7490fae20623a5c3b718e9134e221933c860319dca028963124a24e434982e125b905e61fc817884a70fe451641cf811a074a0bcc25d0d110176129805d0e661cd440887170602134c0bc8d83295e30ec64c808d04ba0fe44ad89731142220417982f5055e0cf4511819b22ca073a0bcc4d300ba1cd4399830104a605e439a83c1187e30ac60783b516a9138e45088e9127a0bd427186f9067a14bc39d879a82f31d2c26983fb00ba094c38b84ab132e09740bc87330e6a) (ReplayFast.packedGroup 6 0x3d6c54486d3088216842e283b5260200c425c8c451b314b8653f8f138bfa5252278c12f0f8654c2164c5a703c613c4789412f859204ba928c7e90f8a48863409450a2631ccc2279250994f23e42c9412f85c20f0409782c98592329a175d1e9006104be898812f244234041758d45077a2f4a910d131025e488467592e10bca0b2467a52e1825e31945099130a50b06bc1f55221a26204bc17591fb87760f145ca51e1889a169a898c12f18f244c46825161a3c216ea898d4cd05c1448e0969122a21f0f0ca694ca3877a4f646644a138f9e1fce38d8257292d0b963f98178825f0b24653910f2a0a06bc1f583ef078206bc70695310f6a328c15783ff0f9e31e41728a13244204bc98f85e925c233a2172c62329f633046748cef13b218c433b82e519e104be4b189611272432c96e9161095604ba509c91f12b647044c1893d0c5e284c94292dca24711042d4510fa2460b26a6a81af221e2fac1f7911b0591448e1708ca78ade54c2651c717263a0772516c71b282d288e2fe859491cb07541c047a793b2370453242e198f254641708d050f4e0d9c9f08d488f4f31e417095191a0a52dc63c8caf04ba0fe45948dd729a206bc70683eb07de443c5f58d4907fe446c1aa87db14460b249818dc285c331e4a6894b70c460b8465c86770f4e1f0c3db87bd0f820d9c63e8c79197219dc52694d1035e54c443f861f0c5e4ff431f84ab188a32d4472913107da0cd4157911b05ca1b4465d89d91b8123965268a4907fe10248a980e11306448c11288e519220784221808709c91e9e63c8a4d0c4606bc70683eb07de443c5f58c7d07fe446c1649531194e1e9c2b1863119450b260d783ef049600bc1f5840b272e15d431f861f0592448c26347a7aa2e329c09691fb153d0b86a5b95190f4e0d9c3db83530f86188c63c94d105c20fe412e880d11660dec09a825d07f206bca9d82af07da2e741ff8a2285c3188c63c8ccd18f2343c33b94d1035e54c443f861f0c5e4ff431f84ab295a339c22182e1145952b653f8a83224627640708d11081252b417247a7a96e546463c862329a206bc70683eb07fe1e9c6878d5304ba288a3d3c1af07de0abc1f583ff0c46534433b950707f2247ca9d930b13061e9c25594f31039541e0d783ef22362fac88794d52a4206bc7068ccd07de092c15783eb0816448c16484b50c3e28cc3da862f13b20b9468850db8e661402175c36121b60baaa73c73f0dc60b72a6ec57726e55346394871b197152de63c951919e60ecc69b92df835e3832511c1af0fb60d541fc92df23860abc3178a2285d74d64203911b244e1fb4a6842e58e7e53e48bf86fa85bb1ca416e891f12ba1a244a589370ef20b6ca9a42e185d61bfc17082e485bb0b744a5892512723d6c1709534a91f523ca9a42b5862a0ad2a4bc6e5282f1fd486b8f5aa82717cc2f28bc6a77b24242dd4f2f89564b726bfcf2f01c134f6a09894898f334f463c950e85cb0b946bf53038cee159441a892311522a242c7837a82ef05dc2dd50db805652da69ec7c7035e34f43f291f5272e15d49de862f0c7e190492b836106ce0dbc0be882729cd34f60d7871b18f21f1c4139507102a34f4a9887390f7e1f0c89194d507d60fbc5f583ff08161024157911b0042038425a8a330c5e14ac293949721d2505a6d2c9271455200641388009947247c4c187db22a6436c1ff930298f3451ca6e83711856209c3e381af2a6220542b187bf0f8615bca6a83eb221e0fbc5f583ff0816446c63c86231a7a1ce465191231b4a34cc16487d923b60d5425a8985128628cc33a852b0a4e525c6d94d3d835e54c43e18beb0ade54dca904ca3835e0fbc88d82af07d6102c1ff8beb221e53543e38827102a1c5c39c9123059212d4519862f0a56149ca0b94971f0131e60d795310f860fbc15783eb07fe1f1c41388150e2e537463c8c2b123e260c8ed9533194634f412e835525bd54ce0d783eb07fe1f1c41388150e2e247c4c191db12ba24dc1f782af26164d84a9a84ab0e7e28cc31791532a6625dc69d54dd98565464a9c8c79104e1f1c0d79531102a1efc3e1856f0e2e53541f583ef17d60ffc010954129ba54dc51994fb0c5e470aaa0d11b055e102c1ff87c7104e205438b81af0e72448c9be84b5146618bc43085272386525c3118cef1c96505aa9fc9271231251e376894698f3451c63c54e782da539c89180e108120fb4914841ea9cf1f946e084c70bb600742ff94e6947f28fc40e553d8e7e1b8c40c91bd1eb554ce8ed91531a7d32c6492948098f306bca9895070ac61efc3e1856f29aa0fbc1f58beb0042548420583ff22360abc0d795071856448ca9b937d096a28cc31788610a4e525ca9e922107f2328c63c953319621f641aa89830cea255a910ccf919de2a7c91089d4aa7b2024a0b873f0e92392c1fc8cb2a82f54d48bf881e8ff31f94302913885cf208c3f3941685bb19dc3bc82dd05ce1fe4a9a41dd8e360772a23c7d90e7e511c32b553b84ba4b7aa9cc7d90fb6330a59dcb3b2a6954de3998c20aa6b19dc37d5533a3b632947098ca0a77b4ef45f55531835e21fc30f93fd29b554be87b8fc2aa5b0bcca95c8a5125913ce27981e0aa532a6c3bd53e592b619dc9f25505835e5412a93c67b0fbe1cf4a92c2730d5548562a09214a7db06bc9f65489a912255270ec71b1c39))) (q (ReplayFast.packedGroup 6 0x1cc497f55858fd61b42a19c335277e50caac1c6c3260956068af826895ff1f5c57f46038fca180a822c72d208954d605192be94771c6c51d52cd8e3654d28c2c82d230928164118a049f871c6c7e14b238e5e2c8a7f5c6251fd548ce08c8acea0c300bc830519d80c2467254ec1ed259925b60308a9c80e305fc038910112da003c0019232909f01e4427557f9e7203a2abec65514162072abdc3490686038268cc3f71a31180e30187fcaaf3181c336557786ca0e02abac10723a54e8619793a09bcf379c3cb497f92fe5012ab9c311061e0d0c16b5571878a0f045bf4e1b812e386aab7c0db01ba1d8aab6c70f09ea1b42ab5c07f010a13faab4c081010a187a537c16914dd559e9c993e0aacb1eec3de812aaac7026427e40f781ee02a2ab0c7c10f720eaa360c6c10f89557e11481e4aabb186430f92c504120382aadc7eb0d99556602b814eaa171fb4a855427a84e1e72aabc63123ed4dce1af937285db0acc176504b8c6a0f6a822c74f0e1d38d63f48e349b27020404183ee9b0f364c6d886251b0d364e31186291b253c7678e904b05be4112a9dc0852a75555610783eaaaa74e4c82c55518a3a190aaa7c6230cb93c4e0d68f1285a70ca416950598aea4162aa6d2570c39552e194832f0e1d552619482ceaa8f08140b755458772550e1df8ccca07340e40c6817b1cd15506102812102d954ee2198030aa730fe41f98c80aa67057c00388daaa630d2c188527587e649d2a90c33305ad546637b82b6aa2f1f0c1c0550f875a0ea4105816eaa0f0cdc1405505a9b6187aa79c33b0ecd53562db884ea9a70d7c1d754d186be4162a66c4b909f10ebe1d783a6a95b15f40d694ad296f53d430f54ad8c32186c26381ad21f9525e0d4861aa92b1fac9c987c4a8a30eb4a0bc1250f894ff666d82b31a1d4f863f68e34a7bf1c4c3a982cea7b304ec01853ab86c60d94018539386d24e4a9cbc5c30f894e4e1b58030a71f1d9c3cd530586720a02980c62f0c314bc60d6861ea5c32b641c1836300614a463f6857906d61f1290fd0c7006204f42d15189814613f2576caed0fda1f0c1d451558bde3452893c1a90c3d44460b593309d5f3abc15682a9052e3a52887c7e7221d047608e811f0f89150e3e78542a21f0dac1d450c3846a430a824c09703c13c4e2be861a9c2f10249484de38e6243826cec09706920c326bcc73f22292ed61fc8bb499730ffc5684ca38a4e129a645c5ed1785276601289d889d713ac40a49958452265263cc5db253617525a0c2af168131160d7861e97d71eec8b54b4189561bfa535c7bd228529962a5855f272528ee33b86f8946f15642534a1fa37a207a4c6c4710c021292279c73f271e5012170c0e905c21f0c3db84f3105220540d7861f131a280c114887f0c7218dc52d44f385c21edc07484f314271ce487044f38f6e1f0c0748229105a20540d784f30c3d276600b814f2965265630092368f4f095c87c479f924a4bc23a5c82d0452487a170c2e1035e03a4416822917d60fbc0f0801b275610922c5c60d246d162637789588aab1f648b088188a871f643ed8d4089e3287c3bc43e38fc6209430686ed0ff90b860d783eb0812102c170436d904a4f7a172c98310350b86a6a80e9035e2fac893802101c212d431b8a328593462451542538aaa150c070412f847a4552074cc79025e0d841b384f104a603a4680425389e204bc1b7836d06a61f0c12982c90bc2168c2d0812d028611041708a13146e28ec4ca42e184a604bc3e182c90bc2168c0a185a109e20d841b6844b14d50b2617282e104a613c4097836706a61f0c0d7887f2a62187c31f82c90e9604b43cf42e58f4e0b8663c84f1025e0d9c6a487c306a61c6c33b825306c2341465787db07f209744c7898512762c9459481af10fe54c430f862f0c7e12ac1648f9d29f2412439d83e31bb1094e4ec825305c213c4097836706a6299417283b71a5e16242c58a1294cb04bc4ec82e109e20d9c3a549d985c213c4097836706c238b2129ca6505c213c409783670f6e1f0c0d7887f0c3e18bc255874b076e34bc1298d791a4627646a34a6585c21e9e278812f06c20d9c66287d50cee1c6c1b687c10f6e1f0c0d7887f0c3e18bc2558d791f3a340c39d87a71bc513c653283c114ca13c463c8cb907f209745a094d1168a3114097836706de0db43e181af2a6221fc30f863f059204b40a18e170062189425c8d9c94cb04bc1b084f118f2343c3e18a652a61311617083c1025e13c417087c32a620d84532cca3170d29261089110942709741fc93ff151113c62788a49025e0d9c1a987c3035e4e5c30f863f14260b240968a65221e1e7e12e83f906f622bc4948a8908821e7a532c7c3272e18fc0d7861f0592050c255862f23ea19dc38d836106de0db43de8a65191631146bc873b25c20ef44d38f12a5c30d9c1b08a4f198e0f8c6654a1394920f045094a5b90564c12509c12f14920d9c1b08a5b025e29241b38361142617bc7adc3bb1981284e5098a4894cb1784a2b85a30b42050c4ca43e390561edc98e836706de0db43e087bd028600c42398a650d8e0f8c0ea878b0845292627882e1025e0d9c1b0836f06da1f041a987c318f24bac0d7861f0c7e0b24096814325c23d6c5248f129eb712ac31789ab0cee1c6c12e83f9131e0dec49d8955115e1be431289290e76) (q (ReplayFast.packedGroup 6 0x1e5ab21c5592bf559061ab82b307b958fe3ed840107ee4f8ab1ecad1237a2a52b1dc7310cfe1c3ab1cc2c7059a099aa92c7df2a4956deadb947f0f3158de0fe9222ac6b0cf47d85633866e45cc13f824506fd58c612b8a94ac5f0474018562d8f920ea41d6820b28a240540b754558c3e515430c562b87fe0f5a176c3f505d958a699e9382ac4f20448b35625809e02b2b11c36306fd559eab38030a74314ac9d056218e420a841539529aa521a62519c4bd1465587e2958523259d55561049554ac3b181c22b51618f92205207bc7d922c22072023c04701ed586e9fc85fb2c33015c2d05135a182159489a561788020d641eb56158e7e1beab09c8c507761012b08c0570291583e29595f6a08b19fc822560d8236047c30d560b8daa1d043eb9114ac13154c27c56078e9e4b3aabac083066a55d2782c1c503763c12b02cdc917ba179c6db5603897210fa7fbc07b00f23fdab00c23b073e57fe19b827ea4f30cd416b50ab8c56247a83bc8250c121ff2838d0ab20e21a7483b50ab8d421a7c8554f599eb23b627afc76324f21d927accf59037a3d7aafdc6e52bf557f612c825718b557ee36c86e31bbd22d645a80e0abf300e490055f786761d8a734c1810326065c73455f5a77e0b3aaf9c20707ca4aaa10cc1eb02fe0862af8c6b5050157be9df911cabdb10b4286845ea39b0ffc8e655eb8c0e168aaf4c519293d579e0468b76abcb0d641ec55e3841206daaf0c20d02e542ee0c582111e9642ea4ccc84b13313c1e03d80791e0d577e28585151e79576e0f595daabbb07ac0c095dba46205729ffd3ff0cb557661c68f94abaf0e3477955d5809609a2ae9cb830c622e02ae8c243066209faae7c11923c605b2ae6d07f2b97012c0659196aa8f0484aa355c98092053aae3c521087211d2ae2c265248e570e1af80550701570621994f4ab7f145c2858654ab7b204418555bb8e6a0c2aadcc11902e156de19c8284ab6b082c0b941c98c6e072430c55b38fd211c436855b18786317aad7c5050a7556b602c826a8c07209430155ab8c4e5052ad4c3c516d120f62b285e5107a164aad3d2fb0f460e22ad2c14522bd10f63df861b0c3e10f4a7a55a3828a4d229b9c7cb26e556863978ddaab3f1cfc3cf8a94958f1d045999589124a0ffc4a58ac6ab3b1ef41bf559bab2e2b42accc40d083d565e1ff8b1eab2b19fc3645593a18e1682ac8c40f0839563e1ff826f0751563649a8986ab17131430c55899c2646f4515545787ee247a7d8c677125224f47d8869289e31cfc3e7842107fe2b444c3883b09e151061a593959056108a9c4c54f0e660d1453e899f01461144188823d00614bf697e86f8a6c70164a9d44ed89da4d8a938c917130619543b788189f1708541fb8f8aa4771cd498e51a583fa020408391a4a47303d491c5145a2d20a0a83fc23b04fd40ae28385b324fd3a7e0818067041e48ea536c08306620382530c50d085a1172527c1f924e1285e384939493f3211490046df94c227e450b85e101b2035432183b505ce0f043188a4f0dbe2c549c44a4f80d601a452746df8c6201b4035897f0da61b3436f8a6c94c327e41e08a60961319fc97f49f99612271c4fc8b0996123a7c7ecd58b05cd3a7e1df8a7e961340ac1734a1781b2035432183b505ce01a40338a1716123a7c7ec902b93ce515c0be4fd98bd640e274fd145161d2c2603480671612271c2fa9038961301a4033806b0bd240e4a2b907f16112ab63918aac941f06bc5074a17803e00540a782e701b20354321801f002a15bc30d958902fa3a7c5848a1714fe17a40a480691fb2075481589a6942f2c240be856f0c3601a41e0958d142e51040ea8fd913ce40ae0bf902a9d3f05f45308e9f161d563600f80152b19562617383b50c625624530558d83720522ac4d45707864514ac4544185ce17ac4f3520f87fe0e9a839c625123d3eb6087856b0b753a7e1e189c698ab1c242634a278c4a289a598cb3101d10ed61da83c1241d16e62b285b8876b0b9c1da8a6101b20354321863120e60b9c1da8a610c62036406a8643241e17a4035806900ce315474f958d1f59293e1ff9441074e293aac6c185134d315662a8a6d0fd64e2262ac6a518a9483e1da82e7241e29fc530958b8c6205f210cc0eb0431515e31889c6a41f0ed43dd82e701b2035403580690c86515c0be8b0f07662ac41d383ff080e476c564898306ae0fcc45c920f07b1515eac487e70766515aac4c631161d41ce036806b00ce3afc14a9072a8af18c4548544180d601a41c7838d1f590ede87b8fa8876b1fb43f283b7076a29fa1dbc7ed076e4e2652783bd134d0ede3f683b7078626b2592c5fd28ad2c560358069152f1f043dc83ac94cf0d5c41a49cd8c0a4e22173c2e7152e0ee44e642e7962a2c941738a66a86b1c6c492893916663ec6966824f055e0c2a737c73510560d2c3cc4af991f64302533caf914ce0efc4e64af99cde2be44c98b2507762a5c760c7eb28752be657c8e6f0d6250ec54b83bb0dda2c92737caf901b2035c3b24b1f867a107a57ccb1f15f22c9458ac3c513992be6a1a806b00d2019c58a874115f23a8c7d8818513992be60be862f00da01ac034806728820a543f383ad1cde3b043e185b726622be295cc6750e42260c4c28987124a24cc41d92b8a86b01b40359434ab0f4bfc1638410a5ff) (ReplayFast.packedGroup 6 0x159c1448edc8acf125477085152d0e1274774927f11aa44049298ed714da159c1c384151dbe06240fb816294db0a2c76c428981fe465c07f84951dc25a1c28a8067003a012c76b82891db21274774849b24fe3b9c46888d30ee203d48db88f30a7614f42648f7d0c963bac101852329ea29b4379936d1db51736aa68eef252a37c491c8edd24a6219c76b87ed082a3b7c1458ed9073a26843e285cd2bbf205c77552399dde1454b4380ff092a3b84214845d11a623cc29781ff2bbe1dc407a92391dd214f47be86450c9608b4775861503c55a1e2d596871da24a560ff9294ad0f16ccb41529581fe4a540b756858b5e5a0e24e8ee8ad030a8c76b567fa2e208ecac0567d882a3b7ab2ac0f50eea14f2b0ec0e1067257a61498ed8abbf0aa4ad7c49d1dd9565638487668c2f0e1c20a8ed50c2e07ac0c0937902b9553624d8ee6aa9713a4af44e9f8a1a141c7728ee7010a3a7aa3bced5021607b44308edea8e71b0c3598ed928c30a4c776542d854e38ca9fbd3cb1db54fae14e8ed69127224c8e5c2971dd9224e24a8ee10912126c77195df0d4a10a4449807b064a1a944bd8515070e219c76a84951dc210a4031849b093a3b9c774845f01e6234c47991b1250207bc0f48f7d217b3bac30a8ed29f331ac49f54f8d86fe457c5b4c055029517263938b688b8317242e087c48b97172c2e791689cfb3e6473e81851f193e660cc90bc9def03ac8e542db9f320b8c16d8ef69f333bc416f8f98a7bb4e4c99753db82d61fb42ec53cda79a4f6c5f6813517c94f6e098813318c14f365b58b4b026e2d8a7bed3cd1efa133c77353cd89ae132c772533f82fe058a901c529240548263e5823b04d1480eac186c3005e11d28c9c1eb0b66058a86bc50728c142ee087919c9e53142c79450ad80b2115a4afc0e512bd41c60fe82030c3505460278150a097132c7a586f71fc323c446e84b09eaf015c0a84f4b899656ba795cb01061d3ca6077853d24124802788c7b10f6e0eb2787c1b328e53afe3a795949d6f467c4b6800f08b93ace7599041055a3a0a759c2a105463a82753cb5b187204d46014ea395ee0382749c127036d3a1631196549ce71cb4aa587530f3139967a590bb2159398e315862d1b0129562b6920294530514a594a21945229541fa8a209c87021404192769c7f14cc32e4e3b84ce4a92597c607246d2c4e38b8a1127b928a61f983f914512c0600b802704d10226372808915ef034c06780850102553255fc07f010620441874a4d85c60b7c7b440898112034c01486d3149a180c1f18474949b2c045978a4d01062afc8228b4501123d8456e8a03143602341f88459010a01fc04180811356412cab4861d15ee2c4c3e1862f0ab21f646c98acd05663cac79484cb226a179c4f543f18c520fc2597d3e916012b4e3988a10957f1b6459c4aa7810a020ca164aa18f7a1f043634a41a7ee3d5a512cf0f1fc207047ae49d780fe005c041802704d20c220cfc50d144902261568088833b06740cf919290f71f9c43d480583823c42009ce3d00251ffe4eb87ff1c720b6c71f47ff85be0b8c74341a18f7a51da044c1a101110fc64d58af68343031400b9196811302243ff86d30db2511459c40898ffe201436983f101121a841588b388113034406980cf0106020404487650ece398c3e093b91c8502260688027050e021474c850d00fe38ec0408e7301063a4c03280cf1cea3a8c34e8b2f0e221c54398872f0f82290456993b91542023404481a11d2d2a860408e73019e0094089816d1cbd0fc63dc87bd01a2009c14380cf010602049dc83f11542398c55f8aa69cc7034c068808501064f6a55fcb2f15861a842008e9695434f340688027050e034c04186f30ece398c7328e750d422a842008abe9ceb3a4c37b8ea29ccb3a9c37b8eb69cc703440138287010a3acc7328e9920e20e5c55047ff810a020430e87ff01a6033c042808124ad1ffe04280810da6187c3dd87bf0d8e398c06980d1010a020c369928710221ffc580421b837a086a72ac8d308bd390ea5d90d69c7b020c040933e96031b8c5a449d79c7a3a141748ea4900b20144eb80811cea01fc7218025002e2c045018a1b135607040a58e5493af020404280d3019e1b4c3f189d6900b1b644024e638052005c2ac8f61094e2c66b0e84a29603034c067808501022ca492b8081010a3afc3188b130aea18824ebc7ff104a5532402c0d3019e1b4c59c89d7100620143f28b190c862c043188ebe93af1b4c06780250c0a275c0b78b011cc60564a228aa0acf71cd46105679805a15ecaf1c61f2bc61862b3bcc3f0c46313ab3ac50109fa11042558adea9b359cc16194d8ace700c40da94bcace312d431b8618acdf1cdc1a1957b04a612d427e566d858e418cb35c30f01f6029ab1cd0ff26660154b1c566987fa189c48f566788863f0a989c721262554ae32781ef04391a5e39482f52a561a5ab32d2530849598e5eb8533177159861df8bc4acb7596c679565f8c02597631a8668a1af4fa40094e01a1ae28aa4bcc9791c01596e2218ce69c5b0f047165659857e0fa2b2bc25718c92bc639384e715e21a626bfd57b1afd59563128bacaca708a43365651858e4d62a97c71b2a5d502e31d940aac9f36ac2fa8bbeac9b09745c5564b8bde17cc5e85649987e04d460456478bde17cc5ea5645a742)))) (q (q (ReplayFast.packedGroup 6 0x38ca347c1811da9091601c8ed6845f08bc768820b041a3b7c7758245105e5b6c2e64245845e3b440ff8ed501920914719919700963b5c0cb82a32b5e3ba2122d6cf045f09141178e33030a20ba122c0c901b609fc00d8245232e5b4c719424581b609fc14280c9048a036c13f823b1dae0a14b6c8ee301b609fc41795d11db601ec11d8ed703ce3bbc28a83212d1201cc76a849d09363ba477385b301e63ada117c22f0d3601cc76a96cd0d6a1adc7778ee30d1e060cb41468f892a3b841c380731daa553428a842901e61a3c22f8edf11aa081c107910126f2293c77556cd9dda5a04b61422f8192036c1178280a4331454777482f81b638cc41793b72cfd20beb648eed0d6a3bbc4178ed10416083490c482fad923bb435a8eef0d6e3b8c28a96dd2d9a3bac1078203105d5b7671980db04fe08ecb3f482f905e3b52b66cee30b6e1a6c0f3838702c621b446c96ccadb7032406d91970036012c1408ed72db31ad4b4456d783fe065c76a56d59dd24e2c0ca81ff1da95b4e0c98ed503fe5b460c28ed0ad9f3b440ff81931da95b362db8462ad970e3c76f482f9c6620bcb3f468f83ce0c9c28a868f0b6e3bac1048ed326f201e48ce468f92da1a3c03d800b1db6119434d93ca905f5b247768e3301d6036c11d882f28564edc771869b0d6a3bbc28a92bb1dc20164ac056c9855a38cab46c2ab1c654866aef8ede95db0bdc1a8482f842245c420e42458d6e08bc7768e3304760a9476b422f8036465a0adc2431db601ec11d8ed71da2486419b85b71dd6083c117869b105e0914772815b1dce0424b46424584f6090c1228337041e18549dc482f9dae3b442d98ee90b6e3bac11780270042038428e85231dce3b940ad8aed1c65056e2168065007246bc41c88d102b620ba90cc2431db608ec76b85ab005e009c01083211dde48644308eeb0b6e3b8c36196c58a5211d290cc3211dde0c5476e92190b815b062918eeaad0304048cb96811dd95a9e9e3967f85423b5a3cac1050f2954ae07781932a5540ae2448eec808b011421480f30a0e019447988f711a640ac93f845f1da216ac2d7869b1dd64f2c1068edb00f608cc190883110b60434a0b8174965b3bb432796548c2f26841d08df107321f1424a8ee108520cdc74f80731daa237c772845f11aa440430b4aed854656ba433c42d08bd205e1c78ed080e70a240398eed05460aa476b8edd009659fa2e6c8171ddd11862438ee285133b648e5807389123b8c14496c51dde3b7c2e68edd092a0cbc24e8ee11dd22cb476c838d00e6219c76885b303ee5b0443688d908c249fc28196a680e7019c1d381ff00e6005c00c93a115da05ba596c7850d6a2cb48ae86f0ad8f125477056c5882a173476e568180965a02b61c2a91db95b062d9818902c523262438ee88e9b037c06d88171dd6190c32286650cbe3b547748183043903d61988edb00f60cac76e83391dde018418980f50a161dc442d8853119221bc3a686f7102e3b9477586151da64de4b5fc3d3034941ee0fb8061072e00248d891c9111e003413a4009800e002483d5207ad7e03d403d83130b561a6c2388ee300ca481ab5fceef0a2a11c4771541783d607b4768839f1dbd486635a8eed019a032406580c5243238ccb52936ca4331ad41528eec95fb048ca0b45c1820238cc0848ee701960a5476c85c12d7e0a022e0c1011c660a5476c80cb15fa3b8c2e0828095fb041476a81011c6605fc0f5807b00be042477380e3019a032403885b72bf216ac7758841108e210c46d88f72d3a0c8476f8eef21e61da490c86428b83038c0808e3302123b9c0828ed5052a3b641228247005e05fc0668df108ea170477495f90ca621144458afcad7f37c428285070a123b947718eeb0b96571ab5ec3371be200ac09396bd0f8a4f843f48286ad7b00ac19b86bb0501438e28490e2ad773b9c08196b989025ade71996b585563bb2b59c7090c3d5ac60808edd09125abe1548eecad5b1bcc16b553391e623bc8d09532ad5702140448ee51dda126c77396a98912237c77156a78d361a843b287851dd95a96033810101c15a8e1e481b9036d5a860f6831911b55a7e0f6807b063e030c8c788c5037249942028ed3079206dab4ec07b063e46c2b4dc2a71db95a661568eeca8e7141c28285090a163b8c7728eeb1dde0214ae393a128e63b72b4bc2951db15a5614c8eeca4570c5c18e8edd24563b6ab48c339065e3b649bbc28f1db94dc615382ad1dba26847765281886a4dda46fc0f3085a0194282807d00ce4a0476e95f12d22237c47991b103da07bc0f581e91dbe3bac7688ed302424dc486b91f91dd14dc604085050ed21dc4777886126e25a1637984b2a5035a14775849527223b8408080f30a0a12748cb8ee900324a0447988d314c240ac2d58ed12d2708340b75685892a4e4407985050c9e14e447988d32d0a2982b48c8d314c216acb4881ed03d607a476f8ed11da64dac1cf8a6cad2357c4032807d0a0a03cc46d88ef093a03cc2828ee92d224a02af8c313062a0c5c18d8edb1db23bbc12195f0ad2312549c8568f88be1a84776568d853a3b72b45c23b1dae5a261518eecad0f142c77754f59dae4db614f8edca52b040476e848924730a7c7764e9f8a263a7c77545cd8b9a29b61478ed88b9b0a2477783390d6a4edc2b3c29b1dad0a2639d85cd1da2) (q (ReplayFast.packedGroup 6 0x7dc03080ef00020014001803902ba3b5c43691a1278e236434d89671dc61b0c77786338a160c9c8d840459dc618cc34d869d0d4a3bb476c849d278e3ba476b80450e823cc2319c64f03de3b8c214850708be2354469890f11e63cc43b78eed093a3ba42d786328b833b8477184290a0e019404280ef037e148c35f8eef0ec23b542e0806702025a9490d9229065a3b6476d8edf0d4a07b472a969c8b83021429186bf1dde1d8476a8ee31dc206fc6f88e3311161a6c3528ed9278e0cac90d8ed700b64f2ca3f82811db600ac2e0861121663b42445c50701de064c95d4761837e01cc08287611c651afe2918ee31dc214bc0df832f2d4a38cc25184a10d7e3b540828761a4365a5a35fc785037e148c19796a51c66141c0778df10d7e1a6c95d817f1da201a42e391f92bc2006401681250d5a525235fc03b0852141c03280ef0ec243cc76d8edf00f607b418f91b110a6210c8ff817f1da25a9c8fc8ed9021a394a2e7c91311b23b8432980ef0a7e3b8c032850721ae10a493f87690ee2117c2d78eef0d363bac3b090f31db63b7c03d81ed2d422214921453f8ca614fc775850903de3cc4b2a87711dda3bbc35995c70b5618ca29fcee10ca614fc244888b1c663bbc01d81950ee23ca229fc43900da194c2f080ef0a5e37c477684a90eea595429f850b09923bbc9e188c90c223b5c02585cf2d8a1afc35c823f275657522e7c04b00da37c42e79553047e27b4af4488b8ca60844077852f00da0cf4244847b1c663b840ca91ff108a211c44588f711e20214a3b821c91e303bc2978ee51efa141429c48c9a472122414e8e32909f14a40df832f2d4a0224815468d865e474a2fcc0eb032a48022fbc0ef082a3b540f7918d2a551186190951885cb25b422e42898a160a22117c1bf06260c6c117428983d6018407786530ede54cc29e422fad4a3b72102d187283d06fe8c98ee701de213c771822f1db206fc2848eeb041a083c10482031da23b7c7698ed5072e0814719817f23320a648808eed108a1a32138d1ff1dc108164278ee3119208bc76c91931dce06fc2848eeb041e3b7c1068ed1072e080c76a820926f203bc32981832bb506fe8c98ee701de08bc76c81e704e20a2476a96e11c6608144788edf0416081c1078ed11da64de4775864f0302118477485b121b2467c0af81bf064a21b447b890d1e6214e42fc85f70e4642ac3e782e488c35b84719884f08c123c68c98ee701de09c4b708e33040a0a2476a884f1dc608bc76c806303ce0c8c061888b11e23b441068eeb0c9e087424396d71dd123c61178ed900c6464c77380ef040a079c19191b1111e213c771839704ea0034243919d11df060c7744205a3263b9c077884f1dc608bc76c807901723b4c102820704123b4476f8eeb20f616c4464468da3fe11ec7704289845e3b6414484b1852a38ca077c0ef01e65b3a138c69b109e3b8c8c98ee7045e3b6406e80db04e238cc0398ed5091211f42438eed1dc23ba434f86531dde25f44278ee3045e3b6403181e70962571c2d5868d0186243c32086331dd51a361178ed906463b7c103820f07b512c68c98ee7045e3b6403181e701b63b947be842b0a7223c447788dd11b61a34258831d062e3b5c3798edb1dba08f417b82d084e339c411782711db139c64278ee3045e3b647388ff521c73b8423d96949feb5b541178ed900c6079c8ff884104e6218c46d8079000e3b4c0ae82051da139c64278ee3045e3b64242969492fb01ec03e8edb2b2a3b92427d1931dce08bc76c806303ce037406d8507109e3b441058205041a07fc76f8ed31dd63b54191807901e646c44698e711c66438c3b4897d0b5e3ba47fa8eef24621a6c3b2523188be0a642148eed09223b827fad1931dce39c4719822f1db2018c4278ed103fe3b540798507040a3b4c03c81e704163b7c19191b11086234cb6986a52402001422f497d845e3b644278ed104163b7c19181e7040a3b4c03c91931dce07fc76a80f3041a3bac03190e30ed2141c8d888d301ba036c4be4e71a3263b9c283884f1da20814769807903ce08bc76c806303fe3b54079820b1dbe0c8c8d888d3041a3bac06e80db21c61da48e58ee90b5e25f62318ff50d361d94777484fa3263b9c283822f1db2018c0f38e711dd225f476a80f3109e16dc775820f04123b7c769937906460e5c03c91b1233a234c0bf8e33239712742498eed24ce3b82427d1931dce25f476a80f30a0e472c76f82071da648c40c0884ea46348c48c98ee712fa3b548e58edf041e3bac327850701e601c47198e711dd208bc76c80dd064a0c747778edb0926118c77088d311e614e429e8f7d0ed2285a918d1cb1dbe081c7698079041e3bac8c98ee712fa3b5428380f3045e3b640c0827129a9472e8c98ee712fa3b5428380f300e238cc7388ee9045e3b64191907b0d4256ba4bed1931dce141c1178ed9051207f410182011c663b4c7758edf01de16dc4be4e71a3263b9c283822f1db216cc7388ed5051207f41008e331da63b7c077897c9ce3464c77381e701e6194c0c192311ce1464e1178ed92dca472a738c183045e3b648c98e712db55b96b70849b1c655b8e2408ee2adc308bcb4b56df85323b62b6ed3bf05ad5b6e1cb8edeadb303c407696cf9daa01cc7194e7183ce082c103820f1da24de47388eeaad131adc140482f830a) (ReplayFast.packedGroup 6 0xc721d1ceeb0a4e3b8c3528866863b140c25982bb885a10ac7718ee108fa11ecb4a8e328173140c086802b0a5214ac2928ee31dd63b94821842d017100461188ed900c6048476980790246003c086802b07fe07cc008831f074621cc18e85030a5214ac292885b1dc63bac77288e1208610b41e982bb09650c7600882311db2049409180251be20c747cc8eed0abf06fc14982991dba5a94719431d804a007c0df80e1074621cc008831f02423b4c0f983ff04623b640928123021a00b4015855f0c2e3b942e9831d2d7e3b6a30bc02d00221ae430b8ee3063e04847698079001e07cc1188ed900c6048c0928025003e06fc070855f10b6238421696850ecd1ae609081250c35174e03186f30e12430c76d455f8abe3bac2898ee307b65b122afc1bf1be2185c77185071dce157c2868ee48abf1d942ab855f27861f142e986428c2f1744b6243a380220c7c0908ed303e608c476c806300f20494091800f003e00940df8df10186140c07083a31dd6185c28385051dc63b942e886b92b8d185e00881211da607cc03c800f04623b64031831f0186009400f81bf0a0603841d18eeb1dce48f408185179dba14461488e32874714242898ee71dc60424b5d8edc863f007c01281bf01c603bc070851f1dcd004600f8025037e3bbc00880e301de0384773851d2bbd0aee379831d1db5004677781211da607cc1188ed900c601e400782bb063e21648d8918711a60e8c2d585111dc61a94232801110ad14462e895de8747577c1188ed900c604847698079001e07cc18f91b111a621648c3802d253e3b8c352838d064749ec13a431f8246048428b85150a223bac7718ee5221a571a15dc1bf05761fa43f5817285773bbc0908ed303e60ffc1188ed900c601e40928123001e04340158df10f8a19fc18e8edb046a0f4c19182bb0dee3b941d1831f01850e8e016801f004a06fc281850b098e48547734323821a225c18fc87303490c761f582d6846304847698079024a048c0078df104620e1c1d2839f0f8a3b7c0f9831d1dc6019405980bb0cfe3bbc191913f0a2a3b6c18f832590b2231c932431f8032038c8cb93711c650c76118839f1dbe048c0928df1074a1f140b4802d0d7a5b1423a8eef0a4e577a135c6bd0d8a1f1205cc4b307925ab2007c313005602e4007827e848b06fc527815d02ca3bac2d585b30c863ba4330868e817b3b9c08481032d1a3b72007c00f1dde02e46f8836b017a15f405d40bd81720c4c059c02b0501003e00780b9062600ac39d832706423b7c76d80b304fe0a049678731080e0b3a059c0b9062600ac13f800f06423b6c385831b1dba0c9c76f873b048a3b8c05c80c1017a02cc189810d00560e1c1cf83a11da20a0434d86c704d638cc24d86171dcd09ae0c292bb02ba3b848808f1b108a57e476b4245801e02e46f882451dca09ac7778327063a3b7a135c02d005627b4361870506d609aa18ec313017200ac13f82451dca003c1908edb0e1602e46f8836b074215f43e24245801e02e4189802b09560c741b5831f1dbe0e7c12283251dde0c8476d911d0e624b3c1404325805a1b0cb6285792d7a04aa18fc36b001e02e40168df1064e0c7c7778edb0d861c1c135d3e12d8909161e4831d070e02e405e810d073e3b441228e3300e63b540c0815d10ca21bc13585290a4e3bbc775832120863b6c1f28ed284d70c4c00f8025037e5ac407042458626007c01281bf048a3b9c4b7851b1dba5aec0704245817a0c7405c839f1da20e1c086818502ba4404422933300560914ac18eee848b003c00c802b06423b6c16386bf04d6091218ec0b9062608c6015827e801f02e4189802b04fe02e40078eef06423b6c89f8327080e3b7a007c0b90626043401582310a5214ac2928ee31dd63b9418e8287070e003c76885b7149e440c530400f805602e4189831d050e37c40908125074a0e7c76f9433001d0c8e1b58121073e0faa18ec2310a523b8c2928ee5085a14ac77580b9018204340168019003e00946f8869b08be2344437831d079252d482180bb02523b4a18ec2310d361494772852b1dd614a477180b90626043401581bf05ae3b6c18f8edf082629ec1c3850f1da108c605c8313004a00ac0df823105ae3b6c18a8edd2d4a38cc14083178d6a5a62118c0250626007c05c802d003200ac6f894b50afa0a0405dc6bb0d8102e6189801f004a00ac0df8ed9064a0c5c18e8eef1dba3b6c05c80bb05a20d143b140bb9db20c7476d83231dbe02ec1f283251dde15f4b5940bb9db20c5c76e81bf004a0c4c05c83231dbe007c070831d1db600ac1a4911c8173007c76c88cf1dce0c7476d83171dba0c8c76f83251dde02cc189810d005606fc6f8852b1dd602e4209841505ae0e1c1b58ed50e0e193ca2883a32bba3b4205cc3251dde149477285291dc610b42958eeb003e233c773831d1db60c5c76e83231dbe030405d80b9021a00b400c8025079252d41f28ed3208621c443b88d311c212cc78486f31dc251a476b8231106200e471984952d1d233e1928eef037e147c91548c99dc211ecb5a488b8a1614bc7728f7d11e21bdc2158fe08ec3142c28a85111dce3b8c772808512dd003e18f8eda800b07dc03080ef02fe001435f88411086233c431933f02ba16ac003800f0c663bbc9018ee30a0e259cb4e869b27ed1afe0779200800b))) (q (ReplayFast.packedGroup 6 0x236442c9187017a3b64352832283e702d477180111da2043400f8025037e038c07780e11dce147428c8eeb0a1e3b9205ec02b017a07ccb6c904f1db907ce0cd80bd03e60044768824506620cdc76d8edf071e057a122c0bd016507ce05a8ee3002200ac28a8eef067207cc14340bd8336004401580bd066e09fc0f9c36b025715f409540f580223b440f88079001e04348ce82a703025b3a05ec0110336559401580bd2db203d205ec0110336559401580bd01eb3b748f3836b075502f60088ed10d363b7c05e8eed0d6a3bbc0fa8061016a3b8c28a81f1001e01e446d8885021a47242d580f50b663ba42db8eeb0056057c76d81a307920b3c89f82d90e62587c05a8ee30a2a004476881f100f2018400781bf106e1dc4321865f1dcd068e0088ed100f207c400780612595057e0088ed100f207c40078061064903d60f880f50e9a3b9a05ecedf033602d47718011003e00940df86d302be0ce40d185030a0e02f407041a3802202d40cd86d302be0ce418f8ed103e201e47718061001e0434061910103ea293c775852b0489057eab28aa10d8e1efc09540ed80220e4476840b58346004476881f301da38cc05a81a3070e00ac35b91e70b6a3bb2076c1a300223b44b6580b5003e00940df846f09125ac477680e1065a0cdcaf48edc817f0044768801f004a06fc1e740b580223b44086802d053211d42d582891dce11fc2418e33271603b405f80b502be221c13840ed85320a2477384831c6600442408eed1da2007c01281bf05763bac0fc83a301c603b40708edd06565b7a15dc2891dce0a640d180111da2007c01281bf05763b741e7d28f02123b7c90d83971db10aee1448ee709065ae2144c02d053211d40088ed1003e009429780ef079e3bac2e282891c664e2c15d80bf03d607dc0f88ed51dbe3b4c7f98edd2d6e11ec77091ff108e23dc1ea853b0c2a3df21eac7690ee243cc77742bb805a0a6423a83cf1dd6171400882891c664e2c07785ab1da2003c086815f07464dfc8808ee5108a0aec8ff90e31db10a26016829908ea0f3c77585c51dd216ac0088ed1001e04340128073091211f41ea8ed51dda3b840f586530512057c777886d109e23dc4898edd0a7e23c21e7c0ef0a5e00b414c84750af216ac0088ed100c2003c086862f03f214241d18e3300e6122424383d51daa3bb477485d90cd6467ca998f310c9a1f9411086db164d0e8e016829908ea16ac0088ed1001e04341d1815f079e467a1d1c0112da10a660d1838700223b4401580df050e07ce1c88ed8834700447688061001e04340d185030a4e148428d85291dd63b947738eef03f201f4077885b239223dc2d88ee908f212147708eed0ede3d2a0d1c0110346440442283a31c660a6476c81f31dba11dc9c584852d6911deb6c91ff119109c623f847704e10aee008802b0a1614247778eeb13da0dac30a8611025507ce01581bf03e60cac3b082ba85330e8c71981a32202211414882991dba02d40f943a3834621b447b802500e6120c23e84871daa3b9c7708ee90ca623c42e78edd03e6213cb43429980220a64776848508f609c69c582708347004476885d31dbe17dc05f81eb03e63b5476e80731c66068c19b83a28bef0044768810d02ba0f5441745d380223b44086801f03ee506c0ae85ab07aa38cc9c5817f08fe121476a8ee71dda51cc0f985b585563b721eac073090e23bc76a41f380223b44030800f021a00b41ea832f06560cb41948eef1db23b7c76d81f700f607cc8d880ef1dce11fc2408eed0d3e507c8c3848310d638cc9c592b2895f21a4a0f43d580223b44007810d003e00940df80e12d4a038c0828e331daa05fc0f5815d233a0f3e880800113f10e8e0088ed1005637c40fc81f11dd63b4c309812704d60a0215dceef0d860a020fac011102d07ce8d0888f02ca49a4a0f412190ea231c953401180220484b488eee824300440fa8edd065a0ca41958edf1db63b640f9888d02421a6c1c6941e824307cc446801103ea3b741958ed9065a3b7c1948edb02423b8c1c6897a824300440fa8edd02420cb476f812301be00b423a910d2bbd07ce0908ed3002207d476e832d1dbe0ca476d83d303e60434118c86f034907d6a168011051e3b6419b8073298907ce00880df02423b4c00f802503d207cc76a8edf00e63fcc19b8e331dba068e1488ed8802300940df801104623b641478edd024b5a94258401184623b6403181211da601e4007810d0a0604940088edb05763b8c2e98eef0a5614947758ee503ea10b406191b110b621cc46988e12086068c1d18a61096612bc1e783d50d461a9c2da45d39db6224c25842bb84623b6409280111db6140c03181211da601e400785270a4214a47758ee51dde07d442d88e105763c9a2dac5b50dea48b2092c121024a03bc773851d0a32188218ec4151da900461188ed902423b4c00881e901733b5403984b08023140c0088edf04623b6403181211da601e400780c310b246c442d88731222234c47080b91dde0c7429085230a323b8c7758ee70d4a0e8c2148ee1051e3b742e986f321063bb424a85f71c65174e086802b05ae10ae1e481a48747140c22f431d82423b4c03c800f0a0608c476c8063018621cc42d88e101723bbc8d888d3021a00ac772831d05ae0f2482183a2863b3b942818079001e018c42d88e10de6) (q (ReplayFast.packedGroup 6 0x240df816e82eb3b540f781e9217905860b0816589123b8a0b0d6c7093a29b4af880731daa3ba446f8ee50852141c077819702c63b440b0856682c707ac2d982e482c300240338085009608ec018843b00e63b540df8df12c0242cc76f947b20fe57440ba81ed0d6a481c76d415f8a0e497a0abc0731daa141c292852b1dca3bac46f8b2c82533b74140823b053e3b5a093d6a7024e149c6f88edd025211d42d585d10b963b449c584771082218c1418281070e0cdc0b181f71dbd04a6077802f084e10c421c8ee11dca14149e593051db63bbc3b8904a824f121477696a70b6904960c980eb070e017c00481bf01da3b74195969f0ec203d677782ad05423bb476b86b5278d03b619e91cc817f505c10e40bd807217e476a829d020a3b7205ac0b51dba3bb424d942c81730ce435a906e816b3bb405a86b51db2126c25840b58a3e3bb43c185dc81670cac13f839f1da206140598ee305021a6c0df83171dde1d8495d80eb063902ce19596891dda5a04b6440b18e620c42008c1090d19003e7198011016206fc007832f247902c604280891dca3bb428696e2802301acb4b400fa85a3b72004c0b51dc602f476980090a2614340d18eea801302f476980111da2003c086801f004a06fc0048eeb017202c405f8eef01ea14ac07080b31dce4e1c92581031daa3b74719817f1d9902ce05f8eef01663b640048eeb003e00940768ed500e64e8428b40ed816202fc77780f500123bac07680b901663b6405a8ee300223b44030800f021a07ac038919f236238cc0c188d3024902fe0048eeb016203b405c80bd1da602d477180111da2006400f80bf1dba492c77381271daa01c48858e32824f02c40048eeb017e3b7405c80111da202cc76c80ed001e02d477186a520f659f205fc0b314d902c605c80b31db202d477180111da2003c05881271dde1a9483d8edf065a4dda058c0df017202cc76c80091dd602d477180111da2043405880ef2db23b9c76e80bf065e0ca40b28eef1db621ac3528204824f02e40598ed900223b44007810d06760cd476f8edb03ee0e5c91a40b981663b640048eeb016a3b8c05c80ef2db203b47738edd01be02fc19783291dde3b6c352941f1396049a05cc0111da202cc76c812903d602e2094c0111da202cc76c8391016a3b8c0088ed10b663ba42d580091dd6003c086812902ae3bbc07a81f30d1e46720abc0b31db202d477180111da2018400786a5034a46c4469888f064504a60948edd019602cc76c80190522465c719412981663b6405a8ee300223b44030800f065e0ca47778edb0d4a01ec8be941e8167002477580b306623b6c19c8eef00f6003c1958edd2db200447688061066e3b7c0fb885b11c2049e05e8ed3016a3b8c30a89811dc902ce09380b51dc60044768810d005604a471980b30d36118c46a910104fe0e1c0c28160824f049c0048eeb017a3b4c05a8ee300223b44007802b03ea055c0948e330c2a3b940af883883eb07d47198129817a3b4c094802d0032007c012802b1be209fc14094950d5e5b320fac0b51dc6004476885b31dd2002477580ed017a3b4c007810d0056069442a81eb1daa07d406681ad24b107d62d580b51dc6004476885b31fde3ba20f9c52b1fdd06960048eeb017a3b4c03e81a38c2a3b92093c0091dd603b405e8ed300223b44007810d003e009401581bf1dce4b4c28e8ed501c207ac0818e3302fe1854772807d10a903b600f8025037e038c07780e10a3a3b9a004c02b00123b640768337024e0e1c13f412780123b64076833700223b440fc80b51dc616dc05e8ed30252049c007810d005637c4527886d11b2068c8e4807b00fa002c76d8ee508ca0f9434d913f050e1c2c1d087c4834700ac0d140ed80123b640158edf03ea03b4b6c8edd0656068e0f9815f8d360a02076cedf016a3b8c08680111da207d452791a100123b640fc85b700c2003c8e4969d1db60cc407a85cc801303b41478edd016a3b8c0af8eef0d4a068c0088ed103f216dc007810d03e600248e441a3816a3b8c0088ed1021a0ca41968edb1dbe0e5c2578a4e82bf0a3c76e80111da207e405a8ee30b6e003c086832f063e03d48e4815f072e59f476a40f5817a3b4c015807b00fa3b6c07a8ee482bf0a3c76e832f063e004476881f9016a3b8c2db800f021a06048cf4125a3963ba2090c70924f103d638481b505ad02f60af8edf024a3b7409080bd1db202d477181a302be3b7c0928edd024206fcb6c80111da207c403c8061001e0434429886f01ea0e1c215841281eb049476e96d901e9057e0928edd017a3b640088ed1072e057a092c2311dde02f476c8025037e0cbc18f812504623bbc0088ed103e201e405a8ee300c2003c28185250a56216c7728eeb11b210b42db845c83473a7c288415f82425b641188eef017a3b640088ed103e201e405a8ee300c2003c01581a510a6057c0d188dd1db60f2416b86f30e123b9421684b2834b02d4771801f004a06fc281850701c23b9c0818510824308c477780bd1db2004476881f1021a0cec19a8edf1db60f4c09081a4846302f476c9377048a02d477180bd1db2004476881f1021a0ca41968edb1dbe0f4c1cb897b04622232122c0b51dc602f476c86a500223b44122839103e509160088ed1017a3b641c880b51dc614540088ed103e2003c03c806110b6) (ReplayFast.packedGroup 6 0x3b740028edf008a38cc8b88ed70072018c05a8ed1020a3b540bf81091dce07dc071805f2ba23b6cb4e88430d7d01ce00280451c660a7414880731dae08ec76c407380c6032c0228e33052209fc76c40059dbe02e476c8005000e00041c380b51da207dc03180e3008a38cc0398edd020a3b540bf93c9240100161c380b51da207dc03180e3008a38cc02f88db236222148d08005016a3b440fb806301c60114719805f001206fc773938702123b5476e9199153a3b4cb518ef6800b011471980052d3502f611d9280800b018c0228e33016a3b441c38105000a3b52001c0bd11b646744208003240102f603180b51da2038c0228e3300f6001c76d815d1e364404770884523fd02e605a826f074d02d609481a3017a0e1c05c88c300c602d40828ed5021201147198df12d4e0e7c1ce94171dbe02fc1e48405064e3bbc36180bb0d6a170c25340bf808a38cc03180b5020a3b5405e839f1dbe049476d96a704f60d24aa440bd837e00240b640b9816a068c0228e331be203bc76c96a70fd202e477485c322d2479c03180b502123b9c0828ed5034602e477485c71dd6193c0778ed9110a038c0228e33032602fa05cc1a300c6011471980b501de3b64b5387e91082041476a80e3018e03140048df1032a02f48ff8ed71dc245c411d839d250102d60398edc80c7018c039c0452859018e0228e331dba018c776807301de3b6435b96a680e704a40318073016a3bbc0ab8045037e01ac195906f116a486c9148aa726b202040428edb1da63b9437b8ac307a63b7c1cf84151cca2772039c157037e01cc76d808302bd01ce0228e332d2e3b8c03980451c663b9c0b08ee5235e234446e815700c63bb40df80b913023bba0b2c32915d905860ab81bf010a057e90d812882af018c06f8eed008a38cc0ab83510f221e2c99182a104ca3b5a0abc0451c66055c182967e82af01147198df12532205476a841705420a5476f8ed71db20bdc8b881251db501ce03981299db203be02284b080e71a6c02296a71c65018e02296c8809b45a4140404580e61a6c0778045009a3b72022c0ef008a3bbc0b08eed0112019c0df80631dce147cb0e406381de01cc34d80631dc6011477781611dda022403381bf0a0e057c19c80e10a4a055c77288f3085a3952077c1611dda0404b61407382c23bb404481291db201cc06580cd0abd01ce0318ee302c23bb40948ed90d420114777808900e63b5403381bf01de057c76e8011065e069477380e11dca141c295842d1dd6117c8728f3082bf3b640b0946081df018c77181611dda04a476c86a1008a3bbc044807300ce06fc0268edd0eea3b9c28f80e106761072026c0631dc6011477781611dda02240398ed500ce06fc008832f034a3b9c0708ee501de141c295842d1dd6117c32788d311e614e49c8804d232d04a60228eef02c25a2c982406382c20114777884f2d5e3b72022c1611dda02240338009008a1a6c34f869d1db23b8c9e58edb09063b9c077850b0ede018c76b804b047600c4213843108723b848258ee480c7058477680450d3a3b8c94a81611dda011434d869d1dc6120c773869f1db24f2c76d808900e63b540df847d090e3b8477486531116148490d936c808b05847768045052e3b62022c15f0442018c7718515008a3b9c2478ee10852117c46c806500e63b549e58edb06420594a0b885b2db23b749e3812882cb0584776947f28f653d20afc0631dc614540b08eed008a3b9c2478ee10852117c46980650e7602240398ed500ce00240df86cb02be012c11d80310d021b1c3af87eb1da245c4ae8917303d63b7476d8edf2db25a720afc1611dda3b5cb40936c8253058477680451dce123c76b80631dc61454770842908be23448db8103011206fc76d94f50466486c19585190a923b941a882d908c101160b28ee900c63b8c0b08eed05523b743b780ef00e63b542498ee102be01144698eeb11e61704094416582ca08840318ee302c23bb43b780ef0a2a019404480731daa435c47988f711a6117c231842d0b5e3b9477581750a4608bc42d416580c63b8c0b08eed05523b74080876f01de145439d808900e63b540df86cb2436059477084931dd2435c47988d308be118c21685af2d823b920b2c0631dc61cec0b086cb1dda02240df82a91dba040490d876f01de01cc76a815f008a234c77588f30a4604a67a58ee480c7018c237806302c23bb428d8ee70ede01cc76a85271dd6193c0948dd1090e19aa094c06302c2146c773812900e63b542938eeb0c9e148460f81650e6a1ccc39681e5195236346e78c4907fa095c33b8f7d0d2d059639d8d748253018c19e80df02c23bb41498ed908de04a2031c1611dda5b0c0b08eed011208bc0398ed500ce06fc08092292d4a486c76d832d1db201ec11a88931dbe018c76881ed09060e5c773827501de223c319416182ca07cc76e95f102c23b4424d8ee700e63b54077968302c7141c0f581830b66058c0058eb682c7060c0b141f380e63b54b5581f503e63bba0fac49b1dce01cc76a81bf109e069477188df1dc907ce24a8ee109363b9c0398ed509123b8c02288df1dd617047724161aa9a068c0b08edd092a07d40f98eeb0ba217020fac0731daa5aa477241f382c23b740398ed52d5606fc0d28eef0912058476e84951dc201cc0228ed4834b149419796a48347)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x197e33f868305ad193625e94550afa052c02b804f1645192e390873f0f3e3f0a319c7130e1a0cd43b246179a7a1dda2fbc7410321174eb2287a085d301ec8e842db85d20b6c77a45d18cd2437c33645cf8bb6046463c45cd8e82384cac686aa8b971b74a93433786ae0fcc1bd404d87560eb419b804c8b8f29ac1bf45c58a461c322e1c62717d91706a6e80308b6b574438745b186b2255a2bcc64b25d1159e394825d124a22ac94e86928abf02e43df92a0884f263c2b1894287b30acc8f643d58bc603d21a9d12d2729061e13282690e6a4652085d26124ed0406295820f03c202040c38a5b0202203c3e488130f96061c19d820f03c2079408d80810a56185494384252af64da400d814e82030cec10781e10b22061c2af820f03c2079408d812d033602041ff852b0e7618bc2038613021603044168579102a1fac2b387c506a60e641af8a5b084a0404084957b0ce217841ea86d3084e0f8c8b68cbb1a2209541fc837b1152432c45b882107b21f646b44427867a20b440a871707fe1b4c0d043d584ca0e6e21383d4834317043bc410b841e07840c3855f010214ac0858a5b21e649bc82c839908e20682085c10b105644aa085c7ed041e07840f2811b0c6a185430981870abe0204295873b0c5e43ccb07926f0d663e64a68839b06d2176c2d885e10da65724aac8b23092e042cabd90cd082e20542da87170c0a34446c38cbb1b7a28346cf45b587fe16d42e0c9492196207a2dac33d082e50643bc45b18286167ca5341878676083c0f081e5023614ac00a85b10b6a190c30981af08261fb40c385c10d5a2b94a6891dc8b8343cc41585c08b6b07842d8882d0b6a43cc2e0c785084916d619d820f03c216c403580690d6216d43db81af238916d641681e10b62031c40a8fa70e62492421245b180da01ac107833b0a5616d432181af08261fb47af882b0b6116d641685b180da01ac010820f067614ac30a81af0826109458a955b21e653cc1a5878127bd16460d784128af314ac879843129e5159e910926f00921dfc3c0810a8ab7156c33840718a0e01c22afc9ef10c114fe3c38781102914ee2e395e08a5315bc25e94550b4d14761fe83f71909146e75d84cd1d71145e77c8fc485d3021c16d8f9705d23eca01fc035007e01047444513803600ac0a5451189ae133c84b450f828204ec91045099d4e14240998137170914265df813119d912ce07c80aa896353e48de8fc2895f1cfc966419f80fa067a048cf49217242940488eca88ff047c9f8447b8df64f9c1eb44778e62376a175c35f26e60baa23ac73522c1119602794a288c303e422ec04f014d10c6414936488571f2c9d587c4884f0a5c75943d59d660a541458e8e87a718e4a4b43cf8e5e26d21d1c7b124b50b5601782cf05aa0cd49c043978d0e02e21a6c02b0032099a194c6e30e4a1d04a319480864b1cc4163830e864714cc3bb41778c4625548ab9415121205da18fc7331e710c7638d93e48523050414843198e9e2c2218bc82b0e6a0d2c3d042e58ea649f215dd3ab07050aae2218fa8854b11542d3429fab864a9214ec35f06fe4cbc130816900610a6634084730d8d0a4e1af92a522be0ea402a92468523098499b428d8c5604cc8ab4289805a00740a44287850e04cc09a8c06850f30f40988cf0846b3f7411a85f30bea3682142c08500d60ce4704427fac96593a13ac0850a464e7a138c811083d09be1df8cfc846b3f7411a8dc2848b153428042359fba17c46d4423384663d440c68e66846705ec0c28e56846308c45eb8bc50bc62f3a118c23128262ef2118c5ef1be508be1178f8f030a39fa117c193030239aa102c3c1171107d6882864283e71eec3e183aa837f036c14041a5acc233ca0d1c7c70fce209ca22915d15ae0eac20f89a1272e551a0cad637083d064639086d50cea1ddc54d8690830739a473e417f86ae1c6c1fd825d2c820acc96d81c106f505d61fe872b069905861fe872b011a18b452e415f8e32533a0adc82b2645055e398870c825311042559534824f1cec9bd41258e6258ec185873b157504161fa8cd281eb159422186290b2103be43f8c452aaa536a060c20f0c8502fe39882c70e2502e625e9296816b09840a38382816759dc31586271b6102c6397873701d1029607e80a480e71cdc8c440638f821ee41d44045a07206240cc819080730cec9d1400f8eba1d94292871280131cbc9674003808a38ccb4b8003008a38cc0048edf06320c9c07a8edc8013000c06080451c6600e4004967e8007003c76e80451c660a4476c800f1dba000c0228e3300e64faa007c00300c6011471981091dce5a5c0078ee3008a38cc284850b1dd63bbc3618126801f011428385150a263b9c777800f1dd501ce11d806301960114719828100e63b741558eed28561ad490c8ee280e7018c06581bf02121d847738eef0a0e1b0c771400980c6032c11d82810fd6031c06280451c6600246f8839925020a9c77080b31db9000e03180c7018a011471980091be2000c0778ed900720e641d082a705423b7476b823b017a02cc7704039816a3b4403180e301960114719827f050a45cc76b829d054a3b747768109020a1adc7738ed51dc6056c0384005816244fa001c0b51da2018c07180451c66017c76f81f700e63b740828ed502fe001476c8397051a000c76b400580e6) (q (ReplayFast.packedGroup 6 0x3dc66486ed288903de1428cf903fa34340b98d010c6202c467186250a66195448a90cb2a06341c48c8909170e209c890856522ce33ba058cb87050a33e40b98d010c6207f468680b11992511407b8419249e155220cc0f7104e1f1c36081731a0207f452c8cef224a05ec311915681ef0a1407b8cf881630a1467c80b101ef159420c40b1850a33e40ac88270f8e05cc680863101ee4484200890919ae246440a91630162301220cca5919dd0a168a38dfe83fb07f43c0844719f107f60fe882b0a6205cc68086591a1e0a1467c86310d9e31a43948c350832501a142c1731a02196468786a5180a07f441585310d7e1f3c98f896312d6259461a891d0d7231a42ba861b0c32205402e87b1258217642ef82850cba14bc24283168cb31d340b98d010d4a30145c382150dde07f429881731a0218c432c870528291d5e318840123851a960b98d010d4a1d5c3188cf88eaf1a9431781fd105614c45398a77088e1fe4687857525863c4ca4b94ab18d20d2c39a8a570eae1c9c67184b927111d5e0fe85311bf91a966f58d0f0d4a1d363fc8cf8888f05cc68087f9088e343a32cc53102e6340432c94450fb63322367c53102e634043e7874d0cb20ffc369944114921fd2352c7810d4a0ffc3678d0f0fa61d360fe853102e634044bf91c10da61964382c72918d11b3e3c0853102e6340436787d90dde1962367c6a518d20ffc0fe853102e634043ba91da8d4b20ac210878103fa14c410887af18d205cc680874d0cad07f60b986a50f5e0ffc0b986a5105611d467781fd19f20d2c680842504222a7a142c21115c507f60b98d010ff2343c22381fc830f1cd41a581872a6107f63fc8d0f02e61a9439a834b101220ac5398a7703fa1b3c73783171f6a147c2ae8ce30d7e15d423a92c3292e33bc6e0954b102a038414284431c5e1d5c7148e310d42341a367c7f91a1e1cd436986eb1a0e419433a8963124a2ccc348824f08820c440518ce309a6526467741fd8ff2343c0b986a50e6a0d2c40485311a0229cc6028c250e0a1b4c3758d0720ca19d44b1896912d6249449a891d1666093cadd831127960afc367887d0e76549466484071c1a51040fe910525b11b3e297849b092e153c232865d0d9e071c72c470582e61a945398a771cde0c5c28f855d1c2e1eba360c173219e1a9235fc62f0f9e03b2202c4a924d6129a0bbc563163607ca076c0ed02e634040bb8d0d080a17842f48d0f104e1c14873440582ee343407681731a0237ac6878827080a338c39186250a661954abe891b122a0ffc41d90cb2a06341c4c986d3163e1dea202cd0d02e6340452c8cef0aca466c68395030e82260c2aa88fb13c205ec5c340c39a1a05cc6808a7114ea195c32a86bf03da14dc06188c5078a0eec8c783f708091a9e68681731a02189429986e7191905de0b980ed1a0220ac29886c10f0205dc68786a70cae084457186a51c22501c48f84198da6258c20c8a3c8d4f14c40b98d01122e24644b294050da6196435286a682ef1e0429881731a021bbc5c3865924161a94708860b19de15940bb478182e634043bfc5eb170d1b063608b868eeb30d44c146c1aa6e1b023a6cc35122d07d610181f48e0b1c14369874d1a0d196673783170e7614bca374531905605cc68086250c46338c677873322c103b667c80ed1bd61fe468743238e460c8a126c7e5100503b66868cf901da1b4c37094491a1d03b667c8d0d0ebe341c2988cef0e4205cc680928319c618942998775049a245c4a589830cb21dec076881c849b05cc680928319c6189423887e90ada17f42ed820d14e629dc492891f0efe2e1c2d085a30bea1104229844b027a22446878699243e48849c99167049e4f0413d824c8eff11c43f4856d0bfa176c5398a77184a1f249a493250232114c2258bf28a6305cc6808d0d0e421e042998ce30a6214dc297862314e229d43bf87611a1e4bec4bf90cd280a1a943a3896312d64cf448e84410cae267c0f68c050186515cb09477f82e61dfc680478182e6340431187750eff17c45c3477582e634046468d0f0ec3209c4a3475f8daa1d320b9cdeb1a1e05cc1b646bfa24a247a0b9c6bf1a1a05cc3178deb1a1e1f8c68387cd0e9a37ac68786d312b11d363a092b925d11c4e30485a28e1719cc3484709905a456434546e78dce34320b9c82d02e637fa269c62909a505ce3068deb1a1e4574b298c05170e19b4111870919de0534099878919922e1c67c817302b2179c7a947098e1219a22eac4710fd215b42ea4709a64a552c91247058fc6450a37ac7410db719d4a9246c587fa1c944aa46c38a3e00e22e8c5d10b411b061e28d0e8d7f16246ff44198f9e1064680931f088f17d45c3441990221f3c2238559083219a235cc7170e661cd46718c690c5a0ff44aa46b38f923ce2358c82928bd111e2238dfe8d4f384448f458b845619c2223c60d2276111c41486ef0ab21e5c2958de6888f111c6f5858b1a1d111e31a866119f218dc108873518d21ccc6718229170e30143538cef264a4d24223811b2c211a9e221856502662942223c56f2692187c14484468d4b31a41fa83fd19ae03a460246a38ade37ec93944f38e3213ca34fc69f1bbe1d246f0469f8e7e1d046ee469d8fd2176a34bc67b15711a3eaae84c301c21a3632094968cd70ff4046862d21a60bd2194c33f0651) (ReplayFast.packedGroup 6 0xd7c05d90c7070204740f0814a8227058c08995cd0096465c06593b7239e4e7400592090476019c923826905b20d7c8af81e903c21e2210ec4d71fa107a6ae6804b232e032c9db87eb0206038c06680c5239e494c9ce9209047625b4357867f1f923f5c7dc8f011f223e147ef8fcf043a01040f4850b06362122089c163022508762648ef9098e3f1426b8efa82c75734025919701964edc3f580c5241208ec03386bd08d657549c9896d0701044e36995cd0096465c06593b70fd62a8492380f107565734025919701964edc3f591cf24a64e74904823b080e293a05ec7370489002eae6804b092a002c11d811301e25734025919701964edc3f591cf24a60224904823b00ce02f408e811b248e09a409f8a450e6e0c34706865e82270d7c13440f184762132005c00b01e20ce4528907e81e3002c025823b2b02002c11d947b08fa2a84025884c81cf142c3b8853c8017124c23e848f14b203c40aa81630302002c85c90af0b66046c805811f0476012c8cb91cf01963d1c9db81bd0d3a2d5c09d82688017058c08d810d14b203c40f58a5d070e124c23e815d2342222400590b12002194c07391cf1e7d002e08681eb070e057443688d901e6047c08d836b0096482411d8507043a1a6c231845f0b66002c08980bb217e494c18d909a843b4f2c7fb831282c72974025821d232d044e0f5850702c64674089900c843b012c904823b00ce0314065897b14a903c652e80f1074a494c7dc40f194ba296423e848f0096482411d806701e208741d28fd71f9e3f0428380652a0e0e841cc869b062a046c08f8f85017601e40f492471fbe0b6418d88a6862b0194078936325023f4c040808310ce3e147db88d303d20c521d2c04b2412019c1d2421d94ba012c9048067043a0e964a28119073a0e9406280bc843b11f47e7848f1fae296452e84930096482411d806700ca141cae5821d12f71fac9db48858232478c0b7421d83da0ffc0788fdb12f6558408e819714aa087403a96a1110929768fe917122e6107252cc47d23fa408424790270a0e124c816804b241208ec03392532b9a465c8e7901d070e031406580e31e324edc03b87eb14aa04341b581190236047c7c88fe7017616cc0f890310636472252ad28106fa09a2528c23b00965602527c42510220c34041913f0cbe25b496784390d8d292633882030cd1285e4618632941b02fc29292fe93fb0fdc1f98c0893f31cc434382c50e1d27d64fa8f9303d23e1a4fac1f103d63fa24f7c2c7242127b68748dd49397179464549b58a4a31524d0c08313e90b7e8238f1f05be41324c0d11929e2404a0afd35b25c6057a4bec39113f925ee7ed86531fad25be1c88fc092db019c024962e92cf0fcc5f44949a96218ac3148c32922732ecac48cb492230a1c5af81371711243e4878911173a17945c949118bce17cc6a0490f972234b42f68d36921b15bc2be814a91e3293400141c181a6130c30e861f10c21efc38a413981b6032410581ff2545044608881c1027123be22494cc862b01ec18a91b091c320a42a987a109fa03ec46e45698c52110c2b482aa91bf1ef43e086c891bb13f481e84f891b71ca43938c9091a312f400448cf8e42515a464c5330ef5231e31e93da918b01fc18448c38eb64b3a45ac0d127261fb48c193dc915715b42d048a991525924099813119e522a65e28b61026e2e2a44bc6231801224e86593a6911f1c84672488d9bb217c46de488b8aa61e82443c71b1aa121de13583ac90eb1c8438d8bde90e71c845db4871a7de0dea437c7bd0f6e1f0cb6e486b9c9a0fcc1fd8c2690d329e46008a7907ee334a432c40123b5216e200915281cf07a407344d38e4e134a361c1070d851a5e3eb86968187485c061416381e6058a42cc7d915d1215e3e48a5490ab12e4b3c48538e325852176c71f05d9213e390960a8dcf00ac37346d787f21b5a360c62b0d81211e4169652908b20ac23a48438e6e4c8a41cc2f929850a663f48298825f0bf4097483780fe4872418c7332c1120be1a595ba89db146427648218a4a285a40fc7352a61205e4128b0288c3076c23047b18e5a581a3cfc0771e0d1e462b6961a8f1300a4830478790164c0a3c2c36b28a11e0638d8b3a8eff1c6c61647758e3654f23a6c72729111c1631593ae8dcf0064a5646d78e524b6a367c71b0dad175e2f085d68d830fec98646bf8f96534235cc62526351a9e38d948e8d4b0da48f4465d905a4f3a10dc05522b5039e073821a8cb305240a6805726490c4e1418281070e0c4c8ce41f780c207dc42c45c78f7651d2298c609104a19a224dc143027a4882223c829298d106641385c685d3126c24a899e850b189422185ef2c5107f617483dc82e7189471f40f7867a14bc3bd40ed8c6255f2061d0cf01d102c60b98d01050a33e43bf828519f21f640b98d010c6203b40fe80b11a1e1b9c4bf80f71992100466b80c30c46189c67792eb1809030e0b98d01050a33e431880b11a1e07f4373897f1a1a43343ec930912d624743a287470186258a07bc1fd1a1a02c468781731a020a1467c86310d4e338c37390cd0e82341c3ec930912d624743a2874712c625fc07680c302e634045398a770c46189c6778c050f9215bc9128f13292212e4910949481630a1467c81731a0218c40fe8d0d0162338c31285330caa245486595031a0e))) (q (ReplayFast.packedGroup 6 0x4574a1e42e780464574a1e8023104e0b9a2ebce6d03263e422e0c97d2bb23e6a131c18503023a0206cc56522ad035e397932680db20ac7da406b905a46d2011c0d704c6008c1da8b250dbd008e011806b0b82008c03583b9109101ae9528ec1099e1bc2011c2630f92035c06c80c700da01ac0348067004600540108eaf0736099c267830525324a2c1d385d7089e1584a0e88668baf01ac0338eaf04c61f241cd80150042099c182928b05ee4bcc06b80d901aa007ca4c850d0c8606dca2c459d8b3a0e0a267c82b002a0084436849904cd098e06b8263018e0354267822c84c7035c13184cf003e005436f814b0c1e457c35d42e7802a0084173459b81aa1b7c95290ff25da1082288c2a1052a40fa173d323084a0c141334263899e007c00a826302961444a1e838100da01a471b4263899e035c173801f002a052c8af80c701aa08b413142e7a87a18bc17384cf003e00540a5933285cf007c267801501ae052c06380d5045a0b9c35d85e11332212c2cd862713ce2b2455882150fb6100451f44cf899e1dc40d78e0d1091133e267821101ae0b9c35f88a71382175c469887b0b35234e3e7862300d601a41dd8a3f241e2122453c3c50d7d21ee317806b00d221ec8af85c711134abc30d487b8a221b7a35fcaf313ce035c173806b00d20ee41df8ab114fe171c1d38b1522be0ffc35f812d13aa2c3a433c84b0b81133e2678866909b4d94074479b8e66056a35dc06900ce060c2e0c59b13cd133e06b82e700d601a403384cf22be50ec09683a70fda0ffc2e08183138e27544e044cf802a007c0a782639096213206bc82d01ae098c1a5849910da133a2cdc3bb1359098e06b8263287a035c416801500421f2c991831f04ce166c3c584ce8ca7194c1c1459b8ab201b40338023002a2c642cd4263802a008471d806b00ce005401082630d761e6c1cd8015003e0524010826300d6019c3c5943f10f64934442ce51052a3d9243dc7c925322cba3cdc0150042098c26746bb803e00541148b2f029e221435d40d790ce035c0638015004221ec1a8879a90f72214870806b00ce0054010887b099e3abc1348ec10de1221603580691e2121ee58a80d901ae01b403580670e620c143b1839b2b0a1bc2436c021002a09a2433c771109121364f383c1134d212655883c513591e6e13384cf899e0a54a1c477187760ee44f3476f8c1a4572363c92b011a22040e946bb818e0054aaf90b5063e02a234ec60b0a621234873465f8db21e4a329c7c30b45182683b86090f76168a2e0c60f028a1b7a2cec7c30b4d166e0368067146d14f60a285a88a731104992451781461cdc18842858e4e0a121dbc7270cea0eda28ac36125091446036806b00d2171c998450d828a545c2d345078c0a183436f418f8c12063c36f45059f862a8a267c06728720a2c266c28f1d0d126639a9322891f0e3c1c68fae88fb25bc8354463879e1efc809445f8cea1b54348443b8ade4d0a1bec225209108ee02b94fe82ff248c49688b7114a22cc0bf423587ea0fdc5fa421ba0b60a5475441e98f821ef43e186cd2a3e2a820e2c33310dd058e63683fd181505562a285571d45044e3e4811d0b3a086a002c005061103c612c965681c7038c52040e79026203c3cb40e3944a07140dd8f0281772294176409387e631fa025cf3d2152133c84e404180f246aa005d5cd0096465c06593b70fd6031407892090476019c00586af04d20df4189400b8096465c08180410016058c24f404181e2012c904823b00ce127424c92532b9a465c06280cb276e57541be924700821e6c43d87351f7e1aec05d82350b36183a020c04b0476482400580f123fa57348cb80cb276e1274aea837d090e494c3f58113248e0b6434d80e3019a03141c391cf0932019c21d8645017a07a40aa80410e761b1c34092210a1e131c086845f01ce024c0f5846310da06040ae44638a16236447b853d0ede4254af690988127406478a8093202d039e18d80e688bf117caee82a9204d117e80d8ff921263cd40c08511037a2d4a0aac7eb00ce19fc189404182260554078823b00161274025919701964edcaea95cd0fd610ec0f491fd06fa121c92983ab248e473c05e864505b2033406283870932019cafb869b02aa1b1c4fa86812442131c086845f08c6400c84f902300823d02231c50d2bda2354469910111e605740c09029203e5954818445f82aa27d485190251e86401c020c181008206f4047443b809608ec90480f12b9a465c06593b7093a57541be92530fd6044c0aa83ab248e03148e7806708760c3422f87eb0cfe08d43e2859b288a183a22fc407227d10ee07891fd24a649b2214c3c10161024e0208505099a14e48f78092874b181c2d443a1a18e169a1ccc429068108d6a859566846308d411840f18476012c13480f106be57321a0c0650a2a235a19cc35f0755039e3b880e7068223d2189c7c5022315f4189403d807a0442089c1132b9a0e74025919701964edc06292090476019caea838102321704442431588764dca10ecef90a2e087477d411383d2044a189c57b006107a6ae6823b03d20d7caea41e98096465c06593b7018a019c0f49221023603c20f4c04b232e573406593b70fd60314904823b2baa1f141c0857b12d9044eae6804b232e032c9db87eb018a473c9ce92090476019c08986bb2baa) (q (ReplayFast.packedGroup 6 0x2fc26c2cd911b5e18946c24d918c463642718d6471b5e17d45e149a7884219b44d386709c2f385c1d34e2f81b638a606483509c2f48cc2104e11878a0812704c559062d231e2b685fb118d37fe9e593050e1d37f641593649be70a040314cef881e33ba6f8cae301121b4c361ce6f062e1b0c3d74deba9be190a6efc5570a8a038251aca35008e12a26d1cddf1b4617b45df4ddf8be617945e44ddd8c5230ba6e1c00b0949360631186251b0136861fd813722ad35fe2fa85e91791058615781609aeb332446e4d698896295269ec72720e5343e017801d04cd3436aa383a69a0f054ca2c852319c53406236899099f3087c0d48b348d1b15d43464cef843e1082671c56f28a9335e06691968c8315d4320911099930324a8d47978e5a1d3c3cb41678fd60ea41d5827d02ce421a65ac7c90ade1f12653c7c912de29ca648c5490aba038257ccaf913051e2600e87889323129c4c891969917008c1d54c6d86be05bc08c838091c31ccc4704c05828e3012634c6430412187a62ac7bf0936168a619d6190b4530b66168b7f0bda33a2616c5e50be62e0244bc62b112d162e2a3858b01c123de1b3840711ee38320efcf1303bd309e3e18a3708a64c5a60ec635141119ae395866a980b04fc0184c018aca0a3221ec7c90c0e48349a486590236047433f843c885b10b41a044bf8c6e1864b389185097e130ca54412b835a04aa2d3c7c90ade1a942d38453089e112c0188a730cfe1b9a3b5c63124e21dac48f4bf58f0a543a3b9c631147d1dae3b9876b28a521c62b2813710e2164a5f9c57715392fb608d814a97d311043254b87898a02fa59dc73f06452cb610091750459222e399888a8ba315b42e84b258bf622aa2e8d3f90bf6174258dc8290aa619c258cc22900d61a2c57192ed041e081c8c286b123592c5638d8fb0961f0fd461a4b03898a1c3257ec0a303c12bce20090cb116e454c31795e503365162576c2b3095d2ba641691de95cb1cfc51d4ad78e7e219a384c22914061c2442347598eb21d6c0704ac98eb250a429092ce909b0d3c8a0447588ea1f244264ac7888204b49964ac3924a2a5255dc2b301612ae6491893725992aa62b68a9c8d6b583432c46ad8b4e16742b9857104c2097c01844cb8d6a1ab4b16421d834e298200fc21d030a007c55484cb09ae3912558cecb030a3f6a07bc0f7133d2a9e02c92ac82271cdc43340ab81f602aa00ac01502250e8600a83a0934300544d04155802a0552189c0150625044600a8110838300540e048b5802a22d224dc01509351a3e00a868e8d8700543614709802a1c222e9c0150ba5042e00a810a8577005415d4275802a09d214ec015053911fe00a847e954700549104a9d802a4942287c0150a1d10ae00a842a85d700541754353802a0d4a172c01505c92a4600a91a6951700549404a7f802a4d8a008c015002100e600a803894f700549ee4a79802a59ba53bc0151afd29d600a94d894e70054a4a4a71802a59ca536c0151d4529ae00a959294cb0054aba4a61802a55ea52ec0152a75296e00a955294b3005470b4a55802a487a528c0152755094e00a8252949f00545324a41802a4b8251bc015272528be00a9214944b005452d4a0f802a52d24fac0152979279e00a8fa493bf00549144789802a1e224e9c01526f9273600a8ff2868b00541a249c7802a4b624e0c01525ad26b600a92d290c3005443049a7802a4a3a4ccc015249525f600a923c92f7005489640e1802a03822a3c0150a8d00c600a803092df0054863496d802a43224a2c93912610c7e3e5831e91ef551c1d548f5a19e485c17048f38f964d92164c6750fba0b2246cd2ab0c39235e00a80a326ae267ca9a91a503c5235619e931291a71b84405844311121e8c3d28c1d28f1229e39b8dda850b18a422182850f461e9460e8fa89113134c9c1487f8cfe55b205dc0bb152921ee49387a90d2521b639b80a3061d219e41d87212c6a1de205dc0bb1259212e0968ca6909318bc8c24771802a4a840da9013097a1cb41f2810b0e2221842ab8095812a13f2208c2c7082202fa36fc015035e4fb426294bc8d7f283c62246bb8b360f94950469d8a56495a2cdc72f097a02e4388867f21e5141e8098a330f7e141a28dc24f025a4cda283c4bd017257cc30e4505802a0444ac58030899f1f14148c01524c105f6148817c876b0aac9ae80f485cf5404191418f8e6220520bec015145e21fc161811081ab11342d040c7802a05049ec406990522a2a033c11902dd008e57e816e803f146c72040158046005400f80670c1a1062033c6bb0045007e0118827003e0ed42839142803f008c0be862f002a0e141bf90ff0f862224011801502fa18bc4e688270b36109200ac023002a45749648506802b005401188272806007a010c6d5158d007e54883b9138d0056011882701aa031c0348067002a00843b8801f2592063c173914321e201140c187bb0f9a1b4c0a2822d0b424c8c220869d0c5e099c23b8305083e0ffc40e8983124a0ee428242e78ee2182c011418f8ee2008c305802321e21b4c41391430fc6007c12793230e2e133c35f401f8ee216ac0118827003e005436f818f22860b9c3dd82290292168a3b8c0230ee21aee28386ba8ee3008c7ec8023104e007c00a860d22860b9c3de822902960e0235fc023104e274c56389de8d77) (ReplayFast.packedGroup 6 0x3a668f395ff0845199e02b8e52886f199c21b46c38f7a3ada2dbd3e90d8501c62db80709ceb0a3c14a8e98946339d41538a309f7b3ef414782951d593ef674e82a720bd2cde59b8391071a3ef259bcb3720cd175e13185d68fab1f5497d4ff3a2e245cc20f4fef805a00740a54fe9a5120e127f3c0cb01b608b25b3c3f716cd3b1634f875d217d3aa617b94ea8def1bdc75482971ce91bde15682950436421437b90749d570a548424ea5854e0a8414a90329d333aac75886f71d4928c682b8a3120b939d673a8e989d533b1475486f71d9d25b63df87bb12d93f8e39f86169fc31f0434086831ce13f761598c9c9fb3037c8e34fd7841e030406f84129fa754543bd4e2986fe0e0402a90ea8d7b1af41d64dc18c62231a43dc56523d6455a146c72107fa095c362887b05192c6e212842125da0cb471445698cea15a22e9c6011b81111e2a68829088e1ccc58d86eb0ba53f3e49289391f86542451d4fc98ade3ec4219861e9f8b201c8c0899709564c023e9c7d30bd24bea79acc710c4631d25a0cb411f85363e68a8d17050a344a625cf350c4618ac6254d839b0618a43118d8e9f83249447d8fbf8d221ea42cb4fb78bde553a18dc5330e460c8c0b98a270ef656fc18d81ef23210c3e041807f061d054e95a8152915f2c54457467b8cf61d24a924fb58e6a3cae041807f1e553ece127963c9e3f14cc3254d5788ca12a2644c629191133ae3128d568bcb179467485e919d5334e668862319a50aee12f82ba8ca70e9478f825f0ca53ec62b794b728b13e9e313862b17793e965ac85e916ad3e6e5bf85ef17053e661e28b989f2f29441bf4ef98892114477c8ed8833b06741ee4f93a2e657449794f8f933e29740394aa7a5ca0514553850c81ef03dc28b4dad85661d249664d839b0618946d6491192220a1c5e144698f7a3b6c2348a509683093c2208b4098bb18ac62e4f8d8e3e59a2152c7c305493e2e39994d6909b1ccc426417da81205f2142c5ef0509159e1fc8566918f1f5c3af407181d601c22e8c8c70ba1395641691368dcf0fd472a445f8e42117a1f0c02d0dcd07161f081c49f0f15c48f0419d80f206720cfc6271f150196032819e82eb18b40ba42eb8f960baa7c2c35f1f193df615696209ebf1c6497e4ea78dc64ae2328cea70ca11a3e2ba868e8d471f243514a71a97629c27acc7312cd9368e6d196049b971c84acf477f8c521dfa3a6c6290e9929d6a5d8a749a0f113c6e548878e42221a5a0c86d168254d261dd5b92aee05c25f3c3f717cd1e963d293d698631b946188889187511ce3f487c108e62942263cce3098e03746834f4ba4f21b2a7a3c4351e87015c22b4c798fd211c42b685fd18f13d0678f8f2c953b1f2c2b693f90f2204fc54e4f3f849e28b279ecd470c4634d2239c4730da13ce68fa857515393cd66d6862718750a961b18c05054a2942798c5e10ce208c2794c73f1296260cacd87789e4f31c48558be69dcb28a47724f1f88a6112c602896f2bd53c6e23887e90ada173c9964cd987ea0fe466c4f19a73a5992630c3f307862d9a049c09318c20fd4668409387f2024a78ac6012981076e0ed83089e231cfc42c4f078d0211ac224857b2c0533e60648cf89def181cad14ee9841e4bb2731c3bb078a2e6a2b9c1712b7215cc2d14da78c0e4c94906856f039239fc22584c68bab17f42ea41e98f96022436981e908d62942236c46d093d31763148b529397272c6d385f317992fe662e8be507ea2fe227cc7370a0213e4050809b096a296453a4ddd9dd217bc2fa8b909893312477b8d2e989317bc2f48d2c987330e4311862b189130e66d586271871320e6418e631bb9337666e8bfd0c522fea66ec62b0c5a3372782cc0307fa319a67ac33d04e117962f785e519e931361e094c8987b313461e86271b5d3136311862b18993c0eb2c80e09e0317f49964efb889e140246fc7c30f7a509446f4ef984be3b5277bc5e51a713bd60d98eef0c3a1f0caaa4eef8366187a776c05d0c393bae3db81e8900b3d6478288051fc51f563e887d49dd32e542f98d2e9dcf05145114c839cc630e2611cc2317e20fdc6414c2387fa0fd4611415382a60e02772c1450a1a3b8e1c08ee188a6112c5284edda9f633ac3148cde9a473b7469186291a5d3b7e6a286231a653b7631286231a3d15de016857718f13b6e3e1836518f13b661bf83850282294276bc0cb01920334112841306a53b5652880c707013a8e75186270c5a348a26ec4dd1a5e189c6074ed387763a7a768caa30d993b361dd8ec1878a2e4275cd06d171d3ade1bf8381069a2da2753c71b276525b6a7e896c98bb0ff41fb8c5c9d4730343128c129d3f3a7c68f862d181d3a7e315862918193a1e303920c946b51c451a4e81930624dc9b047d58fa61f5469d4d918c5a2eca6c6cd911b1939fe67193489cfb04b40e9463d8e6e45822e8c63d0ba12aa63e48aa89ce330141c04e678f9e206a72bcc7b07fa30626d0c62b1b4121c61fd887089bb18ac26e41b1822206c430f4e5587fa0fe45fc488b9052222a729c11d029539362f084a49c8b014402a81e4912f225c5fe862719d539063e0804c8ed7189c3b54e3f8c0e1c2271dc6251c6f46fc42c4dc1a562370460e4e3397aa188c5e14d8d98ce0fd41fe8cd501d2300a6c0cd811b1a18a46d54d9187f20fcc1fd8c8301d2)))) (q (q (ReplayFast.packedGroup 6 0xd941b187c31e8205c488988db046a0e14b1289d112ba25cc48e8af31a82306c5ce8d490ab717ac5ae4175895605d2034c72d0e9e1bac03445198a32156a2cec6eb0f2d156e3e78ef10ab63b4c48f89630776243c98f455b8e4e1ca4ad445198f9e0dfc1b187c31e821f548fd8d451de20e142ce891f101a30140a38963114a11ac0f487f51dd61f4c28c855b0bea1bac5e683bb067e3ae417a47d586fe1f0c1b18f4123f616746a28ef10dca25543ea89270ab62ccc6bf459d8b3a3872778c3bb02c5274668e8c29175635ac6428d5d02b2095c0468ef0862b04ec1af87cb04be031c54583152a69271613d950e937f27444e28285137d467ea9f8a94995b32b43118c9a9d173a2c746864f1cf1466608882eaa32b28bc28051938e622fca6abd1cf1aad129e51784a6a323012424f518f8c5a0e228c6c7cb24e546263718c58a21b29d4224910c9573390c99b4a2995722a52356ca8b094110ce11f92a8857728a415d4103ab8e040c219917c85770514356845308960aec01851878c4a188c643442f8776348a1a0c42f068137863718de0a3071b8c6de51818a9e1e728becf43215a0e0a8bac4d3122e05ca8adc3b917b92f9e3938d9682c7058c1fa8be6a2b331ec3958d28a2ab0ee45f151418dc635f289bc3c5169d3a8e4d5932521324d226a2c3bb1d45349e6a08c1b1e6e2e72523c6e51a6635141428d26928b291c4a285caa25b0a0ca3d96229f4b0eec1e28b8c98833e942fa8c408ca7181c329907b005e0d8c6714405880a4c1a425c24f106a212c1c243b788860eda895c90f1b1e4bec8958c0d87ee3032895c88925f644761fb8c0e9b1f1c9c3908d2899c702d41bf825f1ce131062f68c408d471a8c6a087dd1a9d1a8e3ef87e11b9116761b187bd0d46338c2ce4c9f8776363a624c3bb18912db68fe96648ab7095c28cc5190bea17a45b6451996de17b464f449fa3fa156c8cb4103893e129428c810285cf0b9c0b94ad995b231e2888c25309f9443639b8e3d25e629d478782bf145e5332885c71b274940ce62c86271bb13b8e08884b90c3e186489381d92aa213f26d2cda512a9328e2f09236880b328c20245a58bfa15b477185a49b3f40cc6cf510388ce00c2880c5eb22c543f699c8491269143ce22993388bb300c423f81190bb1435e1b09337262207641924e439eb2013c19248f191e23d9a6cac7f512c623ec4928a2d166637146ca80f51b65343668683ea88cf044423342d585220b540184b0da1ae390a085c031098a042a581cff901060a44581803093c72c342f689e299c7338c60250ebab12563c57f50e58ce641ba871c52b0c65437e2979118a1b31ddc7e7c52f1f9d435e3df9568a1a7455468b4d718e5231ea6b2cd710c4635926afc6291abd43265b786271695408e3909022a18f0acc5f050c38e9e42f633f94e8a173189458750b3897a558c34750b1855e066c2af50af932e1d24a1a89829df71ccc2a78efaa1572d843138bd6a153503c25e8632a14b18bc39d8462a147110c9b382aa93e318a44f84f4ba27e3d2a84fc3d301c13b6e3de84711db51676770859ca13b1fa42fe84711db6405a84dc67f26f613d436450998896301284bcbe10e7e2f8a65dc7290e4232ea84ac48d0ce1424e3008894a0f7051c82b47018d0e1c026bad5511ae91c06148870101063fe27edd4090222186a7c8cfdb0312065c7c85031a0f640c2842c74117b9420e0d7857b098a187a83dc1811fbd41266c087491b053f7633a86a915ce1a4a4f6c5610c4627b487490489f0336ec7ee8d668ac33e048f2443f8f761ee421f4103820615822c3c95b26a24f44494858685ab0b5481e503f819603343b247018eba0a44383870101a240fa233c4c5087d10e621c84670c6541d639087271b3d41ceb35830aa0df1cbc94b90010e1941b690b8c36a0cf2f8cac48bdc96e32dc4ac48b74a0c32dac5b789d516d941763118b54a0af25bc7a048738e4e21ca827c36114a20b548274fbb805a1314af14eb19d6206147dd4ce3898a338a827c7c1207a2942826cdd70c623732825c85515ee00c2824c7411b9d0b3e167800ea08f1d049f145218a421c52821c0e10a8e11bc253503f8d0a3fe487e8764a07b12ec94b503baa0a186a6e1c46b086a370c366488d911a2f8a81cc4c3258940ce2218dbca0572f244ea8bbea053106c0f05027945a2ccc5ec4c8f8e421c9c3948c8ea04b2f345e189d517a9408e3948b74838b20440e25021961e2e8280fc3fd07ea2d4280ec37f070a4a9423485fd25110c2618483110e625b7274dced904be098476a41c58e62071273ac3b917792fce5088bf28a3b155c07c84fa846b08d428e8c28946339d451846bd86be1f2c7298e290d79201674d82a1052a40ea09cc13902d91d0e3a1829510093a6e745828b1d35406e116926c91e723cc07447a78c4a0fd43d3501981be03341a84bf38cfe2fca71ac72d0f412fce71a8bf30061405e33f88569d974a9487f841295633b2c0c98ab1246640b2805c2570cd53f6e81681811fb5401e5588199031239b22dbc5b715c5400e8b793c7083d3eae8dc91d69f4338f44dc41c584e2109423081c506113e567f3841c9ce329447384e9d9d3a062472f4ef3833206147d542e39f2a3e841718ef2801f003c3875001866a0b3a7fcc70f0e2202141484ff7904e10927fad59d0561) (q (ReplayFast.packedGroup 6 0x38aa469c175254a1c9c2ecc3c109830f145be41c58782337a0bac6e5218605d44e891c111a60f141dd80a702ea27446a2891f1296398c5c7837f06ca0d8c87f83850646232439d833d038a0c44260804f1605146637585b685f7029c2ec8519254a253c4478f0b0dca0bec4d245799306252c2bc942085f71f3ca03944f0bc217d4ab883c105f62df24d2cf0b0782340c67f87cf0e8225544c8c675124e24cc9cc8b32911f0f04447494f905e2d4440f46f5878253ba28cc0a71a8a17643f890c311a62744afd91c10f9e255497d87d3126617d487f89b907761bd428c8b9291a7029c8fd467990561cb48b045d9814e46c495286e51e16390ca038955124e19e42fa85d88cf303c459983c119fd174e65e83f717ed17465f48f1a85f72e245c285330e82445431786b484a30974ad3419d87862972064ccdd0fea258c5fe84d317f5029e1e08ed3254a1f3c05389910dca20b4447819d078a2e245be8b4d0c5a03244d480b11e5224e448f82fb199d0326ab888b511a603220ceced3254a029c44789910ba255c466e83c517122df45a6819d199e59442e9419d88864a944d286e5076e25744aa895b21f254bc5c288b7124e20ec12d829b04a202c4a3c894f26aa594409287ab0cf21d1c3a2853516f60abc0ce499187820f145c48b6316fa2d343c8c33f201516be97485af1c8d03266168cdd280d029e76980a70dca4a944168e4301921e443e489910dce4d948d349918dca390c0648791087a0f044c8443d8fd610f24c8c3c516c62e145be8b4d04ae19d48c74791916a1e448d248b5878230b2064c6e50ba20322053d3e9105e207c57187af044608ac203840d01c2029c2a5801b10fa0b94a9040c99c8603243c8c3c51ab90326ab891a50be6178462e8955124e15642ec86eb08e2264406280c9019a08ac51245d987822e14a408b628ba3181c41687ed164a17443c885950896052401580250232176445a863b0b153b4e3728fe908c2430c1bf838521fe0d8c7d291b51da626ac83d4ed38fe21f3c76983bb22553fa67f490c2a3830eec6c74fe986fe1f0c87f89b906c63d043f88385225a11843788fe9009301241cd470b811a3c8208ec7c926924c9432c84410e1604726c8cd9116b511868d8881f15c611841c290c2a363430c0bac7f1002643fc0ba50c387820f14a45509f86ae1aea082d53902091b6e36c86da9f7715bc7dd44479ec2111a0f4c35f03d106c600c81b08ee3082c3b85063905246c281ec6eb218531b63e49216909b20ac4264c018b56150a2b8c685207903562b880d48ed71f643b5416786d6059a1e3c723078d132e3f584ca8eaf1f643ab44f18e3213c2010c721004121c62f38c0082ab154c0aa41b1819e06c22d3c9ab0b4d1dc663695b48d7718ac4384505a81214120f8c7710d76141a020c1f1008103b63ec80ec838303340e046b58d6a4d22721c5c90e4e1ca4ad84df38e524f326cdc73115a6587c5304ccf969a0fdc5bd4bfb97f6515c667488f8e4e223a192c33f0cd508763989063064a386c03f809d043a296450687c1052206ac9884ca7940612fc84f405380a6390c99c4b5195c61ebc88280f913cd29761fd83f316a1274640f838508c22b8a4d4c7c91bc514966ea8d9b050a36e2260c9d12ae50e8637884a2805b19fc653802d259e297426083a101c21184ac842f98f921cc49459299068627e429282f90e1e58ec6f9452583c2079408d814316050876163841107da561c292821c85f71f246f180b1105a101c9ac90e1055e0bec96e8423095646b433092248d1f1cc4347431b935226945c4831b170538763e48e1ca37f1f2c6fe51b9905611d28dbc33f119116762ac859ca36b180476d4e1d9c3a37f464746f584fe38c437a8ddc8b931ca42e451b18ab2597a89fc9ab0ade29ca336d2332d2619b2007c243001d274602789d09c830f04a654cd98a8e18dc8c24ca599b23292437c7bf1c810b5e89f886f05ae00ac1d751af844656428d6ce0d0ade168c619948c9a4f15bc6938cb4966b08a459a51ab86ce101c91391a70f7240528d3c367080e4d6488d8d0c97f307fc1d34967878a0f045b146e797f21b9c1fd8966a34b55c4a0383c518b946861b482809e170f0478551598c7e29b284ac4072a4141ce89f9521075140fe10694589f370f0476e4277aae217cc1e08f9a801f09dc0075039843e564280ec7ed29c64cba7acc49121293ae6312935498df31bc8ac4cd199a232fa74fc48d247d1a3e3468e1b20721a3c53082c106153a4e62f83f5199d04160828c6499a338b43e787f5271a2cea178c2f105e531be392872318dd2ff65fe945719a1302e1fd83f318152926416944d0ce2292411582e49aff0ffc93a4d5d9aba0fec1fc8b4a9abb2d8c1fe8b4c9a4f3a4c81d4b5da77e57bcaa4841c91b312f41e780bf0c6614ac06e88d880a73d64029832489cb18b42724af3897a0f3c319903f0a3e23724e8d07308ba032c16b4847908e125c8c2417582ea3bc41bf851907760f1474f86e50faa501c2f08b8f1d823b6c1db8b968fab1c9c3948c6e8a330e140a3901c85e30a6c178417586fe14643ea894911b608d43e189731202274446d894912e6240440688c10a862bcc20091d50772470c0cd8bc516c22ee45bb862f0c42110c0ba4af39a4e34da4e8c9491ace35ac6ae84430aca50323eac51906fe) (ReplayFast.packedGroup 6 0x2356a0281f10e7e258c4b488111076436220ed40512d220ec50983cf07fe1cec46a841c97fb462c210487f8e5e42a221cc46b08711206397887f0902426a27bc4f717fd2fee08d9558970f1cdc0518a7d0a2e0b14160826908a246525a8c491092e267a4bcc9791bd92cfe399882b223d077e107820703bd17961e085e48aa312f439780990aa213f234ec4bd079e28cc0d78ef50d392ba639784bd079e13b43ac863289db12f40d4861c88271cbc276929720de1c34165851f0eb21d92199c229014607841048737140629e430a8a7d15d20ccc888433b841e104c199833b26f52c0e017942e8dbf367452c461187fe08ea0b9c73102e60c8c108873b1c8a27e458145ef87e6247a26ec24f0d1d08ee0d786df028608ec99c4461993614cc64341638dca058a152ce0120c905d625e8e7e8227044c4c3416382ea058c50389ef241a119c73185e108c1058e0b1817516a20a9486183610bde0eec0b190ff266604b412784dd110e37743084a51851e2bfa308c7cf280a28b44b18d33124a23ec59f45ef905a210c75b44618f9e28b414d84f2854b2d440b1817521860d842838eb683e350144b090cb0f9e2b44acb84f282c70eec0ba8bfb15ee21543e790c302c60a944f7920d08ce0dfc2f08f3e82c705d45fd8b5103e2221c308816308c21cdc5288b8715ae25a4a0290d30bde44725c3cd19182d294668d83f71831184626e87cf17f907c6861817517f62bdc5a88855097a2e1c30881f104be2944088945507012e1e5fd84dd16a21f3c7788b8717fb377497d4bfb87762fec4168b510f9e05d444390c310860e9477884671cc63ca449296311e4d2fee0ba80d7218521ae3e7940525f625a456b886a97d3196c2c78566970f1c846b84b5182ea2a3e3cd90c2950f17844bf4a4790561d9a509d16d214a25fa4f7d20d0c0e165a4d8c72904ba43522bcc57911df3d8441487668af320a42bc48e18cfe1cbc43481f1097a2154461800901720b1401881b10eb228bc7fd46118a0e2bdc0f888551f2d073688c8b230aa207321d2c54d089e4c1c3038f2d074a19c4308917909f5224e050831090d32bdc05f45b58e6e500487087b70f6616d23b3c737097a485c3da87b30c32187c1e782090ea60b946ef8ffa8bf715bc25e85292bc6110401590e50d2117d641690d11e59174e71e87370ba638f41b085410aa229647878f028ba723bc27c441186c216d20f8c0a108a22c8a05fc4bd017e10443df81f08b6b0b1c97c8a0d26de29622cdcc0b0ba5165e25e872f0ade4a0c2279225254208246f54507858e4bd42cd85068af3154c39784bd09fa446447088dd01f23d62271c73b08e70abc9bd41758be61b942cb90c3014e093c23991fb09c605d435a8e630a66372c233c3bb1f3105d68fd89ef1cc60eec29980a704c2097c39383c502ea26c45cb8e710cfe11ac225846689c711cc2cb8d45014e093c2718e630cf216d41dd886889c747ec39383bb10d21f3c97d90f9123e1f4c2f085f50af211045c98f1b172d11ce27185971a8a029c12784730b6a0ff42fd8a130d6a0eec5238e630a66372a35ac7af0a322b8c9f482011fce4414648876710f917ee2fd828507761ad22fdc3bb18e916d6053824f077617ea239d0c3014e224c130847306c24c445f6933288e7284c86185971126029c12f826113de138c6a2824f08e60fdc64f4473850a1f3c393895b25f60e2441d8c490ce619d41dd87310f962a3c7318d310646464c39d85b508e5284e2cb91fa8d0b1a145c349ef8f5e2b8c1a5820113a32cb47f39105138e27ba449c4e30b2e3514053824f13a2284c14283bb1125289644081d091271ad44494a139a8a029c12783bb11260ff463a44e38b2e0eec27149d1a37e430a2cbc5970be70f141dd8b8e8b2f1b941dd85968bb30cf433545978b2e430c05385d913a2097c13085f3150e415a2f9c82d049e1f3c3938e631d82110c44485f30d322e644928f2893a31f2c50945d9a186176443489a58f96378a2ecc5d90e4e029c12789a5135243e42218ec0934b029c2cb8727049e569c2f08893129f14e487c48938e4e43e42218d3518e20c9460746b598e20ff46074597a186029c2ec824f0b2e1c9c2fd86b50a3221a61e28b4f07fa2d9235ac5590fe2093c35a825f27d2098443e87af20ae1cec1ff8ec10dea2e5c2f9916c8deb2ccc44989228d6b1f2c0b1933300aa418c13387ef121a08fa2fdc6891f31176631691368b2f1f2c2184039a7d221f43d78ae30ea208ac01c417f82fe2a52271cc0f050a304a17dc5fb0c6a1ad2102c4430b2d047633f8a72814f0bec95285d909c60bec37292a5023a029c1e083c51aba21a44a793592ca20abc05886f50409253e17d811d254a0f04469c3c5199d05d63e794210e8205d2434c3c10dca4a944348d0326b2594415780b1095e1cfc49c8a2912960a6c98946f5895e4f5459d44e385f64a9408e80a71056253c3738195880e38340ca84e285f7047437282fb0dea43fc1dd8c0d1a250bee08e82fb21fe0f141dd8fa507ee2d3a230cc1307ee345a17dc461023a029c7168c4d050a14cc1e083bb1eb62fdc1fb83fd197a316c02980b119a2192c2f0853882eb26444a6411d82ea4a941e083c516fa029c0ba92a51e16234c17d87eb0dca26943e9828512aa249c1e283c12ae22e042fe811c934b029c0ba92a50782))) (q (ReplayFast.packedGroup 6 0x197609285b70dca197419e8e110bda19d43a0931312962534492896528f2501422085e11c8222ac13b465d824a16dc3728e110bda1c8432e82771269197609285b71c2207140538737061617b415792831c82057c4f78428838b04942db824f0dca38445818b010bda0a942f08e4104ee1fb42b68c33038905a60b48a7a8beb020c03f830c8bdb0f141e08b848bb720b440a87b5194d175686f8654838b28dc87541258dca1fc40e281250f960d7c952824f04c2097c2ed87ed0c021c242f686eb096e2c9482b85d508822c4c31786990f9e248c865881d07fe0ea4357901c8bdb180438492a504be098437893e920ae0a722edc125254a071441687f1091a1fac47b8b17096e26a46d344bb8f9e278cb1e8b070bda277225bc7eb22be0d7c3e584ba891b4a9412f915f0f961bc439a834b15c61ebc2ac944d0446101c01c9279220e0c32113c35f0276089ca87419d81c22984acc4125824a071430086e5033a0c3e2388c1c833b1fc4378873506961ebc2ac83ff007221f4214873b162a261c7334125838a0c3c09293e915c61ebc111822b081a03842a5875510f904960e2830f0fd623dc41686e51c221c841d688b5280a07c44b4842910761cc40ce80c90a9a0b5c90b87b7091a04942ed841f08420ea41a48839044613f425b8ad32435176e372940512c2432c3e783ff081e206c4bf873b0c5e4b3c32e84b713a512363db947d2412543a0cec06b0d16211c2078d9a81931c843e780c9033a46921d6c7210f9e20b44d4860708521c2433b8f29124a2a54a3c824f088217d4053430f8fe220b437286f10e6a0d2c3d785590f3a0ffc01c873b29e614ac8b688ed11690b5e05084510179071616b8735038a1f2c57192050f5d0a763f6835f06fe097c8af8fef1c520a748b783ac838b0b5c37293e915c61ebc206840f04220ffc3e788452ae209dc444940522da25ac39d891d10fa14bc6ef8fb703890b5e37282d7061e4a9412f84a10bb600940428f850bca54d424680728bcb0f144df45db8fe21bc416b830f0ae34a9412f826122be11fc250857102760baa2b8d2a504be09848af847f06be11c43728f851fde38a4701829d112a18bc1ff8a86894317f4751430f894215c42ed830f13b21cdc05345db8ae209dc2508e110e421fc416b86f10dca50144b482e90e6e2b5c21496510d1e0c563e78277112e0c5497d837311a50ba613b82e88ae312843f886f105ae11c43f592830bfa15b405385db02d615c406280d101a629b22b8d4990896114c2fe87c918aa44fa250ce110e421fc416b86f10dca093c58087cf094255c413b9405145a22244b18429124a23ec435869908820c54260c0a316450c5613b87cf145a0c52250cb01160651f437887c905f225d424d8c2720b10be67808453146e2aa216bc2d7254a0b5c3f886f10dca384401682f90e6e0c3c3728e410fe21bc4a0289691c220b5c01682f90e6e2b5c21487211076049416284a10a2e03dc70d84510892123434e803100e6105425b816689433904a0289691c220be439b8ad7062b238421442f99c820ba6a02896311f62494ab88e110f9e22243908f9b10d615c4260402d8e421fac47b8e410dca50144b4883b005a113c46a80f70a5210a2016ce410dca50144b090cb014e0ba44dd802d15a610a2174ce410dca50144b189390f9218bc91285a70ade12ac0a186a5181a2b94214402d814e1b94a028961219643344dd873b08521cc4b1d89f905f2386c1608311013a00b216bc7f10de21fac16b835f04c2097c8af82e90bca04eca87827d2d12002c2508f8f062a1cdc246956a89431fc4307813b06be1f2c3f58f4709424224a0491988bcb0d7c3e587eb097738a47c28a1d023e1abc3e242e985ae457c1af87f10de21fac09f950f0d5e32d216bc24f0fe21bc43f582d90dca51f458087cf1c8250144b1892511f617943079571270a134c435873711ee12ec0dc80a305d24d5c0f1821f2a8e01144bc920525320e9c1868b8704fa0b5a435d571111e3e6c0e2944f0d261ea42c98375098117963f886f10fd62c04581947d0bca10ec4ba8055184e271413445e58fe21bc43f58b010dca3904a028963124a2c0c127888f0d2619cc2f28c27196917964ba90fc838f071c42f457186e6501a25dc8970bca1cdc47084bb0782449227fc1491f0d12eead3886b1849018e03186d0889b15c422684bb05fa13fa532c689016116be49889830b5d225e44b83c31f4e41745ac48c5aad259c4070470d81062312370cd6914d51a5634a86990cea1c845f3469d81464d5c5fd81e088cf1cbc27e870d252e02644d0441da1c61c32142d2f70f7e1a72009c16321863b94009841d0be63b343e786e5050a22241148ca2883b2a3c009d0c302c63b943e58013105a1a2c38483ff0bc2398c76687cf0dc227dc4448467242e17ca009c6e500260a1686181631dca17cc8fd82851d99004e86181631dca004c1dd8ddc8027430c0b187cf1cc61c8437087f511aa258c4b48467124a20ec009824f0d321a4c220867322320f3c20e80b9043e299255fc72f2ad654d425d8e9a80271f2c90b837f070a050400980f7157e112476c40138026413a58bc229105a1f2c58b4c17a8da3652606cf130a09302e416884297ff25549a7838894271cfc5688fe31f9e260a49ad40512d224d44b189250f9e19d459987412731) (q (ReplayFast.packedGroup 6 0x94a13fc25d17fd09ae1e08be50c4e3192134c6230b85094608480e10a960d420f8ca1d0232543a0e2c7291769070e492856722ca196a0b4c72907f20942097cb23025e02e2092c72f097a44642a086330f7e4a8480982092aa1040e2a79118805b392c05840298dca049401687cb06be457c9528055049e040c0b48025005203148cb85b7105a280c7c290e11352181c1828271084a0ffc0e187ed0ada10cca60866529d9070e3e780cf00ce12ec8038a2d13b905a6081802d181605a4081802d254a457c1af87cb024a20b478c81c30fda18047a38709131a0a720e1d2a5105a3c648af805506be1f2c0e187eb1e8e2c5c71486bd143a0eac251827d081e151a0e1d15f0b6e070c37292a5049e1f3c4d28c1683874a944168f19049e0d7c3f887cb0bc2272c38480211f0a38a46d18a45023e28741358e4c82d3040c016815fa54a097c8af805520ad040e01692a522be01543e586e5020602040418025019e0344069815f0296179453e89c10836433a0afc6e5024a00b4952915f00aa040c062919701a603440678085004a020c2db825f049e56940b4822d04d24a1c7fc84a10f9e033c0e28067145a175c4ee4103805a4a9412f915f00aa040c0af8ed50146112425c92be82bf00b40af82d702be00b41af8e29024a040c0e185b7254a093c8af8055025a1fc4372860f03e21fac50e86bd075609f4005840f094d07c63f8860f04621d743e790bf145a27b42b0883d078a2f2a0e1d2a504be457c02a965103863b540edc449157d070e326915e82bf040c39b802d024a16dc952825f049e457c02a835f0f961b94ad28e7101921e240ed83c510e9040e01681250b6e4a9412f824f22be01541af87cb0dca057c3e781c302763b54081946d03e21fb42b8827f145a14941e282a517b109fe13f90eb1c6107c612786e50fe208c43078d950fd62a8c6e141038fe24a9412f915f00aa0d7c3e586e50e620a44a8584390462183c3fa8963124a040c3f58dc282070d7c3e5950b254a093c6ff81030d2a2fd4220843e83871b9401687f102be1f3c09285b7254a093c8af80551f0a2fb452281f128da070c16bc5710539070e61b87f10462183c5168c3125f6355c80681c31e9107c68af8f85023e29147f7835f1c524a9402a87cb0e62047414e804d0c1e1ee4081903719ae18ca0afc02d024a16dc952825f049e457c02a835f0f961b94ad28e710f12057ca3681db8f9e07143fa8963124a0f1481341c58bc23a8a0afd6511f75032612f844d1ce100b609286e50b6e00b44168e11019201ac3848a030d1617841ff840f14c207c498a84290bda1cc43f58ac8819304942db8e11005a20b4372815f01921cdc1348425083e275c111822b080e10340e280e08193057c09285b71c2200b441686e503b60d241a18f2b019210a40f884f10bc222d41118a610a8e3402064c1db0692057c0a681250b6e3844016882d0dca594406484c9031e38641748e27054237bc16b919685d30b6492983031bde38140c6895e819320b405380c9049e2c0c92988b5004242b44c685ec83b7057c09285b71c2200b441686e5084a107c4eb82230456101c20680e1038a434446241c5814e032458185e1116a42b42a3846c82bf049401686e50b6e0eb4708409d92225624284402d824a16dc372802d013a1cdc174409d9e56057c0168277038a04942db8e110e420cf404e87eb0dca0ba42799405014610a44b48ac9107629843bd821f0a5e1a74280402d838a04942db8e11013a00b44088731085226ac3e487210dca1f3c0f88f290bc239044928c550b2a15b47e1929102861104a18402d9e560714016812505f202720e2c15f04d23cac0af81db04ee04942db8e110e420cf404e86e505d213cc0e242698e6e0c1405341db813a00b40ed9283014d076e2b687c90d4a37ec134402d824a16dc0af8e11067a02743728e41280a13cc4b4842910764c4c39d963b05ee00b20afc1250b6e1b940af8e1113ae1c840ed827705d2145c53e88d528fa2c0c11e8429270a00c4160805911ad076e3e781250b6e38440af9039013a1fac37287c903b620443988271084a10a41ff8407081a07c4b1e85e11c82093c2ca856d220e0c220edc15f13ae049404e81db05f31fac51184710bfa050c24d86cd04f61b820edc9d7024a16dc708815f207202743f586e51c8250144b48ad7085219fc5648643196a48942628c2682bf027409285b70dca057c0b48e1104ee0ba439094050e6e25a456b81c58852594418a4169818a033c80d85f482bf04942db86e51c221f3c0af87370e6209c4053842907fe3eca0afc09d13ae1f240af856d038a029c185831101421a940ed867f0d022a8c84a816883b715b43e4929109fe29ca0e2d47d160625d417c415f824a02743e785b71c221fac3728e4111ee1fd44b48ad7085219fc2b78d2720e2564204ec1250b6e1b9404e833d1c2217b43e8815f04ee1fd44b4883b0e824c4a0afc09d0bda19d409285b71c220cf437287412626252c4a6892512ca51e4a0284412932390204ec65d038a04942db86e50a2e38442f687d105d21d0404e88110e6209c4212842907fe27dc3c085e11c820abc0ed8594813b1b940e2865d0a2e04942db870d05d21f242f68e11111e0c2c188809d02be1fb42b68935277e1784370415f855e1d04720815f219a10a431782c51819) (ReplayFast.packedGroup 6 0x182c0a68491093a209ca0181a304ca000c00d801900b6003c80c8e2f0bba5524055883702de2a5c9bd400f8fce1504a8787c1001e1cbc259926c80074574a22860b029a1214248849d104e500c0d187e7015a38bc9118233036e05bc732842107fe10341a880fb04860da40018911279a142412b90ea800709940019061007e095c7288f5d01c608647a642438522440a119ce2f24464574a22860b029a1274413940303461f9c3e3802b06d641b421083ff081a541c1a88bf5152e03ec96082431be608ca121c2650e8644cc44240ada2ba182c41394030f8e159c148800f0e2e09c483683ff015a08ce48885090fae411a056c827288a500c2b38291001e09c493681f522ba2b3c1ff872f015a1f1c305906d0e2e053424e849704ca17843f3850506d2133ca8785630486158411982cf08c33da41538e50859f03c412b915708c1003e3f382cf06d2003ca8742cf8346150416780db095d159e413940303461f9c3e3802b06d615048878bf5152e129c20792c120751586132906104ae23c22a0c2812a0e3e52292d46b0786101c345925d181105fe5f0817f16c113fea5087ed234d13ee5c58c0910e233f2257c40d09d1080e7c08dbd095e36ea0f9c16b040607cc9984023804644a40b741a386ce101c0d18e0c89ef375c5f08dcd209a440462b44f3861a0c4411e909489d3443ca5c44c78e5e13a4263822689e3114404f8b2289df2b3c1d54143828643ca274c72f10fe131e95081ad0e0112ee5e0862317a5129e3f387c70f7e1f0c5fa446daa8e40fc0b444559f4e188c3128bbb17822d545d686310e7e1f6433b88191f3a260c255892512721bec157845515121104a9a80e916d62bb45d04455849e09744368b6a889b4ce42b79491027a00c425c8ee3244a187c89384f72aa213ea1dbc629076d0c06390830081ab035452a8455028616a221ccd050c4633ca219cbd70c462f120bfc25d02fd0dde87c895506ee249c47e8fbe885327f466d83fb18510f0e1e18c6b07ea336a1e1c3f907e632121d7c7dd0ee50eb64538c3685f72be442c42a5876e339a13bd1bd08bd09168c38c891929089e80983cf01724a846648209134107264ad892916662ffc68541698ade40ea053c3cf2542404c3a8875303523324536404d8e5e404c25e841c805300a402680270106005c012807f018a034413381c902d24a9412b814f044e280c053899d1ec2000c7b383511499089e3728169009a00a40e48729002e00940408257029e09dc70694b31442225cad341c9878a268a0b4c9ab009904be19e80ba809b00a4026882d025e1c5c394896706be457c95295c502d23adc7d58e1d0387113c1224169a2be20b43848601044d04be0268029025e1f2c1af915f254a0a7c1a682672b8a09040b485e10e124164486817482d300a4097804d254a0a7c13382412b8a0d348af835f0f961b9482c8bf50f7605d43038eb70d160f4c1ff840d0a8e05a20bac82d0cda07241d3840d081e162a097c04d105a00a409781750bc21c2413288b5014e1534b2e4175805201341d686e503861b94026940512c624943e7812f00520eb40a68265014e55c43159133145a1a64214858f0e5e059e70390e0825f04bc2f0804d0e1200a413280a70f9220b417d856f054a072499293491cfe05d422084e90cb212ac27784290ce21b3c115920502ce17b21d6c6e500d61a2c1ff840d081e09440b4c84912fd04be02680290dca259c12b87cf280a28b44b18429124a1a4c34c86730882099471f80a7054a0292026c029009a04bc394871b053e4a94a2d8267078a17241cb8b72825f01349528029053e099c1208d0f0f961fc4097816914b608c20b4c029009a0a7c952824f28b64d640978aa702d20f142f086e5129e407c5b38b4a82d301340148aa7053e4a94687945b26b2099c120812f22be0d7c3e583c50bc243249069059227e131c6208d911bfa189c1948bd4825f01349528029053e099c120945b26b257141a6824f22be04b437287cf280a258c0b483c5049e1b94492869908821a4c3d48b3311f628b41338241069a04bc2c9902116d504be1af87cb0dca04bc5e887eb05d615d45fa412f9016513c3128bc1025e2eb20b4c6e5124a1a642208b3306be00a455383ad078a05a21d6c6e52b4e308c3f5962c82d34324a4c950f0fd62f44b348b5a809b00a4026872912cd01360268277009a00a43728169112e070a0b4c16900521b9496f83ad078a2d8c5bd83f5280d0eb60b4804d078a0c565bf8623170505a602680290dca4b7c18a816918c2501a18ac3c300520c545b5862316dd0c561e186e5062a2ef4a028963124a2fa218ac6232ae10ba612e81c522462ffa135cac717fd070e1e28d5d280d069e3e48367080e4d6470680e9034e06ac1d793cb0fd6405c33f8c8a809b15bc3e481c30bc24d246198e410fda09ac1448659146e296c08c8a6f10ee0132135c02912ce070c2f09349025a4c9422086e525be483413583c517062df43d38b7a84d70f0c12e865b038a24b44598337174a18945cf41c380521b9413287cf280a258c49281c3014e0a9437385fb280e10a43f9826a83871b94a0289630ade00a496f831512ce070c17443158dca281c70888d50b2e10a2174c3c517062df485c8b7a85af574c5c18a2716f90a964f791aa814b12f488c8b2320de006c0524253942e))))) (q (q (q (ReplayFast.packedGroup 6 0x95c679862317161b8c2f081c129ce0a3468581278162302433f8127029f4b7c1e1412799e61c842c3891f21aa596c4a58126827b00a400180cf0dc61c841df825908662f1409e8b7702862eac1f985870d122ffc220844317c222a42608bb882874d64b2882af17c2425c514413d84b21b8c390833f07f205e42c3891f17c21104221894b1772437c3bd40678bc2000c01487c90bfa031406787210dc603440a78b8b0382342c033862522a2339c2d381431e0e126c89f40678bfa33f43ec86310f9217842b786a500ce169c0a1813d0b3e126c89f844d08d6339c88185331af202c2033c42900ce30220a7c3bf04b22f3c5d586310fb20fcc0a7415d8a66165c673414f878e1dd45dc859717c103461b388f726b2101c3f593cb1a19033e68883bf17c5031668283bf17ad000e3f3836d104e500c00180c501a603440678085004e0204843919b050213a42e380c10c41000e3f3836d000500ce1af803322be008c12f92a4824f0abc09387788007053c0c58002829f09a40a780030fce37a4121815d114e07048cd8d808253192c0948f5e81ab15bc35280d484d3053c001915d0c461894a22860b092e12441d6899f29f60efc5d64247907e23e2119c2af0e7e28a2117c44306ed070639081c083f304141ba887a829f000c0a7818ba2be4a9412f835f0fce209ca2294030dda008a0bdc17b031606044b889e082f7159432b8f17123205ec9de41dda346062c06c41c18dc61f5c3a08991129a1de414d8a50829f1f9c6f482430006209ca22919b0da6053c0e08d03031a33fa0e0c7e71bd2053c8ae88272806466ca2281c10bc207740fc8d0919ee1c842b287d90c6221ec0c5817b0cae50dc2dd41f98da619d40c68cfb03f22d4467282ab26ba0f520fcc287180e27848a6855a831b1f5c3908741031a00820eeccf119da370467441c197122e14ae988c6829f209c8cd87e71bd2053c0ae8259077e00845e8414fa2ba511441394030346466c3f38de904b20efc0e085e10da607745a88873029e2e9c5d98bdb07e64c820a7c6750042053c1c441dd94ba077439080210a122ffa0eecbcd1752427c5af41c197862e845df8bbb07e60c020c3cddf10fa1d4417289c726de061c40f82c50242016428e41bfa7a21ea47f2418d93220a6ca89415d97aa0efc681414f87e62ea2082c6310fb2468c8dd91c281e3340c3118cf081c709a464a862b17dd036e87c80ab8b1a2ffa019c35f013a00cc1c1834d2a1e45bc9db83ab01b605ba04ec35f254a457c0a0813b248e543a038c7c306d20dac61985a30dc20522033c2152345016e39790b28067144c011c0232a0e383ca87402387560ea40df80668007209c3f3800306be4a941a695c52806543a001d4450dde008c001915d0486016c3028827084a1084206835101f6042480c876307fe51148ae849d18560b4c67781b904ca1f9c3e3864301561bb4437809d012601c45b881e5029e006c0198281046620140ae81c10c9e3a448748bd2813b03c4007825704b208bc3188c628127038c73c81851f11016e8ae860522ba511424e8023044a0844121882719de000c61582650bc21f1c02d81f90dda125c24283ff081a1d74070803f073e0a0400d802b029e205439c84b50a5a18bc04e8461031a2dc40ee83f9020a024c54f8b80831b06340bd8e5c83bb07745b8824717aa0ca45e84247a82a0c5422a8e32813b1d74007829b04b200b475840718fce1f1c01582810f09016e4138cef044a10540fc4023a88a1bbc02d8247288a457424e800304ca209c3f387c7203238bc121814d059e1bb4a018497090a008c3218a5f07fe02747a68f5d1ee239447b680711ed50b3e0a680f12266003c12b82a1042a4f3472742478fce3f9c8829223082a1e5471783ab074e25dc8d0405b80b63fda121c60b22b9016ea2286ef000630ac7f3915d288a127410886e70bc2209c0ee86ed2806182c02d83ff029a0994121809d08c1090e078913304ae096431391a318c5000ea2286ef000505ae207816b074d08ce2888e8c80b71f9c02d828117f213a202dc02b06d213ba001c1a322ba511400195a100b507e6413841f09d2406490d405b892e1b9c0dc81051016178436988272806182c24e84910126016c2b2863123d61f641ba8e9309a6241c48b894b0b7605ec18d405b994a016c056c4430a663df475d405b9d260efc5d74003a336000a01bc67f0eb2038429086d080074574a2280032b42125c4138cef0372068c13287e70f8e500c305849d092200dc80c864300b6129c27495ef07fe103420a835101f602ac54b8785015a07940a7803302ba038c0ae880516e207047448e8b1c72135c5d841c184320a54171415da01e0a5473c40e38302064c72e40ad84ca03c4007822f05160a84402864f1cf502ae03381e480b70cac41b921b0502089400d802b15dd00de8ae9445093a099401b803f807e3a942668e82807f0a6c14582a11d2900de413800319de1094112841f081a03841ff95a122ba51143058491093a500c24b8c8f0da61f9c3e3838727960a041cf801b0056091c8b480a9029e070426186130e2a1cec01f8037003e0efc37a8ce0806f09942b08b710ffe0b6c16f8f1d006e4eb408792011082218c465815d1e1207e4828403f801e007c12b825918bd003e12b800e8007466c001400f84b22d8a001d15d288a) (q (ReplayFast.packedGroup 6 0x19e41581950052000c604946b22a231ac12b8a65000600a4604946b22a21f2463582570e5234145c58c350712245c33a855b1a1609bc3f590450ada2d747f395f480730014001802900ce00e46f88525077e096436c82a916ee2f743f5806929422f845d582b305da0d5c44f889b225e249c45b833715120f5c22083ff290e1a2c45440718fd6411427a8ebe8073019c0028003005201c41a58ae30e6a1ebc03591af0456101c20680e10a9621f401c873b0a5623b445483bf04b22eac5f088af066d01c60338003000a20ac0148265077e0964038872d01b6049c035822919de43841a3834f12f61ecc12882e50b8a307a093c72d029a22a40b3407196ee13fc5f08071175603fe097806a81b7019c067c7c9000a1cb4049c5590c0e2cbc94c8a4880e32ddc27f807080cf0014001802900ce024c6f883bf0db20aa45bb843317ba0fe44d882af26b24114062d0c71755024e0338005000600a40498ae30f5e101c206840f077e09645e2843317560fcc3448be1030e2ee4393822e8127019c0018005105600a41df8259018a2ddc5e284330e520fe40318179038a0e242c68be10cea04145ee903d179d019e0018005105600a43e480670da637c41df82590db20aa45bb8bdd0e520fe4049847505f237f45d58bcf17c20d5c3ec867705da109c44f4093a1562d84406866b114a2ee417a80871df5019e0028845000a000c01483bf018a2ddc0338625140e2ee2038c17f1755019e03181c5025a110499c406387f21ca413f4005800600a40338093269a2e2c6888005105a1c240388cf3029a22a403181c11a161fac06d8f7f1c2a033c7b7947d1e32396402282a7052a064c7bc8f751ec60c1413d86b7073a088c21b86ac819f1c24454814d0542033a06dc0030052179c187826e819f3dfc72c91cf092a02f4b2d8f7a80c700a40018d11269a09946358257067e3dcc7b78f690de206640cb87eb1ca23d7407f8a4309121054924806280e3001404980670052000c6888709038210f468540058052000c0498d1117164d3403380c500e2070468580cf19e647c4311800501aa036c19e83490686049c07b826f08e228243469158824f1c8487d935508824ed4b2d40db8052000c67986230382342c81c80db01ee09bc2388a090c5e049c67384d3122e289a093cb8714fa08cc05840dba1f61a24b2d8b87016103560628cf323e22e2c604814d115208547b18f6f1fce44149ce8e59008a0a9c3ca8f78800b024c01480031a2203140678cf3269a47c431180710382342c5c58067049e0a6c14582a101aa036c07b826f08e2282496f868d0c7e298482f8ead239e001207bc6230aca1f64318817a81b733cc390891f037e252c22080f72cb50356014800301260a2c14d80c5019e33cc31191f11a2201c40e08d0b0e422e2c9a680671812053445482151ec63dfc7bc8f75220a106c4e68a610d6e21ec0f9826e819f00a400180931a22070468587eb269a019c067829b01b6454406a853921f5033e0148003012634440e08d0b0fd64d3403380cf01b731540b940cf8052000c06287211716454460480cf01ab46b421440cf923e4d5448b85330157156c673928304dd01c60148003012634440628b8b269a31ac12b833f00e207046798d0b23e2188c14694e7024d01c6014800301263444635833f04ae4d3403381c11a1602ac0d38cdb017602c40678071202d033e049802900063444635833f269a095c05581a719b602ec05883c3018a070468587eb04ca2e2c0338cfd02ba17ac3188071078e414c82a84cb0902339a055cc6b067e031439091511812539c1fe80b102ba4d52049c3bf000600a403380930e122d841fd80cf0dc61c8412c80ab178a22a43158bfe8157000c0148093019e019c1df800300521c240e0843d17b9024e0148003019e1b8c3908259077e024c5e2813d086602ac5bb814317560fcc06d40ab8dc61c8412c83f901560712049c0290006033c06286e304b20efc033809302862eac1f9818b0ada0354390826b21f5062e0148003077e033c062806703822f743f58259179e1f64318877517c219fc0b9c0711969035631285a1089e2ee2049c003077e00a45bb87c90dc60efc001802903822f740498625215603545dc409387f21c841744067800600a403380cf0e4205cc0c580930c0233cc41680d1034201ac677834319b229820d0c42909f5024e03386010006062c0148c6b04ae0994033852502e633cc5c580cf0e4220b42f08cfd09f6159403582290d1633bc4f89019081a339cb5289c12a8e024a0c5c1730052000c06786e300ce17841df8259178a062c0a181a10c022f3a0d0cbab06ae0fcc41685650d7627c45b08bb900d633bc0518a78831700a400180cf077e2ddc19f8525178a1b8c390882d0bc218045e785651b4227c45b08bb900d608a4345854d0cde0ffc206862f03420d442a8909682e7181c033c5e1000600a4033860f018a033c39086e3027a062c0b993592ca20abc05886770e7e214c51489390536520a0b9c003005233cc0c581c11a161b8c2f081d304d2339cb2d853309a6192c48b894b01621a3ca3e817284d311c432085750fda1cdc0518b51281e29845c384f3083e29f49e08f4a83a7336c679862317161c842148c09115206fc4068215033e1104b2d888303a614bc39b8ae0831700a40018c6b067e) (ReplayFast.packedGroup 6 0x1f2c0149003003e06e4ad2813b19de534c3078231006605bc203840d0f7632443cd881520764abc0ec8183084a1e2c24c92bd0121007e41592a52006457c1af801f0e2e008c571834b0f5e097c0688fe7220a07d410089c7255e48cc1868c910b8e21f40908620804720ac75b8fab1df6236a00fc82b254a400c78c824f22be0d7c0648ae306961ebc39a825f01a23f9c8828201138e48cc1868023192221f439d8121003e183c1188fbc803f1f3477d8ce3213210fc22c8fdd17ba007c6cc40c990564a94127915f053e0d7c133945b069a3adc7d5824126b23bec11a9113024d024e002915f06be000c3e580290126047406486d32bf6143c82c811fa2be143c3f595a5254a0d7c3e5860f013a370c74d411d997641d488581db1d350326064800506be1f2c049915f000600a408f811d025e143c82c412f8fda00148af813b2b4a4a94127829f06be000c3e580290de204bc12f8e9b08fe133c3ae869f15164ea485395351b3e43aca32412f800a4a94127829f000600a4923829314d20ffc48983f51afa07046bb411f8fda457c09d95a5053e4a941af87cb1b0e4b7c2ba868d281e3ce4263918d047e29848398a7c823b4a94127835f0f960e243399058819300148af809302765694001829f254a00a4118811d0192047c12f8e9b23325694118860f0de200cc3dc8ec50e62131420e8c0c823f0014ad280030462183c952824f053e00a404e945b0fd64d64378812f211e0fd41e68912823b5694118860f22be0a7c9528d87023a097c74d87371dc5047614f92a5013a099ca2d87eb072e1bc476240c9a2be04ecad2812d254a093c14f838912aa25743d187a90cea242486591571b6236dc6d491db0c620bac1ff81768127000c00292a5049e457c14f835f0f9600a404986d3231257ec3f580c901663e1475b8e290a263fbc5f6811f143a0ce408e8e0d001609f420790951bc2442c8a0867707ee484c220813d08e2380c25189ad12fa28bc232926d061904f6952835f1c52287400587eb22be0a7c30786bd09490326afd87eb06be3f8465a4093800a457c14f80030052024c5f68e0d027a032483a864d221504f6002915f053e024c5f68e0d1f0a047c7f7835f1c523adc00192a5049e1f2c014813d053a4cbc44a8471023a0ffc2f08e030c5e050c62c8c570e7e287c54a414387ee35cc5d58d7b233e458a09ec231025e0fdc6278b61187e03dc623412f846235cc5d58d6701ee35aa064d15f1fde02cc09692a5049e0a7c3e5891f0712245c33987a914b602cc1189157178a36c461f855b1b51024e001800522be0a7c9528029027e024c12f84a112de034409e80c9025e412c88940c98e2e41d4064910a827b000c00292a5049e0a7c1af87cb005204f41fb8c4f18b2311c0e086310fb2314c3ba87eb099e315a09ec003000a4a94127829f06be1f2c0148d731afa35ac3ec81c10c6235dc3ba87eb099e35ea097c29f254a097c4b7915f094204fc127835f0d12247c1c489170ce6049c27b873105d637fa049c00522be04fc00192a5049e0a7c1af87cb0052099c923945b1976343c1209359046a049c819913f0125049e48f8389122e19d480a950f0fd62f746e98c530ab63722002c0030052001454183bf13d5041e31181f881ff1b8c6ec40db8ce611ca06ac5630882160c4c040cf825a4d22055c25917fd024e04986270382314a049c1c11ba5019e6ec86231b7900e66dd86231bad00160018029000a00e403380931be21b6415182a918d6342c394806909fe02c49fe8cdb0cee0bb444f889b124e24dc54486ff088212aca4388312cb5024e033803900060014415802901260d2c57187350f5e46bc11583ff033a152c093887d01621cec3aa8b151a16261c9d3409380ce00a40018039000a20ac63585250e52095c0498cf301564d6420382af0d16107c604833d0c564352055c029000631ac12b826519b602ac05893fd01760cf4147806b029a22a47b384f51ec902ae39680ab00d60d1c1a785da8157000c0148cf318d62e2c4158c090b3a342ca40892b12023cdc831826e812700a4001803918d6095c0338005019e336c04980ab01fe02c2067c7c9086246aa055c003005200e4604806718d61ca42928005012602c49fe86772c62248c4968937114a1bfc17884ab010e023467387330aa63e2c46e4093819e019a038c72d0f92024a033c029000600e45c580051a0a019c3698df10db20a8c15482ad04ca31ac68587290fd602ac679862301aa4b7c63583c319b601c455d90d481ab3414679862323e22e2c604814d1152035410a946b2b563d748ab8e510c1e18bc2b1848721da177a055cc6b1a0a20ac3e480ab181211d46fe83c327fa036c86a40abacd219ac48b80aa80cf000c01c80291a0a0014415806706962b8c39a87af081a103c4228cf323e2041c11280e114ae049c05884f30146075c6738afb0efd049e172854910f9041e6828623081e10342038735069644141168429138e041c279887d030e1d3c1528d0a80cf000c01c80291a0a2e2c0028c6b0e52095c0338cf323e2049c0a7862310560414344838904de02c433a903d1a15049e0018039005234140338cf30c4631ac12b872904ca0014604814d115251ac7b986eb0391019e0148003007231ac12b8d05000a20ac3e4806708ea0f0c6fe80b10d12036e3128a0719cd))) (q (ReplayFast.packedGroup 6 0x1ec46a786750fae1ca412b8b0f20d2484c48b80d4804f12f40048d550f62353c3979347105223bc41885791a821a8c9918c7d0882054c0ca8ccd1a6e34742b2872902e619d4533892280131da40048c1b004e12f43978ab521c2519c3d986390c6e094c2334027804e352404c8623089e34da04cc7690012306c1428d1d013231f41fa825702be352401384410e4206fc58792132026260c3d193288133057c6a4802708821da40048c1b097a1cbc55a80730a5e06446a788c30b2e34dc31181bf224e28ba013c7690012306c99584bd2a6a0a146a48b230132027c88c8ab50b2e057c69b8623037e449c263867f082500266aa8721034e352425e817f0372057c0df81d72542404c0e4862f0882074c22f82af23b2353c33f8009044e1fa401382c7059a0f9c0da94a518fa215c3e582571a6e3d5c66695ad27f5009e950819b156a347442a8027124200642158ccc83af1c840bf8ab51252249c4ad86c507ee31f405f8d1c83a74a5c33f8d4f04ee4ba20e4d2a12026082431784bd0e5e2ad4a6f9119164614bc07e80e11186213c6a741bf8ade15d469b8d410c62178c42c82fb1312110448e85d4834f06fc25e87b1034e35520dfc1b90af207143df81bf2025071639788d915e506fe0dc8579097a1cbc20e87b321c1069e0bf81a70e421cbc0dc89a9264e34dc2da8ccd026e34742cd8955225e096419b41a798fa0cfc397867f264e333412a86e303431c941fe817b033b138c86a41958e5e12f497b8a331dea1ed43df866308cd05be6a9867708861c640b785630aca350495886350956065449189370339065622f8f151a9d05be6a98677088605bc6a9873f0329067639f86f8832b24ec51d84ab2562350425692cd130a253422186290dc6599c49486770e322abc600881b0c96217440c8fe50ef20b740fd8535079608e415a416f924e1b8ca3c416b87ea354c39f82b302d634ac5768257063a24ec312892702de35220b5cd5305661cfc1fa816b1a92065469b8623063906560b58d491aa64a0c6a08aed22fe3c420b5cd5305661cfc1fa816b1a6e054c60d817f063905ae6a982b30e7e0fd418e873f05b218a43158d2b183605aca3341938cee1c9c22182ab20f21b4c12783171cde20bc40f852f0e760abc04392cd1e66139a0c5ca9b2c61061e22186e30c9505d61a5806a82cf05d463e84c90de60f840b3417584ae1324379817482ff18ac3138d371d0e35220bdc3fd002d05e62f186310c46159442c85551306262447d891d2a224fca0b3c2bb1a6e110c0b38d4902ee35543718f1e82ef20ac24c41678cee1f2c85a8d550dc61cfca3c864b124614bc8658167230905d669582d905c2347439587cb07ea05d46aa8dfd1aa60acc0bb8923125a24a449b88a525ba0bcc268895a82ef2a2483c84410a1a34da0bac72b067e1b8c0ba894b11921dec6a4852f1dee395469b85e10c52110c0df41758e56249444e891f119a136c17a417384ba4a4a0b7d079151234dc220948682d71bcc63e8167130605ac1708d1c82d724e415992cc82cf18bc31a85431031057e39d873f0e82354c4688d4e82bb09741ab867707ea066c2b783d9131e22ea0a9c54d0c0e39520a7cb7705662eaa0a1c4710fd2173a0a0cddd173904fe3e5843522f904f641288428277147c3b2412f8c0e1012093d64d16ed007e00f8bb88243598c5f1411fa1ea0cda068c7d327ea17a43b68c8c813b158c02640938fae1732002c533000900a61378bce804f12f4af140238fae28fa00fc3bf19cd005e39293d32a190016318865514164ba2001c0290006001400f8027002e4a94133809315a62d140118b29049e022471e8acd105a2c5c50d83f70d120fc44218adc804700a40018005003e4a941278089004e005c133809315a62d1454a892512961c6c01180890e7e2cec3bc8add067a1cdc2fa4093803e009c00180291672001400b92a504ce0704011d3e91691007e002835f0f96024c011801f22be04ec0a08f38803f008c049801f000a0d7c04e915f254a098412f847f02be38a4849409d8046024c00f800506be3adc1af8a9c8047024c3f5801f000a008c04e8b172549032622092128047024c3f5801f000a0d7c952829f22be20b45b6802304fa09ecae29057096e38a419c840f0a8e3fbc3f588430d7a42b42514093803e001404987ed06be4a9441690030c0205ac1d4840d2816162a062c78b0efa23b4a4395c11461024e00f800506be1f2c0018029254a457c4168b6d2006385c203840d081e1dc42a38093019208a40358b1721c219bc9cd8d0f253e034408f84a322fa031439995fa818b175c10d80c516ed047e3c586f081a3035c39692bd07410326002835f105a4a94801915f1c2e1dc41ff824f16da000c0148eb7091a38244d295fb20ce1d7434f8ecf030a3f7a049c82d254a400c8af8e170ee2171c303813f02e9024614a8ec880471fac0f8401f800a4a940498091004600149528093012220ac8af829f003e385c3698df1080e10342078d0f19220324002882b254a0d7c00195a51e32183c254879b22f903266f88153069a05a40a540919056571428c900280471fb41af87cb0752008c57187352409008e952829f0f96099c687824114b5007e049800522be0a7c952835f000600a400f86eb0a32047c92380230191007e049882b000a4a9478c915f0006) (q (ReplayFast.packedGroup 6 0x361c13580a7010209ec06180390566202c04e89411182585c04c409d807209ec06182d915da0894101409980060262040c0a7016603fc6ed8d870aa2020404480b31bb6361c06182d9035a09ac2788291079e1cec13d823f00060022040c0b31bb6361c0d68081010602741e784f1052102060d680b90abe1efc3e087b30f72020427884ce813b1cec0598ddb1b0e12f406182d904d609ec1ab84f50e064004124809d224e13b43dd820f075208fc036409d9b0e030c12e8807043608bc04e87d71579029e05980ff1bb6030c16c8d8704d609ec12e8371101620ac59f90dd2ad2029c36980bb00720f3c11387530f06016a05dc35704ba2a5415980bb12460cf445b962b083d029e0598ddb1b0e20ac86e9569102a030c16c826b04f60354053803904da0acc0f140a7967e20ac05340d58166376c6c3882b21ba55a459f80d5014f029c739868d02aa016a06ac0b31bb620ac6c3881501860b64135827b00720acc06a879905a6078e1328e2481ab02cc06182d91b0e09ac13d80390e762c7c06a40ff8166204440982390da603fca2281e31a460d543718d8526ca2cc413484011b0619dc061825d100e202c159927508f622eca1187e32091078e061825d05b202cc403880b04d61cbc399825306ae078c33b82b3048a0ffc93a847b048622ea122c7330e5e33d412241e38dc6078a129c6e31ac909466b086231ad90916061825d100e19dc06a82ed113e090ea1187e313d903fe11c8d870e6603fa11cc0c304ba0b6405982391b0e09ac397827b048600e211cc2392b42000c1d98d228473030c12e82d9016603a411c8d8304d2090e54a82b30176248c19e88b71afe09c211cc0b301860b640748733000608e41d98f3d018609741d9833f0176076a11cc3b31dbd087e05980c305b203a46b186231add078e6dc86231ba9076e68a86231a2d044619f82570dc602ea061c003048a076c39b80b3018612f4142807315ee291c063851f00b21ed440787b32026449c50b833b14ed016625e8073050a2bdc063851f01462c8c0d68737102a047c05c82c503c60164224811083c71cdc52384bd142e01cc05185171c3640a44cc8ae8823f1f043dc86870e0e2a2c43640c781462c8c0d684bd0e6e0f3c4fc87110f7e1f043d987b905824a8411c8a8b0611030e0ed80c31016004c04c87db007219dc10f827b0802047c36981e3018e066c8ea88c11316206c568873b1cde019a112c6231bb1078e061809908020d643ed880b03c6066c8ea88bb1182250c4c5858122a6191c6d841e38bc202cc12281db0146030c40381e3046215d492a8143095637dc117421f95ee076c0618245016606bc57e837d018e087c118940f14c2324c070411f900e02cc12281db023e030c00980990fb61cdc405840123aa585c509819b055e031c53e834b1119047e33b88bb117a249c49e8b411529031e061809915ee02cc12281db0146202c57e837d03c6087c0969263044a090c06f834324ae29f415e851709720abc15f824f018e09ec21c811f2c2d090e13a89ad00e50896059821f044a09140ed87370186186c30e83db0f6a12d43079299240a038459b833114f9076e061815f04dd038e16a823d072d030e13e919b04a2091441387c70166094c65680c301c6568412181db0e7a1b5433b880706b225143ef82730b964b544988933124a253454a86910eee096c2c2908c84fb229c122c2450006348c059827d104e59ec6c284771b06201c57b87db0e7e1b8c1d98edd1d363ca48cd857b127236047538fc484fb361c001842e81ff460c31180fe84f7359c3118d7282230444978803084df32743118cae835b06b42be92a084d70a14074426984d2357c6ac42698c4633aa12ace851779094e946824484a332a43118c96848732ac3118c9883b7000c79a40e398fe188c64040b3986e038c61e87330006058c61080b281c7038c39d8c370e821cfc61c88d11895038e0018163016630dc1218c4b114e038c6ed8733187a062e0ed86e30315090e00181630166568461b423f8fb6202c200881b130622e4b0b90b123a908e603989990c31042e0da810a846b324418b412b828a0aec773846d06ca04aa117c003045d08ce0a2843a845f456c6a740338fce451c8cd82430065086e508875883f718c4a49885883f3167caac41f38bce178c5c14101891e11f203fc86100fe0402008c0110a5619ba0f8ccbb29ed0796958863509d619a20edc7290dc654320ebc47d03a70a5c1568e96839f306c63e81cf1a5505060a08ddd1a6e17c46a441c9871e575a0dfccc51982330c0bc8b78834f10045d54191902214020b9c1e503c2046cae4416b9c6a4e3a0afc0030025054e3908da481ab0acc17684d52599026669b86231a9101b655a80991a6e03546aa87331056437403686231a92002425f83d30452154c35882e112f60d4c76b88610f39035600480d48133002450380d51aa901b663e82570e52026468e83f512b622840048d5302d61a241768d550da60cf4036410394b20faa06acc7d05c205ac68e409980120b82013c67504ae1ca436c83888013009c60d809918fa0ff40048d5502fe12f43d88d4f0cea1ca412b92130882040a04cc0091aaa2ad452340278012355441580091aaa1cbc55a9323199a1d9c63e802722c234da013c0271a92188c1428d1d07e60d5c25e80091aaa) (ReplayFast.packedGroup 6 0x41e0018c6f025a001443d8d3f025a000c637800510f6348469d8c73064a3abc36e8c111c5e175c0ea903a81cf012400840e1877e330a002cd1f1a6a34c40028d2c81a717c431887d914c6034c47d81812775034ea8e8a62811303dc0ee4015801600e4008815f002a00de30590f0802b00e431386250006011c69582330091004600180150022182c0018011006e2e4c0058b952416200c8778b9b0f762e5c2d09503088209da01bc5ff0499004600189af00162e5401c8b910022057c5ce9449172600dc394872116ca16dc5cd40378fb218c42b285e323460364aab897329ee470c0f680f31216142c19390bb0b7500460018011002b004c5ce40119012000c5c8800b00722e54a248b930bc60ac4413887b0f7a041c096838116f1002e04480150022002c4ac8b60801725640058089002a000c5dc882d006e1f2c06b8be1219e2ddc1d28bc50c56539c3cd80f08017002c4ac8089002a16dc5f18723105a18b4008800301a62f14221801f0dc6037c1fb8bab06c243fc9998f9304c23c647578bed05ee0fba06fd0f912e63f9412789012821034e4f58653003d002e0448015001625645bb400b84ae023426480110cd60cf415482a7051e034c00592c724823a3a005cf2100163922069ceaf239e3c92044c0030022058a01bc01f002b005430180370093000c8619544806f005430186010f9620b40088003078a0ee455a803701120dfc3e187bd06c63b6c8a2907b0091022600a8603105a180400183c507722ad401b80111e323fcc884808901c2401a044c0030232498c714929b2af100de0018381070a0d942348edb1e3251ec130804502723aba00ac003105a256400a83c501a61f2c61d83b901124ccc1c083850f7a1f047758f191fe61b242378e651d5e088c115939b156a0cbc29f80370ec502260088959008e0f1400183b91a82022469b8f3711f2241406f85e101a60054416851301ce06140c0813f00923c6402a8eaf029605cc20a8263052e39ea0b9c82d08421984b06404980924a2209fc00323ce57fc20f40e7800634dc2b28011180216ec2de862f08b23bac1bf960d16d1037e044800301a630ec1e2801112b2011c1dc890f1a6e04cc06f85b701e21b8c7bf900723fa3e4206fc01112b2011c1e28003077235040448d371e6e240c44181330c56243c0698c3b002a31f406f80d7088e354ca7380f081bf011c0018c7d07fa28d469581cf011a060477f408981a6000c61d8015105a181c06f8147093e022455881e906fe3fcc070c297055a3a72044c0df0c0e065c0c481991cb639b4111822b0112410c14b907b04f2397a069c3b9078a25640019542802b0ee44ac8003002a430caa1401581a6037c00a818901a6181c4ac882d028e127c5589643025d034e4ac80110772011c00183c5045e350469b8f3711fe24a40698e09038203c2069d48118f900561e289590772000c41680110fde30ec7d08015121e44b4023822f0d46350469b856502663cdc47c89050b7a16ec069862f2c1a052c02a8048802b005406fd5172bd50056303814720f6127c01790371f2e090400a40d39eaa1a847a740478772000c1e28c1a8053000c1df8c5a80230044001868b00d608a4501832d0052461410780e101f607841078590803f000c861801f171500a6345806b065a280c1148709105a0044001810914b2038458c8b1b040e078418386072646077a00fc3b31739004606980df01ba151c4ac80030d1601ac8c28ee9230a18ec293822901ba034c416806b00221a2c72a80cd0006181c00f87cb26460d841bf96331e320c1436584a3256e1fbc09f401f80d6461472a86070d1618ec31783ff0bc2000c8618029034a300402380b3003e091c07a4047a30a149c11480dd01a620b400880cd2032011c073928c808f39543038229166a06ac02384a3278a07e4aaf4047808e05ca0f1c2bf08120fb2027c04f023607640a4415580062de4399882b00e625dc5c281e30696003c13286d904e61bbc0aa41e3940a01ce001807283b7459c3f186ed07c6251c5bf87fd17060c545c084430bc20bea04fc72f0006376c039d48b1715016e0d684bd0e5e13f4039805b013e0a4416a82cb0171070e5c0856513e1063622d867d0d5104a6001812882ab56dc82041299cea34ba07fcdaf01fe057c6d840ff904e36ac36a818c81e345546aa40e387ca548206ac05f22f617e205ec05f01d645ec05e40c3829a052c02a90fe817b00ec2fc40bb8e422572059cc0b0452028c39b81c30d3a02f2053c677014659d42978128813312f4397880b080208fc39d84630e2218bc157915323e6585a040cddf09f900e60af803880cf000c8614039814e020421c8af71b0e1e6c03380990792030c16c80b3017608bc7838ed902220d3401c84f101c502ee19480c2814f026404080a71dba466c6c09147018600cc33a94811a46248c1ac87df106a02ec06a86290aca362206ac3b904a902ee1dc8e84814f029c01995372b42026404080c30162044407840a7813256840538edf077212ea053d537014e3cf41dc8e32814f04440614099810202cc06182d90132027413595a12a6e334c6b2821f0066094c8cd81db2c62248c49785cb04a1027605980c305b233e41348edd000603a40d7851506c21024b1c93b88133030c16c80b31b0e09ac13d40818166030c16c80ff1bb6)))) (q (q (ReplayFast.packedGroup 6 0x1ccc7e387b50c3e0f946228eef0062154c2a2855713be08b421140318f6a311430f801907ca1ccc46e80fb01f2108a00cc7330062006477a882b10863ed41a5806d06220c2c04d82bf1342377c3ce406d80321ccc415881510863ed477a803100da0afc17e808080db0d2c3db8fb50e660c341f4809b10c2460200cc0310e66185425a8019263a1edc1a5955507d60fbc4e9809b0aae01c200cc031097212d430a80850e6600ac00c836f14e255541f789d3068a026c188882b108651f2018d409017e01b402e817d006101b639983b10c3100c645680bf0e66017425a84b9108601b40d9834500620984449403194ea00c41f2825f2b7901c6399830d0622436c1618a7e80db02fc02e83610f9612e4456873307de186ca2c82c30f761efc018826101420e1418886670f1a436a023c73f0e6e029a01bc003173a000c02487cb077200dc63e8047154e34dc0368071105602b49468d2a818b0fd44ad40ad90561f2c0b393651aa501c600486d3000603c403886f080db000c0368629027101c600194e71aa619fc03883f51a3a58e49a04071867e1ca412b801721f6435439d8443055e4dec695404780060ee401b8c7d0e52095c00486d3008e0ff403880f1067e1e44695817f002e539c1c490d50e76036c6a940718772000c01b8c7d008e0ff439480090dd608bca40892900e23524313895a80e30ee4001803718fa002402486eb045e520449189370f9601c468e8dad0862354a038c00300121bac896882b156a0d8487f9333063e3adc78c80550d6601c4a2d80c51aa500de0248037015a1cd49938ae30f5e08041a5800313a21ad2056c037008e000c1dc80090da62ad402480f10de21c840568d490c4e085406c8d371fc2038469592831a8204fc31885eb1aa6505420883f71a3903866a487210a6603842f0814b0bd6354c2e88d4081c314cc10a82e7033e1cec39f8d1d25fe354a06cc037008e000c1dc804901e2002437880ad1a92085436981330be203648ba813881b335243138721156a1cdc4708f071aa62b5c47f891b12b61664aa783f7088214bc27c8d1c815b1f2c41690cf0159034e1fb895a815b000c55a86531a6e20b43e58139031e05ba01bc003077201243e58ee51a6e48ec07880371bc602cc0b78138806f000c1dc8ab500923a6c00487cb1dca48ec378846b01e2047469b8d49028200e40448d410fd215dc5a884970922127405681388017002400580370772000c8fd8bd6806f00241d980110012002c014c3b917050046004800b000600444c982b121e2451c61d912d17a21ef42f0860b178e0e0401c8bbd025a15942c988ff11f224a4865802917aa1b742478e12805316dca408b6e80230ee4004c00b0006002401480111a9100a600191fa8023002c8788011002b182c01c40118016000c00482b10fca1ef43dd8011002a31d41fe83f5182603bc68b40158006264c00a8d428023002c00180091326350c00880158b6e07046a340118016000c004801118ea00541df8cc4802b000c15887e51a7243c42f087bd0702182c09681290e520362004c009002a004400189930562209c87887e50bc200a47fa860b049e00dc06985b701ce022469880211a69034e01b80290012209c7fa8f19049e43c4305800305621f9461d87bd0702264c896800b002200542f087bb0f8e3adc06980e1020e23d40738089020a0fd468a40e7800634ec0e08d3e81c3002487880290c160ac43de8381025a17843f28993000654dc0708d3b1a4234b436c856881c3004400a800905621f9487885e1001600a4305803701a61ef475b8003104e022408283f511e63452069c00318e6022463840378012000c00582b10fca1ee43dd80370b6e54dc3ea40378006221c1138d8e8053004400a800905621f944138003006e1c8401485b701a634fa014c72900520042069c721000616dc6c78ccb0c7a034c69a40378022002415887e5000603840088015001243c42f08003006e02241df8cc0806f00dc004c003002600440248003001208bc33a80150022002c0e086d91aaa20ac2db8c7d0e52095c1c483fd07ea011c4798d1c8013000c55a80150022039c0048d530e3604646aa882b0b6e31f407b8d410fd211c4775838106fe01541a68ff31da103de00185eb020a03dc1fe81728233000c0048d5301ce0054008873f02c6046409f8179042a05ce69b8ee5008d058e3b4800900062ad40738d530dc60054a738c7d02c655bc33b871b0fd211c4775838106fe04b4448824f12da22542ef86930bc217f4317892b1a6e1e943ba41638f96002c00181630fd211c4a7482991dd61b2c3df8e9b06fe45c48b98f952849058e39f80150022000c61d81192062084409f400981ce1f2c00180150022002c0a581630a8604643188009042228fc32b83ff122a432c42c873b237e355441980f71a6e3b940238fe707ee0ff446f8d1d25f231f2004c01101ce058c08c86310006002c0a5801502e631f400491bf1aa900263948003067e1b8c7e98533001234aa0b9c01101ce058c08c8631000630ec005814b0b6e355437185d702e63e4424982150c1e14340234173a05a183c243902f1dd6332405a919682c719fc00187e9217a11c43ad8eeb0d9a41fc1bf414b8bd6050484e8d4081c70c340f082c301c504fe2f58631288d04e600185f31a55046600183c51a81) (q (ReplayFast.packedGroup 6 0x58482240738e5a1784415891f07121b4c51e40678c16057c03681270102003c0388b6107f6181c855867700e6032403340738c16057c036812716ee0204007807116c20fec0298efb2262021c2558019029e2b52033c6f3001e2d841fd805d267204b414480671f6222c40cd8a2480e3014c305815f00e21c9c3948bb91a0e2dda038c053108a057c305805300da181c3e491b91bfa01c45f0406d80da143403980818c16057c02987c90e3637f45f0407380a621140af860b0c0e42ac5b085fd179e2f5c31887d900a61da44f489e50bc22ddc1fe825723ee50548e194f70a1603cc108821307fe0c9c41584230bb22142036c60b02be181c5eb805313d61f24220844f0b3e122c2488ee1177218943938ee516c220ac18b936507062ddc5f0824f07fa19dc90940538c0e182c0af8bd70bc22f8c029806d01022ee43918a27122e249403992e50a1a093c22086e30d3101ce0af860b01022ee43038be30bc2003c2fe805300da2f5c3918a27122e18942f78bab122a432c5e7807317c22f3c0018c010c222072040c0530c16113c286801e80e3003c5d583f306ae19dc2b78b77029e049c0ae898f0c3e24ec797406d82be182c2fe8bcf0c0e18c45eb405382be182c2fe8bcf0c0e2f5c318815f0c162f8c390860721562d845eb85fd179e17840298b7707fa01b45f080710242555a038c44f039a10ea036cb7717c62f5c5e78f8d00d9014e0af860b0c0e2f5c5f185fd179e17840298be100e22ee4039ca27122a432c788407182be182c30385fd179e2d84855805317c201c45d58be30e42113c2e99097001e1f641fd94f680e32f5c5f188cf00db260c788405382be182c5f187210c0e42ac5b08bd70bfa2f3c2f0873100a62eac1fb91f70a5e0484227911680a72f8c8558bd713d602fc0298bb90242093c5138917124a28ac1178b090e7607ea033c37b00060d545ce404980062e62007c01f001e2004024400f8092003c5c480670a5e01b45c195d30a66231c5be8b850c161bb422791670952473c0c8406d801e2e24033852f009214c431788c700e5019e024800f1712019c5c288c70bee574c220933480cf1bb40249627001e2e2439086e317021f6402487e320ee574c88a873b1af202c433f86c90e1e000cae8404980ce2e2c5bf807116fa110c0078b890e461b8c04083e3170a1d04024806c8103019c5c58b7f00e22df4221800f17122e0c04085330bee1d845c2407387c62e12038c07300e202045c087d907c6205c5c2862f001e1d7c5c4407180e61814038809f010501c63e380710071020e0588083114e2d8a041c00f29ce2e22038c82503c9003e0aa807116fa01cc04e8b85012a0204377860d0ab2382472a800f04ca2d8c51a8b4d0db21c2a038c15500e602845be88230dde182c8b380710ab22cbc09791fd0c1101c60508071010502863fc801e810302045c495d300ce2e2c05086ed118e2e12050cb8901422dfc5c081f30fb2574c01c8b8300ce2e2c4638b85014e241c4c185b910b23c4422c873b016219fc92240a7918e2e1437187210aca23ec48f933d13c2111405380b1015a1cec46840ad90b207ec2aa89890a6e043c48e865703d6071a053c6e30e7e539c788811316c502865bf8b8103e62e0c5be80a105ad02065bf8b8103e600e45c1882b02aa2df40338b8b0dde070c040852f062e2d8c6ae83f516f603a43968797147a32c45c2408196fe2e040f995d3007202045c140a1922e23ec1ea408397022e0c0338b8b23b6260c47d83d516fe182c041949b171101c60338b8b22721f9c5bc88230f8e10045bd936500e1020e0338b8b170614cc4008082813b019c5c587e3013a4bbc5bf409d80ce2e2c3f18b7d13fe2e0c221862900ce2e2c89d85e10dd2208c3fc81db1702574c39d87d901ea44d447d8459122e527436586570d060844a228e98812b019c3fc8b8a810b110c33a86d508be0ed449285ae81071914ae9884f170a209c8b3404f964615bc99c804f254101c600f8071170a1b643e388230dde1fe44ac80b10e922e043938b832ba62cc471d8d5d0e6a0d2c857407181062e2403886d30dca2e2c3f1882322764bbc1f187f903b617845bf803917062e04ae9873b08861f641ea913511f223ec22c90cb147a1b2c55091db0e6a1cb489e40718dd601c4297808480e320ac18b8797001e01c2042c3c90992007c41587e322764bbc1f189470bc22dfc04e8b832ba6134c79140838992007c41383c922ce0f8c4a38b7f013a2e0c5c095d30a6607cc040d14f07a901c600f81a316f202c454a8923125e19ec5c280b1152a24a4413872707c62e0c312895b03b601c41708d5c80e31cec39f8b890dd239ba036c76f16f1012636d8ae70f25007e024801e80bb2ee4af38b60803320ac00c401b932e563434b40198e664c8c00d80830032017430a806c8033153c39984fd00360064041808111ba03ec3d086eb00e1020e39984bd161a157c1cb8711021606cc3a982e51bbe0252038c73309fa01c446e4081835e00c4abf407181f6509a036d31d00631edc1f7401b8e6600c425e806d102a2cac25a801b0f6e55541f589d326a62132036c615102a1f2c02e401b8e6600c425a80831656006c31c897b1115006e00c8031097a1ccc25c8b2b00da092c00d911b096a153c6f394bf018227d2036c2d1295e4c3a018c733263a) (ReplayFast.packedGroup 6 0x12ac49588eb12a1034641391492696457469d83b91791008641390e70da6450c3e687b90f7645249a5802119ee1064377824f1b8e03446c5804d1b8a2b0c07040d1904e4d2c8a490e70dde371c3908419049e15fc00286d322861f343dc862908863f0434c894b01c224ac6e288eb014a36fc056832312a2328439d84ab02ad029641391430f7a1c2423b8eb6804315fc002882721ce1b4c8a4856500421064377824f010a02946e880a117ce02f46cb40a5904e452487386d3000a1064127915d0aca1c8405280bd019f34941dc8bb2817b110ca9180f6814b1c84413914921ce1b4c00286ef0832093c8a180850afe4d2c05080a50d322a5422081251b9d02963e687b90f76209c49280e1009a373a050c82722861ef4384813d1d6d02164f088fb122e188c2f1863113aa195c1ff821114bd00868ae8827269645248a187bb000a331c0108c03198e15fc007814d02b23fc42f38f530c5e4dac30d40218aca001438480290c62278447c89052242003a002c005104e450c3de812d070201cc1d98005a2ba00140428021026e04d45a74021800a033c042915d181e04c45c840058142033ca4d882722861ef4096838122924d2c8ae87c70e1200e40528d2d1a6a04a45c885eb000a008486795fc814b033c38480392936028404288272696457409a8b93014a2e52050c0cf010a45248ae8d31026a2e5a042c12d269245748a4882722861ef40968381198e526c66587412696330c87386d30f9a3304050862b1d4e05ec042885918b632fc1d18028814b04d48ae8b9b0c624ba44c1892514560de418040a1904e450c3de83812292439c9a5915d17ee331c38486ef19961d040df408d811a0a3c14a8e60811b397c1538fa281174e6cb1c8ea880cb19d42b2884b0591018608d92af03aa030a025c67507690126001804187663492006c3f70c4e18c43ec86450ed201243918533014202943a087450e8e0f1c8e1945712ba25cc3ab914b0bd6100c48388b7110223ac10b8feb009600340cd83d1037a010406c86b90ac612ac310400d8c62189c02487230a6619143ec83f7014202943a28747078e470c3ab914b0bd6100c4ae88b712e623ac10b8feb0ed21d04440804b00c2515c48381b90792003435c84e703a212ac05e8399217616fc073856325821882006c6310c4e012439185330c8a1f641fb80a1014a1d143a383c723861d5c8a585eb0806257445b897311d6085c7f587690e822204025806128ae241c4aa81b90792022c0468ec301aa0034068806501b216b407392c11cee120c7ff40e79f9a120c73540d98b7e0d0441a40658c621d1c3a087d90f5a0d6c2df839900ca2ab2068c56b06ba045a030c3f703720f24030808d037a40249608fd5001b07dc8ce8899001a045415b83dc80c313242738f45017a4b1c763404b899206e41e485ab2112332403086430a46149c06881bd09ce110405e839900964b1c75e40d181a203649609005085a3ff206ccfd1085a3f2a068c5b3233a3ff408681b680c313241fb8209041a03447c18061217646740e8800d022a02340fe40d1837206ec0de80411ea2117477e40a58c4e38da050c73f29ed012605083f70c4e18c43ec8721245e53dc3ab89170e7e156c02440a181b206e406880a50e5e1da42d58645097a04940e284510f7e028480980e7114e35d2052c0d10dda1f8c06c872f142219fc0dc83c90c8a238405c84f5014a1b3423c880281a3036409383f701a208bc3b48627037218c43ec86450e5e284446888e10e7607c206cc0d907ee189c3188127026604bc42d41338c4e18c409985eb042a20ca099cbb30dda51145c7412fa45e260a06cc3f701a2189c91789170ab62ee2068c6270c62036406841278c4e0fdc180402d805217ac51383bd122a432c3128533024e1c8c8fb85650ed233b411781fb10b603b40168cd507fe11dc11d8f04824f17aca21410787722efa021c12f0266050409380430fc61fec3f287e7174e2e340338ba30c6204fc139912d21023f5c29d81008087010c8cd81268087049c5d380431bd22ea2021c1410266019c09380430c6218145d140438e821f5c0a085e10266019c0978127136e26cc9748983130a262447d8909126624740278605174200e45d189e10cae159486081071f5a010c2aa867512ae1aac11b83950f1d0506093915d171a04e409fc3b3001d04e60938827083243c48cd86ef049e2e9c0108ba88267049c1f1860d174e1dbc5c6827302722ea457f824f04b204ca09cc589024d04ce20c800e825f04bc3718ba8825f049c36c8977174d049e5d5800307762e3208ec6250c4e2d4a08cc40129c1044e15885b70d85043e4928fc10a361a62083c7dd031903e69f48a4681ef18a410240f38032141a078c7c921c103be0ca828481cf00ac0d840e18e323ca206dc9a7084903662f4876a81930d7c23440ad8e4646da053c6292145028633f8700813f3bcc74e409d8d26025631686c6810f074c75a829520d5020e2998eb8810351ec862882e80e70ee40074029800600a466240718ade4ce4591852903b24a82036c3f90e4a25ca033c0031a2e0ee45d24053835207545fe403b806a00ec79d404f80a62114305815f00da019c5f08071089e013a038c05302be182c0338be100da049c5bb8081001e01c45b083fb0c0e42ac2fe8bcf17ae2ee40398675045e))) (q (q (ReplayFast.packedGroup 6 0x4ac57a844307aa2bc426e8b1080c72c9c02b8adb0c4a1f2c0298a1900fa01ec5a1805b168e056c415873516624c2c0318a4a80b701f403b807b0d723ccc26f405780a62864119879b00722d1c02b805b1685018e1fa8aca80b7539c37180471495015e0298a1904662bd45938075035a0a142788291079e02e44f4873b066a05e4588868d145e016a029cb2700ea01f403d81b90c4e014c54080571496018c3cd8b470dc6020c5a184bd11c2088437881c50e82422c38390b681071e6c5a386e300fa01ec9858adf07ee11042e98aca80c7015c525806315b6020c5a3807d00f601dc35c88e3126e137c5a188eb12a623a431386e312b60c8c1fb873b0e822b2c58482208107015c52580630c4e01f403b884515ea110c27288e711d2249c4ad81930cbe0fdc5a1822106322b2a031c0630f361c845a3405780ae1c943958b4700e71e6c56d405787fa189c03c807713d208545004053964e189c1fd80531496266c3948a4a80a70fec593862700e62bd402988e311d222dc02b895a80e701e403b86c10e0a21e445b805793b62b2c02b80638e4e2b6a02bc075003202fc5a387191685014e593807d00ee01ec4228b470d722b6c02987f71685014e03c807b10d2512c5654015802a072a026c045139d012e3a081788093183400240458772000c1df801f00121bb43778cc70382332a020c801003e00960018041004a38f463c89b88083010412f9499089630142d24041a932114c225800315b23e84520800315b23e842fe814701920dfa016c6eb046900ae36c86e317b500865d8804b17a1006e06580cd0aba0d3c0b54005904e439c377802b008a0084002882721ce1b4c8a187bb22924d2c8ae8675003600b47d084191876093c78c8041077239a46a38709009234d40508565014e34a2024cc190ca645ac6478c7b1cae02746944041805a1064127915d22923e8400d80210cea001441390e70da6450c3dd8bd50e122d7c0208bc30ca645ac06d902316ea2edc108869307fa0252020c01b17aa00b40108675008a001441390e70da615fc2b280a701422eda016c04122ba00b200dc04122ba006c016c0731995006e022915d229200843188645000a209c87386d322861ef49a58fa1225a10641c08c3b010a093c78c801b173600b469a8183013e05140fa809080370e0433a82730772006c5e18bdf028a31b45af811d10e60e241fe83f716ea04e43428ce2808b209c9a5915d1a7e0ee45e64041a2ba526c01583b3077e2e6a016cd3f173617ac6a3402b8382008641391430f7600ac01680450042001487380410da6018a022c5a1007101060158021104e439c36991430f9a45249a5915d008234ec6a18c770c62096423b8d4b152a1dd44918d4d219638843d7404187660082016d49b005a00ac0108005104e439c369914922ba01042208045014a1c941fc833f00c6020c01c844f009101166a18ca906aa0fe412e93fe805b00841b8802d008a51744538f42808b00b441390e7092a00848a4934b22ba229c5228171008a0ecc5cb402d88ee209c01691430c7a527c01587bb269631a430c402d904e4574015802126960374229934902d200b40d78052805b046c1b88148805700841b8882722861eec384802d0e26168402b81490056046c31e89a91f9100ae0108371104e450c3dd802d0b42439c389870900ae052401595ad293601348a4915d23220a0c01f8f59082a3a1c0558d4d1966095c2e040ab87663054692879118ed00b60168021104e4524873915d0dde01061d98d4c805b00848a4915d005a1c8c392804100424524413914322ba0e8c052d37518ed00b63b4870900420dc4002882722861f343dc914926964574016892b1252240405280ab12b6320c31580cf074630546218c5123660d543c340ab87f60fe46218bf10aca0e8c07b8c2e805b1da401680a5804245248ae83b31a6100b6384802106e2001441390e70da6450c3dc914926960294067802c814b1c240528c430aca02ac1fc8bf1074630bc1b980bc819f071464140a587f602aa016cc830c560e8c8d98a9518a1008641390e70da64524010802d019e106412780d101aa2a5405240d581a24524067802d0042209c87386ef1b6a1b4c8a187cd124a0384052c0a51b6503460678419049e209c87386ef22861ef41c0915d22923e8401687090da61f343dd85a1009a3d04329903508823a7c11e8c8f2c4a18bc06a86951246432c06840d581b23532068d12d103a0ffc20f92f3067a308ca9490f901a234943168c1481a3216c0e484d91ab5033e01687090042209c87386d322861eec8a4915d198e33b460185a108821bbc81a8e9f1a12338431787910962319c4d480b0809b209c9a5915d0ae500b68a4804d019e3384068915d198e1c9c01486250c62209c3e3800f005a17ac68481051bfa59ec6c640cf809a45240108ced104e2fac8a1404d81a2008441391430f9a1ee43dd914921ce1064377824f019e45ac0948db50c621dd40268db2819f45248ae80cf2292457406a8d4307722f4206ac625104e439c37784192292457489680d10da64d2c31880d51a9a363c2998c3b172e3c642f5809f051e3f4a06ac0d100424524083882721ce1bbc8a1841922921b4c3e687b901aa03661dc8bda81ab1c9c3188533222a1cec391824f22c23a8c992825f047a110439c87150d32) (ReplayFast.packedGroup 6 0xa60138be117c6425c0c58b770e6e1f2c8708030804f009c0148be316ee0ca4117867f04ae0cfc37180d7006206840778b60802f0cfc0ce8016806342ac772803880532ddc12b8be3067e2ee4335801316c1009e5f186e30e420d843e592f90e620ffc87f824f04be09848338bf316122f3c39d87d90c2e03cc870812080272ddc5dc8257004e2f840098015045220b45e2862920f2539c4958be3120226542ac8bcf1e6203d2013cb7704ae1f2c5dc872b004e3bdc114882d178a37f4314844317c60cfc37195290d3214bc495874b1e6224048608bce804f2ddc5eb802707ea010c018804f237214f4220802880631f2c5dc8bc5088637f4014c25717721cac5f18121067e1b8ca944027977218945bb872b12b6009c4b98929045e24040148bc508860f544668bcf0dc640f45f14029809e568a011cbb90f2219e45f1401596ee095c5dc8be1002600545538b6100ba1e443168be3009e521c597844104222a2449588811cfa4d2200ac3fd1dee2d82009cb7700260ff41fa8b6101d2010a009cbd7177218945f086770e36004c5e2801516ee095c9098441009e4c9200acbe11772004c5e28bd71a7a260c0208bcf1e2221145f1401397ae189438d895b12521d341519666800f2f8c3718047157e2f82000c00300260004024800700462d0c0009345127e00540788af4800f008c5a180071432000441680311502072c315862d15ea2b6c31e8029149500c638b80231686001c50c800100fa01dc9a2893b128224fc49e8927114a23ac4c3803114961cdc39a8adb168e18b427286e32632110c54a852f15ea093c37e92a50c5e53e4559403180ee01ec1fe82f08047001c50c80010046292c0198a8101ae2b6c018872d0f222d1a019c00714320dc401881cb0e5e18b456d40318046292c01890e1000100c603b807b0f96204c3e48a8115ea005445186d68047001c50c8001105a01dc03d89a90e622bd400a88bf00462b2c16388150f9600c46fc8a81036a054409b8e0a804700044ed9327150100560038a19000220b403c807711021b049918a80800f000403a807900f600540038023150200cc5a18de30f6601345a3872100a2012c4908aca809728340254051800e00040198b431bc61ed44d48af50c522b6c1999012809b001c0ba800080971cc416386de8067008c5408007002a0ffc0008229105a01f403d86f3268a250446089db1596102c203840915661f6c6f28b47216a1cd41a587b701c6293c04b866f00fe5132011c007000220b403e80770f963bdc605818f15ea2b6c5a180330c521c74471933a800f292c0118b4300962d1c19f8006809700040118b43149600a45408ef715ea00cc491825720f201ca019c937268900a603b807b268a135436b4023800201ac0008a4b04ae1ca403b807b067a0bbc44f892729020884034807b00ee292c12b8729067a0bbc44d88b7113e249c00a832d07fe00041148079168e0d4437180fb0d2607843d583df035e2b2a00ac68b0001001e38f807700f65212000c051104e1f1c40a8001000e00540024007834600148a3860b266604b40038023005202141dc8a8c80530ee454c402387722a4a003c0050c16451c4e189c9010a273a000c0050bc202bc0038001016e014c0148371228e466c019860b044200e4026804b135e270c4e489cf010a18c4006840110be008a025c3b915322a340258a92809b2a141dc89b68053001441387c70052019c026860b156d0136311804c8053209c3e380290afe00e4026c1cb102900a60268053000600a402b89db117a23a47f595a1008a26f2014c00500fa01ec014805713b622f449e805b09be2baa02dc9db117a23044c5893d0bfe01f403d84df154a21945824057904e1f1c02b402980fa01ec0148b1d13b64f9c26f405789c22052029c05300ae2c84562805b00062aaa02dc07900f60d6420083df1182262c8ed91471615015e41387c726c9014e002805300ae016c30586ef0225016e031802900ce016c58e406380fa01ec03189fb14a62b0431393b080c7018c036880b0c4e59ec32889f280db01f403d806d13e64284058406d80f201ec49040638e2e376a02bc05300fa01ec5908a15158a2cf431390a080a7209c3e3807d102a1c5c0298b21167a451c8cd8b0b26be0882029c8270f8e205400295372cf633e402b81cb09c2014c32486251639015ea9b967b19f2209c01991471bd22ff43dd87bd11ca40ea029c7170396138401c86490bfe18940b4806702ba28e2028c057150201445a180531596016e4ed88bd127a4d12029c0511686015c0298a19164e01e403e80e9035e4b7c0f1837d15661f6c02d8b4724763bb43db8e232aaa148c536405b835e01e403e807700f61da439f805b1bca2b6c1ff80a30d7e0fb44108f0c80a3015c540805314322c9c03a8063210606bc0778adb0c4a072c0388b471fd623ac0368a4b058e0874988879f00a2283a038c1af00ea01e403e807700f620ac98e92d10f6e387c7118df50a46040c4da80fb01fa5132031c0571502014c50c807d00ee01ec56589db07e622f445b88a111d21b5c5258063168e03e44228adb15ea00e49734063964e01d405d8feb00722b6c3e4856f008201c40d680c7023e089a02bcb2700ae2b6c03e807700a628643e580631bfa2d1c35c88eb12a6239c47e85330c4a01d437180ad1496)) (q (ReplayFast.packedGroup 6 0x5600483bb0772001c8a38017003200142f08827002200241dc8a5f2336182c3068211004600e4021800b17aa07045e8400b8012100400880090772002c5e683af17b5003e3f08064801700241dc87db147e18c40e08bc880030024000839105160a5c1dc80170006002c1cd8f9f2b9e0e14007400b801200041c6828f052e007c005808724a64242005c00907760ee4005801b1d5d002e005820b00064bb44489332801700240008391052a0a3c14b8fb924a639b2000c0090772005c001801500de0ab47598eaf00020404005901124c63ddc01382d906063c94072803d2a823fb2013c01500de3acc1328015055a002c808800900020404001926303fe0e04091816c801708440008a5f0051000600a806f1d5e3acc156801100120ee420a832d202200a4158800b005641f4084835105b200041818f25006a009a000c001002a0ab4008806f1d5e0cb4014899300063acc158800b005641f409d8eab0212059482d832106a20b6432287e50f7a105480880eb082e017c5fe955115220f246c98a5921021bdc28181ef057100ae3f28415202200ac80c802d860a376a015c6450c9e0304840402783ce081c04781bd1fd9005600a80271d41006e00388270035009e00483bb0772001c413801f00373c647fa401580120eec0138993002200241dc802a802300241dc8003003e20ac0148977228e00146f486ef225a182c3de801100363fd41c091a9025a00b41ff902b04e6005436c8ea0802b00c40048029003e00143059147077225dc37780111bd21ef41c0812d005a0ffc8158273000644b47fa882b003646a4757841500aa16dc68781132a6e115c05481b9055a00ec00a4031801200a400f80050c16451c1dc89770dde00446f487bd070204b401683ff205609cc7fa882b003646a40018c3b225a397c1568fae805b007c01486ef1fea20ac4bb801b2352000c8a38c3b225a002408081d7052e0ab41c78e5e805300241dd80278772001a011c023083d00961dc8017001d0026004815f006d00260018025004e002437786ed173635348a380051a7e18343058d471a6a05e43a495a11aa1009e012800300121b4c37786ed1a9a34a48a380050cea34fc2f0860b076a34d2012d147233600142f0860d0c1607040018039172e34ec6a18d310e420222011d0ff01164bca00fc0170033011400740178782005c1d983bf0006466c0048b970dde07045cd40178766000c1df8b9c802b08648084013a2be4ccc8bb400d85fe516a003c01f0032001c5dc800d16ee00540098257178a2d8402e832517c6005c8df8be0802f010c5bb83f50e4e053ca969078801b001c5dc87270032010c4f5802317c61b8c0068b9d053e4a9412f801720ae2c5c5e28b611292110c1fb80de802f00345ce92a504be093c00b822f0fd60a7c1af802317c61b8c00387cb13d604846e58be10cfe0c4a006c02317c6005c11780070032010c1c381a7004a1cec84b963b0cfe5744ad98bcf004e2f5c0188121001a03b45b08ee50461009e0118025134a425a012c019034e1f6c0118be30dc6001c5dc872700861f2c08c86171306048441680250cee063c5f04025924a16c47d482ab0ac611047968bc48047009c00bc0190d361b6433a8017254a2e740d3827301262f8c011881f069602048e7803e8047006436c8043000e2ee45bb801507ea0edc5e240178db2001c5dc87270032010c1278b331252005c5e28629004603145bb40238db2001c5dc8727049e2ccc4948017178a24ac480869b00462f5c1ea8bcf004a05dc83340258032010c1ff8401173a0d7c3f687af21d62f8a011c0190086008c1fb8b1716c1008e0038bb90db21c9c1278b331252005c5e2862921ed005e0038bb90e4e00640218ee516c218b40694007800e2d843cd8be30032010c371801716ee0cfc12b8329022208bc5f0867f01ae00c40d040178f362f8c3718721000e2d8400c80430f9627ac39b8017049e4a945ce87db034e4384509803117c258fc4709084802f1e6c5f186e30032010c0038b6107ee27ac605803102a61a2411788e117c1001e3cd89eb002e3be400340178f362f8c01192a5049e1b8c390829f0032010c5bb826702220fd41208be101ae00c400b4023973a00640d3879b17c6010c39086e300462ddc12b811107ea419c5f0867f0132005a011c79b17c61b8c3e580b3008e01645f04019804a0064014802306c2004c75b4029804a008c5e28bb908861c9c31489eb0052010486b8be10a2a00cc204840b005a08ba020c36100520e0c0128023178a2ee422187270c522ae45f08033045e064c09684430c5224ac48080f70b32158c2b285e1179e4a940a1403386c21b6432f810f1d02248a014c02506c227ac12f826100522f84163810b262100a6127802517721c9c0118bc506c241e449190cb126e4d84013c519045d0056772801516c1008e7728b61004e00565bb80230029009e0bb802586c22f8c371802717c2425c0c58b7700522f1405a8025009e2f3c99287d90882112c7e18cb714e900a60148bb9004e425c5f08be30dc60d84b338443030e248c56f86a70242432c25582af25620fa49ac8543197100a65f1802717c2425c0c58b770dc61c844f5873710ce261c014932717ae3c445e79283178a00cc4a594e50a5e174ca0796750136114452c910c80671c8408784410ba5) (ReplayFast.packedGroup 4 0x1800907720eec000801f002e44b2000c009004a0054001800b00120eec1dc800700360014009800d25da081c3068fd700020dfc3e1861a8003007400483b90776001c00080030036001424e8013001600340218359002a4bb410384150c16183401c85e10032004418180210e862d5c5aa8b5b001e2d7a010c01304c2007400c8011002a00241dd83b9000e000400d80050c1a182c3fd87cb07fe1b4c0968e530ce600848158bd0804309cc0499024803b0054001800b00120eec1dc800700360014009800d25da081c00c860d1fae3e8474d802f003a3f6a006c02d21fd002e009800900020eec1dc8007000a12743058ff7007e0984005933306c201841f7800d1bb5002e00483bb0772001c7fb821100260014305860d00721784000801b003200543698011000645dc7ec8043165a279c0058a7d01fe00845e3401380120eec1dc8007000a182c3068039000212742f08003003630ec00c801100263fdc046803f04220e2c1c980230086002c5ea80ff178e01945e84023a6660d8402a806128b60fba009c00900060eec1dc8007000a182c413801500220cb420a8e2f06a22c6c7658013069a022c9a080c2803700640008011228e1bc200cc00907760ee400bd19b000d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44072 : (runProg 6 (evenMask 217) (s44072,get4 s44072 0) p44072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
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
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h50 h63 h64 h76 h84 h94 h96 h100 h109 h110 h114 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s44072 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3120 u92 92),Z7381,(R u1 Z4 1)⟩,⟨(R u71 Z739 71),Z4083,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u63 Z1566 63),Z4945,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u100 Z2273 100),Z6086,(R u100 Z2273 100),(R u100 Z2273 100)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3456,Z7630,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z966 u84 84),Z4307,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 Z1850 100),Z5228,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u121 Z2547 121),Z6791,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z366 71),Z3713,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1112,Z4604,Z1112,Z1112⟩,⟨(R Z1976 u110 110),Z5399,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2746,Z6915,Z2746,Z2746⟩⟩,⟨⟨(R u28 Z552 28),Z3881,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z4790 u76 76),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2137,Z5712,Z2137,Z2137⟩,⟨Z2908,Z7171,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u63 (R Z3237 u61 61) 63),Z7472,(R u65 Z26 65)⟩,⟨Z788,Z4192,Z788,Z788⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z4972,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6258,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩⟩,⟨⟨Z292,Z3531,Z7804,Z292⟩,⟨(R u28 (R u20 Z984 20) 28),Z4352,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨(R u100 Z1866 100),Z5280,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2623,Z6816,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z424 65),Z3764,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1145 7),Z4663,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),Z5455,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u50 Z2783 50) 62),Z6957,(R u62 (R u50 Z2783 50) 62),(R u62 (R u50 Z2783 50) 62)⟩⟩,⟨⟨Z620,(R Z3983 u76 76),Z620,Z620⟩,⟨Z1385,(R Z4816 u76 76),Z1385,Z1385⟩,⟨(R Z2183 u110 110),Z5754,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z2930,Z7215,Z2930,Z2930⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3351,Z7499,(R u1 Z42 1)⟩,⟨(R u65 Z847 65),Z4236,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,Z5022,Z1712,Z1712⟩,⟨(R u109 Z2440 109),Z6723,(R u109 Z2440 109),(R u109 Z2440 109)⟩⟩,⟨⟨(R u7 Z316 7),Z3596,Z7852,(R u7 Z316 7)⟩,⟨Z1053,Z4407,Z1053,Z1053⟩,⟨Z1909,Z5317,Z1909,Z1909⟩,⟨Z2657,Z6868,Z2657,Z2657⟩⟩,⟨⟨Z483,Z3809,Z483,Z483⟩,⟨(R Z1206 u32 32),Z4714,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u100 Z2057 100),Z5479,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u63 Z2830 63),Z7021,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z657,(R Z4010 u76 76),Z657,Z657⟩,⟨(R u28 (R u20 Z1409 20) 28),(R Z4864 u76 76),(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨Z2217,Z5798,Z2217,Z2217⟩,⟨(R u121 Z2962 121),Z7263,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3415,Z7586,(R u7 (R u1 Z99 1) 7)⟩,⟨Z907,Z4278,Z907,Z907⟩,⟨(R Z1789 u36 36),Z5198,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2487,Z6753,Z2487,Z2487⟩⟩,⟨⟨(R u71 Z333 71),Z3670,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1081,Z4562,Z1081,Z1081⟩,⟨Z1947,Z5368,Z1947,Z1947⟩,⟨(R u50 Z2677 50),Z6893,(R u50 Z2677 50),(R u50 Z2677 50)⟩⟩,⟨⟨Z517,Z3858,Z517,Z517⟩,⟨(R u121 Z1268 121),(R Z4749 u76 76),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2080,Z5546,Z2080,Z2080⟩,⟨Z2874,Z7070,Z2874,Z2874⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4039 u76 76),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1484,(R Z4899 u76 76),Z1484,Z1484⟩,⟨Z2242,Z5869,Z2242,Z2242⟩,⟨(R u57 Z3034 57),Z7293,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u62 Z3192 62),Z7389,(R u1 Z13 1)⟩,⟨(R u71 Z746 71),Z4102,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u96 Z1581 96),Z4950,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2280,Z6118,Z2280,Z2280⟩⟩,⟨⟨Z263,Z3471,Z7664,Z263⟩,⟨(R u20 Z971 20),Z4328,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u100 Z1854 100),Z5261,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2556 u114 114),Z6798,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨(R u71 Z370 71),Z3719,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1123 u94 94),Z4610,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1986 7),Z5409,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2761,Z6925,Z2761,Z2761⟩⟩,⟨⟨(R u28 Z556 28),Z3885,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1342 28),(R Z4796 u76 76),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2147,Z5718,Z2147,Z2147⟩,⟨Z2916,Z7188,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u126 Z3304 126),Z7482,(R u65 Z30 65)⟩,⟨(R u96 Z800 96),Z4200,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u1 Z1663 1),Z4977,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2365 62),Z6418,(R u62 Z2365 62),(R u62 Z2365 62)⟩⟩,⟨⟨Z296,Z3563,Z7818,Z296⟩,⟨(R u28 (R u20 Z988 20) 28),Z4358,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨(R u100 Z1870 100),Z5293,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2634,Z6827,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z431 65),Z3780,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1158 71),Z4668,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),Z5461,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u50 Z2790 50) 62),Z6976,(R u62 (R u50 Z2790 50) 62),(R u62 (R u50 Z2790 50) 62)⟩⟩,⟨⟨(R u109 Z629 109),(R Z3987 u76 76),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1389 u92 92),(R Z4823 u76 76),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2188 u110 110),Z5759,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 Z2945 57),Z7220,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3372,Z7509,(R u65 Z63 65)⟩,⟨(R u65 Z854 65),Z4246,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1739 100),Z5037,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2456,Z6729,Z2456,Z2456⟩⟩,⟨⟨(R u71 Z320 71),Z3613,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1060,Z4414,Z1060,Z1060⟩,⟨Z1924,Z5323,Z1924,Z1924⟩,⟨Z2661,Z6878,Z2661,Z2661⟩⟩,⟨⟨(R Z487 u76 76),Z3826,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u96 Z1222 96),Z4724,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u100 Z2062 100),Z5492,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u63 Z2836 63),Z7032,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z669,(R Z4015 u76 76),Z669,Z669⟩,⟨Z1447,(R Z4871 u76 76),Z1447,Z1447⟩,⟨Z2223,Z5809,Z2223,Z2223⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7270,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3427,Z7602,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z914 u84 84) u114 114),Z4287,(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨(R u100 Z1793 100),Z5204,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2501 u110 110),Z6760,(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨(R u7 Z338 7),Z3675,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1088,Z4574,Z1088,Z1088⟩,⟨Z1951,Z5373,Z1951,Z1951⟩,⟨Z2697,Z6897,Z2697,Z2697⟩⟩,⟨⟨Z535,Z3862,Z535,Z535⟩,⟨(R u121 Z1276 121),(R Z4773 u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2093 57),Z5556,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2878,Z7084,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z707 7),(R Z4043 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z4923,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2248,Z5978,Z2248,Z2248⟩,⟨(R u121 Z3058 121),Z7306,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u126 Z3201 126),Z7421,(R u1 Z17 1)⟩,⟨Z758,Z4108,Z758,Z758⟩,⟨Z1591,Z4957,Z1591,Z1591⟩,⟨(R u109 Z2332 109),Z6142,(R u109 Z2332 109),(R u109 Z2332 109)⟩⟩,⟨⟨Z269,Z3503,Z7703,Z269⟩,⟨(R u20 Z976 20),Z4334,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u100 Z1858 100),Z5266,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R u50 Z2581 50) u58 58),Z6805,(R (R u50 Z2581 50) u58 58),(R (R u50 Z2581 50) u58 58)⟩⟩,⟨⟨(R u1 Z392 1),Z3756,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1128 u94 94),Z4615,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1993 7),Z5415,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2769 u125 125),Z6933,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u28 Z562 28),Z3911,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1349 28),(R Z4803 u76 76),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2157 u58 58),Z5735,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z2922,Z7200,Z2922,Z2922⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3321,Z7488,(R u65 Z34 65)⟩,⟨(R u1 Z814 1),Z4216,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z5008,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u63 Z2407 63),Z6622,(R u63 Z2407 63),(R u63 Z2407 63)⟩⟩,⟨⟨(R u7 Z304 7),Z3569,Z7828,(R u7 Z304 7)⟩,⟨Z1028,Z4362,Z1028,Z1028⟩,⟨Z1894,Z5303,Z1894,Z1894⟩,⟨Z2644,Z6838,Z2644,Z2644⟩⟩,⟨⟨Z452,Z3786,Z452,Z452⟩,⟨(R u71 Z1167 71),Z4698,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2038,Z5468,Z2038,Z2038⟩,⟨(R u126 Z2807 126),Z6980,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u109 Z638 109),(R Z3992 u76 76),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1393,(R Z4852 u76 76),Z1393,Z1393⟩,⟨Z2196,Z5772,Z2196,Z2196⟩,⟨(R u121 Z2949 121),Z7226,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3382,Z7543,(R u65 Z67 65)⟩,⟨(R u50 (R u20 Z868 20) 50),Z4256,(R u50 (R u20 Z868 20) 50),(R u50 (R u20 Z868 20) 50)⟩,⟨(R u100 Z1751 100),Z5047,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2469,Z6734,Z2469,Z2469⟩⟩,⟨⟨(R u71 Z325 71),Z3644,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1072,Z4535,Z1072,Z1072⟩,⟨Z1933,Z5330,Z1933,Z1933⟩,⟨Z2665,Z6884,Z2665,Z2665⟩⟩,⟨⟨Z491,Z3830,Z491,Z491⟩,⟨(R Z1231 u84 84),(R Z4737 u76 76),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u100 Z2069 100),Z5503,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2854,Z7048,Z2854,Z2854⟩⟩,⟨⟨Z677,(R Z4024 u76 76),Z677,Z677⟩,⟨Z1459,(R Z4884 u76 76),Z1459,Z1459⟩,⟨Z2233,Z5844,Z2233,Z2233⟩,⟨(R u57 Z3020 57),Z7278,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3445,Z7612,(R Z163 u36 36)⟩,⟨(R u20 Z924 20),Z4297,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u100 Z1799 100),Z5212,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2506 u110 110),Z6764,(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R u7 Z342 7),Z3690,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1100,Z4580,Z1100,Z1100⟩,⟨Z1957,Z5379,Z1957,Z1957⟩,⟨(R (R Z2714 u84 84) u114 114),Z6903,(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩⟩,⟨⟨(R Z543 u76 76),Z3873,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1288,(R Z4779 u76 76),Z1288,Z1288⟩,⟨(R u121 Z2117 121),Z5569,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2888,Z7092,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z716 7),Z4058,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1499 u125 125),Z4932,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2255,Z6030,Z2255,Z2255⟩,⟨Z3071,Z7337,Z3071,Z3071⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7438,(R u65 Z21 65)⟩,⟨(R Z779 u32 32),Z4115,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u96 Z1642 96),Z4963,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z6162,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩⟩,⟨⟨Z288,Z3524,Z7721,Z288⟩,⟨(R u20 Z980 20),Z4343,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u100 Z1862 100),Z5273,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R u50 Z2586 50) u58 58),Z6812,(R (R u50 Z2586 50) u58 58),(R (R u50 Z2586 50) u58 58)⟩⟩,⟨⟨(R u65 Z415 65),Z3760,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1137 7),Z4656,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2007 71),Z5427,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2774 62),Z6944,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u28 Z566 28),(R Z3974 u76 76),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1378,(R Z4809 u76 76),Z1378,Z1378⟩,⟨(R Z2162 u58 58),Z5745,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z2926,Z7204,Z2926,Z2926⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3328,Z7494,(R u1 Z38 1)⟩,⟨(R u1 Z828 1),Z4227,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1698 65),Z5016,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u109 Z2431 109),Z6717,(R u109 Z2431 109),(R u109 Z2431 109)⟩⟩,⟨⟨(R u7 Z309 7),Z3591,Z7844,(R u7 Z309 7)⟩,⟨Z1047,Z4384,Z1047,Z1047⟩,⟨(R u109 Z1902 109),Z5308,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2651,Z6857,Z2651,Z2651⟩⟩,⟨⟨Z461,Z3803,Z461,Z461⟩,⟨(R u71 Z1174 71),Z4704,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2052 u36 36),Z5474,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z2821 u114 114),Z7005,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨Z652,(R Z3996 u76 76),Z652,Z652⟩,⟨(R u28 (R u20 Z1402 20) 28),(R Z4857 u76 76),(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,⟨Z2210,Z5783,Z2210,Z2210⟩,⟨(R u121 Z2955 121),Z7246,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3388,Z7569,(R u65 Z71 65)⟩,⟨(R u50 (R u20 Z879 20) 50),Z4271,(R u50 (R u20 Z879 20) 50),(R u50 (R u20 Z879 20) 50)⟩,⟨Z1765,Z5054,Z1765,Z1765⟩,⟨(R Z2478 u64 64),Z6744,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z3651,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1076,Z4544,Z1076,Z1076⟩,⟨Z1939,Z5337,Z1939,Z1939⟩,⟨(R u50 (R u20 Z2670 20) 50),Z6888,(R u50 (R u20 Z2670 20) 50),(R u50 (R u20 Z2670 20) 50)⟩⟩,⟨⟨Z503,Z3837,Z503,Z503⟩,⟨(R u57 Z1248 57),(R Z4744 u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2073 100),Z5535,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2863,Z7055,Z2863,Z2863⟩⟩,⟨⟨Z683,(R Z4034 u76 76),Z683,Z683⟩,⟨(R Z1470 u61 61),(R Z4894 u76 76),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2238,Z5850,Z2238,Z2238⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7287,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3451,Z7623,(R u7 (R u1 Z205 1) 7)⟩,⟨Z956,Z4302,Z956,Z956⟩,⟨(R u100 Z1846 100),Z5218,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u57 (R u50 Z2515 50) 57),Z6779,(R u57 (R u50 Z2515 50) 57),(R u57 (R u50 Z2515 50) 57)⟩⟩,⟨⟨(R u71 Z362 71),Z3707,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1105,Z4594,Z1105,Z1105⟩,⟨(R Z1971 u110 110),Z5386,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2740 u61 61),Z6909,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z548,Z3877,Z548,Z548⟩,⟨Z1305,(R Z4784 u76 76),Z1305,Z1305⟩,⟨(R u121 Z2125 121),Z5581,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2900 u64 64),Z7124,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4064,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 Z1518 62),Z4938,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2267 u36 36),Z6054,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3103,Z7348,Z3103,Z3103⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3121 u92 92),Z7382,(R u1 Z5 1)⟩,⟨(R u71 Z740 71),Z4084,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u63 Z1569 63),Z4947,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2274,Z6090,Z2274,Z2274⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3458,Z7631,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z967 u84 84),Z4308,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z1851 100),Z5230,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z2548 121),Z6793,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z367 71),Z3715,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1114,Z4606,Z1114,Z1114⟩,⟨Z1977,Z5400,Z1977,Z1977⟩,⟨Z2755,Z6918,Z2755,Z2755⟩⟩,⟨⟨Z553,Z3882,Z553,Z553⟩,⟨(R Z1339 u94 94),(R Z4792 u76 76),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2138,Z5713,Z2138,Z2138⟩,⟨Z2910,Z7183,Z2910,Z2910⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u126 Z3301 126),Z7473,(R u65 Z27 65)⟩,⟨(R u96 Z794 96),Z4195,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z4974,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u62 Z2360 62),Z6270,(R u62 Z2360 62),(R u62 Z2360 62)⟩⟩,⟨⟨Z293,Z3533,Z7807,Z293⟩,⟨(R u28 (R u20 Z985 20) 28),Z4354,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨(R u100 Z1867 100),Z5281,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2629,Z6817,Z2629,Z2629⟩⟩,⟨⟨(R u65 Z427 65),Z3775,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1146 7),Z4664,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),Z5457,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2786 62),Z6967,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R Z621 u45 45),(R Z3984 u76 76),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1386,(R Z4817 u76 76),Z1386,Z1386⟩,⟨(R Z2185 u110 110),Z5756,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z2939 57),Z7216,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3353,Z7504,(R u1 Z44 1)⟩,⟨(R u65 Z849 65),Z4239,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u50 Z1729 50),Z5024,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R Z2452 u127 127),Z6724,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u7 Z317 7),Z3606,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1054,Z4408,Z1054,Z1054⟩,⟨(R u109 Z1911 109),Z5318,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2658,Z6869,Z2658,Z2658⟩⟩,⟨⟨Z484,Z3823,Z484,Z484⟩,⟨(R u96 Z1210 96),Z4715,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2058,Z5489,Z2058,Z2058⟩,⟨Z2832,Z7026,Z2832,Z2832⟩⟩,⟨⟨Z660,(R Z4011 u76 76),Z660,Z660⟩,⟨(R u28 Z1410 28),(R Z4865 u76 76),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2219,Z5800,Z2219,Z2219⟩,⟨(R u121 Z2963 121),Z7264,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3422,Z7587,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z911 u84 84),Z4279,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1790 u36 36),Z5199,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2488,Z6757,Z2488,Z2488⟩⟩,⟨⟨Z334,Z3671,Z334,Z334⟩,⟨Z1082,Z4563,Z1082,Z1082⟩,⟨Z1948,Z5369,Z1948,Z1948⟩,⟨(R u50 (R u20 Z2679 20) 50),Z6894,(R u50 (R u20 Z2679 20) 50),(R u50 (R u20 Z2679 20) 50)⟩⟩,⟨⟨Z518,Z3859,Z518,Z518⟩,⟨(R u121 Z1270 121),(R Z4768 u76 76),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2083,Z5547,Z2083,Z2083⟩,⟨(R Z2875 u127 127),Z7078,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4040 u76 76),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1485,(R Z4901 u76 76),Z1485,Z1485⟩,⟨Z2243,Z5954,Z2243,Z2243⟩,⟨(R u121 Z3046 121),Z7294,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u62 Z3193 62),Z7390,(R u1 Z14 1)⟩,⟨(R u71 Z748 71),Z4103,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u96 Z1582 96),Z4952,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u100 Z2282 100),Z6122,(R u100 Z2282 100),(R u100 Z2282 100)⟩⟩,⟨⟨Z265,Z3472,Z7676,Z265⟩,⟨(R u28 (R u20 Z972 20) 28),Z4330,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R u100 Z1855 100),Z5263,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u50 Z2572 50),Z6801,(R u50 Z2572 50),(R u50 Z2572 50)⟩⟩,⟨⟨Z386,Z3722,Z386,Z386⟩,⟨(R Z1124 u94 94),Z4611,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1987 7),Z5410,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2764,Z6926,Z2764,Z2764⟩⟩,⟨⟨(R u28 Z558 28),Z3886,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1344 28),(R Z4797 u76 76),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2149,Z5720,Z2149,Z2149⟩,⟨Z2917,Z7189,Z2917,Z2917⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 (R u96 Z3305 96) 126),Z7483,(R u65 Z31 65)⟩,⟨(R u96 Z804 96),Z4211,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u1 Z1666 1),Z5002,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2367 62),Z6442,(R u62 Z2367 62),(R u62 Z2367 62)⟩⟩,⟨⟨Z297,Z3564,Z7822,Z297⟩,⟨(R u20 Z989 20),Z4359,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1871,Z5294,Z1871,Z1871⟩,⟨Z2635,Z6833,Z2635,Z2635⟩⟩,⟨⟨Z436,Z3782,Z436,Z436⟩,⟨(R u71 Z1161 71),Z4694,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),Z5462,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2792 62),Z6977,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z631,(R Z3988 u76 76),Z631,Z631⟩,⟨(R Z1390 u92 92),(R Z4824 u76 76),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2189,Z5769,Z2189,Z2189⟩,⟨(R u57 Z2946 57),Z7223,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3375,Z7516,(R u65 Z64 65)⟩,⟨(R u65 Z856 65),Z4247,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1740 100),Z5038,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2459,Z6731,Z2459,Z2459⟩⟩,⟨⟨(R u71 Z321 71),Z3620,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1062,Z4415,Z1062,Z1062⟩,⟨Z1925,Z5324,Z1925,Z1925⟩,⟨Z2662,Z6879,Z2662,Z2662⟩⟩,⟨⟨(R Z488 u76 76),Z3827,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u96 Z1223 96),(R Z4734 u76 76),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2064,Z5499,Z2064,Z2064⟩,⟨(R u63 Z2840 63),Z7038,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z674,(R Z4016 u76 76),Z674,Z674⟩,⟨Z1448,(R Z4872 u76 76),Z1448,Z1448⟩,⟨Z2226,Z5811,Z2226,Z2226⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7273,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3428,Z7603,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z915 u114 114),Z4288,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u100 Z1794 100),Z5206,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2502 u110 110),Z6761,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u7 Z339 7),Z3677,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1093,Z4575,Z1093,Z1093⟩,⟨Z1953,Z5375,Z1953,Z1953⟩,⟨(R u100 Z2698 100),Z6898,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨Z538,Z3863,Z538,Z538⟩,⟨(R u121 Z1277 121),(R Z4774 u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2099 57),Z5557,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2879,Z7088,Z2879,Z2879⟩⟩,⟨⟨(R u7 Z710 7),(R Z4044 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z4926,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2249,Z5994,Z2249,Z2249⟩,⟨(R u121 Z3059 121),Z7308,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u126 Z3204 126),Z7430,(R u1 Z18 1)⟩,⟨Z762,Z4110,Z762,Z762⟩,⟨(R Z1605 u127 127),Z4959,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u109 Z2334 109),Z6150,(R u109 Z2334 109),(R u109 Z2334 109)⟩⟩,⟨⟨Z270,Z3505,Z7707,Z270⟩,⟨(R u20 Z977 20),Z4335,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u100 Z1859 100),Z5268,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R u50 Z2582 50) u58 58),Z6806,(R (R u50 Z2582 50) u58 58),(R (R u50 Z2582 50) u58 58)⟩⟩,⟨⟨(R u1 Z398 1),Z3757,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1129,Z4616,Z1129,Z1129⟩,⟨(R u7 Z1995 7),Z5420,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2770 u125 125),Z6934,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u28 Z563 28),Z3914,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1351 28),(R Z4804 u76 76),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R Z2159 u58 58),Z5736,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z2923,Z7201,Z2923,Z2923⟩⟩⟩,⟨⟨⟨Z35,Z3323,Z7490,Z35⟩,⟨(R u1 Z817 1),Z4219,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),Z5010,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2423 u45 45),Z6713,(R Z2423 u45 45),(R Z2423 u45 45)⟩⟩,⟨⟨(R u7 Z305 7),Z3570,Z7830,(R u7 Z305 7)⟩,⟨Z1032,Z4363,Z1032,Z1032⟩,⟨(R Z1897 u45 45),Z5304,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2645,Z6850,Z2645,Z2645⟩⟩,⟨⟨Z453,Z3787,Z453,Z453⟩,⟨(R u71 Z1169 71),Z4699,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2044,Z5469,Z2044,Z2044⟩,⟨(R u126 Z2812 126),Z6981,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u109 Z641 109),(R Z3993 u76 76),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u28 (R u20 Z1396 20) 28),(R Z4854 u76 76),(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨Z2198,Z5779,Z2198,Z2198⟩,⟨(R u121 Z2951 121),Z7227,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3384,Z7557,(R u65 Z68 65)⟩,⟨(R u50 Z873 50),Z4259,(R u50 Z873 50),(R u50 Z873 50)⟩,⟨(R u100 Z1753 100),Z5049,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2472,Z6735,Z2472,Z2472⟩⟩,⟨⟨(R u71 Z326 71),Z3645,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1073,Z4536,Z1073,Z1073⟩,⟨Z1935,Z5333,Z1935,Z1935⟩,⟨Z2666,Z6885,Z2666,Z2666⟩⟩,⟨⟨(R Z492 u76 76),Z3831,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1235,(R Z4740 u76 76),Z1235,Z1235⟩,⟨Z2070,Z5504,Z2070,Z2070⟩,⟨Z2855,Z7049,Z2855,Z2855⟩⟩,⟨⟨Z678,(R Z4030 u76 76),Z678,Z678⟩,⟨Z1461,(R Z4885 u76 76),Z1461,Z1461⟩,⟨Z2234,Z5845,Z2234,Z2234⟩,⟨(R u57 Z3021 57),Z7281,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3446,Z7615,(R (R Z188 u76 76) u84 84)⟩,⟨(R u20 Z926 20),Z4298,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1805,Z5213,Z1805,Z1805⟩,⟨Z2507,Z6766,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z343 7),Z3691,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1101,Z4582,Z1101,Z1101⟩,⟨Z1960,Z5380,Z1960,Z1960⟩,⟨Z2719,Z6904,Z2719,Z2719⟩⟩,⟨⟨(R Z544 u76 76),Z3874,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u28 Z1299 28),(R Z4780 u76 76),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u121 Z2119 121),Z5570,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2890,Z7093,Z2890,Z2890⟩⟩,⟨⟨(R u7 Z719 7),Z4059,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 Z1507 62),Z4933,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2258,Z6034,Z2258,Z2258⟩,⟨(R u28 Z3091 28),Z7338,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7439,(R u65 Z22 65)⟩,⟨Z780,Z4116,Z780,Z780⟩,⟨(R u96 Z1652 96),Z4964,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z6166,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩⟩,⟨⟨Z289,Z3527,Z7728,Z289⟩,⟨(R u28 (R u20 Z981 20) 28),Z4344,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨(R u100 Z1863 100),Z5274,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2613,Z6813,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z418 65),Z3761,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1139 7),Z4658,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2010 71),Z5428,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u50 Z2777 50) 62),Z6947,(R u62 (R u50 Z2777 50) 62),(R u62 (R u50 Z2777 50) 62)⟩⟩,⟨⟨Z599,(R Z3975 u76 76),Z599,Z599⟩,⟨Z1379,(R Z4810 u76 76),Z1379,Z1379⟩,⟨Z2166,Z5747,Z2166,Z2166⟩,⟨Z2927,Z7206,Z2927,Z2927⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3335,Z7496,(R u1 Z39 1)⟩,⟨(R u65 Z840 65),Z4228,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),Z5017,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2432,Z6718,Z2432,Z2432⟩⟩,⟨⟨(R u7 Z312 7),Z3593,Z7846,(R u7 Z312 7)⟩,⟨Z1049,Z4388,Z1049,Z1049⟩,⟨Z1903,Z5310,Z1903,Z1903⟩,⟨Z2652,Z6858,Z2652,Z2652⟩⟩,⟨⟨Z472,Z3805,Z472,Z472⟩,⟨(R u71 Z1175 71),Z4710,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2053 u36 36),Z5476,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2825,Z7014,Z2825,Z2825⟩⟩,⟨⟨Z653,(R Z4006 u76 76),Z653,Z653⟩,⟨(R u28 (R u20 Z1403 20) 28),(R Z4859 u76 76),(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨Z2212,Z5784,Z2212,Z2212⟩,⟨(R u121 Z2956 121),Z7247,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨Z87,Z3390,Z7576,Z87⟩,⟨(R u50 (R u20 Z880 20) 50),Z4274,(R u50 (R u20 Z880 20) 50),(R u50 (R u20 Z880 20) 50)⟩,⟨Z1779,Z5193,Z1779,Z1779⟩,⟨(R Z2479 u64 64),Z6749,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z3661,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1077,Z4547,Z1077,Z1077⟩,⟨Z1942,Z5338,Z1942,Z1942⟩,⟨Z2671,Z6889,Z2671,Z2671⟩⟩,⟨⟨Z506,Z3839,Z506,Z506⟩,⟨(R u57 Z1253 57),(R Z4746 u76 76),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u100 Z2074 100),Z5537,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2864,Z7056,Z2864,Z2864⟩⟩,⟨⟨Z689,(R Z4035 u76 76),Z689,Z689⟩,⟨(R Z1471 u61 61),(R Z4895 u76 76),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2239,Z5863,Z2239,Z2239⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7288,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3452,Z7624,(R u7 (R u1 Z206 1) 7)⟩,⟨Z958,Z4303,Z958,Z958⟩,⟨(R u100 Z1847 100),Z5219,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u57 Z2518 57),Z6780,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z363 71),Z3708,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1106,Z4596,Z1106,Z1106⟩,⟨(R Z1972 u110 110),Z5387,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2741 u61 61),Z6911,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u28 Z549 28),Z3878,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1313 u58 58),(R Z4785 u76 76),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5582,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R Z2904 u64 64),Z7148,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4067,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 Z1519 62),Z4941,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2269,Z6066,Z2269,Z2269⟩,⟨Z3105,Z7373,Z3105,Z3105⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3123 u92 92),Z7383,(R u1 Z7 1)⟩,⟨(R u71 Z742 71),Z4086,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1574 u32 32),Z4948,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u100 Z2276 100),Z6094,(R u100 Z2276 100),(R u100 Z2276 100)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3469,Z7632,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z968 u84 84),Z4315,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u100 Z1852 100),Z5233,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u121 Z2550 121),Z6794,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z368 71),Z3716,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1115,Z4607,Z1115,Z1115⟩,⟨(R u7 Z1981 7),Z5401,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2757,Z6919,Z2757,Z2757⟩⟩,⟨⟨(R u28 Z554 28),Z3883,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z4794 u76 76),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2141,Z5714,Z2141,Z2141⟩,⟨Z2911,Z7186,Z2911,Z2911⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u126 Z3302 126),Z7478,(R u65 Z28 65)⟩,⟨(R u96 Z798 96),Z4196,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z4975,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨(R u62 Z2362 62),Z6354,(R u62 Z2362 62),(R u62 Z2362 62)⟩⟩,⟨⟨Z294,Z3534,Z7813,Z294⟩,⟨(R u20 Z986 20),Z4355,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u100 Z1868 100),Z5282,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2632,Z6818,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z428 65),Z3776,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1148 7),Z4666,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),Z5459,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2787 62),Z6969,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R Z625 u45 45),(R Z3985 u76 76),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1387,(R Z4819 u76 76),Z1387,Z1387⟩,⟨Z2186,Z5757,Z2186,Z2186⟩,⟨(R u57 Z2940 57),Z7218,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3355,Z7506,(R u1 Z45 1)⟩,⟨(R u65 Z851 65),Z4240,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u50 Z1732 50),Z5025,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨Z2454,Z6725,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z318 71),Z3610,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1056,Z4411,Z1056,Z1056⟩,⟨(R u109 Z1914 109),Z5320,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2659,Z6872,Z2659,Z2659⟩⟩,⟨⟨Z485,Z3824,Z485,Z485⟩,⟨Z1212,Z4716,Z1212,Z1212⟩,⟨Z2059,Z5490,Z2059,Z2059⟩,⟨(R u63 Z2833 63),Z7028,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z663,(R Z4012 u76 76),Z663,Z663⟩,⟨(R u28 (R u20 Z1414 20) 28),(R Z4866 u76 76),(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨Z2220,Z5807,Z2220,Z2220⟩,⟨(R (R u121 Z2964 121) u125 125),Z7266,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3424,Z7598,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z912 u84 84) u114 114),Z4280,(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨Z1791,Z5201,Z1791,Z1791⟩,⟨Z2489,Z6758,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z335 7),Z3672,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1084,Z4570,Z1084,Z1084⟩,⟨Z1949,Z5370,Z1949,Z1949⟩,⟨(R u50 (R u20 Z2681 20) 50),Z6895,(R u50 (R u20 Z2681 20) 50),(R u50 (R u20 Z2681 20) 50)⟩⟩,⟨⟨Z519,Z3860,Z519,Z519⟩,⟨(R u121 Z1271 121),(R Z4769 u76 76),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2086 57),Z5548,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2876 u127 127),Z7082,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4041 u76 76),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1487,Z4921,Z1487,Z1487⟩,⟨Z2245,Z5958,Z2245,Z2245⟩,⟨(R u121 Z3047 121),Z7295,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R u62 (R (R Z3194 u58 58) u61 61) 62) u64 64),Z7393,(R u1 Z15 1)⟩,⟨(R u71 Z749 71),Z4106,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u96 Z1584 96),Z4955,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u100 Z2285 100),Z6134,(R u100 Z2285 100),(R u100 Z2285 100)⟩⟩,⟨⟨Z267,Z3500,Z7679,Z267⟩,⟨(R u20 Z973 20),Z4331,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u100 Z1856 100),Z5264,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u50 Z2576 50),Z6803,(R u50 Z2576 50),(R u50 Z2576 50)⟩⟩,⟨⟨Z387,Z3732,Z387,Z387⟩,⟨(R Z1126 u94 94),Z4612,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1990 7),Z5412,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2766 u125 125),Z6931,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u28 Z560 28),(R Z3895 u76 76),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1346 28),(R Z4799 u76 76),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2151,Z5733,Z2151,Z2151⟩,⟨Z2920,Z7198,Z2920,Z2920⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 (R u96 Z3306 96) 126),Z7484,(R u65 Z32 65)⟩,⟨(R Z806 u76 76),Z4214,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u1 Z1672 1),Z5005,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2368 62),Z6526,(R u62 Z2368 62),(R u62 Z2368 62)⟩⟩,⟨⟨Z298,Z3566,Z7824,Z298⟩,⟨(R u28 (R u20 Z990 20) 28),Z4360,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨Z1874,Z5295,Z1874,Z1874⟩,⟨Z2640,Z6835,Z2640,Z2640⟩⟩,⟨⟨Z440,Z3783,Z440,Z440⟩,⟨(R u71 Z1163 71),Z4695,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2024,Z5464,Z2024,Z2024⟩,⟨(R u126 Z2800 126),Z6978,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u109 Z632 109),(R Z3990 u76 76),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1391 u92 92),(R Z4849 u76 76),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2191,Z5770,Z2191,Z2191⟩,⟨(R u57 Z2947 57),Z7224,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3376,Z7517,(R u65 Z65 65)⟩,⟨Z859,Z4248,Z859,Z859⟩,⟨Z1743,Z5039,Z1743,Z1743⟩,⟨Z2461,Z6732,Z2461,Z2461⟩⟩,⟨⟨(R u71 Z322 71),Z3635,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1067,Z4416,Z1067,Z1067⟩,⟨Z1928,Z5325,Z1928,Z1928⟩,⟨Z2663,Z6881,Z2663,Z2663⟩⟩,⟨⟨(R Z489 u76 76),Z3828,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1224,(R Z4735 u76 76),Z1224,Z1224⟩,⟨(R u100 Z2067 100),Z5500,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2848,Z7039,Z2848,Z2848⟩⟩,⟨⟨Z675,(R Z4022 u76 76),Z675,Z675⟩,⟨Z1449,(R Z4873 u76 76),Z1449,Z1449⟩,⟨Z2228,Z5812,Z2228,Z2228⟩,⟨Z3018,Z7275,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3430,Z7604,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z916 u84 84) u114 114),Z4294,(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨(R u100 Z1796 100),Z5208,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2503 u110 110),Z6762,(R Z2503 u110 110),(R Z2503 u110 110)⟩⟩,⟨⟨(R u7 Z340 7),Z3679,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1098,Z4576,Z1098,Z1098⟩,⟨Z1954,Z5377,Z1954,Z1954⟩,⟨(R u100 Z2700 100),Z6899,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R Z540 u76 76),Z3866,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u121 Z1279 121),(R Z4775 u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2112 121),Z5567,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2881,Z7090,Z2881,Z2881⟩⟩,⟨⟨(R u7 Z713 7),Z4055,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z4927,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2252,Z6014,Z2252,Z2252⟩,⟨(R u121 Z3060 121),Z7330,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z7431,(R u65 Z19 65)⟩,⟨Z771,Z4111,Z771,Z771⟩,⟨(R u96 Z1640 96),Z4961,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u109 Z2336 109),Z6154,(R u109 Z2336 109),(R u109 Z2336 109)⟩⟩,⟨⟨Z286,Z3519,Z7716,Z286⟩,⟨(R u28 (R u20 Z978 20) 28),Z4336,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨(R u100 Z1860 100),Z5270,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R u50 Z2584 50) u58 58),Z6807,(R (R u50 Z2584 50) u58 58),(R (R u50 Z2584 50) u58 58)⟩⟩,⟨⟨(R u1 Z401 1),Z3758,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1132 7),Z4654,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),Z5421,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2771 u125 125),Z6935,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z564,Z3955,Z564,Z564⟩,⟨Z1355,(R Z4806 u76 76),Z1355,Z1355⟩,⟨(R Z2160 u58 58),Z5743,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z2924,Z7202,Z2924,Z2924⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3325,Z7492,(R u1 Z36 1)⟩,⟨(R u1 Z823 1),Z4220,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),Z5012,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u109 Z2428 109),Z6715,(R u109 Z2428 109),(R u109 Z2428 109)⟩⟩,⟨⟨(R u7 Z306 7),Z3586,Z7831,(R u7 Z306 7)⟩,⟨Z1044,Z4364,Z1044,Z1044⟩,⟨(R u109 Z1899 109),Z5305,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2646,Z6854,Z2646,Z2646⟩⟩,⟨⟨Z456,Z3789,Z456,Z456⟩,⟨(R u71 Z1171 71),Z4700,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2046,Z5470,Z2046,Z2046⟩,⟨(R u126 Z2813 126),Z6987,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u109 Z644 109),(R Z3994 u76 76),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u28 Z1397 28),(R Z4855 u76 76),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2200,Z5780,Z2200,Z2200⟩,⟨(R u121 Z2952 121),Z7229,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3385,Z7562,(R u65 Z69 65)⟩,⟨(R u20 Z875 20),Z4260,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1756,Z5051,Z1756,Z1756⟩,⟨(R Z2475 u64 64),Z6741,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z3647,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1074,Z4539,Z1074,Z1074⟩,⟨Z1936,Z5335,Z1936,Z1936⟩,⟨(R u50 Z2667 50),Z6886,(R u50 Z2667 50),(R u50 Z2667 50)⟩⟩,⟨⟨Z493,Z3833,Z493,Z493⟩,⟨(R u57 Z1239 57),(R Z4741 u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2071,Z5506,Z2071,Z2071⟩,⟨Z2857,Z7051,Z2857,Z2857⟩⟩,⟨⟨Z679,(R Z4031 u76 76),Z679,Z679⟩,⟨Z1464,(R Z4886 u76 76),Z1464,Z1464⟩,⟨Z2236,Z5847,Z2236,Z2236⟩,⟨(R u57 Z3022 57),Z7284,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨Z194,Z3447,Z7621,Z194⟩,⟨Z943,Z4299,Z943,Z943⟩,⟨Z1817,Z5215,Z1817,Z1817⟩,⟨(R u57 (R u50 Z2509 50) 57),Z6772,(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩⟩,⟨⟨(R u7 Z344 7),Z3694,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1102,Z4583,Z1102,Z1102⟩,⟨Z1966,Z5383,Z1966,Z1966⟩,⟨Z2729,Z6905,Z2729,Z2729⟩⟩,⟨⟨Z545,Z3875,Z545,Z545⟩,⟨(R u28 Z1300 28),(R Z4781 u76 76),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5577,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2897,Z7103,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z720 7),Z4060,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 Z1509 62),Z4935,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2261,Z6038,Z2261,Z2261⟩,⟨(R (R Z3092 u58 58) u64 64),Z7340,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7442,(R u65 Z23 65)⟩,⟨(R Z783 u32 32),Z4190,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z4969,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6198,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩⟩,⟨⟨Z290,Z3528,Z7798,Z290⟩,⟨(R u20 Z982 20),Z4350,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u100 Z1864 100),Z5275,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2619,Z6814,Z2619,Z2619⟩⟩,⟨⟨(R u65 Z421 65),Z3762,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1141 7),Z4659,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),Z5429,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2780 62),Z6953,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z602,(R Z3976 u76 76),Z602,Z602⟩,⟨Z1381,(R Z4811 u76 76),Z1381,Z1381⟩,⟨Z2171,Z5748,Z2171,Z2171⟩,⟨Z2928,Z7207,Z2928,Z2928⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3337,Z7497,(R u1 Z40 1)⟩,⟨(R u65 Z843 65),Z4233,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),Z5018,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2434,Z6719,Z2434,Z2434⟩⟩,⟨⟨(R u7 Z314 7),Z3594,Z7847,(R u7 Z314 7)⟩,⟨Z1050,Z4403,Z1050,Z1050⟩,⟨(R u109 Z1905 109),Z5313,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2655,Z6864,Z2655,Z2655⟩⟩,⟨⟨Z473,Z3806,Z473,Z473⟩,⟨Z1182,Z4711,Z1182,Z1182⟩,⟨(R Z2055 u36 36),Z5477,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2826,Z7017,Z2826,Z2826⟩⟩,⟨⟨Z654,(R Z4007 u76 76),Z654,Z654⟩,⟨(R u28 Z1404 28),(R Z4861 u76 76),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2213,Z5786,Z2213,Z2213⟩,⟨(R u121 Z2957 121),Z7261,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨Z88,Z3405,Z7582,Z88⟩,⟨(R u50 Z882 50),Z4275,(R u50 Z882 50),(R u50 Z882 50)⟩,⟨(R Z1787 u36 36),Z5194,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2480 u64 64),Z6750,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z3663,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1078,Z4548,Z1078,Z1078⟩,⟨Z1945,Z5363,Z1945,Z1945⟩,⟨(R u20 Z2673 20),Z6890,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨Z514,Z3840,Z514,Z514⟩,⟨(R u57 Z1254 57),(R Z4747 u76 76),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u100 Z2075 100),Z5540,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R Z2872 u127 127),Z7068,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4036 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1472 u61 61),(R Z4896 u76 76),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2240,Z5864,Z2240,Z2240⟩,⟨(R u57 Z3032 57),Z7290,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3454,Z7625,(R u7 (R u1 Z207 1) 7)⟩,⟨Z961,Z4304,Z961,Z961⟩,⟨(R u100 Z1848 100),Z5220,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u57 Z2521 57),Z6789,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z364 71),Z3710,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1108,Z4602,Z1108,Z1108⟩,⟨(R Z1974 u110 110),Z5388,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2743 u61 61),Z6912,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z550,Z3879,Z550,Z550⟩,⟨Z1322,(R Z4788 u76 76),Z1322,Z1322⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5584,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2905,Z7158,Z2905,Z2905⟩⟩,⟨⟨(R u71 Z733 71),Z4068,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u62 Z1520 62),Z4942,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u100 Z2270 100),Z6074,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3118,Z7378,Z3118,Z3118⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u62 Z3191 62),Z7387,(R u1 Z12 1)⟩,⟨(R u71 Z745 71),Z4094,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u96 Z1580 96),Z4949,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u100 Z2279 100),Z6114,(R u100 Z2279 100),(R u100 Z2279 100)⟩⟩,⟨⟨Z247,Z3470,Z7659,Z247⟩,⟨Z969,Z4316,Z969,Z969⟩,⟨(R u100 Z1853 100),Z5258,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2551 121),Z6795,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z369 71),Z3718,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1118,Z4608,Z1118,Z1118⟩,⟨(R u7 Z1984 7),Z5408,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2758,Z6920,Z2758,Z2758⟩⟩,⟨⟨Z555,Z3884,Z555,Z555⟩,⟨Z1341,(R Z4795 u76 76),Z1341,Z1341⟩,⟨Z2145,Z5715,Z2145,Z2145⟩,⟨Z2913,Z7187,Z2913,Z2913⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u126 (R u96 Z3303 96) 126),Z7481,(R u65 Z29 65)⟩,⟨Z799,Z4199,Z799,Z799⟩,⟨Z1659,Z4976,Z1659,Z1659⟩,⟨(R u62 Z2364 62),Z6394,(R u62 Z2364 62),(R u62 Z2364 62)⟩⟩,⟨⟨Z295,Z3550,Z7817,Z295⟩,⟨(R u28 (R u20 Z987 20) 28),Z4356,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨(R u100 Z1869 100),Z5283,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2633,Z6820,Z2633,Z2633⟩⟩,⟨⟨(R u65 Z430 65),Z3778,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1149 7),Z4667,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),Z5460,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u50 Z2789 50) 62),Z6974,(R u62 (R u50 Z2789 50) 62),(R u62 (R u50 Z2789 50) 62)⟩⟩,⟨⟨Z628,(R Z3986 u76 76),Z628,Z628⟩,⟨(R Z1388 u92 92),(R Z4821 u76 76),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2187 u110 110),Z5758,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z2941 57),Z7219,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3359,Z7507,(R u65 Z62 65)⟩,⟨(R u65 Z853 65),Z4243,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1734 u36 36),Z5027,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2455,Z6726,Z2455,Z2455⟩⟩,⟨⟨(R u71 Z319 71),Z3611,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1058,Z4412,Z1058,Z1058⟩,⟨Z1920,Z5322,Z1920,Z1920⟩,⟨Z2660,Z6875,Z2660,Z2660⟩⟩,⟨⟨Z486,Z3825,Z486,Z486⟩,⟨(R u96 Z1217 96),Z4723,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u100 Z2061 100),Z5491,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u63 Z2834 63),Z7029,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z664,(R Z4014 u76 76),Z664,Z664⟩,⟨(R (R u28 Z1417 28) u32 32),(R Z4869 u76 76),(R (R u28 Z1417 28) u32 32),(R (R u28 Z1417 28) u32 32)⟩,⟨Z2222,Z5808,Z2222,Z2222⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7267,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3425,Z7601,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z913 u84 84) u114 114),Z4286,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u100 Z1792 100),Z5203,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2500,Z6759,Z2500,Z2500⟩⟩,⟨⟨(R u7 Z336 7),Z3674,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1087,Z4571,Z1087,Z1087⟩,⟨Z1950,Z5371,Z1950,Z1950⟩,⟨(R u20 Z2684 20),Z6896,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨Z531,Z3861,Z531,Z531⟩,⟨(R u121 Z1274 121),(R Z4770 u76 76),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2091 57),Z5549,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z2877 u127 127),Z7083,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z705,(R Z4042 u76 76),Z705,Z705⟩,⟨Z1490,Z4922,Z1490,Z1490⟩,⟨Z2246,Z5962,Z2246,Z2246⟩,⟨(R u121 Z3048 121),Z7305,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u126 Z3200 126),Z7398,(R u1 Z16 1)⟩,⟨(R u71 Z751 71),Z4107,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u96 Z1585 96),Z4956,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R Z2291 u76 76),Z6138,(R Z2291 u76 76),(R Z2291 u76 76)⟩⟩,⟨⟨Z268,Z3501,Z7683,Z268⟩,⟨(R u28 (R u20 Z975 20) 28),Z4332,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨(R u100 Z1857 100),Z5265,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u50 Z2579 50),Z6804,(R u50 Z2579 50),(R u50 Z2579 50)⟩⟩,⟨⟨(R u1 Z389 1),Z3754,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1127 u94 94),Z4614,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1992 7),Z5413,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2767 u125 125),Z6932,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z561,Z3899,Z561,Z561⟩,⟨(R u28 Z1347 28),(R Z4802 u76 76),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2154,Z5734,Z2154,Z2154⟩,⟨Z2921,Z7199,Z2921,Z2921⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3319,Z7486,(R u65 Z33 65)⟩,⟨Z811,Z4215,Z811,Z811⟩,⟨(R u1 Z1675 1),Z5007,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2401,Z6602,Z2401,Z2401⟩⟩,⟨⟨(R u7 Z302 7),Z3568,Z7825,(R u7 Z302 7)⟩,⟨Z1023,Z4361,Z1023,Z1023⟩,⟨(R Z1893 u45 45),Z5296,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2643,Z6837,Z2643,Z2643⟩⟩,⟨⟨Z447,Z3784,Z447,Z447⟩,⟨(R u71 Z1165 71),Z4696,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2030,Z5466,Z2030,Z2030⟩,⟨(R u126 Z2806 126),Z6979,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u109 Z635 109),(R Z3991 u76 76),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R Z1392 u92 92),(R Z4850 u76 76),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2194,Z5771,Z2194,Z2194⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7225,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3380,Z7518,(R u65 Z66 65)⟩,⟨Z864,Z4254,Z864,Z864⟩,⟨(R u100 Z1749 100),Z5040,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2463,Z6733,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z324 71),Z3642,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1070,Z4527,Z1070,Z1070⟩,⟨Z1931,Z5329,Z1931,Z1931⟩,⟨Z2664,Z6883,Z2664,Z2664⟩⟩,⟨⟨(R Z490 u76 76),Z3829,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u96 Z1228 96),(R Z4736 u76 76),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u100 Z2068 100),Z5501,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2852,Z7040,Z2852,Z2852⟩⟩,⟨⟨Z676,(R Z4023 u76 76),Z676,Z676⟩,⟨Z1455,(R Z4874 u76 76),Z1455,Z1455⟩,⟨Z2232,Z5843,Z2232,Z2232⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7276,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩⟩,⟨⟨⟨Z141,Z3443,Z7607,Z141⟩,⟨Z917,Z4295,Z917,Z917⟩,⟨(R u100 Z1797 100),Z5211,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2504 u110 110),Z6763,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R u7 Z341 7),Z3689,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1099,Z4579,Z1099,Z1099⟩,⟨Z1956,Z5378,Z1956,Z1956⟩,⟨(R u100 Z2709 100),Z6900,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R Z541 u76 76),Z3868,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u121 Z1280 121),(R Z4777 u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5568,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z2884,Z7091,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z714 7),Z4056,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z4930,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2254,Z6022,Z2254,Z2254⟩,⟨(R Z3069 u127 127),Z7335,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3231 63),Z7436,(R u65 Z20 65)⟩,⟨Z773,Z4114,Z773,Z773⟩,⟨(R u96 Z1641 96),Z4962,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u109 Z2339 109),Z6158,(R u109 Z2339 109),(R u109 Z2339 109)⟩⟩,⟨⟨Z287,Z3522,Z7718,Z287⟩,⟨(R u28 (R u20 Z979 20) 28),Z4342,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨(R u100 Z1861 100),Z5272,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R (R u50 Z2585 50) u58 58),Z6809,(R (R u50 Z2585 50) u58 58),(R (R u50 Z2585 50) u58 58)⟩⟩,⟨⟨Z410,Z3759,Z410,Z410⟩,⟨(R u7 Z1135 7),Z4655,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),Z5424,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2772,Z6942,Z2772,Z2772⟩⟩,⟨⟨(R u28 Z565 28),Z3959,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1358,(R Z4808 u76 76),Z1358,Z1358⟩,⟨(R Z2161 u58 58),Z5744,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z2925,Z7203,Z2925,Z2925⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3326,Z7493,(R u1 Z37 1)⟩,⟨(R u1 Z825 1),Z4226,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1695 65),Z5014,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u109 Z2429 109),Z6716,(R u109 Z2429 109),(R u109 Z2429 109)⟩⟩,⟨⟨(R u7 Z308 7),Z3589,Z7842,(R u7 Z308 7)⟩,⟨Z1046,Z4383,Z1046,Z1046⟩,⟨Z1900,Z5307,Z1900,Z1900⟩,⟨Z2649,Z6855,Z2649,Z2649⟩⟩,⟨⟨Z459,Z3801,Z459,Z459⟩,⟨(R u71 Z1172 71),Z4703,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2050,Z5471,Z2050,Z2050⟩,⟨(R u126 Z2818 126),Z7001,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z646,(R Z3995 u76 76),Z646,Z646⟩,⟨(R u28 Z1398 28),(R Z4856 u76 76),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2207,Z5781,Z2207,Z2207⟩,⟨(R u121 Z2953 121),Z7236,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3386,Z7567,(R u65 Z70 65)⟩,⟨(R u50 (R u20 Z877 20) 50),Z4270,(R u50 (R u20 Z877 20) 50),(R u50 (R u20 Z877 20) 50)⟩,⟨(R Z1763 u114 114),Z5052,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2477 u64 64),Z6743,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z3649,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1075,Z4543,Z1075,Z1075⟩,⟨Z1937,Z5336,Z1937,Z1937⟩,⟨(R u50 Z2668 50),Z6887,(R u50 Z2668 50),(R u50 Z2668 50)⟩⟩,⟨⟨Z500,Z3835,Z500,Z500⟩,⟨(R u57 Z1242 57),(R Z4742 u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2072,Z5532,Z2072,Z2072⟩,⟨Z2858,Z7054,Z2858,Z2858⟩⟩,⟨⟨Z680,(R Z4032 u76 76),Z680,Z680⟩,⟨(R Z1469 u61 61),(R Z4887 u76 76),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2237,Z5848,Z2237,Z2237⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7285,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3449,Z7622,(R u7 (R u1 Z195 1) 7)⟩,⟨Z954,Z4300,Z954,Z954⟩,⟨(R u100 Z1845 100),Z5217,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u57 (R u50 Z2512 50) 57),Z6776,(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩⟩,⟨⟨(R u71 Z361 71),Z3696,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1103,Z4584,Z1103,Z1103⟩,⟨Z1969,Z5385,Z1969,Z1969⟩,⟨Z2735,Z6906,Z2735,Z2735⟩⟩,⟨⟨Z547,Z3876,Z547,Z547⟩,⟨(R u28 Z1302 28),(R Z4782 u76 76),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u121 Z2123 121),Z5579,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2899 u64 64),Z7105,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4062,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u62 Z1510 62),Z4937,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2264 u36 36),Z6050,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3102,Z7341,Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7443,(R u65 Z25 65)⟩,⟨(R u96 Z787 96),Z4191,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z4970,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z6246,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩⟩,⟨⟨Z291,Z3530,Z7802,Z291⟩,⟨(R u20 Z983 20),Z4351,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u100 Z1865 100),Z5278,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2620,Z6815,Z2620,Z2620⟩⟩,⟨⟨(R u65 Z422 65),Z3763,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1143 7),Z4662,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),Z5454,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2781 62),Z6954,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z605,(R Z3982 u76 76),Z605,Z605⟩,⟨Z1384,(R Z4815 u76 76),Z1384,Z1384⟩,⟨Z2177,Z5750,Z2177,Z2177⟩,⟨Z2929,Z7213,Z2929,Z2929⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3341,Z7498,(R u1 Z41 1)⟩,⟨(R u65 Z845 65),Z4235,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,Z5019,Z1706,Z1706⟩,⟨(R u109 Z2438 109),Z6720,(R u109 Z2438 109),(R u109 Z2438 109)⟩⟩,⟨⟨(R u7 Z315 7),Z3595,Z7851,(R u7 Z315 7)⟩,⟨Z1051,Z4404,Z1051,Z1051⟩,⟨(R u109 Z1908 109),Z5316,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2656,Z6866,Z2656,Z2656⟩⟩,⟨⟨Z476,Z3808,Z476,Z476⟩,⟨(R u20 Z1195 20),Z4712,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R Z2056 u36 36),Z5478,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u63 Z2827 63),Z7020,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z655,(R Z4008 u76 76),Z655,Z655⟩,⟨(R u28 (R u20 Z1408 20) 28),(R Z4863 u76 76),(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨Z2215,Z5797,Z2215,Z2215⟩,⟨(R u121 Z2961 121),Z7262,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3413,Z7584,(R u7 (R u1 Z89 1) 7)⟩,⟨Z895,Z4276,Z895,Z895⟩,⟨(R Z1788 u36 36),Z5197,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2485,Z6751,Z2485,Z2485⟩⟩,⟨⟨(R u71 Z332 71),Z3665,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1079,Z4556,Z1079,Z1079⟩,⟨Z1946,Z5366,Z1946,Z1946⟩,⟨(R u20 Z2675 20),Z6892,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z515,Z3854,Z515,Z515⟩,⟨(R u121 Z1265 121),(R Z4748 u76 76),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2076,Z5544,Z2076,Z2076⟩,⟨(R Z2873 u127 127),Z7069,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4038 u76 76),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1473 u61 61),(R Z4898 u76 76),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2241,Z5866,Z2241,Z2241⟩,⟨(R u57 Z3033 57),Z7292,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3455,Z7627,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z964 u84 84),Z4306,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z1849 100),Z5225,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2544 121),Z6790,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z365 71),Z3712,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1109,Z4603,Z1109,Z1109⟩,⟨(R Z1975 u110 110),Z5398,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2744 u61 61),Z6913,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z551,Z3880,Z551,Z551⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z4789 u76 76),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2136,Z5710,Z2136,Z2136⟩,⟨Z2907,Z7168,Z2907,Z2907⟩⟩,⟨⟨(R u71 Z736 71),Z4082,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1553,Z4943,Z1553,Z1553⟩,⟨Z2271,Z6082,Z2271,Z2271⟩,⟨(R Z3119 u92 92),Z7380,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44072 ok44072)
