import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s40577 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227975) (lf 882806691161735176) (lf 90117)) (node (lf 30239321546787) (lf 1080973870792310856) (lf 999910180299456586) (lf 30239321546787)) (node (lf 44535120453701) (lf 1053965468576858208) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876165) (lf 9150539925943575281722) (lf 1876165) (lf 1876165))) (node (node (lf 79791760605869320014209030) (lf 3252619) (lf 7305604288900155785236) (lf 79791760605869320014209030)) (node (lf 4228243499) (lf 1080990361923141643) (lf 4228243499) (lf 4228243499)) (node (lf 6376005711) (lf 128656551526440) (lf 6376005711) (lf 6376005711)) (node (lf 15906676941) (lf 1026932878649098312) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161240211) (lf 13691486343) (lf 936849887629803542) (lf 14161240211)) (node (lf 105015777091751) (lf 900825483422728216) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916741) (lf 8855337969871575646252) (lf 14295916741) (lf 14295916741)) (node (lf 7986798647) (lf 8412724220483030745172) (lf 7986798647) (lf 7986798647))) (node (node (lf 720662262378037388) (lf 837769595577647158) (lf 828759099599880230) (lf 720662262378037388)) (node (lf 1441187618913386528) (lf 1026915283510263852) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 12913153249393756454942) (lf 1008918478931623990) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293463) (lf 5903588682303826657288) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597573) (lf 3424597) (lf 8191246156226359771144) (lf 1597573)) (node (lf 8486322024707295297670) (lf 128656551526407) (lf 7674755370644922777670) (lf 8486322024707295297670)) (node (lf 114912455598217) (lf 981879282806915112) (lf 114912455598217) (lf 114912455598217)) (node (lf 127008828350631) (lf 9150620990736868098106) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 9887652990688889487364) (lf 3539325) (lf 7305703368091958116372) (lf 9887652990688889487364)) (node (lf 35737416622121) (lf 13691486232) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040714439) (lf 1080987063388209192) (lf 16040714439) (lf 16040714439)) (node (lf 132507192090799) (lf 9150566955237920948296) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 954848892909928580) (lf 131951865454704) (lf 828753601236353050) (lf 954848892909928580)) (node (lf 34638576050203) (lf 116561923440664) (lf 34638576050203) (lf 34638576050203)) (node (lf 122059885166742) (lf 8265123224305089069100) (lf 122059885166742) (lf 122059885166742)) (node (lf 14020074998952721350716) (lf 9150593986731289870426) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 10805829787) (lf 1080963975187660854) (lf 7674755353052736733222) (lf 10805829787)) (node (lf 13356277955) (lf 864793393506025530) (lf 13356277955) (lf 13356277955)) (node (lf 1826975) (lf 8634058111277509328950) (lf 1826975) (lf 1826975)) (node (lf 3309863) (lf 7674512142180183867400) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 7674521151578461880332) (lf 1409392645)) (node (lf 129205167022243) (lf 1035944471588290644) (lf 129205167022243) (lf 129205167022243)) (node (lf 129207314784459) (lf 864793387331960872) (lf 129207314784459) (lf 129207314784459)) (node (lf 136355549839560) (lf 1053954475876499520) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 1302663) (lf 94567060045848) (lf 8191246162823429537812) (lf 1302663)) (node (lf 132503030849709) (lf 136347495235608) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709085573321) (lf 8412535047308448284716) (lf 123709085573321) (lf 123709085573321)) (node (lf 1657386792527724592) (lf 1008922878454530132) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1261025489527685140) (lf 131950455947304) (lf 7231871362397781671968) (lf 1261025489527685140)) (node (lf 4362575917) (lf 1080983764853276696) (lf 4362575917) (lf 4362575917)) (node (lf 52232909840411) (lf 9150638997438796218412) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 9150621013826612281444) (lf 3350935) (lf 3350935))) (node (node (lf 10625612834976808763408) (lf 1035930178205564986) (lf 8781559999676346351658) (lf 10625612834976808763408)) (node (lf 11953940559313576148996) (lf 1026926278626541632) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1013431976714698912) (lf 9150666024534118629430) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3457325) (lf 7231817306008113594376) (lf 3457325) (lf 3457325)))) (node (node (node (lf 319495) (lf 3162479) (lf 7305793435686459179020) (lf 319495)) (node (lf 11879686315) (lf 1026943867054456843) (lf 11879686315) (lf 11879686315)) (node (lf 121510062301381) (lf 1026926274868150312) (lf 121510062301381) (lf 121510062301381)) (node (lf 1062978719843958954) (lf 8486511185782886891584) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 5436219409) (lf 125353386082328) (lf 828753600967917590) (lf 5436219409)) (node (lf 12282388643) (lf 1008906378532012056) (lf 12282388643) (lf 12282388643)) (node (lf 1745107) (lf 7379562415175108132908) (lf 1745107) (lf 1745107)) (node (lf 1007715) (lf 1117015866581385312) (lf 1007715) (lf 1007715))) (node (node (lf 120409073868947) (lf 954857688062918700) (lf 999900283084193824) (lf 120409073868947)) (node (lf 12953575583) (lf 109961632350248) (lf 12953575583) (lf 12953575583)) (node (lf 6241869909) (lf 8265006136212335362102) (lf 6241869909) (lf 6241869909)) (node (lf 3293453) (lf 765696606900404250) (lf 3293453) (lf 3293453))) (node (node (lf 1368227) (lf 1053947874981527616) (lf 7674755358550294872112) (lf 1368227)) (node (lf 8412634141899923931268) (lf 123158993797216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007363) (lf 8633977048683239768122) (lf 15504007363) (lf 15504007363)) (node (lf 3277119) (lf 7674593206973476683784) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 548871) (lf 3408201) (lf 999900281473581064) (lf 548871)) (node (lf 30239724199971) (lf 116561923858516) (lf 7305793463174249873470) (lf 30239724199971)) (node (lf 1477224663142137864) (lf 1080989265364385892) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 65427854647335) (lf 8855419042361449857082) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 109960357789828) (lf 3449251) (lf 7231844334202947633172) (lf 109960357789828)) (node (lf 7449600047) (lf 1080992562489983082) (lf 7449600047) (lf 7449600047)) (node (lf 7449731147) (lf 1008922871206674472) (lf 7449731147) (lf 7449731147)) (node (lf 1957999) (lf 1117004871196672072) (lf 1957999) (lf 1957999))) (node (node (lf 46730922074117) (lf 119857237516378) (lf 7453367393773962166294) (lf 46730922074117)) (node (lf 855785096552530086) (lf 1035933474257109016) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14295802005) (lf 1008918478260535340) (lf 14295802005) (lf 14295802005)) (node (lf 206716307161204) (lf 9150593983432754987092) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 990879889489035404) (lf 112162400952374) (lf 882806693175001126) (lf 990879889489035404)) (node (lf 106115288670369) (lf 1116987276057837612) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101321435) (lf 1080976072969682998) (lf 15101321435) (lf 15101321435)) (node (lf 3195163) (lf 7453115184498247565320) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597575) (lf 3359067) (lf 8781559980984648679432) (lf 1597575)) (node (lf 162730942472200) (lf 131955086647408) (lf 162730942472200) (lf 162730942472200)) (node (lf 1712329) (lf 1053936877918584872) (lf 1712329) (lf 1712329)) (node (lf 15504023753) (lf 918844288031850560) (lf 15504023753) (lf 15504023753))) (node (node (lf 774704907278172292) (lf 9060024331) (lf 891813891221798932) (lf 774704907278172292)) (node (lf 26941055115281) (lf 128653330300952) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750412361) (lf 1053968763756265512) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943847) (lf 8855446071655795523656) (lf 16040943847) (lf 16040943847))) (node (node (lf 84022336846697872777953286) (lf 102263909990440) (lf 7453277323980437848090) (lf 84022336846697872777953286)) (node (lf 94905178124558541550600218) (lf 126457528238104) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843401) (lf 9150566939844758159404) (lf 1843401) (lf 1843401)) (node (lf 1949918) (lf 9150612001129799385178) (lf 1949918) (lf 1949918))) (node (node (lf 10671579287) (lf 900822189384204346) (lf 7453277332776530870314) (lf 10671579287)) (node (lf 13624729795) (lf 981886983817871418) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457348688) (lf 8486511180285328752694) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3424553) (lf 5903633718300100444168) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10000343173) (lf 3457381) (lf 7453205258689818394636) (lf 10000343173)) (node (lf 8633913990596238000266) (lf 1080980468130512980) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8634004080183119200394) (lf 981886979388424232) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 61030076604459) (lf 8265096213702441074752) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695903) (lf 102263641554968) (lf 8781559987581718446100) (lf 1695903)) (node (lf 1080969475564880044) (lf 900814488306286616) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 132505178579145) (lf 9150404810258172526636) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194321) (lf 1080980472492589140) (lf 16175194321) (lf 16175194321))) (node (node (lf 50031738740763) (lf 819749693805658123) (lf 8191102054232423186464) (lf 50031738740763)) (node (lf 35738356244527) (lf 1080987063388209176) (lf 35738356244527) (lf 35738356244527)) (node (lf 104576584816600607743361050) (lf 918836590779252790) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3547567) (lf 8855491124144743727206) (lf 3547567) (lf 3547567))) (node (node (lf 106113677910173) (lf 1116994971229945914) (lf 909828291610361904) (lf 106113677910173)) (node (lf 117111478853827) (lf 1116998271174115392) (lf 117111478853827) (lf 117111478853827)) (node (lf 6778806339) (lf 8043645209526441345082) (lf 6778806339) (lf 6778806339)) (node (lf 3309873) (lf 6493974564656153624584) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1368199) (lf 3342703) (lf 7674755338759085572108) (lf 1368199)) (node (lf 15906218155) (lf 1053965465221333003) (lf 15906218155) (lf 15906218155)) (node (lf 130306155323533) (lf 1116998268757737512) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315742821) (lf 8486529200181396406336) (lf 7315742821) (lf 7315742821))) (node (node (lf 3422724115) (lf 131950455947288) (lf 7674593214670058078230) (lf 3422724115)) (node (lf 1515699) (lf 1080963973643681816) (lf 1515699) (lf 1515699)) (node (lf 1794259) (lf 8265006130714777223212) (lf 1794259) (lf 1794259)) (node (lf 811059) (lf 1117018065604640868) (lf 811059) (lf 811059))) (node (node (lf 8043618171440365453450) (lf 1008900883859898412) (lf 7305793446681575456800) (lf 8043618171440365453450)) (node (lf 12819325103) (lf 125354795368488) (lf 12819325103) (lf 12819325103)) (node (lf 14832853197) (lf 8855301946572114755638) (lf 14832853197) (lf 14832853197)) (node (lf 3244303) (lf 882796794684669990) (lf 3244303) (lf 3244303))) (node (node (lf 11476983971) (lf 1116998269764829248) (lf 909831590682116158) (lf 11476983971)) (node (lf 43435608825923) (lf 136353133330552) (lf 43435608825923) (lf 43435608825923)) (node (lf 8634112179769926238370) (lf 981896881435787322) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3408193) (lf 7231889363602151653384) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 286739) (lf 3244363) (lf 7453340364479616499720) (lf 286739)) (node (lf 88859811084653856798556166) (lf 123158993625184) (lf 7453376422963449479230) (lf 88859811084653856798556166)) (node (lf 110514274869385) (lf 1117021360918298730) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911075) (lf 8634085135074296856634) (lf 16040911075) (lf 16040911075))) (node (node (lf 614411) (lf 3187075) (lf 828753600833699860) (lf 614411)) (node (lf 16040468655) (lf 1117024658043895920) (lf 16040468655) (lf 16040468655)) (node (lf 14027448523) (lf 1117009263874179112) (lf 14027448523) (lf 14027448523)) (node (lf 62129856897103) (lf 8634031099575349706824) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1243039678052057092) (lf 125354795688036) (lf 7674737329858134196246) (lf 1243039678052057092)) (node (lf 855784546461073558) (lf 112163608395800) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728663) (lf 1080976072298594348) (lf 1728663) (lf 1728663)) (node (lf 1007707) (lf 9150611997831264501844) (lf 1007707) (lf 1007707))) (node (node (lf 4228128799) (lf 981884783385329718) (lf 999900283486847014) (lf 4228128799)) (node (lf 106115221553312) (lf 112162401124406) (lf 106115221553312) (lf 106115221553312)) (node (lf 15101321375) (lf 8412670160794827784246) (lf 15101321375) (lf 15101321375)) (node (lf 3178785) (lf 5903624711100845686792) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335443) (lf 3490139) (lf 6493920523659648335884) (lf 1335443)) (node (lf 58827831877675) (lf 136353133191288) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 112162400288808) (lf 1663051) (lf 1663051)) (node (lf 16712081637) (lf 8412616123096857378880) (lf 16712081637) (lf 16712081637))) (node (node (lf 385041) (lf 123154362793995) (lf 7453340371076686266388) (lf 385041)) (node (lf 62126769446953) (lf 102258474024984) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750363153) (lf 1117024657037197352) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040911023) (lf 8855464086054305038408) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615985488019) (lf 13691314216) (lf 7305793443383040573466) (lf 100615985488019)) (node (lf 105015911211163) (lf 1008922871206674456) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711950549) (lf 9150593961442522431532) (lf 16711950549) (lf 16711950549)) (node (lf 15973728446) (lf 9150666044325327929434) (lf 15973728446) (lf 15973728446))) (node (node (lf 14966579351) (lf 954865384912748602) (lf 909828291207708714) (lf 14966579351)) (node (lf 15235375299) (lf 1053944577855930426) (lf 15235375299) (lf 15235375299)) (node (lf 15101321437) (lf 8486529194683838267446) (lf 15101321437) (lf 15101321437)) (node (lf 3195179) (lf 7010438362724686807048) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1155205) (lf 3408231) (lf 7453250294686092181516) (lf 1155205)) (node (lf 26941055131661) (lf 1008926172627337306) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 1053944574500093992) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407546245323) (lf 8855392024062220468288) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 2214731789) (lf 105557411430411) (lf 6125039690877872898070) (lf 2214731789)) (node (lf 131954281685164) (lf 1053936877918584856) (lf 131954281685164) (lf 131954281685164)) (node (lf 1080978823360118984) (lf 7822257251347178405932) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16175177905) (lf 1035947774753685594) (lf 16175177905) (lf 16175177905))) (node (node (lf 85232590957989897410068490) (lf 864785695515344940) (lf 7305703374689027883040) (lf 85232590957989897410068490)) (node (lf 11732417495893935505438) (lf 1080989262411497496) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122610245001371) (lf 8486340043499488362550) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227913) (lf 666607519493423112) (lf 3227913) (lf 3227913))) (node (node (lf 105563922088092) (lf 954868683179196480) (lf 7305793455477668479024) (lf 105563922088092)) (node (lf 125907840344261) (lf 1008916278163537992) (lf 125907840344261) (lf 125907840344261)) (node (lf 6913024035) (lf 8633941019886220738618) (lf 6913024035) (lf 6913024035)) (node (lf 3522871) (lf 7305631303900850290696) (lf 3522871) (lf 3522871)))) (node (node (node (lf 40133852209157) (lf 3457393) (lf 6493929535256949604372) (lf 40133852209157)) (node (lf 15906218125) (lf 1035953267681312868) (lf 15906218125) (lf 15906218125)) (node (lf 8117504253868195217548) (lf 1008916274136809512) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315693613) (lf 8634112159970596012096) (lf 7315693613) (lf 7315693613))) (node (node (lf 10134659219) (lf 100066028216374) (lf 7231916392896497319958) (lf 10134659219)) (node (lf 12349489300) (lf 112162668757016) (lf 12349489300) (lf 12349489300)) (node (lf 14698569875) (lf 8855301941074556616748) (lf 14698569875) (lf 14698569875)) (node (lf 1859763) (lf 1080992567120494698) (lf 1859763) (lf 1859763))) (node (node (lf 121506840682651) (lf 1053936877918584839) (lf 7674737335355692335136) (lf 121506840682651)) (node (lf 7084410014100092207262) (lf 819749700650844204) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101304989) (lf 8043681236124437119030) (lf 15101304989) (lf 15101304989)) (node (lf 3178773) (lf 111063023394890) (lf 3178773) (lf 3178773))) (node (node (lf 15235113123) (lf 954873081494143048) (lf 936856486981271620) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 1053958871507091540) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1603345245797105732) (lf 1053954475473846330) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3522881) (lf 828759097586614280) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 8191237149027105013768) (lf 1106053)) (node (lf 819750800901554310) (lf 125358016593931) (lf 8781560010671462629438) (lf 819750800901554310)) (node (lf 1646791) (lf 864785690750451752) (lf 1646791) (lf 1646791)) (node (lf 16040911015) (lf 8855464078357723643962) (lf 16040911015) (lf 16040911015))) (node (node (lf 1663115) (lf 3416479) (lf 7674593213570546450452) (lf 1663115)) (node (lf 12819226791) (lf 100066027552792) (lf 12819226791) (lf 12819226791)) (node (lf 13893198023) (lf 1080983764853276712) (lf 13893198023) (lf 13893198023)) (node (lf 13503521126143398363182) (lf 8412697192288196706376) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10537312389) (lf 128653330538602) (lf 8781559988681230073878) (lf 10537312389)) (node (lf 16711688377) (lf 1035937872303685656) (lf 16711688377) (lf 16711688377)) (node (lf 14967005383) (lf 8412670155297269645356) (lf 14967005383) (lf 14967005383)) (node (lf 1007677) (lf 9150666041026793046100) (lf 1007677) (lf 1007677))) (node (node (lf 6375596059) (lf 1026920779659116598) (lf 7674728331454972461094) (lf 6375596059)) (node (lf 6644342851) (lf 1026920781068402742) (lf 6644342851) (lf 6644342851)) (node (lf 1827035) (lf 9150539923744552026166) (lf 1827035) (lf 1827035)) (node (lf 3162407) (lf 7010429355525432049672) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3375457) (lf 7674512144379207122956) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 1008922873824018516) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120410416455883) (lf 1035927976698888232) (lf 120410416455883) (lf 120410416455883)) (node (lf 136355549855972) (lf 954875284074168384) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 81605370723245044590002182) (lf 2684551175) (lf 8191237155624174780436) (lf 81605370723245044590002182)) (node (lf 91882494582086001678942224) (lf 123151745089560) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12396716473473078771728) (lf 918834391084875820) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1657386792662171728) (lf 8855491107652069310536) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 18143619768341) (lf 123154631229480) (lf 7674755346455666966554) (lf 18143619768341)) (node (lf 104466155389082) (lf 1080980466318344216) (lf 104466155389082) (lf 104466155389082)) (node (lf 1794139) (lf 8634112148975479734316) (lf 1794139) (lf 1794139)) (node (lf 3252619) (lf 9150621011627589025888) (lf 3252619) (lf 3252619))) (node (node (lf 53330676293663) (lf 1026922978682372154) (lf 7453367404769078444074) (lf 53330676293663)) (node (lf 55531042021443) (lf 112163072213056) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101305041) (lf 8634112154473037873206) (lf 15101305041) (lf 15101305041)) (node (lf 3326251) (lf 7674521149379438624776) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1613957) (lf 3391851) (lf 891813890684928012) (lf 1613957)) (node (lf 11068532865974057410602) (lf 1117012563415990362) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 130305886871749) (lf 112163071459368) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407411765419) (lf 8634058116775067467840) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288473609) (lf 116557292929048) (lf 7305631311597431685142) (lf 3288473609)) (node (lf 1532083) (lf 900819985864507416) (lf 1532083) (lf 1532083)) (node (lf 1728595) (lf 8486340038001930223660) (lf 1728595) (lf 1728595)) (node (lf 1007735) (lf 1026943874033811552) (lf 1007735) (lf 1007735))) (node (node (lf 102814874558611) (lf 112161729118215) (lf 882806692772347936) (lf 102814874558611)) (node (lf 12953575611) (lf 94568469332008) (lf 12953575611) (lf 12953575611)) (node (lf 990912328639266970) (lf 7379562420672666271798) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178765) (lf 909804098797781004) (lf 3178765) (lf 3178765))) (node (node (lf 123158188531868) (lf 1026926277217255488) (lf 8781532981377116962864) (lf 123158188531868)) (node (lf 125908377247941) (lf 1080973872201597000) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772459235) (lf 7822320309438543102010) (lf 15772459235) (lf 15772459235)) (node (lf 3473723) (lf 828753600028393480) (lf 3473723) (lf 3473723)))) (node (node (node (lf 40134926082057) (lf 3391859) (lf 7453160227091591118868) (lf 40134926082057)) (node (lf 3288719399) (lf 1080989264223535204) (lf 3288719399) (lf 3288719399)) (node (lf 8707854109071898083468) (lf 119860458373160) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726061) (lf 9150666030031676768320) (lf 15906726061) (lf 15906726061))) (node (node (lf 10403111059) (lf 105563586355264) (lf 8781442895090918227990) (lf 10403111059)) (node (lf 65424633159703) (lf 1035930175722176536) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262509879364) (lf 8043681230626878980140) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 958565) (lf 8412697198885266473044) (lf 958565) (lf 958565))) (node (node (lf 88521223348365) (lf 1080958477629521964) (lf 8781559994178788212768) (lf 88521223348365)) (node (lf 1441187619047702576) (lf 112161730035756) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8265136760400524181660) (lf 8855337975369133785142) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3162391) (lf 936856482484977732) (lf 3162391) (lf 3162391))) (node (node (lf 1876141) (lf 1026930675263766600) (lf 936857586492899398) (lf 1876141)) (node (lf 15503794375) (lf 1053962170041974874) (lf 15503794375) (lf 15503794375)) (node (lf 1876195) (lf 8265096210403906191418) (lf 1876195) (lf 1876195)) (node (lf 3227973) (lf 7674638242969750470664) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 891813890416492552) (lf 155653)) (node (lf 30239724216359) (lf 1080973871060746312) (lf 1071967774337515594) (lf 30239724216359)) (node (lf 40136939708425) (lf 1080987066341130336) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 8265123232001670463546) (lf 1892455) (lf 1892455))) (node (node (lf 9195012228) (lf 3375481) (lf 7453178241490100633620) (lf 9195012228)) (node (lf 7449468971) (lf 1080990363735162982) (lf 7449468971) (lf 7449468971)) (node (lf 7449747535) (lf 131955086458920) (lf 7449747535) (lf 7449747535)) (node (lf 15906676909) (lf 1035940077903855688) (lf 15906676909) (lf 15906676909))) (node (node (lf 7748434236364146507923) (lf 13691486347) (lf 1071957876451164182) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 112163071459352) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916693) (lf 9150485875051465343020) (lf 14295916693) (lf 14295916693)) (node (lf 2039929) (lf 8486511196778003169364) (lf 2039929) (lf 2039929))) (node (node (lf 990879889489084564) (lf 864791193073483830) (lf 7453277330577507614758) (lf 990879889489084564)) (node (lf 106115691389105) (lf 1035922482765021228) (lf 106115691389105) (lf 106115691389105)) (node (lf 1576312652513787934) (lf 1026932877441138742) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3326231) (lf 828739306377019400) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1138823) (lf 3473749) (lf 8781541966586139164680) (lf 1138823)) (node (lf 26940786663433) (lf 128656551764074) (lf 8191264204709729747014) (lf 26940786663433)) (node (lf 1646789) (lf 1008900880973791272) (lf 1646789) (lf 1646789)) (node (lf 1071983720075411622) (lf 8855491099955487916090) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1206988890464952330) (lf 3383707) (lf 7453277320681902964756) (lf 1206988890464952330)) (node (lf 62125695688745) (lf 116558702215192) (lf 62125695688745) (lf 62125695688745)) (node (lf 16040845519) (lf 1053967664244621352) (lf 16040845519) (lf 16040845519)) (node (lf 16175194343) (lf 8412724213885960978504) (lf 16175194343) (lf 16175194343))) (node (node (lf 1237015) (lf 136349911933048) (lf 7453232287984164061210) (lf 1237015)) (node (lf 32439015923739) (lf 119860458373144) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843413) (lf 8412697176895033917484) (lf 1843413) (lf 1843413)) (node (lf 1941725) (lf 8486529214475047567450) (lf 1941725) (lf 1941725))) (node (node (lf 10805829783) (lf 1080963975456096310) (lf 8191264187117543702566) (lf 10805829783)) (node (lf 13624713411) (lf 900822190525055034) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 8855419040162426601526) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 8191020976244990836744) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630618117) (lf 3375461) (lf 828747003226963980) (lf 4630618117)) (node (lf 6862972516324592599178) (lf 1053958870097805396) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410416439491) (lf 900822184887795752) (lf 120410416439491) (lf 120410416439491)) (node (lf 1925227) (lf 1080976073640771648) (lf 1925227) (lf 1925227))) (node (node (lf 1433735) (lf 100059182202887) (lf 8781541973183208931348) (lf 1433735)) (node (lf 132504104607919) (lf 819749693805658136) (lf 132504104607919) (lf 132504104607919)) (node (lf 132505178595529) (lf 8486322023603420708908) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194349) (lf 1026937276964044884) (lf 16175194349) (lf 16175194349))) (node (node (lf 1261025489527685128) (lf 131950724382760) (lf 7305658338692754096160) (lf 1261025489527685128)) (node (lf 1423172670715281452) (lf 1026943867054456856) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 50033349713947) (lf 9150666019036560490540) (lf 50033349713947) (lf 50033349713947)) (node (lf 3449251) (lf 8855491123045232099428) (lf 3449251) (lf 3449251))) (node (node (lf 10625756950164884619280) (lf 1053944576715079738) (lf 855785096081817648) (lf 10625756950164884619280)) (node (lf 97926681115941660810297348) (lf 1035933477881299008) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859683) (lf 7379562422871689527354) (lf 1859683) (lf 1859683)) (node (lf 3522861) (lf 7305604282303086018568) (lf 3522861) (lf 3522861)))) (node (node (node (lf 581639) (lf 3244399) (lf 7453367388276404027404) (lf 581639)) (node (lf 97318390292621) (lf 1035951068658057312) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 1035933474257109032) (lf 130306155323589) (lf 130306155323589)) (node (lf 1071985919098699946) (lf 8634085138372831739968) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1204243) (lf 126452897726488) (lf 7231871356900223533078) (lf 1204243)) (node (lf 12282388627) (lf 1026920777309929496) (lf 12282388627) (lf 12282388627)) (node (lf 14698586323) (lf 918839888643096620) (lf 14698586323) (lf 14698586323)) (node (lf 1007699) (lf 1035953272311824484) (lf 1007699) (lf 1007699))) (node (node (lf 6862900449933387776138) (lf 954857688331354156) (lf 1071957877122252832) (lf 6862900449933387776138)) (node (lf 105015911309487) (lf 116558702215208) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510321749) (lf 8412580088802280210486) (lf 6510321749) (lf 6510321749)) (node (lf 3326221) (lf 101165405528090) (lf 3326221) (lf 3326221))) (node (node (lf 1400995) (lf 1053947875249963072) (lf 8191264192615101841456) (lf 1400995)) (node (lf 8412670170696942895236) (lf 125358017052772) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007331) (lf 8855337977568157040698) (lf 15504007331) (lf 15504007331)) (node (lf 3309887) (lf 8191102041038283653128) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 155659) (lf 3457353) (lf 1071957875511640072) (lf 155659)) (node (lf 56628003266595) (lf 116561923891284) (lf 7453367415764194721854) (lf 56628003266595)) (node (lf 114912455614661) (lf 1117018062383415396) (lf 114912455614661) (lf 114912455614661)) (node (lf 13208400242012121219110) (lf 9150566947541339553850) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 106507) (lf 3473785) (lf 7305631310497920057364) (lf 106507)) (node (lf 11879702699) (lf 1080992562758418538) (lf 11879702699) (lf 11879702699)) (node (lf 6375989319) (lf 1026937269984591912) (lf 6375989319) (lf 6375989319)) (node (lf 62129856929895) (lf 8043735289215570313288) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1243006692703223812) (lf 119857237549146) (lf 7674728322658879438870) (lf 1243006692703223812)) (node (lf 855785096552530070) (lf 1053947873035026456) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 990909030104334484) (lf 1026932876770050092) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 25233924212) (lf 8486529211176512684116) (lf 25233924212) (lf 25233924212))) (node (node (lf 1302559) (lf 112162400985142) (lf 891813892429758502) (lf 1302559)) (node (lf 106115624272048) (lf 837769596718497846) (lf 106115624272048) (lf 106115624272048)) (node (lf 123710025195679) (lf 1117004869988712502) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244315) (lf 7674476113383164837896) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1204363) (lf 3391835) (lf 8191291192222633558024) (lf 1204363)) (node (lf 1400875) (lf 131955086458891) (lf 1400875) (lf 1400875)) (node (lf 14027399305) (lf 1080958476085461032) (lf 14027399305) (lf 14027399305)) (node (lf 16712081639) (lf 7822320312737077985344) (lf 16712081639) (lf 16712081639))) (node (node (lf 918820095354028164) (lf 100064618266635) (lf 909828289731313684) (lf 918820095354028164)) (node (lf 62125695672361) (lf 131951865233432) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843434569) (lf 1117019159478976552) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040943823) (lf 9150593976835685220424) (lf 16040943823) (lf 16040943823))) (node (node (lf 10256524826167014998022) (lf 105562176487464) (lf 909828290133966874) (lf 10256524826167014998022)) (node (lf 94905178115550791936065562) (lf 128656551526424) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 2040033) (lf 8412724198492798189612) (lf 2040033) (lf 2040033)) (node (lf 1949886) (lf 8855473103149164445786) (lf 1949886) (lf 1949886))) (node (node (lf 12819095707) (lf 112162669387834) (lf 8781442906086034505770) (lf 12819095707)) (node (lf 14161600707) (lf 1008908581582143546) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457348640) (lf 8634085132875273601078) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3457321) (lf 6124994647185017716744) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1122437) (lf 3506533) (lf 828753600296828940) (lf 1122437)) (node (lf 8633913991695749628042) (lf 1117009264881107028) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058124478226456714) (lf 1008908577555300392) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 109412288176133265261609034) (lf 8412670166292385923136) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1695919) (lf 102263909990424) (lf 828747003898052630) (lf 1695919)) (node (lf 131953275027628) (lf 112161729118232) (lf 131953275027628) (lf 131953275027628)) (node (lf 132506252353741) (lf 7084387488397454164012) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194289) (lf 1117009269511618644) (lf 16175194289) (lf 16175194289))) (node (node (lf 10404224882845061103626) (lf 819749699509993516) (lf 7453250305681208459296) (lf 10404224882845061103626)) (node (lf 35738356211759) (lf 1117015860944044056) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610379350219) (lf 7822257256844736544822) (lf 122610379350219) (lf 122610379350219)) (node (lf 3383707) (lf 9150639029324633423974) (lf 3383707) (lf 3383707))) (node (node (lf 123705863954589) (lf 1116994971498381370) (lf 936849889374634032) (lf 123705863954589)) (node (lf 117111747289283) (lf 112163609083976) (lf 117111747289283) (lf 117111747289283)) (node (lf 6778806307) (lf 8265006138411358617658) (lf 6778806307) (lf 6778806307)) (node (lf 3359031) (lf 828750301493461000) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1630343) (lf 3375473) (lf 8191264172823892541452) (lf 1630343)) (node (lf 11879686285) (lf 1080987064931844192) (lf 11879686285) (lf 11879686285)) (node (lf 121509793800333) (lf 112163608395816) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315742765) (lf 8634103152771341254720) (lf 7315742765) (lf 7315742765))) (node (node (lf 1812127763) (lf 136348502523928) (lf 6494019608349008805910) (lf 1812127763)) (node (lf 12416606357) (lf 1116992771199516696) (lf 12416606357) (lf 12416606357)) (node (lf 1728707) (lf 8412580083304722071596) (lf 1728707) (lf 1728707)) (node (lf 679987) (lf 1053968770332967014) (lf 679987) (lf 679987))) (node (node (lf 8043618172539877081226) (lf 1026915279751708683) (lf 7674728328156437577760) (lf 8043618172539877081226)) (node (lf 12819325087) (lf 128653330300968) (lf 12819325087) (lf 12819325087)) (node (lf 14832853149) (lf 9150449851752004452406) (lf 14832853149) (lf 14832853149)) (node (lf 3260687) (lf 101166479269930) (lf 3260687) (lf 3260687))) (node (node (lf 12013854883) (lf 112163608911944) (lf 936853188446388286) (lf 12013854883)) (node (lf 56629748359235) (lf 981901277469032532) (lf 56629748359235) (lf 56629748359235)) (node (lf 1876069) (lf 1008918479200059450) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 7305676339897124077576) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548883) (lf 3293515) (lf 7305793433487435923464) (lf 548883)) (node (lf 88859811120685952419553286) (lf 123158993657952) (lf 7674737351848366751806) (lf 88859811120685952419553286)) (node (lf 14027399367) (lf 1117024659453182064) (lf 14027399367) (lf 14027399367)) (node (lf 15504007367) (lf 8855446063959214129210) (lf 15504007367) (lf 15504007367))) (node (node (lf 1155211) (lf 3219847) (lf 7231871355800711905300) (lf 1155211)) (node (lf 11745452199) (lf 1117024658312331376) (lf 11745452199) (lf 11745452199)) (node (lf 14027448519) (lf 1008926169741606952) (lf 14027448519) (lf 14027448519)) (node (lf 61030076833839) (lf 8855392028460266979400) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1243039678253408260) (lf 126454307283046) (lf 8191246163922941165590) (lf 1243039678253408260)) (node (lf 12953526455) (lf 954873077803057176) (lf 12953526455) (lf 12953526455)) (node (lf 1827015) (lf 1117004869317623852) (lf 1827015) (lf 1827015)) (node (lf 1007675) (lf 8855473099850629562452) (lf 1007675) (lf 1007675))) (node (node (lf 6375612447) (lf 981884783653765174) (lf 1071957877524906022) (lf 6375612447)) (node (lf 1597507) (lf 954863187030343734) (lf 1597507) (lf 1597507)) (node (lf 15101321423) (lf 8486457137089800208438) (lf 15101321423) (lf 15101321423)) (node (lf 3211553) (lf 6124985639985762959368) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597587) (lf 3277151) (lf 7231790286609372577804) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 981901276059746388) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175256455500754599946) (lf 954863182198259752) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175112393) (lf 8633977051981774651456) (lf 16175112393) (lf 16175112393))) (node (node (lf 647185) (lf 136348502523915) (lf 7305793440084505690132) (lf 647185)) (node (lf 62125695639569) (lf 105557411561496) (lf 62125695639569) (lf 62125695639569)) (node (lf 62127843385361) (lf 6863008545114027376684) (lf 62127843385361) (lf 62127843385361)) (node (lf 8855513644349823500462) (lf 9150611991234194735176) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12282159251) (lf 116557292929064) (lf 7453367395972985421850) (lf 12282159251)) (node (lf 102816351084699) (lf 1026937269984591896) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711852233) (lf 8634103141776224976940) (lf 16711852233) (lf 16711852233)) (node (lf 3162371) (lf 8634103170363527299168) (lf 3162371) (lf 3162371))) (node (node (lf 14966841503) (lf 981886982677020730) (lf 936849888971980842) (lf 14966841503)) (node (lf 8338874188302428700867) (lf 1080966175620202554) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321425) (lf 8634103147273783115830) (lf 15101321425) (lf 15101321425)) (node (lf 3244331) (lf 7231799291609604079624) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221601413) (lf 3424615) (lf 828759097855049740) (lf 13221601413)) (node (lf 59926672416811) (lf 1053962168901124186) (lf 59926672416811) (lf 59926672416811)) (node (lf 121510062301387) (lf 1080966172666970152) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407546245291) (lf 9150539929242110165056) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 3288473613) (lf 109960223064088) (lf 6493974572352735019030) (lf 3288473613)) (node (lf 1466419) (lf 1080958476085461016) (lf 1466419) (lf 1466419)) (node (lf 1080987069898670284) (lf 8043618180232095678508) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507057660081) (lf 1053962173263200346) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 87421711769747) (lf 864785690750451723) (lf 7453277327278972731424) (lf 87421711769747)) (node (lf 11732417495893667069982) (lf 1080992560946429976) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 999920078253867210) (lf 8633913996089433210934) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260681) (lf 666607519896076296) (lf 3260681) (lf 3260681))) (node (node (lf 123156108132508) (lf 981890280943468608) (lf 7453367408067613327408) (lf 123156108132508)) (node (lf 112713432342661) (lf 1026930676673052744) (lf 112713432342661) (lf 112713432342661)) (node (lf 7181459523) (lf 8855301948771138011194) (lf 7181459523) (lf 7181459523)) (node (lf 3359035) (lf 7453205256490795139080) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40134925950981) (lf 3482023) (lf 828744804740546580) (lf 40134925950981)) (node (lf 1062946280693907596) (lf 1035953265466703883) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707800064226900869260) (lf 1053952271081603112) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177963) (lf 9150620994035402981440) (lf 16175177963) (lf 16175177963))) (node (node (lf 10403094675) (lf 100066028249142) (lf 7305703369191469744150) (lf 10403094675)) (node (lf 1499191) (lf 981886979388424216) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 9150449846254446313516) (lf 1744981) (lf 1744981)) (node (lf 1728691) (lf 1117021364139524202) (lf 1728691) (lf 1728691))) (node (node (lf 86322065875085) (lf 1053936879865249836) (lf 8191246169420499304480) (lf 86322065875085)) (node (lf 1581121) (lf 837764099160358956) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 8265042165009354391606) (lf 14832804045) (lf 14832804045)) (node (lf 3195157) (lf 111063023444042) (lf 3195157) (lf 3195157))) (node (node (lf 1417379) (lf 981894678989979720) (lf 999906881764573252) (lf 1417379)) (node (lf 12027736546106405347334) (lf 1080980469271363668) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1603345246266892356) (lf 1080976073238118458) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3547567) (lf 7231916385199915925512) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 8781532959386884407304) (lf 1138821)) (node (lf 1035923583015338118) (lf 125358016913508) (lf 7674755369545411149892) (lf 1035923583015338118)) (node (lf 13490512009) (lf 900814488306286632) (lf 13490512009) (lf 13490512009)) (node (lf 15503777959) (lf 9150611983537613340730) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 3441021) (lf 7231889370199221420052) (lf 1155085)) (node (lf 16040452263) (lf 102265050841112) (lf 16040452263) (lf 16040452263)) (node (lf 14966972619) (lf 1026943867054456872) (lf 14966972619) (lf 14966972619)) (node (lf 13503516619794991923246) (lf 8486484168583169130568) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117108525670533) (lf 128653330571370) (lf 8191291199919214952470) (lf 117108525670533)) (node (lf 136352328261814) (lf 1053952271081603096) (lf 136352328261814) (lf 136352328261814)) (node (lf 14967005335) (lf 8634031084182186917932) (lf 14967005335) (lf 14967005335)) (node (lf 893021) (lf 8412724223781565628506) (lf 893021) (lf 893021))) (node (node (lf 4228112407) (lf 1026920779927552054) (lf 8191237165519779430438) (lf 4228112407)) (node (lf 5033746499) (lf 1053942378832674870) (lf 5033746499) (lf 5033746499)) (node (lf 14967070879) (lf 8265123229802647207990) (lf 14967070879) (lf 14967070879)) (node (lf 3211559) (lf 7231790284410349322248) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 3408225) (lf 828744804203675660) (lf 872488965)) (node (lf 102816082665643) (lf 1008922871206674443) (lf 102816082665643) (lf 102816082665643)) (node (lf 129206509478091) (lf 1053942375476805672) (lf 129206509478091) (lf 129206509478091)) (node (lf 131956832239816) (lf 981896881838440512) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 1302667) (lf 9060024344) (lf 8781532965983954173972) (lf 1302667)) (node (lf 91882494649641645491191824) (lf 125351036780568) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 101553901350691461298454544) (lf 7822239236948668891180) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1657386792662171696) (lf 9150639012831959007304) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 13745439023113) (lf 125353386082344) (lf 8191264180520473935898) (lf 13745439023113)) (node (lf 102816283967642) (lf 1117009263874179096) (lf 102816283967642) (lf 102816283967642)) (node (lf 51133398278219) (lf 8855473077860397006892) (lf 51133398278219) (lf 51133398278219)) (node (lf 3260675) (lf 8855491120846208843872) (lf 3260675) (lf 3260675))) (node (node (lf 35736342700049) (lf 1026922978950807610) (lf 7453376411968333201450) (lf 35736342700049)) (node (lf 55531042054213) (lf 954868684588482624) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101304993) (lf 8855473083357955145782) (lf 15101304993) (lf 15101304993)) (node (lf 3375405) (lf 8191029983444245594120) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1105927) (lf 3441003) (lf 909828289194442764) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 1117012563684425818) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 112713566560397) (lf 954868679756480552) (lf 112713566560397) (lf 112713566560397)) (node (lf 1071986469458690250) (lf 8855419045659984740416) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 5435957257) (lf 119855827861528) (lf 7453205264187376533526) (lf 5435957257)) (node (lf 1466531) (lf 112162400288792) (lf 1466531) (lf 1466531)) (node (lf 6107603027) (lf 8633913990591875072044) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 1035951073288568928) (lf 974947) (lf 974947))) (node (node (lf 120407060603027) (lf 112161729863724) (lf 891813892027105312) (lf 120407060603027)) (node (lf 106115691372703) (lf 100066027552808) (lf 106115691372703) (lf 106115691372703)) (node (lf 999919527894007962) (lf 918839889314185270) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195149) (lf 936830094205911060) (lf 3195149) (lf 3195149))) (node (node (lf 1335331) (lf 1026926277485690944) (lf 7453376415266868084784) (lf 1335331)) (node (lf 117111747289221) (lf 1117002669220626504) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789635) (lf 8043681238323460374586) (lf 15369789635) (lf 15369789635)) (node (lf 3522875) (lf 7231871349203642138632) (lf 3522875) (lf 3522875)))) (node (node (node (lf 79790579942186610048679940) (lf 3424627) (lf 7674521155976508391444) (lf 79790579942186610048679940)) (node (lf 4228259887) (lf 1117018061242564708) (lf 4228259887) (lf 4228259887)) (node (lf 1695823) (lf 123158993305640) (lf 1695823) (lf 1695823)) (node (lf 16175177957) (lf 954875284611039304) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013723795) (lf 105563586388032) (lf 882806692101259286) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 1053944574500093976) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12544308438262509879316) (lf 8265042159511796252716) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 958549) (lf 8634058127770183745620) (lf 958549) (lf 958549))) (node (node (lf 121506840682645) (lf 1080958477897957420) (lf 6494019617145101828134) (lf 121506840682645)) (node (lf 1441187619047702560) (lf 954857689472204844) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1826911) (lf 9150485880549023481910) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 936856482887630916) (lf 3211543) (lf 3211543))) (node (node (lf 1876101) (lf 1026930675532202056) (lf 999907981276201030) (lf 1876101)) (node (lf 15503777987) (lf 1080983767806247002) (lf 15503777987) (lf 15503777987)) (node (lf 15369789637) (lf 8412670162993851039802) (lf 15369789637) (lf 15369789637)) (node (lf 3342661) (lf 8191147077034557440008) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 909828288926007304) (lf 286725)) (node (lf 56628003282983) (lf 1117002667811340360) (lf 999913478834339920) (lf 56628003282983)) (node (lf 44535120453641) (lf 1117015863360159840) (lf 44535120453641) (lf 44535120453641)) (node (lf 56631493189671) (lf 8412697184591615311930) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 109960357789828) (lf 3408249) (lf 6493974571253223391252) (lf 109960357789828)) (node (lf 4228243495) (lf 1117019160485757030) (lf 4228243495) (lf 4228243495)) (node (lf 5302214727) (lf 136353133035560) (lf 5302214727) (lf 5302214727)) (node (lf 15906480301) (lf 1053954476413370440) (lf 15906480301) (lf 15906480301))) (node (node (lf 1220629) (lf 116558702633044) (lf 7453340372176197894166) (lf 1220629)) (node (lf 105015642841255) (lf 954868679756480536) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832804037) (lf 954875282731991084) (lf 14832804037) (lf 14832804037)) (node (lf 206716307161204) (lf 8634085149367948017748) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 990879889489084556) (lf 900819985864507399) (lf 8781442903887011250214) (lf 990879889489084556)) (node (lf 106115691389089) (lf 1053936881274535980) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101321435) (lf 1035940076695896118) (lf 15101321435) (lf 15101321435)) (node (lf 3490073) (lf 7231754255613330292744) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1204359) (lf 3490133) (lf 7674755336560062316552) (lf 1204359)) (node (lf 162730942472230) (lf 128656551526411) (lf 8191291228506517274698) (lf 162730942472230)) (node (lf 13490495625) (lf 1026915279751708712) (lf 13490495625) (lf 13490495625)) (node (lf 16175128805) (lf 9150639005135377612858) (lf 16175128805) (lf 16175128805))) (node (node (lf 112710479093893) (lf 9059893259) (lf 7674638249566820237332) (lf 112710479093893)) (node (lf 62126769446959) (lf 123155772080152) (lf 62126769446959) (lf 62126769446959)) (node (lf 8781650092566125297862) (lf 1080989262411497512) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194319) (lf 8486511190180933402696) (lf 16175194319) (lf 16175194319))) (node (node (lf 30238247673875) (lf 136349911965816) (lf 828755800259641370) (lf 30238247673875)) (node (lf 94905178124558541550665770) (lf 123158993305624) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1745097) (lf 8634058105779951190060) (lf 1745097) (lf 1745097)) (node (lf 1933532) (lf 8634103167064992415834) (lf 1933532) (lf 1933532))) (node (node (lf 12819112095) (lf 1116992772206690358) (lf 8781559997477323096102) (lf 12819112095)) (node (lf 14161584323) (lf 112162669559866) (lf 14161584323) (lf 14161584323)) (node (lf 53332689952801) (lf 9150566945342316298294) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375401) (lf 8781316786604770230280) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4630683653) (lf 3391845) (lf 7453178237092054122508) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 1053958870366240852) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314768067) (lf 112162668757032) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030211084363) (lf 1117004870659801152) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1695879) (lf 100064618266648) (lf 7674755343157132083220) (lf 1695879)) (node (lf 132504104607917) (lf 837764092583575576) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353743) (lf 8633895976193365557292) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107217) (lf 1035944476218802260) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1261025489527668744) (lf 136348502523944) (lf 7453232291282698944544) (lf 1261025489527668744)) (node (lf 1564735) (lf 1035951066443415576) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357961290) (lf 7084387493895012302902) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3482023) (lf 9150639028225121796196) (lf 3482023) (lf 3482023))) (node (node (lf 10625756967207516225552) (lf 1080966174210916410) (lf 882806693846089776) (lf 10625756967207516225552)) (node (lf 11953940565910847266820) (lf 1053947876390813760) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 6913040483) (lf 918839889582620730) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 7453178234893030866952) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122439) (lf 3285391) (lf 7674728317161321299980) (lf 1122439)) (node (lf 130304007577771) (lf 1053965465221332999) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724033677) (lf 1053947873035026472) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 8855446067257749012544) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 128651921014808) (lf 7305658333195195957270) (lf 1543675923)) (node (lf 12550824099) (lf 1035927976698888216) (lf 12550824099) (lf 12550824099)) (node (lf 14295916739) (lf 7822284272944942678060) (lf 14295916739) (lf 14295916739)) (node (lf 1007667) (lf 1053967670821339236) (lf 1007667) (lf 1007667))) (node (node (lf 8043492070650799079562) (lf 981879286095626284) (lf 7305766425083811184672) (lf 8043492070650799079562)) (node (lf 105015911309471) (lf 119857237147688) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305051) (lf 8486367065097252634678) (lf 15101305051) (lf 15101305051)) (node (lf 3162383) (lf 792721503602212896) (lf 3162383) (lf 3162383))) (node (node (lf 1466531) (lf 1080969472745799744) (lf 8781560002974881234992) (lf 1466531)) (node (lf 8412670172895966150788) (lf 128656551936106) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442819) (lf 9150485882748046737466) (lf 15772442819) (lf 15772442819)) (node (lf 3350935) (lf 6494019600652427411464) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286731) (lf 3162443) (lf 7231979435594699227144) (lf 286731)) (node (lf 56628540137507) (lf 119860458741850) (lf 7674728344649111994430) (lf 56628540137507)) (node (lf 13490512069) (lf 1117019161895043174) (lf 13490512069) (lf 13490512069)) (node (lf 13208400238163494748198) (lf 8412724206189379584058) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 221195) (lf 3506553) (lf 7453205263087864905748) (lf 221195)) (node (lf 11879702695) (lf 1117021359509012586) (lf 11879702695) (lf 11879702695)) (node (lf 7449731143) (lf 1053958868151468072) (lf 7449731143) (lf 7449731143)) (node (lf 62129856929871) (lf 8265096218100487585864) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10182981044251920580612) (lf 123155772399712) (lf 8191237156723686408214) (lf 10182981044251920580612)) (node (lf 828762948696850582) (lf 1080969471201902616) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1827027) (lf 1035940076024807468) (lf 1827027) (lf 1827027)) (node (lf 2039993) (lf 8634103163766457532500) (lf 2039993) (lf 2039993))) (node (node (lf 2214846491) (lf 954863185621057590) (lf 909828290939273254) (lf 2214846491)) (node (lf 106115624272032) (lf 864791194482769974) (lf 106115624272032) (lf 106115624272032)) (node (lf 15101321423) (lf 8043735279319965663286) (lf 15101321423) (lf 15101321423)) (node (lf 3277083) (lf 8190984947447971807240) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335435) (lf 3440987) (lf 5903624713299868942348) (lf 1335435)) (node (lf 32438747504683) (lf 131955086680176) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027399305) (lf 1116987273641295912) (lf 14027399305) (lf 14027399305)) (node (lf 16175128777) (lf 8043681241621995257920) (lf 16175128777) (lf 16175128777))) (node (node (lf 918828891447050372) (lf 109960223064075) (lf 936849887495585812) (lf 918828891447050372)) (node (lf 62126769446957) (lf 94560953106456) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192783) (lf 1080992560946429992) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943791) (lf 8486529204579442917448) (lf 16040943791) (lf 16040943791))) (node (node (lf 10256632915856673923078) (lf 105562444922920) (lf 936849887898239002) (lf 10256632915856673923078)) (node (lf 105015911276715) (lf 131955086458904) (lf 105015911276715) (lf 105015911276715)) (node (lf 2040009) (lf 8634085127377715462188) (lf 2040009) (lf 2040009)) (node (lf 1818814) (lf 8855491117547673960538) (lf 1818814) (lf 1818814))) (node (node (lf 14966579355) (lf 112162669420602) (lf 882806693443436586) (lf 14966579355)) (node (lf 15235342531) (lf 1026922980091658298) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401457250336) (lf 8855446061760190873654) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522857) (lf 6493929528659879837704) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13221568645) (lf 3539301) (lf 7305658327697637818380) (lf 13221568645)) (node (lf 1417261) (lf 1117009265149542484) (lf 1417261) (lf 1417261)) (node (lf 8634058123378647646346) (lf 1026922976333217832) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 109412288176133265261609002) (lf 8486457142587358347328) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 927837191354269830) (lf 105557411430407) (lf 7231817313704694988822) (lf 927837191354269830)) (node (lf 1080969475564880044) (lf 1008900880973791256) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 132506252353737) (lf 7379535393577343860780) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507191877809) (lf 1008926176989413466) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10404368998033136959498) (lf 837764098019508268) (lf 828759099197227040) (lf 10404368998033136959498)) (node (lf 35738356211743) (lf 1035953265466703896) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610245066955) (lf 8264979114614571089974) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178761) (lf 9150666050922397696102) (lf 3178761) (lf 3178761))) (node (node (lf 123708011454623) (lf 900825487650652224) (lf 999900284157935664) (lf 123708011454623)) (node (lf 125907840311491) (lf 954873082634993736) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181492323) (lf 8412580091001303466042) (lf 7181492323) (lf 7181492323)) (node (lf 3408183) (lf 7010483398720960593928) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122313) (lf 3408241) (lf 8781559983183671934988) (lf 1122313)) (node (lf 15906250925) (lf 1117015861950873696) (lf 15906250925) (lf 15906250925)) (node (lf 130305886822541) (lf 954873077803057192) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194661) (lf 8855464081656258527296) (lf 7584194661) (lf 7584194661))) (node (node (lf 3422740499) (lf 10470088744) (lf 7453250300183650320406) (lf 3422740499)) (node (lf 1466517) (lf 864793387331960856) (lf 1466517) (lf 1466517)) (node (lf 1728659) (lf 8486367059599694495788) (lf 1728659) (lf 1728659)) (node (lf 111830139851395718072385586) (lf 1080990368097239142) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88521223397525) (lf 1035922481355735084) (lf 8191237162221244547104) (lf 88521223397525)) (node (lf 12819292335) (lf 131951865233448) (lf 12819292335) (lf 12819292335)) (node (lf 15101305045) (lf 918844287360761910) (lf 15101305045) (lf 15101305045)) (node (lf 3293455) (lf 101166881873968) (lf 3293455) (lf 3293455))) (node (node (lf 15235080355) (lf 112163608944712) (lf 891820490707484740) (lf 15235080355)) (node (lf 56630151028807) (lf 1008922875233304660) (lf 56630151028807) (lf 56630151028807)) (node (lf 13134604257418382426180) (lf 1026932877709574202) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3473729) (lf 7453250292487068925960) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548899) (lf 3342667) (lf 7453367386077380771848) (lf 548899)) (node (lf 88859811120685952352403462) (lf 125358016593927) (lf 7674755366246876266558) (lf 88859811120685952352403462)) (node (lf 14027399367) (lf 819749693805658152) (lf 14027399367) (lf 14027399367)) (node (lf 15504007335) (lf 9150593969139103825978) (lf 15504007335) (lf 15504007335))) (node (node (lf 1269899) (lf 3375485) (lf 7305658332095684329492) (lf 1269899)) (node (lf 12819226795) (lf 10469310488) (lf 12819226795) (lf 12819226795)) (node (lf 14966989007) (lf 1026940568519524392) (lf 14966989007) (lf 14966989007)) (node (lf 110620845065368920025317422) (lf 9150539933640156676168) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10537312403) (lf 126454307012619) (lf 7674755344256643710998) (lf 10537312403)) (node (lf 16711622839) (lf 1008916274136809496) (lf 16711622839) (lf 16711622839)) (node (lf 1826967) (lf 8043735273822407524396) (lf 1826967) (lf 1826967)) (node (lf 1007725) (lf 8855491114249139077204) (lf 1007725) (lf 1007725))) (node (node (lf 2080595991) (lf 1008906381149601846) (lf 7453340380972290916390) (lf 2080595991)) (node (lf 4765294659) (lf 981884784794615862) (lf 4765294659) (lf 4765294659)) (node (lf 15101321375) (lf 8634031089679745056822) (lf 15101321375) (lf 15101321375)) (node (lf 3244321) (lf 6493920521460625080328) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597603) (lf 3318163) (lf 7305577262904345001996) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 981901276328181844) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12175328513094792527882) (lf 1008906378532012072) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16711983305) (lf 8855337980866691924032) (lf 16711983305) (lf 16711983305))) (node (node (lf 385055) (lf 10470088728) (lf 7453367392674450538516) (lf 385055)) (node (lf 62126769446929) (lf 13690535960) (lf 62126769446929) (lf 62126769446929)) (node (lf 12396644407632502259728) (lf 7084369473998944649260) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1974385) (lf 8634112164368642523208) (lf 1974385) (lf 1974385))) (node (node (lf 12282224791) (lf 119855827861544) (lf 7674728324857902694426) (lf 12282224791)) (node (lf 104466155454634) (lf 1035944469373550616) (lf 104466155454634) (lf 104466155454634)) (node (lf 16711950537) (lf 8855464070661142249516) (lf 16711950537) (lf 16711950537)) (node (lf 3195139) (lf 8855464099248444571744) (lf 3195139) (lf 3195139))) (node (node (lf 1318945) (lf 1008908580172857402) (lf 999900283755282474) (lf 1318945)) (node (lf 1613893) (lf 1116994972639232058) (lf 1613893) (lf 1613893)) (node (lf 15101321377) (lf 8855464076158700388406) (lf 15101321377) (lf 15101321377)) (node (lf 3260715) (lf 7305586267904576503816) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1220741) (lf 3457383) (lf 7305703363693911605260) (lf 1220741)) (node (lf 33538124898317) (lf 1080983766396960858) (lf 33538124898317) (lf 33538124898317)) (node (lf 130306155323595) (lf 1116994970222805032) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407411962059) (lf 8265123235300205346880) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5435957261) (lf 109960491499544) (lf 828750302432985110) (lf 5435957261)) (node (lf 3959873587) (lf 1116987273641295896) (lf 3959873587) (lf 3959873587)) (node (lf 1080987069898670280) (lf 8264979109117012951084) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16174948529) (lf 1080983771027472474) (lf 16174948529) (lf 16174948529))) (node (node (lf 102815008792731) (lf 864785695783780396) (lf 7674638256163890004000) (lf 102815008792731)) (node (lf 11732412989545260630046) (lf 1117021358502264856) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 999920078253867162) (lf 8855274924974350483510) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293449) (lf 936823497136144392) (lf 3293449) (lf 3293449))) (node (node (lf 1008911880453079196) (lf 1008911878707740736) (lf 7674728336952530599984) (lf 1008911880453079196)) (node (lf 125908377215173) (lf 1035937875927810120) (lf 125908377215173) (lf 125908377215173)) (node (lf 7181459491) (lf 9150449853951027707962) (lf 7181459491) (lf 7181459491)) (node (lf 3391803) (lf 7674566185375712411656) (lf 3391803) (lf 3391803)))) (node (node (node (lf 22541666230281) (lf 3539313) (lf 7231799298206673846292) (lf 22541666230281)) (node (lf 1433647) (lf 1053967666459263076) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 1080973869248479272) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726117) (lf 8855491103254022799424) (lf 15906726117) (lf 15906726117))) (node (node (lf 12013707411) (lf 102265051471930) (lf 7453277321781414592534) (lf 12013707411)) (node (lf 30239992635415) (lf 1008908577555300376) (lf 30239992635415) (lf 30239992635415)) (node (lf 51132995625029) (lf 918844286689673260) (lf 51132995625029) (lf 51132995625029)) (node (lf 15168323762) (lf 1117024662674407536) (lf 15168323762) (lf 15168323762))) (node (node (lf 121506572230805) (lf 1053936877918584843) (lf 7674755349754201849888) (lf 121506572230805)) (node (lf 35738356162593) (lf 864785696924631084) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832803997) (lf 8412616117599299239990) (lf 14832803997) (lf 14832803997)) (node (lf 3227925) (lf 909831586185822270) (lf 3227925) (lf 3227925))) (node (node (lf 1876131) (lf 981894679258415176) (lf 1071964475802632260) (lf 1876131)) (node (lf 12027736546106338197510) (lf 1117009266290393172) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676963) (lf 1117004870257147962) (lf 15906676963) (lf 15906676963)) (node (lf 3178821) (lf 7305703361494888349704) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 7453376393276635529224) (lf 1204357)) (node (lf 1035927981061849222) (lf 126457528508518) (lf 8191291225207982391364) (lf 1035927981061849222)) (node (lf 13490512009) (lf 112161729118248) (lf 13490512009) (lf 13490512009)) (node (lf 131407143526599) (lf 8634112156672061128762) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9887652990688889487364) (lf 3473789) (lf 7453250299084138692628) (lf 9887652990688889487364)) (node (lf 16040583343) (lf 105563585773592) (lf 16040583343) (lf 16040583343)) (node (lf 16040714443) (lf 1035951066443415592) (lf 16040714443) (lf 16040714443)) (node (lf 132507192090855) (lf 8634058121173113978952) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14295474325) (lf 131951865421936) (lf 8781587010278994346006) (lf 14295474325)) (node (lf 1531963) (lf 1080973869248479256) (lf 1531963) (lf 1531963)) (node (lf 14161600663) (lf 8855392013067104190508) (lf 14161600663) (lf 14161600663)) (node (lf 892989) (lf 8634085152666482901082) (lf 892989) (lf 892989))) (node (node (lf 6375596055) (lf 1053942377423388726) (lf 7453376409769309945894) (lf 6375596055)) (node (lf 5570617411) (lf 1080963976596946998) (lf 5570617411) (lf 5570617411)) (node (lf 14967070927) (lf 8412697182392592056374) (lf 14967070927) (lf 14967070927)) (node (lf 3227943) (lf 7305577260705321746440) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409359877) (lf 3440993) (lf 7231799293808627335180) (lf 1409359877)) (node (lf 102815948431523) (lf 1008922874092453972) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410282221763) (lf 1080963973643681832) (lf 120410282221763) (lf 120410282221763)) (node (lf 136354878750920) (lf 1008918479602712640) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1433739) (lf 2684551179) (lf 7453376399873705295892) (lf 1433739)) (node (lf 91882494649641645491159056) (lf 128649974317080) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 114912858317001) (lf 8043600165833586163756) (lf 114912858317001) (lf 114912858317001)) (node (lf 13577312605488510795824) (lf 9150666034429723279432) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 18143619768329) (lf 126452897726504) (lf 8781559990880253329434) (lf 18143619768329)) (node (lf 4362575931) (lf 1026940568519524376) (lf 4362575931) (lf 4362575931)) (node (lf 51133398212635) (lf 9150620983040286703660) (lf 51133398212635) (lf 51133398212635)) (node (lf 3318163) (lf 9150639026026098540640) (lf 3318163) (lf 3318163))) (node (node (lf 53330676293657) (lf 1035930177937129530) (lf 7674755355251759988778) (lf 53330676293657)) (node (lf 55531042021381) (lf 981890282352754752) (lf 55531042021381) (lf 55531042021381)) (node (lf 123709890896033) (lf 8855491097756464660534) (lf 123709890896033) (lf 123709890896033)) (node (lf 3391789) (lf 8781325793804024987656) (lf 3391789) (lf 3391789)))) (node (node (node (lf 73735) (lf 3457387) (lf 936849886958714892) (lf 73735)) (node (lf 11068532865973856059404) (lf 1026943867054456839) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 121509793849485) (lf 981890277923356712) (lf 121509793849485) (lf 121509793849485)) (node (lf 1071986469458690218) (lf 9150566950839874437184) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 3288604689) (lf 123154362794008) (lf 7674566193072293806102) (lf 3288604689)) (node (lf 1466515) (lf 954863182198259736) (lf 1466515) (lf 1466515)) (node (lf 5704933395) (lf 8855274919476792344620) (lf 5704933395) (lf 5704933395)) (node (lf 974931) (lf 1053965471798083680) (lf 974931) (lf 974931))) (node (node (lf 120409073885339) (lf 112161729118219) (lf 909828290536620064) (lf 120409073885339)) (node (lf 12953575607) (lf 102265050841128) (lf 12953575607) (lf 12953575607)) (node (lf 1810525) (lf 7822284278442500816950) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 936830094608564244) (lf 3244301) (lf 3244301))) (node (node (lf 2886000675) (lf 1035933476472012864) (lf 7674737344151785357360) (lf 2886000675)) (node (lf 8412670172896167502018) (lf 116561924030548) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789603) (lf 8265042167208377647162) (lf 15369789603) (lf 15369789603)) (node (lf 3326269) (lf 7305658325498614562824) (lf 3326269) (lf 3326269)))) (node (node (node (lf 79791760533807327459983364) (lf 3473779) (lf 8191029990041315360788) (lf 79791760533807327459983364)) (node (lf 7449485359) (lf 1053968763756265483) (lf 7449485359) (lf 7449485359)) (node (lf 5436465227) (lf 125358016593960) (lf 5436465227) (lf 5436465227)) (node (lf 16175177933) (lf 981896882375311432) (lf 16175177933) (lf 16175177933))) (node (node (lf 14161207443) (lf 109961632866376) (lf 891813891356016662) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 1080966172666970136) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12544308434414017740820) (lf 8412616112101741101100) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121147495) (lf 8855419056655101018196) (lf 8121147495) (lf 8121147495))) (node (node (lf 121506840682637) (lf 1116987274648551468) (lf 828755801064947750) (lf 121506840682637)) (node (lf 11806208975238779502624) (lf 981879287236476972) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 53332690034767) (lf 954875283403079734) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227927) (lf 5460866824533992112136) (lf 3227927) (lf 3227927))) (node (node (lf 125355869618308) (lf 1035937874518523976) (lf 1071965575314260038) (lf 125355869618308)) (node (lf 8486430125394151096454) (lf 1117012564825276506) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676933) (lf 8634031091878768312378) (lf 15906676933) (lf 15906676933)) (node (lf 3162439) (lf 8781442887394336833544) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 548869) (lf 3342663) (lf 936849886690279432) (lf 548869)) (node (lf 56628540153895) (lf 1117002668079775816) (lf 1071971072872398928) (lf 56628540153895)) (node (lf 44535120437257) (lf 1053967667600113764) (lf 44535120437257) (lf 44535120437257)) (node (lf 61029808136231) (lf 8634058113476532584506) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 109960357789828) (lf 3424633) (lf 828750302298767380) (lf 109960357789828)) (node (lf 7449468967) (lf 1117019160754192486) (lf 7449468967) (lf 7449468967)) (node (lf 6375989323) (lf 981901273039798312) (lf 6375989323) (lf 6375989323)) (node (lf 8855504637150434525356) (lf 1080976074177642568) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 46730922074131) (lf 116558702665812) (lf 7305793441184017317910) (lf 46730922074131)) (node (lf 105015642841239) (lf 1008911876090232856) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832803989) (lf 981896880496263212) (lf 14832803989) (lf 14832803989)) (node (lf 206716307161204) (lf 8855446078252865290324) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 990878240020267148) (lf 900819990092513334) (lf 855785095410728998) (lf 990878240020267148)) (node (lf 106115691323553) (lf 1080958479038808108) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025195727) (lf 1053954475205410870) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162395) (lf 7305541231908302716936) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335431) (lf 3539285) (lf 8191264170624869285896) (lf 1335431)) (node (lf 162730472685576) (lf 128656551796842) (lf 162730472685576) (lf 162730472685576)) (node (lf 13490495625) (lf 1035922479140667432) (lf 13490495625) (lf 13490495625)) (node (lf 16711999717) (lf 9150666026733141884986) (lf 16711999717) (lf 16711999717))) (node (node (lf 112711552966797) (lf 10470088715) (lf 882806691967041556) (lf 112711552966797)) (node (lf 35737416605737) (lf 125354795368472) (lf 35737416605737) (lf 35737416605737)) (node (lf 1712209) (lf 1117018059967332392) (lf 1712209) (lf 1712209)) (node (lf 16175194287) (lf 8634085142770878251080) (lf 16175194287) (lf 16175194287))) (node (node (lf 30238650343447) (lf 100064618266664) (lf 7453250302382673575962) (lf 30238650343447)) (node (lf 94905178124558541550665754) (lf 125358016593944) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2040021) (lf 8855419034664868462636) (lf 2040021) (lf 2040021)) (node (lf 16040845503) (lf 8855464095949909688410) (lf 16040845503) (lf 16040845503))) (node (node (lf 14966595743) (lf 900822189115768890) (lf 828759099868315690) (lf 14966595743)) (node (lf 15235326147) (lf 954865386053599290) (lf 15235326147) (lf 15235326147)) (node (lf 53332555735073) (lf 8412724203990356328502) (lf 53332555735073) (lf 53332555735073)) (node (lf 3408169) (lf 5682272789415183171592) (lf 3408169) (lf 3408169)))) (node (node (node (lf 9463472261) (lf 3424613) (lf 7305631306099873546252) (lf 9463472261)) (node (lf 8633913991695816810634) (lf 1080980467862077524) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8043708269824413548682) (lf 954865381221548072) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076801099) (lf 8043735284817523802176) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1433759) (lf 100059182202891) (lf 8191264177221939052564) (lf 1433759)) (node (lf 105564995961004) (lf 864785690750451736) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709085556937) (lf 8855256905078282829868) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192107185) (lf 1053958874728317012) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1269787) (lf 136348770959400) (lf 7674593220167616217120) (lf 1269787)) (node (lf 35738356244535) (lf 1053965465221333016) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584825608357357961242) (lf 7379535399074901999670) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3514795) (lf 9150666049822886068324) (lf 3514795) (lf 3514795))) (node (node (lf 87046201075363972919787536) (lf 1080966174479351866) (lf 891813893100847152) (lf 87046201075363972919787536)) (node (lf 112713432342723) (lf 1080969474155085888) (lf 112713432342723) (lf 112713432342723)) (node (lf 7181475939) (lf 7822284280641524072506) (lf 7181475939) (lf 7181475939)) (node (lf 3211569) (lf 6125039683181291503624) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1237127) (lf 3309935) (lf 7453376395475658784780) (lf 1237127)) (node (lf 11611234445) (lf 1053965467167572064) (lf 11611234445) (lf 11611234445)) (node (lf 121510062301325) (lf 1080969471201902632) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584194667) (lf 9150593972437638709312) (lf 7584194667) (lf 7584194667))) (node (node (lf 1812111379) (lf 128652189450264) (lf 7453232285785140805654) (lf 1812111379)) (node (lf 12550824083) (lf 1053942375476805656) (lf 12550824083) (lf 12550824083)) (node (lf 14295916691) (lf 8043645201829859950636) (lf 14295916691) (lf 14295916691)) (node (lf 811091) (lf 1080989268585611364) (lf 811091) (lf 811091))) (node (node (lf 8043618172539944263818) (lf 1008900883591462956) (lf 7453340377673756033056) (lf 8043618172539944263818)) (node (lf 12819325111) (lf 123155772080168) (lf 12819325111) (lf 12819325111)) (node (lf 14832853205) (lf 8633941017687197483062) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 792724801734443046) (lf 3211535) (lf 3211535))) (node (node (lf 1859747) (lf 1080969473014235200) (lf 891817192172601406) (lf 1859747)) (node (lf 8412670172896167501956) (lf 131955086819440) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15772442787) (lf 954875283671515194) (lf 15772442787) (lf 15772442787)) (node (lf 3375425) (lf 828755799051681800) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548875) (lf 3195211) (lf 7305766411889671651336) (lf 548875)) (node (lf 88858040197222780681601030) (lf 119860458774618) (lf 8191237178713918963774) (lf 88858040197222780681601030)) (node (lf 13490512069) (lf 1080992563899269226) (lf 13490512069) (lf 13490512069)) (node (lf 13208400242012120989734) (lf 8486511182484352008250) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 352267) (lf 3539321) (lf 8191075026037589147668) (lf 352267)) (node (lf 12819243183) (lf 1117021359777448042) (lf 12819243183) (lf 12819243183)) (node (lf 7449862223) (lf 1080980466318344232) (lf 7449862223) (lf 7449862223)) (node (lf 62129856929839) (lf 8412670170690432434248) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10182981044251920580612) (lf 123155772432480) (lf 7453376400973216923670) (lf 10182981044251920580612)) (node (lf 855785096552431766) (lf 1116998268757737496) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1728711) (lf 1053954474534322220) (lf 1728711) (lf 1728711)) (node (lf 1007723) (lf 8855464092651374805076) (lf 1007723) (lf 1007723))) (node (node (lf 2214846487) (lf 954863185889493046) (lf 936849888703545382) (lf 2214846487)) (node (lf 106115624206496) (lf 900819991501799478) (lf 106115624206496) (lf 106115624206496)) (node (lf 1843423) (lf 8265096208204882935862) (lf 1843423) (lf 1843423)) (node (lf 3293467) (lf 5534689829625983565832) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597579) (lf 3473755) (lf 6124985642184786214924) (lf 1597579)) (node (lf 32438613270563) (lf 136353133158520) (lf 32438613270563) (lf 32438613270563)) (node (lf 1646729) (lf 864791188308672552) (lf 1646729) (lf 1646729)) (node (lf 16711999689) (lf 8265042170506912530496) (lf 16711999689) (lf 16711999689))) (node (node (lf 253969) (lf 116557292929035) (lf 7305766418486741418004) (lf 253969)) (node (lf 62125695672337) (lf 100059182333976) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192777) (lf 1117021358502264872) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911055) (lf 8634103157169387765832) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256632915856606773254) (lf 109960223064104) (lf 7453340374375221149722) (lf 10256632915856606773254)) (node (lf 105015911276699) (lf 136353133035544) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101239497) (lf 8855446056262632734764) (lf 15101239497) (lf 15101239497)) (node (lf 15973728446) (lf 9150639022727563657306) (lf 15973728446) (lf 15973728446))) (node (node (lf 12819095703) (lf 954865384644313146) (lf 891813892698193962) (lf 12819095703)) (node (lf 14161633475) (lf 1035930179346415674) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401323032608) (lf 9150593966940080570422) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3162411) (lf 828744803935240200) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000375941) (lf 3359079) (lf 7453232280287582666764) (lf 10000375941)) (node (lf 33538393350187) (lf 1008926172358901850) (lf 33538393350187) (lf 33538393350187)) (node (lf 8634058124478159274122) (lf 1035930175722176552) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 109412288167125515646877738) (lf 8634031095177303195712) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1140957193) (lf 105562176487448) (lf 7453178242589612261398) (lf 1140957193)) (node (lf 131954281685166) (lf 1026915279751708696) (lf 131954281685166) (lf 131954281685166)) (node (lf 1008921229322191048) (lf 918836590108164140) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16175177937) (lf 1026940575498928218) (lf 16175177937) (lf 16175177937))) (node (node (lf 10404369013426501148682) (lf 864785690750451719) (lf 7231916398394055458848) (lf 10404369013426501148682)) (node (lf 96111964126363120197550110) (lf 1053967664244621336) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245066907) (lf 8412553067204515938358) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211529) (lf 9150666053121420951658) (lf 3211529) (lf 3211529))) (node (node (lf 123708011454621) (lf 112163072041024) (lf 7453340386469849055280) (lf 123708011454621)) (node (lf 125908377182403) (lf 981894680399265864) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913024067) (lf 8486367067296275890234) (lf 6913024067) (lf 6913024067)) (node (lf 3424567) (lf 7231844327605877866504) (lf 3424567) (lf 3424567)))) (node (node (node (lf 22541666164741) (lf 3441009) (lf 6124994653782087483412) (lf 22541666164741)) (node (lf 130304007577741) (lf 1117015862219309152) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132676) (lf 981894675969933352) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194605) (lf 9150611986836148224064) (lf 7584194605) (lf 7584194605))) (node (node (lf 5570224147) (lf 94568470110252) (lf 828759098526138390) (lf 5570224147)) (node (lf 1515669) (lf 900822184887795736) (lf 1515669) (lf 1515669)) (node (lf 14698569923) (lf 8633941012189639344172) (lf 14698569923) (lf 14698569923)) (node (lf 1859795) (lf 1117019165116268646) (lf 1859795) (lf 1859795))) (node (node (lf 88521223397517) (lf 1035922479140667403) (lf 7453376406470775062560) (lf 88521223397517)) (node (lf 12819292319) (lf 136349911810088) (lf 12819292319) (lf 12819292319)) (node (lf 15101305037) (lf 7822320307239519846454) (lf 15101305037) (lf 15101305037)) (node (lf 3326223) (lf 101166881923120) (lf 3326223) (lf 3326223))) (node (node (lf 12013887651) (lf 954873081225707592) (lf 909834889216999492) (lf 12013887651)) (node (lf 12027628456416746422278) (lf 1026937273742819412) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1603345246266892386) (lf 1035940076964331578) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3506497) (lf 8191120055436793167880) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 7674728314962298044424) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 125358016880740) (lf 8191264200311683235902) (lf 127005875298467)) (node (lf 114912455614601) (lf 837764092583575592) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 8634103149472806371386) (lf 16040911047) (lf 16040911047))) (node (node (lf 1400971) (lf 3391869) (lf 7453232284685629177876) (lf 1400971)) (node (lf 16040452267) (lf 94568469331992) (lf 16040452267) (lf 16040452267)) (node (lf 16040730831) (lf 1053962166686400552) (lf 16040730831) (lf 16040730831)) (node (lf 13503521126143666798638) (lf 8265123239698251857992) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 14295408787) (lf 126454307315814) (lf 8191264178321450680342) (lf 14295408787)) (node (lf 136902151184567) (lf 1026930672914726936) (lf 136902151184567) (lf 136902151184567)) (node (lf 1630359) (lf 8265096202707324796972) (lf 1630359) (lf 1630359)) (node (lf 1007709) (lf 9150639019429028773972) (lf 1007709) (lf 1007709))) (node (node (lf 4228112411) (lf 1008906381418037302) (lf 7305793449980110340134) (lf 4228112411)) (node (lf 5033730115) (lf 1008906382558887990) (lf 5033730115) (lf 5033730115)) (node (lf 14967070927) (lf 8855392018564662329398) (lf 14967070927) (lf 14967070927)) (node (lf 3277089) (lf 828743704423596040) (lf 3277089) (lf 3277089)))) (node (node (node (lf 7158066364012550996100) (lf 3342687) (lf 7453151215494289850380) (lf 7158066364012550996100)) (node (lf 90068884532267570048622602) (lf 1008922871206674439) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12175328519692063694858) (lf 1026920777309929512) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16712081609) (lf 9150485886046581620800) (lf 16712081609) (lf 16712081609))) (node (node (lf 647199) (lf 10470121496) (lf 7674728321559367811092) (lf 647199)) (node (lf 91880723694654925561987088) (lf 119852807553048) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12396716465226540187664) (lf 7379517379178834346028) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 62129856716849) (lf 8855473093253559795784) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 819742003734659206) (lf 123154362794024) (lf 7453376403172240179226) (lf 819742003734659206)) (node (lf 104466155454618) (lf 1053958868151468056) (lf 104466155454618) (lf 104466155454618)) (node (lf 136354475966664) (lf 9150611975841031946284) (lf 136354475966664) (lf 136354475966664)) (node (lf 3227907) (lf 9150612004428334268512) (lf 3227907) (lf 3227907))) (node (node (lf 35736342749209) (lf 1008908580441292858) (lf 7453340383171314171946) (lf 35736342749209)) (node (lf 46734143692867) (lf 900825489059938368) (lf 46734143692867) (lf 46734143692867)) (node (lf 123710025113761) (lf 9150611981338590085174) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309867) (lf 7453160220494521352200) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221666949) (lf 3359083) (lf 7453277316283856453644) (lf 13221666949)) (node (lf 59926403964941) (lf 1080983766665396314) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724082829) (lf 900825483422728232) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411962027) (lf 8412697187890150195264) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 2214731785) (lf 13691314200) (lf 7231844335302459260950) (lf 2214731785)) (node (lf 1499315) (lf 864791188308672536) (lf 1499315) (lf 1499315)) (node (lf 1080987069898653896) (lf 8412553061706957799468) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1085498367919390896) (lf 1117012568046501978) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 120407194837147) (lf 900814492534374444) (lf 855785095008075808) (lf 120407194837147)) (node (lf 106115691405495) (lf 1117024657037197336) (lf 106115691405495) (lf 106115691405495)) (node (lf 999920078253801626) (lf 9150422830154240180278) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326217) (lf 909804098395127820) (lf 3326217) (lf 3326217))) (node (node (lf 123158188531870) (lf 1008911878976176192) (lf 8191237171017337569328) (lf 123158188531870)) (node (lf 117111478853765) (lf 1053952274437324872) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504023779) (lf 918844287629197370) (lf 15504023779) (lf 15504023779)) (node (lf 3440955) (lf 8191075019440519381000) (lf 3440955) (lf 3440955)))) (node (node (node (lf 40134926016521) (lf 3359091) (lf 7305586274501646270484) (lf 40134926016521)) (node (lf 3288719403) (lf 1080989263955099748) (lf 3288719403) (lf 3288719403)) (node (lf 8707854107422429315212) (lf 116561923440680) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726093) (lf 9150639008433912496192) (lf 15906726093) (lf 15906726093))) (node (node (lf 14161191059) (lf 102265051504698) (lf 7674638250666331865110) (lf 14161191059)) (node (lf 34638307581975) (lf 1026922976333217816) (lf 34638307581975) (lf 34638307581975)) (node (lf 46734814781461) (lf 7822320301741961707564) (lf 46734814781461) (lf 46734814781461)) (node (lf 991349) (lf 8265123246295321624660) (lf 991349) (lf 991349))) (node (node (lf 121506572230797) (lf 1053936880133685292) (lf 8191264183819008819232) (lf 121506572230797)) (node (lf 35738221944865) (lf 900814493943660588) (lf 35738221944865) (lf 35738221944865)) (node (lf 14832738461) (lf 8633977046484216512566) (lf 14832738461) (lf 14832738461)) (node (lf 3277077) (lf 909831586588475454) (lf 3277077) (lf 3277077))) (node (node (lf 1417349) (lf 1008916276754251848) (lf 909835988728627270) (lf 1417349)) (node (lf 13490512067) (lf 1008926173768187994) (lf 13490512067) (lf 13490512067)) (node (lf 15369789637) (lf 8043735281518988918842) (lf 15369789637) (lf 15369789637)) (node (lf 3195205) (lf 7453277314084833198088) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 7674737322161552801800) (lf 1335429)) (node (lf 1035927981531652230) (lf 126457528238091) (lf 8781587035567761784900) (lf 1035927981531652230)) (node (lf 14027399365) (lf 954857684640038952) (lf 14027399365) (lf 14027399365)) (node (lf 131407143526567) (lf 8855473085556978401338) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1206973497100812292) (lf 3506557) (lf 7231916391796985692180) (lf 1206973497100812292)) (node (lf 1450033) (lf 109961632350232) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 1053965465221333032) (lf 14966972615) (lf 14966972615)) (node (lf 16175194347) (lf 8855419050058031251528) (lf 16175194347) (lf 16175194347))) (node (node (lf 14295408773) (lf 131951865233419) (lf 7453205266386399789082) (lf 14295408773)) (node (lf 34638710399003) (lf 1117002666804314136) (lf 34638710399003) (lf 34638710399003)) (node (lf 14966907031) (lf 9150539918246993887276) (lf 14966907031) (lf 14966907031)) (node (lf 761917) (lf 8855446081551400173658) (lf 761917) (lf 761917))) (node (node (lf 6375858207) (lf 1053942377691824182) (lf 7674737338654227218470) (lf 6375858207)) (node (lf 6644359235) (lf 1116992773615976502) (lf 6644359235) (lf 6644359235)) (node (lf 1827023) (lf 8486484158687564480566) (lf 1827023) (lf 1827023)) (node (lf 3260711) (lf 7453151213295266594824) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630585349) (lf 3490145) (lf 7453160222693544607756) (lf 4630585349)) (node (lf 129205167038635) (lf 1026937272333533268) (lf 129205167038635) (lf 129205167038635)) (node (lf 129206375243971) (lf 1116992771199516712) (lf 129206375243971) (lf 129206375243971)) (node (lf 136355549855944) (lf 1026932878112227392) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 1695883) (lf 9328459800) (lf 7674737328758622568468) (lf 1695883)) (node (lf 106114751783085) (lf 131948911853592) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085573325) (lf 8264961094718503436332) (lf 123709085573325) (lf 123709085573325)) (node (lf 1657386792661942320) (lf 981901280690258004) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 18143619751945) (lf 128651921014824) (lf 828753601639006240) (lf 18143619751945)) (node (lf 4094124077) (lf 1053962166686400536) (lf 4094124077) (lf 4094124077)) (node (lf 52232909905947) (lf 8855491092258906521644) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326211) (lf 9150666047623862812768) (lf 3326211) (lf 3326211))) (node (node (lf 53330676293649) (lf 1035930175722176523) (lf 8191264189316566958122) (lf 53330676293649)) (node (lf 11953868501719538221060) (lf 1008911880117026880) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15101206689) (lf 9150639002936354357302) (lf 15101206689) (lf 15101206689)) (node (lf 3440941) (lf 828747002958528520) (lf 3440941) (lf 3440941)))) (node (node (node (lf 188423) (lf 3539307) (lf 7453340366678639755276) (lf 188423)) (node (lf 11068532865974057410572) (lf 1026943869403299936) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 130305886871693) (lf 1008911876090232872) (lf 130305886871693) (lf 130305886871693)) (node (lf 1071986469458493610) (lf 8412724209487914467392) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5436088337) (lf 123154631229464) (lf 8191075027137100775446) (lf 5436088337)) (node (lf 12550856883) (lf 981884780365135896) (lf 12550856883) (lf 12550856883)) (node (lf 6107586627) (lf 9150422824656682041388) (lf 6107586627) (lf 6107586627)) (node (lf 974899) (lf 1080987069562355808) (lf 974899) (lf 974899))) (node (node (lf 120409073901723) (lf 112161729896492) (lf 936849888300892192) (lf 120409073901723)) (node (lf 12953575599) (lf 105563585773608) (lf 12953575599) (lf 12953575599)) (node (lf 6510321755) (lf 8043645207327418089526) (lf 6510321755) (lf 6510321755)) (node (lf 3260685) (lf 101165137092630) (lf 3260685) (lf 3260685))) (node (node (lf 6644097059) (lf 1035933474257109003) (lf 8781541988576371720240) (lf 6644097059)) (node (lf 7822338331541218279556) (lf 119860458913882) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772475619) (lf 8412616119798322495546) (lf 15772475619) (lf 15772475619)) (node (lf 3211583) (lf 7453232278088559411208) (lf 3211583) (lf 3211583)))) (node (node (node (lf 79791760605864921497911300) (lf 3539315) (lf 7231817312605183361044) (lf 79791760605864921497911300)) (node (lf 3154468903) (lf 1080990363466727526) (lf 3154468903) (lf 3154468903)) (node (lf 5436465223) (lf 126457528238120) (lf 5436465223) (lf 5436465223)) (node (lf 16175177901) (lf 1008918480139583560) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013756563) (lf 109961632899144) (lf 909828289865531414) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 1116994970222805016) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12544308438262509764628) (lf 8633977040986658373676) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8121147447) (lf 9150566961834990714964) (lf 8121147447) (lf 8121147447))) (node (node (lf 121506572181645) (lf 1116987274916986924) (lf 7453250308979743342630) (lf 121506572181645)) (node (lf 1441187619047604256) (lf 1008900885000749100) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332690034719) (lf 981896881167351862) (lf 53332690034719) (lf 53332690034719)) (node (lf 3277079) (lf 5534653800828964536328) (lf 3277079) (lf 3277079))) (node (node (lf 1368103) (lf 1053952273028038728) (lf 936859785516154954) (lf 1368103)) (node (lf 1646665) (lf 1026943870812586080) (lf 1646665) (lf 1646665)) (node (lf 1941733) (lf 8855392020763685584954) (lf 1941733) (lf 1941733)) (node (lf 3211591) (lf 855785093397463048) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p40577 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ff43a653bf8172203c3b35303a60602e29dec27f25ad203e449880e9003025c14580cc88970264225476981721d943b4889111021d34400807d000e0fba227c099089d4eee20384b4a773065c04680eb05ee4c129dbc2390022052a9dac5eb03f9028601d80a0a7674cfc3d953b188fa01741cd840507e14ebe40b84b6a75b4c8c04e476f8ede02e29d5c5090a6d4ea602e813d02554e9e99f8818a6df04f49b753a58eca02e296dd2db04214e6e9cd80b8a74704742854879913221e437653a18daa0b3a9cfc13d01ae088c13c87a0a73b169425d52eb86e60b3a3d0c05d262620d43d0820f00220014975531380ba1d543c09312a6074c0c109539b8ed61f8643287e0a7331b541655397849a0b1a9cac0eb032a023c19082f702964ddc9c9d3070f154e461ca847f25eb005c05c92f50e694e3e41a87b68ff322043fc538d8d9649829c5c0f1269d201e3f28806a7130e0c9c3c6cb059d4c8e99180b8a70b1d9c05c52f7864202e497b814aa70700f402e80d700fa4e069a9810aa6ff4d7c1c0537da68207029bdc05d019e027403e9379a67e1d729bbc0eb025108ce1908232a59701a49655375811e08ca9b9c341054e0e029b8c2a7055639d23eac8990fa94dbe02e80d7031e070409493070f294db643287b4a6d7206c3f28762a6d308d49b3c09d26cb1edc41a8760a6c709ac1635361812609ac999535f910e1faa3a0c74110354d7614682188e0f1c1c9adc721110a226444b47ab90e61eaa968c0b925a201f2384c6f709b6158438447478e8e2092965c28d259520ae44c882aa6b30ac41bc5357a60e1eca443c889110d1db63b680b8a65f0414178481f9132207a949c7af25260ada3e9c1dd265e4b5a3a5c3790e961f4a9aac1cf071d4d4e3b988930e9d4d3e03381af269d4d461778182a69f0c0c09b534d870a07429a5c235269302e497a87b0a68f22443d75345809649ca9a1c8810f394d063ca933f91021d4299ac06104464cd2982c05f01724c14097533d91461f4a99dc5bf03ad4ce63d8931105714cde0249264a66b00f403d475b91261d6a969d2d30571493e3768721249e21da970c6ed25c2210a999c05101514cc6047806103ba4c54997c2350f364cb644987b0a6074c0c3ce532b839e0e42994c06126294c9e0c693258172027c991c76511221d62990c093008e02a298fc0470092061a98ec8070e8302e43a0876ea6371da405c531981720fc43b493179102200298ac1dd04214c4e03d8003025149b6025926ca623224c3e3530f8092020a986c099261712440665309a60a02e23e4c7c901714c1e440877ca60b1df4981c8810ed11f263b5928d02511cf639e87c8a59f024c0bc92cea60322443bc52ef80be4bba968d2d10e994bfe432878ca5fb065409452fb91221e6297cc8930f111ff644887fca5ef1e2497ac8930ecd4bce3c881c2a5e3070405c92d10f21059e04a8166a5df03ac39cc0b90ed21ce43be812aa5db03c409b477f8efe21943cf52eb825201ec974c77911221d32973c1c125cb042c3c992e391261dca970c8a310ed4b6604b92d8a4ff026493f52df8e7a1e8296ec0470105216644c8858a5b71e8405c873d0ed94b6614a824682d702540b552d783ba083a0b5c0f902d54b5615b92d381721f14968c8910ec94b3e02780a8a59b01a414c92cb83c20862964c0690532078410d48718d761d163a28870a58f013404247d1812a05aa3a4c6a30e5507b63a487d083d707ac0f686f48e1313ec41287090e8f1d1c44652c58dfa1c1295ad2b50fa51d0e44387430fd60de2961c29f06f14b0616b82f08fdf20fc3a387ef06f51f9e94180368e971d2c3f352bf83c601440fe52bd8fce1f2e45187caa577207c44c883aa57315a439252b7840e0bea410c88910411e163a387849053228c41452b59146220a43dc6ed105a222443d52b3866e0ce41728244a5634ab437a42c385860332957c6c30e494ab601880330bd14aae0f8829704894aa614a8242856b0ad40dd8380a54f0a4c12252a58ae61a041ec846ea54719dc2b4844108dd4a8638285a9253f221c444883ca53b0cdc19d809703c60a54122529b86b20cda94cc56f03b24a5e0e981a50715497e1d4925ea52b026424c83a9089d4a4e44887c4a52303240e9528f90064a36432877ea5170ff430986f4a51302fc0628036a50f19b437c85f3250b1c84423888911354a0e0f2928183ce1bd293fc49b089d49f63868536a4f7068c0e852798946033293bc56f08e949d60d181d2a4e70194041527181e20482937c56f08f149b6032842d010d49ae3428724a4d316dc933c49509a949960328086a4c701942138086a4c30e24167525f81321264223525d8b7a1c92210c09907464972205c49300d6102c1d083fc810b01942108084a4bb11442488446a4b713ac2769256a4b31c841bc889711321fa292bc1fb03ea00da92ac68524a715dc39252518a8a1c84414924f91462252926c1e90485492e37b87070bde4926442884591322112923c2590e421f04439889ca48b1a14921c56f0e494906379811905e148fe2af8546a47b1304066523b82020592385c6f70e1548e637b92378dfe1c2291acbc7067a2eca919cbc706822e1a918c4e509ce00da917c66b195948b633782ad0d8148ae38982d5068e0cf41925229855a19bc12c5227840e0892382c6f70e09) (ReplayFast.packedGroup 6 0x4df403d536780c2065c046827b00ce0c840ee9411047204dc3d887b70362224c41a87670ec24d9c06c80b901b202349f0825101414f86835848b0a2e419a9b3c27b281e3e223b2c08d04f645fc7ef9367209d0ade9f0912722fe3fb411180d900c2065c04681a304f6019c09b8031003a03f407d91b10a2e14548dd86f5237e122c05c870d0bf21d9418d81fd11220dcc12687c5056d1f0606c803d01ce1f02a02c48b01724b6c3b287671122224c3a6873500fe0fac00b53e1a84a09ec04794052106448c7e29045007a077406c93e0a80b50940d1827b00ce065c1909405026e09ec0ee9410a80b023c827909704a2039ca02542583464bb603392ec8f13020c044878922523fdc8c191a9011a065c190805d050a077411c87b10f6e224c41a87670f1e4fe48a980d70172508c85180f100ce04dc0d891e30916145c8ed5423811a039c0a553f980ce068ca0881368f13020c0448789224e45fc7f6819727f250868a5837527d24f9aa0fc5e5006d4fe60d1917f27f20dcc8d881d70a560c6a9fcc1a300ce04dc078909d007a00741118061032e023413d92d581b2024c28b8515237646fc24580b925aa1d941268891015a1d3403f8405080646f423291b8a76f00f49c0c0d90f834e0499a478d90e61f023c4c08301121e343c493b71f8a447c9fc9401a1060bbc89553f986ea06449f4c0d9027e4df499a53b783ba0184047827b00ce065c19082390f62224c3b387df28024edc078813703624fe406c80b927d20dd48bb848b0a2e45ba9f4c19727d14fe60cb827b27f23f4aa00c27b03ba039c9bb53b784f6023c0ee832104721ec444987df032e4fe48464789811e09ec8919145032e0c841ba940111261e243d893b68f3b04fca0581c08f1b020c044879d0f19507606c93348f3b07740d1827b00ce04dc018801d0066038c078937721061e74a0cc19f28391e760d1941502fa3f1401e822301b20774047827b0126019c3ce94190469507628a913aa83711a492e479d83ba018404787b30f62220444987370ea21e743b3801700fe4c5405c83eb07fe180c23d83fd226d1e3604491230346019c09b80e3003a00c41908197011e09ec049941502fa052c3c688650f6a08dca0cc24d015a07f4a0bc6810e49505604980ab015249140e9541380ce068c09b408381060222a07c0d304a2503a041c0670096020aa08c0e326ed503e047832104721edc41a876126ee000c04e540d84f603741ba82b6a6ef023c0cb832126ed502e04787970f26219444987b50f124edaa04c0472623019c041440ba6221ec2044d34508150216905806501120214208921508fe48429f6c08d032e0c8414281dd05ee4fb29bbd3770471501e177908ca80b08dc9bbc7b7106a1e3c0a547c78d0a11ba3bec19700c20bdc9bb440b8efa102c8ca91cf225e46dc808910500c209e4111808d23d2077406c8195280a04f409d91670f8e42c2a02d40527b11de607581950e9a22443bc93a8a80b03ac0ca93fd81b2018499a874d11221de409553d985de42c29e5d3cb090216943b288910f22205c0e382ad09711f1e0bc92cf0fa6093490b82350f62224c3b387c727960adc9ec9214a7bf02349ef440b8efa102c8c1917f1fbe448c873808f0642065c07593fd0295500e3d8889328031f7c1a85333811e024c11b824d26654ff6075819701b20c84047827b0f161e243c68881112621943ba87930f6a08e411b8005049a4ff48a2813d27854ffe1779096a7fb4b3c84b813b02154fee075819700ba0c8413d93f3825e1e049cfc7e306a94e6e9cd835488171df40308285273e0bdc86790f51f6e43b4046819704460c840ee82390f661ec43db8881112620d43a8879d0ece1f7c3c782110c06102c88b93f321b64fe61ba8350a7e7065c0d393f306e607449fbc08d02f2052c0739078a7e70a141a8440b81b202e423d93cb0916123c88a8351221e446420583752212436c01f807f07fe1b249f7c5bf09a94e7e142806127de3f148949127219e0364111808f03ba066c9cf92d70f42447c3ce813b1102420c3d992cf049a08d29f7c285011a065c9f793f2a7eb0bbc85153f3832e0a148d490ed1fda4e7c11180d922961e8409d909d02f24fc63e9872ca7cb07642dd87248fa7069c2da81d28efb4f943be87d3230645fc7ef9123209e09ec04793678642036401d825126ce08da9f4c27b06a14f661b985bf03b11f4e17b93d9219d1df69f287d327ca02340cb877d230645fc827827b064209449f582368efb065c0468061050a4fa48d490f50642077407582390efa1eca9f4c285032e02349f493ef864207749f6c23927d71ec444987df06a94fa68768fed032e0a1406c82230f4204ec9f3d09d05de46c29f2d195239e44bc8db901120be09e404681dd01b24f8e01d93e184a24da23e9d1231f8a44a4822912700c20a14111808b04a21f4a9efc15126da08e23bec8810efa04ba9eec4e90ab54f6e33c8272a6db4db43c653d9811a0a1417b90f51f6e43b481f80d90642077401d825126ce08e23f1c8350fc54f5e8e4822320094f568c682f721fd20563f28814a7a71d649e8c8910f0d4f3e072813902514f360f081fca6934d2411c408780ca012c04353cb81c2120405c53c9808e49ca3b5c76b01714e560309394a78f1254066477790ca1dda9e2c6b7096d4f0e1ba81c0a783)) (q (ReplayFast.packedGroup 6 0x83c1119229268a4042914c2790642065c1aa51cf847208d4190825120bd102e1a7808308160bcc3dbd1cf2252065c8d487a186420a040ee92a888174f241a780830816449c8db8fed0f42452c1ba87b727cd1e8613c822301b21e840d191b7032e023403082f30fbe427401e805123624b5c91492a703ae0dcc96a52d780a2068c06c92d726361db43b7933f0e7a206c03f92fd25a60af41268373015a075ca0d85a3097246f297ec3ff25b7180c35a870d0c7d4b5e0d192a70626075a953c5b50b7e46fc24091bc87db0fb495352ab89aa506c26852a78a2e46ea3efc04f02f250523d0d1b7032e0bcc18790ed0ea31e8409d84df85de4272205c34f2792020c20584df20223dd47bb912f0ea2459a26fc1dd04f20bcc26f82231fa63f141ba832124761f1611c932d0fbd137e0ee827905e61ec43cd879f265a1f8411c8321223e0dd40c8835288170774047827900c20bcc3e29011225e088c06c87b10f364b7c9a1932d0eaa08d412692cf2162039c01e941d0e6a01fc09d910509be102c98d44df87d2137a3e2c1dd04f20bcc95381a30f8a088c7e28051282a05e49bb80e71f3d1f1695381a303ba023c13c80610f621e6c96f92fb26864cb43aa87c5047208d4190824d1f8a4b3c06c908300a200f4056807f2556506498d52aba5560af41b981d7283616d489c848122754aae23d83ff0d6a12ac9f79138a54f077413c92a704463f14190819725534fac11c52a783ba09e43d8879b25be4cb411c8235064209347e290cf259e03640cd93130276420a3cec0e7113d0d3e04182f3224646548bf918306420a040cb834f209e09449f58236869f448c8ca917f05020c848c1808305e64f247ef80d9069e45141ba879d212e0bbc8c6434fa2464fec87381a3032e0c841a792a702f2425a1a7c28103a24ccc1b987b50fc20d3a953d12301ce065c140832102964e7c3c7529981c24f2a949c19f27e51e760c6879c8ecb09dc3b2528b81164eb291fc06125b548a603093029147034499348a180d64a2a44fc28126ed08ce0478232913b036c9dd489b89024e7244cc2852771225607393829127022c9bd48918aee4a62444c18f279d22060c793a88143022c050487384fe4cc203fc05d00fd01ee02e807a80fb017403e408180ba0202327c70f0c9d1936387864c8c971c3c32545458e2215122f8c6f90be1052e046814a841f01841074235811e08d20a6c08d02990546046815087e3018c1f8409d8116027221ac09108690fbe03183ee87eb018c1fa43f380c60fca0a7c08d029d0856030821484230184108421380c2084a097c05f025d04ae02f812a825b017c096412980be04a2219c091086510de0488436813f022c04f40a38116028a27ec6fb09f913fe37d84fe89f71bec27d4239811e08e2192c7130649152638885488a8f1c442a348698e2248fa195c71306550ca63898328864f1c4c19344f98df613e211bc08f046d219e1a092288be71be42f945ed8df217b22f7c6f90bdd2196033930e90a7222442947cf91121f3a3d4c8890f51211e444884690c3226444a47bd91321ef239bc8810e6d1dd64408774908322449d2473391221cca406c89110c11fce448880c8fe31fcc3f847db8fe61f6a3e1c7f30f851eb63f987ac907f210441f4831908220c2412c84110492176439885c90ab21cc42a480b90e6202a424c87310911cfe451873e90af228c42b484f9146213a3f2c7e510d120de3f2883690371f9440d47fb8fca1fea41ac83510cd20ce43288328f2f21943cb473591261cd23fbc8930fed1c864508720912f227c3904895912e1c8243fc8950e4121f644e872090ef226c39046ed90fe1bb23eec87d0dd91cfe43b86ec86871f741a140178e7e005a39dc73b002d1cde39b80168e6b1cd400b47338e66005a926c0d700ba4df291dc321032e0a041a747b780ba063406c813f044600f49be47b180c24ef23d7c0eb00be4bf23ccc18d28451e26034935c8f0f06949a64773812e4aaa3b3c097254d113604b92a8888f026422340ad812602b210cc0690431112604c844887fb0264226422180d2088210ec0690439086e034821a843f01a410f424b812e092a121c0970485091604b8244848f025c12342b7812e4932124c097049105a603583fc826f019c09b40ab812602aa054c0930151059604a923a82c702540b240b9812a058a044c09502d102160269262810702240419195239e44bc8db806104f202340ee82b722ce063406e877320be094411a87b10f6e224c41a87670ec202e404e80390076010c04290108ee7473c15b9167225e46dc7bb8f75281240443a8c2530ea242c23b2d29304691d4617791e889bf145c9084253844603740c681dd011a09e403080e7027e4fa401e933506ee1d343a787511122224c44087330f0e1e643d787730f2a005ca11814d262a4b5c11a810d0386173c26f83230e02094c2b1924e856f46dc0ee912f011a473c13c942521620adc82f80d304a201049b442b7a84a42c489794092022473c8db82b70817066428a9216856f00f411180d901ce0774046827900c2145c28a9211280a485a041c08901061e2415b9129230646a40468197050a0c840ee82390f6e20d43c791c928464fd215bc27b056e1d948918fc5208a449c88f8223011609440ee8235081650323b2c1970eca4d9ca108feca6fb) (q (ReplayFast.packedGroup 6 0xbbc84153cb83ba09dc09f803d283a1d343a792fb268e4b8c1079329046a08e4380824f05aa0c9c3eb810b0f9e039417e53038eca50b4041930300a20bbc9e553d784ee023c11a93390f664cb499f9385095602029e5c18d01ba018413b808f01264f2c09f813d218a41e403393d70a2e21043b790bd0e9a201c202943380fe001c1f753cb831a03740da81dd04ee023c04988bb152a50cc11a824d279550ce03087b3265a4cfc9c2941d27ad50c6126934a8ecb50b49e480830eca3f1488f81a5070a075c3ef90830f3600f4867813b01ca4e02a16d1cf224550ae240942b0366478aa15c47b0906033414e91e4a843210497953af90824eba981c083239e4f3c1779302a64f11ec240847f0906409c80e9029036601ac9935419a5ca070a9c9c12b272605329f3c18d0f661ed4996930725fe1e5c9c2814d038615f4813872720521234095901d0a3e3eda9ebc47b218a120424190c7219206cc9935303836a077413b930327ce08d412693d6a7cf024c06e818d00c209dc047932d271e4e149e48f9f02723edc03381af0a2a5064813848f20514c0e0ee8277260608d412681b527af01449e580a8a60703740c6806104ee023c3da932d25fe1e5c9c293c91f3e039c0e1814d038215f41b9902726061c9c32f8abca79f473c0418765279e088c0ee93e70ea20bbc9eb53e784ee508411a938f0ec250ac9a293e6a8430944a145407a68a40929e7c223279e4dc611181dd00c209dc04781a5280e0e149e481d103ae05f4028879b28423edc812819501c216d48138725090209c43b680ad271e19dc33e93710469501e9e493d6a75b05e40e8534d834a0dc43e0c2d906751d968e781dd04ee1d9406c87c1269a4eb4824540583ba4bec9a393b9841e08e4179831d06e14d363e08765239e020c9a680d903ba09dc9dc905b034a018404783852716075c81f85a3032a16fc2da906920d612049fdc76b1066160a9f1c2ef20b54d368e781dd0eca020c9dc87c1269a416a9dcc0d904ee4eb604793e28f834ee43e0915ca2df4b7c9d647c1a772023c13b91cf03ba1d9406c87c1280e0184073803d0276436c28b851522de45dc0cc94048f834ee49fd87c0a6db052c9b682388f834ee43b291cf0f8242329f0d175090612048bc872722ed4ee63b280d9239e07740478083034a4ee4a1693e1215604ec87f81a527520c1c178542d834a03640308277011e0e140eb81d10ae205e43cd943100a250b2a18c03d027616fc2da9115222e1c940cc8481261e442498d8407285f4cfc03f542da0f216fc8628725282a168c0ca85b5218e1c94240846d108242d440b889ca84f12841d08168a77306949dc9426a7534ea409b54278fbe1f0485553b9834a0e140eb81d10ae24ee23b2d1cf0eca509ca15c0d328534d147c4542783ba09dc9a28f8904a208d49c7876127ce508e17790048ecb1d949e75229a4521eca3b2c0830eca03849e49025200a50860d2838526754bf61b8829d0e511d9604191cf279201443b2824d015a4bf4802541b8b46075aa0cc29d019a11ec251876d0332409a97ec1a5070a075ca0d902525fa3edc3cdc3030f354bf62d18385034a07740308277011e06542da902709021db442092df102e083c25c82f325f91d9602881a503ba09dc04782350eca4ce43d983732686075c10782f3200a4bf4812925d2836505613880aca5fb1adc814829d25fa0dc2a08c39507e1503e34b902883ab02aca0d81d4a81b11a405653fb85de45729f9c1af25d94f9e7c493e71f3d4fae0d29332a7d306940e853e7808202729f0d2cf02f209343b2837303a14f3e9e48fd2a67309dc99c8234a79702b42bb8182a77b0e8420783e2a77719dc39253b9a6061c929d6c48b0ed94ea607d82f0a6fb1a049295327853a03328e7c083239e45149a28fdf231a4c9c09f937ca64f4d147ef80dd04ee4c9a9d2c60107c54c9e8c6932727fd4e7e3b8810aa64f00f4073918d00ba063404793a521ce22541ff85150e1a145c8d1939f264e46729d2c03d01ce46340c6889507fe1c349cf930111014e7e3b88791021a070c279939d8b4614da9c1c0eb031a1d743ac875f260e4f443cb812902960704179831d06e60dc29bed097027a4e2c873537b83da1bb29b4c46501594d9e1d083e2a6bb02749b28234a39f020c8e7918d05de4d361c281a5266b0744999c1d70ae2061a998c2f30606439c09d87aea64f122c42053258e421fc41bd51cf810606948e787df212e463407382f306064f248738fdf027600f43d793158ef64b8c08553138ade07521d2c3a7074a1bd2987c05104e211b4056530380a209c498180ad0cee2b441568b0aa607014413880ad0cfa19dc5a951cf810646341c291cea5fb0ba419d51cfa31a1ede386831a8f374d3c07d833b069f0dc414e82138b1e1ca2041c08305e60d3c10987b68ea30124939440b912e20fc2d44213869e473c109822307db4d147f6421381060d3c8e79127081641443a891b7268a3fb401d80d304264b543cd4213832e09e417982130076034c046827900c24c9401d80d307da4b5e3a792d58eb6027a1f6c3ed00fd1d468db830f21da4d147f6822305e6034c13c8197268a1d447f6479f8f3e4a3409751cf869e077413c840b01060bcc8e7904504a24d1411a8fc50f66088c914d3430f61473e0ee8279239e1ecc3da93430fc2) (ReplayFast.packedGroup 6 0x473e01c915320af0a3c9b0805120ad454e8bf9123232a454c891917f232a46348e793fea3a71b5426a51cf81ce44a49cf51c98cbe2bea8e0c5bd04de1c928dcc483108146a60d98370a2df15cc39251538006001444f512986420a049e8934720c6004411c50a3870e41ae147936100a209ac0be80ad059a419e33e8724a0c70c840cb814aa0af09ac7fbc2cb015a3dce33e925283ab06cc0ea4f718bbe1982025c39507dd00e6025803923911e1e30181688ef3070c20ec09f082b1d6c3c94039809600e48d84411874a0f8a129c3070de9075614e9278838b17643304081a5c6043201cc04b225607540ee82790102094411a938f01a6023c030804b279e06348dc876d0efe00e4021900523de4b1c8ff847f23ee10449324081809602048954083a74e12d2040c04b20b64f3c0c680dd011e075413c80610096020c9e490050446020409f813d215643fc0d780f1026e1454179851724021ec48b791f6810306340e2808121fe06bc111804f01ba0774047827900c2094c8ff9437287a02b423291ef007e493403d83730e9a1d4c42094050f2e11ec14e81c32406168c8f0848d09aa10548fb425381ba023c9eb92990a2a4802040c22302460714027818d01ba020499c824d015a11943bc943923dd02061118123031a0374047827900c247fc95287792532020490084050a2647da0e2cf711ee6094c855404b810607140259183225246a482b841d22a64d147fb93f504fe077401d91d301a20634046806101ce4e7c98087331082220487a847b0726474c44a934f07fe0fa407e80fb1142476a20ed1a92252415c20e8ff727ea033c1c281a5011a09fc0308787027643d428a851723c6476c0cc848b0ed620cca0d85828f0f09fc0ee877f049a0e143c390f50606504c018801d01fa03ec0fe8f598bf21bd23c3c0e700760654386831b05e64c54094477f8076033c9ae441d870a06943c381d70ae21d440c3404b838a020c0ea82790efe03740259127208a077412882350f664cfc20e90832716433c7ac8fc5044600ec09e807a9eb309e4893904503ba10743a89082883b037402090a28097012c20e90511eb204fc09e909d271643b27acc03b044603747abd2d700f5109e073810a883b09e40ee841d007646e220ecf571eb2094c177903681474d3c00e931080970fb402580a30072107493991ce883b028c09c9435007249ca051c1dd031a023406e827900c246e47c480a3207e4d3c00e80e30a2a145c835906709164c6c39b83950839028e13c81dd237204e43a890368097077406e827900c2012c83191cf014600e481f938b084d418e030827903ba4d148e040a384a208d49c787610145109e81b8045083b498c831404b831a023406e91b91f12012c9369069084e40fc9a7926501c61072213d26d20d2012c0c6808d01d6499420ec427083a418c9c89066a39f3e247db804127163e7a8e0c0eb011a03747c4825127ce08d28dcc0dd214709449ae477f83aa09e40e2877f224e41140ee825101a608d49c78761268a02847e2477f83aa09e403081c501064f3c828914b01a60e149a28fed04461dfc85190ed06061eda851c385034a02340ca813b213a4cec828803b237a4704420874d00fe0ffc2038405237246ec02b83a10a1249f41ef83e30d0249da3bfd3451fda00ec11180d304f201ec3a792e30efe43b4181938b28264274071810a8eff00ec03d874d070a06940468061032a210495381d683ab448c8e7917e838b020c04993c9038a460c89491a91fee018413f808d03aa454c0c680d723a61dfca1590f500ce06bc9c590a301ce4e7c420847b019a0a748f2848f091a478c28f91daa857063407591d305de428ca16939ea3a704fc09e90a3271643d23bfc03d27e90756894808d235209fc0ee81a5070a4dc4a1890f521460654075813b007a474c02881d502fa4db418e84292556032c249849706e2476c8f282f30c0e04ac3bf82148e7704ac946873aa557478495553fd8926133a8f0c6cf0e49474e13f80610126478406d91d300fa1d34420942b08fe01ac8ed51d3a3c20ffc203840523a6476c98786010e1a18f432086170dad07169e48083038a45fc7f693fd09bd50c60d287dea7fb449c073803d27fa452c09f9380a7fb449c073937121da065409d93fca85b4c0409551c1890612048e08727237d4dc61c281a50ecb1e6c0eb41c5a792020ca16806103ba07143b282231f8a4f3c9b882ef286150f61388724a86f05fc23380aaa86303747e2818d00a209dc0478f9f286e04e47db934f006203f407d85150a2e1bd4813901d0bf2122ca1881fca86f09dc7e28f9f01ce0374028808f27ce50dc11a543b808a042a96dd33d10fd1d960e28765285a0bbc96d533981ba07740308277011e08d499c87b3265a1ad499f9307270a01ec040847b000600fc1ff84d108ca22048845439807e01ea96dc0dd036a0144a1b81dd10e64ce421492daa86f093405480ad08ce060aa1ac2ef1f3d50ce3f28696a64f00d41f0530390821dbc3a6880728654a960c680dd03ba018413b823527ae1ecc88a930701d622020e2d42d03ba018413b808f2792024c041930304463f148128051279e0634070932710821db43c8938f046a093415382ab015a07149d785a307fe1c3429b92a509c24f2e94181fca60750b49e48083068a1d949818fc52796)))) (q (q (ReplayFast.packedGroup 6 0x23403081950f5e0bcc101913d22964e5c449513d851e4d32836d06d20a200ec7ab513381ce0e0c0d793e9063a1e640a5914b03324a948df4787816e46c405b91b722a60fa401c82ef27ee41448938197050a018484e80e70eca1df43c390ec912700ec449809d23b64c8a3c3d12727ee414484e808d20ae452c0c09133049a1e1c073803b25c944ce01d8893013a0ffc3ac875f10821e5c23d91db038646f42d191d2a0af0e240d193348ecb00ec98a43ed883649921f4c0b707d9053e33c867305a102de8a980610072023c0ee827f029e0fa414780b70eca411401d912b0706415c88f93a1227244cc03e874d268e08e411a831d049a4fa416486cb219e44f40c791b8a0af411401d9261058e1b541269133046a4ecc03e4765816e41b489540b7851e09fc0ee9057031a480c05b915d20b60e1c163824d0efd02de82b818d2406066405b828f04fe07741c18765279e41248bb93e90efe0c74126872704720b248bc87b90d6a50ca3b2c38320ae06340ca920303160a3c163824d0eca077413f877f207d480e83690a322b941b61c183eaa0af09fc0ee806120ae41b482d828f011e480c3b6876b271e1e5c11a824d058e0dcc1c381c122b9480e1479431059e1b5436591ff0906480aa18c03b051e0dcc1c3915d0efe0704126879505964cfc36a807d23fe476e2548778a0db0e0c147808f058e0b3c1268235265a4e3c9c2876101421b543659069090641b289bc067035e03321f5c28f26c50fa60a7915304fe077401c83eb225e4f9c1f4818b0322067c88f913b226e1d349a38235049a44ac1c491db058d44de822803b00fa44ac1c49133083b16dc0eb43e9829e0fac01c915327ce0fa420e5133a2720ffc2028407226e44cc38683a100b218041f1864107c214143688474883b44ac177911f208a00ec13f81dd03021dfc126841d0f0f07041b982d10d961b4432f8aa887d344bc8959045007609fc0ee808f00c20e2417783e900fa1d349a38841046a093416886d50d9644e4241913c87d344ac1c490450076420c1f490cf034651121f4c3ff04fe0774047806105ee0394094877b0f024a3439a92df0ed60e4c1f4821508f61e1c89b53e7a7ce50c489553e7a7ce44aaa24c58f0e594f6601d8407239d0fae01c83eb0316065c0cc927923d2485c1c492a58b6a075a1f5c14f22a609fc0ee806100724a94a2491e920be512c8b393d90076039c1f5837325cd512e1c493d907d700ec04780e70efe093416882c70d6a1b2c36a80cb24324854241876d263620d499f87370d2a01f41c983eb0c060ffc0b49210a89300e48a9814f254a09fc0ee832104721ed49c792ff0ec25124831800305de027c82d5449a0c6000c073809f206d5116999944183465102a21c79d20f14a9695291e927ef4d841358051015a15dc9a893e7a6c2014413580ad0aee0e2483382d0a54b09fc0ee808f00c20c8411c87b30f6a4cb499f930725fe1e5c3f093850efa4fdca2190630006039c03e9445009e4a941b9936104d605fc9f35447836204daa22d08d0382070c135837309520b4436a90c4a887019c23d809303460334148936102fa418c00180e700fa0ffc0bc847b2192120c95590c4a8830e240e853f786424d8413593f720c6436c00181c1038601f41b984a905a21b5488a543f8cee198295ed2bd06f150e655e94358cee494aa18d36104d60144056857726a14f9e16890670159053e8a98039029e4f9c8f2542d8d561ca2a15c6611235506e7db900527164fa47cf831d26db039c9b653e784fe07749a293e728173edc8029405835e0e0c9c593e91f3e0c7411c87b525fe1e643b28fd2a7cf40141c180eb051e09fc0ee808f00c24e447e993e723dd4fd6a1b8724a4f749ec9c251efa3de0b1a979d30125e54fa60d7828f07060c0c1b853d78ce64f5634f865ea79f06340ca90daa77309fc0ee808f00c24c6c3b69343271e4ee29cfd3c9207d4e460d28387051e09fc0ee819501d64db418e837105e61ebc3bd927b858e4cb48f7c24d0469053e0a791e5a68a3f12894d2d50ef5053e8a981dd029e4d14808889f2252000c8f7502985221b2c165486590ca1d44858486584fe077419082390f661ed498387e10efa219493d838923c642aa432c75120f1053e8a9827f03ba023c030803923ca49e443290111f123f4c19093950126502c11c8fb703861ed4996806725fe4e140a7847b0afa409c0d8851f019a4074148848d205147968a9827f03ba00e443290111f120c8444f93950472039c7db87b51f3e068c3f0817923c921968a981dd2792417c44f939501ce40fc4329036a6bb47a40ee889f01ce42aa99cc4670e494a961908350a39309bc19c91c8a4f3065c0c69166a34b1ecc983877ca2a700e48bf9153051e4ce495291a4a39f4b5c03e51a58072448c9a28fdf239e413c8a99279228a4ce40c6828f019e00ec02e808d270e4694163824d013a1d64420848f091a468c8ce81b30a3e4e0c87353398706463293cc03922fe4d148e7904f22a649e41c3828f24c605ec98853318da61c92988c2c7254f09b43925279870e0a3c93c92a585064e1c8d25279a2463f7c84b80cf034a0e1c147803b058e093404e875d0eb24c1c9a38237063a0dc4998918ca4c70e1c9f4524d85064c6a8f7c759013d47960e891e386e60e2491d82f3284a4f528edc2910e55) (q (ReplayFast.packedGroup 6 0x16f43d0927904fe077403090970642053c11c87b50fc20d5409e87c52276031c9c3513b86e60d42858c61d0de91e8693c827f00c2023c85880f1026e0bcc28a87a1242a459c90b84810b4a210428b8817242244be20284b4a1b70c8495450b1a4f209fc0ee8061212e0c840a790b1234203ac09e82f7252645da858c1dd212e49e4030814f06aa04f488a847f0a26443a1aac1dd04fe0c8411c87b50fc20d5486d5097a2ce04f488245bd8a3e425c07d81dd00c216f43ce851f0a2a145c8d140fba69e4fa407d833aa15745d42409176a12f42ac09f915c8f370c84a0182388b7b42c409f91668a3f147c86d813f20f1147e09d813d21190fae8278fdf016e00e41f59401027644ac86783890346075c2d185bf0b6a44e489d851f0f3644ba28fc48104fe0184047819f0ed620cc0cf858287d700e405b8fdf209e0fac2de851f2676031c9d0477f8d9a0b3a2dec27f03ba0e1c2de451f807202dc7ef904f07d609fc0ee851f070e06940e8817902f6425c3bf50c78bd21bd23bfc387034a075c147905b0e4a1dfc2da824d059a1b1c394509785de0faa28fc2ef23d207740308197029e227c07591ff212e43fc240851f240141ae9c791ee86ab0bdc1aa47c5a22a120c88c45bd87121f148f443eba0d6431c86481a323c60e1c0e881d70b7a0faa8f1d35d218f41ac1c493110712431c99d51238126061a863c1dd0346069c86380e70276227c88250c784fe018485890792246431a8d1d0b1218e42f40cb848b029d41ae8358387034a07440eb857107d70fac0c350c9a19243fa835d06b26b9432609d90aaa0d70e2486481a503a2075c2b88187071241ac864c1dd2192468c858813b20ae44128d1d19d20ae510a864c051071209fc0ee806121924d8a8d0d1150902445a864c08f018e0a440e881d702fa168c86492152432120c2da8725242e09bc0cc80ad108211b440b889d241543260cb814f26ee039c862848321914676075813b113e42c2827cfdf04fe077405b8039209e4d147e2942321cd46568ed9010a28b15d439250e79fa606347cf81392836224a84bd1e923fe47dc23f814ea09f3f7c01c904f212e439a891c32101d60bdc94950e783ba4d147e292e51125413e82790978ea2508a3e2c3210f8a478a827c0391fbe413c80280391fbe413c89580391fbe413c84b93c926ba0e1c9f55097a4c64d72827d1e50712501c13f81dd00c2023c9a2904f03ae224c14794051f6e06542da9027090249ea827c18b034a069c8089229204d3f7e05b9123268a3f7c02e904f228a035c09f813d231a425c873938b0a2a46548d191a10916145c8ce51bd875a0eac37a51a1a28a06340a780112039413e9a28fdf016e00e48de80db019e46848279349212e4d36967804f04de4fd29a4c13b231a439c1c4933583464cea8ded1bd23194cce40383eea623069499d51bda68a3f7c01c80b7237a4ffa97bc1d703a215c498852298902053a8dec05d2246039c09d918d21ce0e240d181d70b7e16d48d091a30332120480e879b23294076047828125ed053e047828106424d2205bc039016e053c9148fed01ae036c067914b237a41449b08051203a44ca914c0b7029e4f2482880d524da46f2851c46702fa02aa0a7c0b70072053c06790a327ce41128a9c04f203a4fd2851c0b7029e033c06d80d722a600e4851904920d24f8c81b80e72452417c972c387254b0a3c9d0522983ba227a851c0b7029e035c01c90a3245248ee13592cea3730e2492e81d8a14702dc0a780d7007246e48519229a7ee4572901d15d23b70a3c8e4c383274146e68a981dd016e02bc058803927ee47a4855832126d944f60ee832127f208e41799228a26705f43924787892605a20a7c0b7029e0fa67e293c9208a03549369138829f02dc8a98039029e1e1c89987511f1203447e9900527160fa2899c78727924014147838320da3f4c06f93a1204941b60d293aca03b09bca06478783ba02c43c393451f1203447e993912815218e43180d101be41a2431d04901aa45d23d7d05b01a245723c3d3c91f3e401405880af0f0e3f4c06f902501ce07741478383280a3edc3d787b3a60e04aa3d7c0b301621ecc4318235049a0b3435a86cd281d1e1e802937107d34e447db414f816e0fa40a787870ea23e240688fd28f0f053c8a980b7016602c401c93c91fa6037c81281dd20220c8411c87b50fc21ecc98b889f00261ebc3c3901d24760dcc36a93a105a20a448e4501d840e0fd428b901c8f0f0ce4558414f87d200e48a980b701621e1c0a788658ea240120a7c0b10ea20e248088f890f5e0c8406a81a3204a075c19c925d029e2bea3c3c105013605e4432878720090fa68a981dd016e224c1f493c9085b10b4073889f20be03448b3442da11a034481b43e9a2a64d748a981dd007202dc4498389085a4f241f481a32665224e808879d1f3d10b605887af2792021c44980d520da10b490a506d83ba4e54a214893a0be4e5481f43e9810e0e240ee80b107d21e1c0e881d90f3a03540639215099a0b3a3c3c1dd28821ebc9e4905f0f0e40fa3d7c1dd20223edc3c3c3210efa4d5c11c44dfa45208e21f4c8651f3d02de8a98039016e0fa43c384df23611d96352872889bf137c1c1828f26c6414401d91270eca43b489992ff0ebe027a3b2d06d07060a3c9b19051274246f489380e70eca) (ReplayFast.packedGroup 6 0xc641c850db8ce61c9242dc3a902d10f9e423885a87bb0f7401083e6a19f21f43a286c0a193014c22d83a307bd42ae4128896a13b157c2d5509782ba1f02846c81f108a17b437384f8a1070f64285507990fa2174327506d847e0cea835c5d90cb541a60e7838ca0bf15a42208552a0b715ac8285057907616a2828c15d0aa9413e94f8704a093208427d5045910a1c1281fc83b107a207c44384fb0dba1c12812c1bd0b5d046e08d850aa02317742ed80369fdb215c43f4fdf89f613e408283b5031211e40da84a70b5d3f4e27185529f8b15943924f898ade4eea7bbc2c101991f162b087c48d4b1a9c35280cc9eeb1c14540d35f06f529f60e580cc94e7221c91c4a1f853a1aca4efc6750e4926fe359896f853a1cb248ac6650e49227e11f865c9137157439248658e421b64382425d84ba2194392489385b20cd2432c9150aee287a431c2c50dad097612e8a810cfa287a42fc2971067078c122425d8cca097450f86770d0229f45398091011e1f7212ec6b504ba217450f86650d0a19dc340896f14fa29cc38786f910fa0cfc1a089bf13be0b641ac872d0e560cd414b84a30d65097633280910116023c38f8a1f0d0a19dc340896f14fa29cc2e3864f10be1f0c12e48178e0a2016443885a8fc3221c38247dd8b8e193a3e2c4db0a911ed60308805262e4b7c98d800d04211ec6048848910811ebe2bb80cd012606123d0c5690ab11e7630588550fb91e6e02980aa8eff1d6c3ff46d3a6021d62366c5df0cb51a5e2b8818887e300fc20183f10b7b4f0403e4597808e02aa29fc2910d9a125c359451f8b2e137e2748552885b06a407c80b8882b1a1423b41658a9e05921f5c09d082a070a1f4c5150a22154a1aac1a9026d0d460cd82f702510716300842307c106ee27485650b0a154a091c1fd05b60bc207dc0d50086027205bc6750389028e05c81670202154a01cc039016e028c8bf93451fda03ec8a5813f027a46c484e90ed0a2a46fc9c591b7050a449c046806127ee414401d85172376122c45140fba3620bbc9a28fed213a04ec87693f720ad028e05b80391fbe048c051807501ae036c06781bb22ea41248ae81dd22a6447c28f908d0f3a03ec8b341bb83760d44895835106aa4d3482d435586a2432482d935d0126068c1478387226e075c26291c105990d461c48351208a0d54841813b266a433a1a8c38904fe07741a8835507d240fc9c5942520be0bcc19084de87d303ac2df81d7034a227c82f4355a59e05e413791b886a3077499a85bf03ae06948ce90790f3a44120ddd06923fe0e240dd911502764314967817904de4f920ddd13904fe4dc489e92148147048c05181bb1f8a447c03280d125ba41120ddc0a302463f7c05b803906a20d5443280af04fe07743a88fd303760fa47db938b0f3640421f4c75127da46521aac27f03ba439c1aa842b24ca011c3d7435580ca4b740c08087085a0a3c1c182cf0d9a1b4c264865f17c90d46051812310c60d549e480df2049028e1a880a310c90d46051912b01463f7c01c83510b7e4d741c381a503ad0d4609180a30a7e028c9e490048147048c0578fdf04fe07741f48351014650949c5875105e6436c80840a380720e247ef827f03ba0d440d1944103ae15c405188932792061a051c0a328090d461a88123015e3f7c0ee803907120fac3a88fb7254a16f21f5c3890b7e075c0d2926d11250d460918351036a037c43193c920490d46091835506a2048c7ef803910ca02bc3a883891f6e409406a8f8920da16f21a8c12306aa048c7ef803906a240149e4853e86a3501c06a80af07d60d440d293450b7b09fc0ee901106420bdc9544351a80e03541c4835103a2075c14785710b6a1ca4a1483890e4a1b1c13782cc8a7f47fc06a905a87d74e7c7db43559fa64f24431435183ba501c06a8893279240dc3ce905e824702dc82783eb0246447c09f813d2256420c867938b029f1454396412387d6413c7ef827f03ba018404780b7007216f4091814f051e0d541a8938b2402457428b819323ee122c3b6938f046a09349cc43558a2a0d461479203027a472487f414f829e1cb2191c0a70309053e1f58039016e3f7c827814f02450b262f3941e829f145493c827f03ba018484b8321029e08e43da87e106aa04f41a883730a26443c246911905221dfa091c27f03ba01840478123051e0b240c581af036614fc09e90ff23420c8a29fc28f0a7d0c8e3b6838320d50b2609185bd04fe0184047832305924e2c900915d23fe064c24085a50a2e21048fb8817225d0b26147827f03ba018404793cf0d2e04f488a90ff2342445c1c1876d10824ee49c7881700f208d444d824d0d6a0b2234bc28f04fe0774030853f811e42ac8ae876d07064e3c11a824d059212ee365872886471454091828f04fe0774030808f279e0c8c3b6938f106a08d4126853f027a43fc1c18727059212ec88c453f83ba09fc04780610eda4e3c11a824d106a0a3c8ae83830e4e0b248bc84bb8d6a1a5a191d3e1027a1c9c3e241238b7a09fc0ee8061011e49e43d080c72276048c0d89177242a459c7ba8f77242e12042d2876d10821dac96f938f102e20cc11c82350646093425d87b126521c0417e87cd0a2e1604908853f0c0a21e225dc07905961ad425d517783ba01840a7851722ee12042459220a2ef489423f9222a277))) (q (ReplayFast.packedGroup 6 0x1c92011c963280e244401142218132025c1104911a80a0cfc37b87130132025ca29890b0abe48dc4428861044319ac338891b016e2442011d4070442008c2ae85630abe4e2c51a4023804606d419f86f70e26026404993ed107e16bc2539239110a218433293d50f5f15dc23a40238b4602fc05e80bb004602543d7940a8443150ca0389070ac64fb4412883f04424f940da82d5067e1bdc3898099012e0e341a293e1123602dca068910a7cb158c04c8093012a16bc2d584a70af6155c48584db09f20ed423889028443241c2b193ed107e209416a86ff0dee08842b4890284431c8c48385630b460264049890b0af2136c27c83b508e6129c2d781b5071a0d149f28220a80f0cfc37b8713270e23cca29898f0ac6225c412883f0ac6024c04a9463036a06140c0856b280d518e2b185ab0af6518c4c5c5771315518e2b18099012602540c38557280f0414a03540d8ce25032a30c86128bf2214385545d8bbe1aa43315455a7c250ce344942b868a1caa9f6c33f0dee1c4c446889724724e1a2a1c31927da150ca15896392c623ba4b4c7132851259633e943292c7252c37f940f28a625a44b185630e0a2214446881f107e51540da85ab0af651742b18099012602540c3855712c951762bb895ea8ab024c04a8185030215ac4b2c10527fe2592a15d42b28aa23caa2dc86d0d765166344872aa8575164a2d81f928aa50ac3428902a8571bfc04c80970e0a221442289110cda17bc9da85c32855516ea2b838905de024c04a818112415166049809704e6199434286790d06516437f898aa8b31c144428845144e4ed450d54578126025c1628feca8ab0bbc0498097012a06040c38389289b1c8c139454386324fb42a1898111ee514ca2689b0a8a7024c04a94518aea513e08e8186a81f024c04a940ea89b1bfc0498095289a26cc3848105030e15dc4d6544d8ad64e2a4ddc099012e19ac33889c3016e26eaa22c565283d510e34c93f7906a1db22a1c31927da4fdca2194450132025c05b8542a89715bc481454391e6246c2a182d50aba1bdc9f05445805a093400d81fca8871c9400d802d049a51062ff81fca867026404984cb08e950c637f94298dee1c1aa11c90b283f026404a85890aad506e363872aa7ef024c04a93f7281f15c40e78184a7ef502c2bb93f6a81b4d6c91b540b867e1c4c37b8093012a262c5099237110e4f5443b855d0ac6061c08e8a0aa7ab026404b866b0ce24f52a03c4fb09b6264aa02c099012a159c9fc5403868a5122a00c02b003604829ffc4db09f54fe62718558a7db4fb449253f7812602541778186a7eb1c8c0c253ed81260254177818727d715dc51853e98af6151a9f3c6110de94b6e43e87450d713d863898097012a0cac7b092daa7c719e43924fed8cfe09ca48bc85d0fb121c6438887c91f709cc05e82ce8a870d142ae87230126025c47986ff068e23ec39586890a8623bc13993e3053e2484382888b0e8a1aec33681f91221150e34486ff068a1bdc389833f0a86248433787068a870cfc3898749279e245c48d85cd0cd608c47f6864c8443248447982d50e2602f404c8097005a025419f866f27c21c8448d87db0cc2177c19385c30442493c01c93530a86242a9f2c55d0e464f8c47793e1279e246a9f1c7230126025c1628272a7c31c4c19f93088d7b21f43a286bca7ab289c05b8a1aa6a7026404a9352a79f026404b93d4a7734ee4545866f12ed4ee6333866b12f54ed62e385ee94f31c4c9844a7594ea19b43348a8a94eb29d43338a78a7670de49d6c7eb110e1c2a9cfc6ff05fa1c149cbc1ed111d4e560ee8732a70f026404b866b0ce24e1c4cf539189aa11d29c5c099012a13a42ac5387816e266a9bbc74709f54dd601580bb026d4dc605e82caa6db1d1443e536589b641268248876a6c742ac27c535f8d3e1b5a9aec6f70e0a22149abc84510c21b842f7535389d216642ad5349852607a410d5347a66a078414681fd0c4a0b2a99ac28d25494c4602980aca61319ac118887f267a0c92972c1ef03e21bd296ec6f503e20cea954c83b0b554a960f0821aa52712241cd860707e949ee30383f2a4f3112422792638ad24412924c091090e2102914c263015948960d583310171488e3218244a44306940665219834e033290ac28b2429485e3fa875901f60f0412693b4a42b0984908c1e3048505260d28148a41700cc89792310241480e3369114a403171c92551efa4921c128f4c34106f547962749050a3c7171c2f651c980b210428e0d153019a025419d4a1793d60eec50b517fa2fe0c6a8dfc5c7142d46ee37b91b9a4720d049ad51b786820ab492c51a38d7646863a2888a8b7b16f41f7519d8cc619dc223519582164d4c03e517f834a14ac0eb517989421ca21d6c513075a1ca430e8168a2ef1504219423984a202749b2937482930a3c1b840098912192414180d5013e1d649a387f3086a10dc00480150f62052411c5175907e225a8b3c03b013d457606d847d0e71454e04b82950199452e94a925f0cee197289ec5990fa144ee07f87d08e73017c39c513980b200da897c5e10de9216e24c885aa25741f42899076825b063c984812ca24f06ac198829506e1447e291852907bd44661c6817b0e49445e2bb80a7031144562e285eea21f15b4392510589d2155287fc0f3017143b618a830aa1cf) (q (ReplayFast.packedGroup 6 0x387c4e389c5148a3552490d44904260a7437f836713460dac4d086fd149a36ea191d4490dfe0c7419189210ae22e741ae923492430c8c19e8921067e163c10994490dfa1bfc5168a4924d633c2524c29d13760d845288dba945b0c8c19e94490dfe36241ae8e429243279ca07892086475124109829d0dfa1bfc1918a8706de28b45418a7f1e921aac0664a2da8921bfc37e821306462a1c1b7944904260a7435786a915122a2c066432394925124109829d068a1bf437f86df0db21bdc9848a2d1b76268c4d08cc70d5e36242b780cd035606941918b9c945b28b42b7857117cd28b6a24836f06ba1b7c37b86d9068a292498482130b1e1bf451684970d5e12742e08d3b03a23bb4053868524ed28b6a2486df0dee1b641a28a4926122a4c4bd926b14592a4ea248213053a0dbc36f86f70db20d14524930915265124109829d14520332549c0cd12f2495448e4a8f84a61482543cdbb0d5236f2524c21328921bf437f855d0a462924a0f84e90b1e441410981bb093a51240d5829d150e148403580cc950f084c24e9449053a44da52bc49d0caa0ec42244a49853a295c2b08d971492291c5228f1294af0a746d18f2b14aa295c5224a7b89d229be36f86db0aaa154c0a38431064e245c3254a5b94fa2702529c87d10ba192a417c85d105d29464d08a4d8d5e0332522c6af06de0332509c885108a17b2507c5c70b9a3b8a505c6a30e51272e27086f493870eec8f149c18ae217024ddc35d0e5926de274855310b614824d9c66d0ac626c61dd908c89ef1b9c27b85ec93271c8c0c28183009e02b24c0c68b0b9a192a4bfc685014e09ca4bbc67106820a9c12f494d8132025c7b84947a3ea402c20191fc91ef008c0fc88f70046515c9f649299fb24624201918a923721343d6822491ef008ca2b88ef83f218e212ad17d231a19248c942218bde00e6423886e8047008c01c89cb0442150c4c086ff26ea23dc1a2870511de1bfc37b894d1376025c04a888511061f2c12a88610e221b943878f6b1ebe3d8c17d827f03ba065407593de84ab271c4a680bd0126025c49482cb0556414c12a91a691ef008c11089c70a8626044a69375017a00b448d892891df23bc4db940f11ed246e15582190596242e877918105ee470a479c70f246e270a477c5630abe26c4a0289b28443150c0118981017a006c01682191252088410389c10c4a07f2110c94d0132024c00d8097005a45f4825825123021b4436a81fd0c0211cc4d640398046260400d802d14a2501c01c89c1129a02fc05e8099012e271c49482cb12160aac1039183016e45ec4e186b30c92461201cc01b005a189c0fe4023807214ac01c8023281e249201cc02300720884518857301260254a2789248443008c01c897f067e29bc47982d50e26150c52686fb0ac623bc4a3891b152619bc43e885d12ee2a3c11893e1068a264c543872b0d1219342e38a7b0d022a4c53780bf044218a426a42218132024c04b847304420f442578a0693271c042e6924e92ef026404b86770cc2170c2ef924f0e022a1a48dc023007223bc47985430132024c33e891b08ea15dc492491b8cfa246a4a3c099012a136426d87a114b5246e4bf80bd0132025c01686c90cbe2a3c1188219012e251c4858625150e081c8be490b803600b40fe48ef804600e45184221846246ca01cc2210a4e432c50982210a4e432c01c833f12bd00e601c82210a4e432c9a987131416257c9ea8a0f09b6158c37d8093012a263c44b81b5104a0604205c10509f5088629380390e26150c05f80bb11de243c19f852d03a6088426a86d50721088648385630df623bc110840b11fe0264049802f003612bc49089030c6219f41f1847284af15a44c94039a6a623cc2a1803904ae026404b802b0036149c090891b016e048a12bc90b0a4e23bc16a857b121e241c2af86fb0e5a0d149f040398a862944479937526ca15742ba8577270e502c9dc8039141e257c16a8099012e08c48d88231067e15047b04039817a02640498097005a02544bb8a4514a600e437d854104ad502e00d802d280f18c40fe5387a6ca1c8c9ba8099012e19842bd80bf0dde14b41d68520a6cb15ec04c8093012e02540c38725270e4d9405b87290d524fb6296863aa7cb171437c924ea70f1b0c39453658e4a02fc05e93650d661ca29b2c0bf0132024c313862f0d0e13544c9850908e1443e04c80950ad6155a865c5771325410e36484d494a302f451ac02d0431264e04c8093132610a42118470932702fc04c8093005e006c4c983e308e211dc4cbc6cf09a9264e05f809901261a04318939092c70b2c1c848f392c623cc9a9899293171bcc17848f38126025447994511315263e8ba85aa931723cc4a5898f132e262c37d855f270e0cfc3898093012a061c082936492c7503c4794023804628d44b188f292cb15bc4b2496392c6008c51a910f14a1095e16a833f0e26449482190cb04ae1c843ed832705ee0864890510fa80a243c485910f0dfe150c4818221067e1bdc3898099012e025433b891b04621c1489291b1110a14f44304a5192c6008c51a8a51121e241c9f2856128454f9611086ff12d30cfc4b453cf8d121cba91bc673279d29460118a352896243a51ad453281e28d42bb8a12947b209427c4a35a81e265c37f8093012a061c0828a3d27161c2452849118cf6) (ReplayFast.packedGroup 6 0x13fc27c85ab09b62954a05813911d1502e03380650b323eea957c4af1f8228a41ff92aea7470e140eb52af89c2049448e857327460f64320500da85e1c92219d3bf08653f062008405095212c4257812501820194012940b2032514495784e1201a3f040b185752745403603280671f6601a47ed805b011a065444c900d0e4e406c143860728854abe032901909c6159c95785590e4a49ee062802924f54abe29c806500d23f6c2a89015073610cc408931725264abc80d545187fe14daa27c39b08651a663038698a8170ffc092940b0a6d512e060802524a6058aa05c3ff281650be01480190cfa17f41f054238182075c4cc527b8cfa19cc22451f5914a1ce2093c28704f2402c3658ff0824b0054092870d024e47d4293927aa8171414392527b87fe030c035806900ca00a400c927b2006462c96a83e30c6225041678f5ea4f70ffc03280290032101420093a5200147d6386806507fe0304014801903ae23744cc8f71080a1004800850907be502c4865157a5aa400a093c12714e2049446988ad8e1a030c03486370c5e233c45d88e9059e47d41589180824f29c429680c1024a075c386801500d601a4033806500b622b491a898722b644fc7e590d522c211fc17b80db024e455c3939163050e4c7493d4a898ac616aa3dcc67d0cee2a22092c319024a00543dc853311a6485c8b788d6a83f00fc03e83c10fee1d3a9fbc6710be54aa61628390a0a7101c88347b98f72049400a852d00d600a400c88d3080a101c53f863107c647b23dcc1250f7218bc03480651fb23c4c8fa47b9824a234c00a806900ca00a400c90531fb240041f18f130f71414e00a806b00ca414a90bca7f210f19f446b412594e20492829c40120053e6e0329000948301ac5208405080e42ca520c06b00ca26867ce84011f3526660338065210d0496293870d002a0194014801920a61ee490b852d07c604944fb8a392552297a092c52d0052006400a87b907c61c34092892f00ca24cc954893a824b1ee44cc86030c5604944c384af13410496014801907c601ac033806500b608047d790012006049423f839508020fcc45689ef13f21ffc1de8734933300a400c83e300d60194520899927ee081c8009003080227f29fbc065130e4aa61dd9000948329044995217802a414c3dc870d0052006429683e327ee27dc4f789f9130e22b406d80c300d6019c02d8019004e24bc1038203040201bc11189fd0c562804256866d25520ee4a0690fd21de0fcc16587fd04d6485c81d540d824e049497a52a98ac643ec846813d25514fde03592d5880a101c8f647b98f72250449b50538e1a005429693f725aa414aa05d3df24a5414e0348029003246241f183df0c62414a96ac0db018201ac0348067080e00fc870918b027a04ec23f8395227e42441f781d302f21ffc96a904aa80f1d343fe83eea7ef01a40328fd88eff1dfc04f53df805200642fe83e2a7a71a0c3924a7f91ba12bc47449418c6a18c449784af128129c618a8f6a8f73189c31887b927a612bc4d0820714fd0fc61ca83f08f73189c31a87b8933326641038a7094832904103898ca7a726541038a62a72726545318207126d47d645d91f51189421e83990871f2e019c032938782723eba843c06720e601947e55073a10e04f409f9072a10f421c09d90d48f3f1e7c10a5365818a133c4cb92b8a61304ec88052ef8a0e1c924cbc0c5132d49de06284d5099e1b5444891e0a49f019c0328fbb1fae04e47d1523f8ad605740c1523593ee234c0de89cc802b1c3400a51f5840e238a8e1c4610e4946162ba857707bd460e13082c6a2f70d641c751378ad61c92865c06900ce0d9c821c2df06210056296852700293dc6035806700ca43f4801813d22b5005606280c3018200a401280191ed60054315863107c6432c2678f2b0daa1b3c39590431ee1432e035806900ca47e48c7900723e2100c49787b9930e081c4fe4015818a01a4033806509aa4814880918f200e432c00a91eb05ee23144938079130d0056032900700d2463c03591f900ce440406080250e4e481c1438607091a1ee4896808d032a44dc1c391cb01b2088c3da923f002a0fd289bc067220206540468065200e3d848af80d725dd432e032900700d2463c06180c103ae0b3c7b091cb044622ea82bc6fb27c1414e0618681208607e416550438e4a22441c84f7186e20b648f082f10aee04827b5c06900ce3d8e16b830c9ec3019c0329101200e04f48af4f5f80d601948018223238d3d264d990569e5703148214f1380d2019c1ae830e9c3f1d4c401840507de001c03e47b584f21ed2549c279247d2a2e16f8336938f03540cc8541013e4f4c4e34a878ad60622541c4b5285e2062528c04724c91fe63fc8810949b4a240b444a1894205a2524c5df0cc5291606481d6945b116c1d18446938f039c0a6487384fa034c98d48138a9e1f423dcc35922791e3e0f58218847310d434a8835102500161908251000a052c0018011047100163c792ff271e1d7c1198005013908e613b82388f4713ac1d886f4855f05cc87f42a98ad210e428f4235832a03ac09c93928423018c30380910c92077411a923f042221cc3d182af0fca1a5211ac2a9046a1ee499687e5270a0acc34a42a985560aa49fb8694934706f4490ca810e150c8e37e86ff2892084c14e83231242))))) (q (q (q (ReplayFast.packedGroup 6 0x2a2a2fad0a700ca0e7c51c90072816019438685b107fe1c94175850d27be1bd480b85f52916523650b8a08a91717d4a44c67d0c81484e8539212a2e715849ff50a794720e7c853852322e5520606286cf08aa13428b9c403080e0ed41ff80c500d6019ca4085b30b7e16e48899173027a236439291e10776134434088e0a90301ac177912aa14f28e41cf90a70b660ffc0358029003252048f992d523e1521e8af840522b545ae8b4840522d5483e90e85bf22d947ce28483e307be1a0496f50a780d6429c17791faa14f0ffc20290a70b72148c8f951d7a41e476c8eb51f3818a51fc8f9870d23c21c94a36c4d121731a0432050a7a43a426e2848a7e9473426c85c839f05de426c0928a6d214e298c37e8705110a207ca36839f07fe01a40328fd92012181c8058f2b200e10048008509147213fc2b08599149d429e092839f07fe4eac84d839f28da42e41ff80c500ca52048008401200e13543128a5f0776429c51c54858cfe1c92a40c2ef073d51b6a369213873e01ac03282ef2005430617b9212873f43041cf806b00ca3e74a36d09b217143061cf806b0b1e43029d1ca4125d30ffc014801920ff18041f04f53a3c213421cfc39f08060ffc7a9823920fd42ee1118936a0ff0ffc201840520fe42da85cc8dd00f224da83fc02900323e8e01390bb14fd3d4e1ff839f080610142918f5314fe42e27a9c5230b6641fa7a8d2e911010e7e1cf852b02490e7e84d80651f4601941ff850d073e148c2d885b329010e7e0328f9707fe29b4a368fa1148211fc7a88f53073e180c7ccc6010c790e7e458839f14c53d4e060806501be03847c88f950712075a7a8c06700ca3e3c060819b031e3e649d18f90873f01947cb93891ea601a47c980671f1e3d4402d82f5073e3e9416993e6a71301940348f9301860a1c14282791f4a3e649c48f94873f4c6c98b83f500260e7c1ce930505f2520a17ac607050e4c6c98b83f500260e7c1ce930505f20bd4a41c7050e7e220aa40cfa1148251fe9ef8724a8fb0ed42e185f70bbe297c53386690bd9426e03285a30952426c092947d1f4251b61ff80c528d951f62d182ef024a12a484d83ff018a0194803947509a951ee2e386690bdd503638588eaa5bf009400c8a93a4a60482304c7250c0b030c36886410d060b2a076c27900b64e143b68a930e6a4b7c304860501da03bc107873f281a220c38288eaa8f30314a395477811a228aa3ac537214f141c8f0509ba1360bbc8535473a3c21352a38c5c50bd951be9778536a8db133c4cb92d3a2de14da84dc4a907fe0494062806b213642fc96984d4a6cb115c81a52d380d201ac84a90bf0daa428411189450e16223441f85a90aba478284dc4a907fe00a400c8027080608e485b909b2177141430083e124d607f285ac0c103ad426e1ff8403047241fe53f90b68473031426784d50daa3cac0349467212642ec84f80d9044608e490b90b4847301a48498607050e12340339075018a133c26a86b5132e030c060805b004a009c048839b0472190c324909b048a0934969872526ca06542bb816320fd485e22991e0a14f12a41ff80c500d6485c85690a909aa133c20190a728cf11848f052178952485c1ff812500d614dc28492772255485e1ff812500ce485c7b884030a6e1424a28d0fb274b04f48ac521787fe0494a2885368f6301ac034806700b6100c01f918b21fa456c14380d7031e01ec3a6874f0f621d6c8fb8457013e4162895d1f91ebf100c8f84a7f805200649d247b58f6a003c1fa48e380d601a48c586d51ebd12a61ff812500d601947e084a920064b5447193ab2151238e7e0806500d612a4801806721fa04ec08288e28f73180413581fc8a031ee439244b188da1c92254ca7f080e3f0425484b1095e0ffc092806b00ce485c280912b2756441c09e9168a2570494060806b00d2019c014801903a6075c0b6817b070a28a439287b907c2441c8cb9209113244c2514c7250d0219ec5144501a42e29fc2038fc1095e0ffc09280c100d6019c895946903a651b409d91070a6e1404a33546d9f8229fc90b8067225651a406081d3080e12bc1ff812500d62904860850d0a6e519ea33946b8aea17f4392512b827e04f4895546980d6019c86c813b2115519e09280c1005200640e985750a1629de39283e10f73199433e87b9152229dc2e38a130e15485e53f921711c551962b4944aa8c722a442048e3880e12bc1ff812511d6235c3858885108a238c4708537210713842b9908291c723a4a3288e30d46518aa32c5c50be1518e03580690c46170c2ef85ed0cd22392a21c71b0aba158c2af88d911b6138428583d911c217b42e185c70b8a2394471869d0882196a90bca7f080e049447588d7242e1c2c442888d103e20fca2185ab0ac62364a28c11d1169510e08285a709fe45bc46c412d85ee0a140964a7f80d63f0403280691fba019c7da84a90962030453f8fd103a6075c1c2900f03360bdc14288991f8605bc0b68f871f3a022c072930494ff01947e0806b00ce3ed40c7812507fe14dc0348fdd095212c453f94431f3a039409c91f5050e09e481186cb1fe9510e2839067281704744804a7f87fe04940358fc100ca14dc0338fb5095e29fc09c8f9d023a2472957c685014e11e27e0c4af024a10142008fc115221c2c442888d103e20fc9578a470ac6) (q (ReplayFast.packedGroup 6 0x1947d9840109ba3ee23d8c23900e20ffc035806900ca3f747ec8fdb08023f8426ec5b90e1a28b211cc3ff00d601a411c84dd080e1ec48c59095233e1c3453b8a2d90e61c923d8ca2d1eba1ec47bec5b90e491ec67ae8a2d04720ffc3d88f7d00d63e3c281908a9f1f031426780c124a6074a7bec23907fe01ac93b915a8f6303147ae83ff09aa133c51684dd007e08e41cf806b036a3df44718f711e561ec48fe4f7d8326035c06284d5099e01ac033805b1efa41dc09e90af1e561b5486190a1091e088c03d874d2492210485e808b26c93df606284cf25de4b7a7aec4dd080e08e403591f905de42fa53bc0250032141c09085710a6d28b626e840704720ffc51682ef00d642fc3868872945b137401f8407047201c41cf83ff018a030c035806700b6009c89590fd0d9e52043da819d09a247dc8ad86850cee11a424380d7048a41648d7827f2516094416591c690e70314367946c8f6b16fc4cb44dd847201c403591ed05de42ca259c88b0e1508e6038806b00ce100c20284dd047212cc8958a2d21f512ce202840300e221cc11c84b3099615bc1ff870d21721c9227ec279114508e626e8405080601c41ff84fd05de08e2281c0c50a06135227ec3ff00d6019c89590fb24ee4e9226ec4b3080a100c1cf848b00e20ffc062806b00d2019402d8a77033a13f4895918909ba135479586d5128e471430380d904461ed47c644dd8916137227ec3ff00e2100c20284b309fa3d74265887390e642da7aec67d04721c34a3745038e1a51d211cc239216d13f61cf83ff00e2100c20284b314ee122c06284dd09aa42dc201839f0af6140a26ec19d0b4614ac29188eb11b21c2c442881f09fa137426d8f5b8256160441b87828a0701ac03385210a061c347ad874711d529de2bd80c500ce43ec88590750e1a23ac53b84d50e16221440f85231eb7236417591f309fa136437a4a778e1a132c29b850728f128b609e85bf22b112ce202840300e20e7c1ff84b309160314034806700b642dc83a9093047213440ce85bf0b721b542fa9089213e40cc09e808b1f1912ce1ff84b310e528a629b85030a4121ce202840300e20bbc8f844b3818a133c26885b923c10f6688f84ce80e30ffc00c802920fe0ffc80a8070841b019c0328193033a3ea2038c39f145a429c1ec820d0b46122c03280711f423fa423285bf1efa3e440688a7680e3429c386839f145a0f6410684b3033a15bc24583ff00d218244398a2908ca116c84c8f5d1eb642948628091073601c2514c06900b640e4817903108a216fc81b902d012204f47c6487387fe122c2b784b3033a1c34304887309960ffc300864090e721cc85244b38ade0ffc03390a920f508361ec839f145a122c85383ff076a019c259823920f60674514903901db11ac258407184f2088c06c805b1f1a4c6c038931701da0fd4008820d260928a61ff83b504721c3443990a50c0a1c94282927c90e7033c01d80692132016c00c802704f24a2c12685018c0207f2259c0650916019c7d08f8f1fd21144232819d1f3e3df406284d500ca01a47c9805b1e561b547d28f9525264c5c43943d9873e28b424590a707fe101428083d90966168c93e44b380ca3fa49c480671f1e067402d84b30e8203547be846b14511d063a084b8896712cc53b4fe9811602447be845b1f3d29de032938900ce3e3c0ce805b27f51406853870d07fe00a400c83e30a0240d4282900d0a4629aa280c02900320ffc1f18505214e1c341da84af0a0128b685383ff076a0e7c03580290032409c84d90bf0e1a28b42d184af24fa14145148a76945b01ac0328f9d215e1c340339077033a120406d83ff00b63fa4516876f1036180425c90358d6a19027f4c06b07fe420484593a300d615ec2b48fe9206a116c2a984e314fd3fa6035806720ee01947ce813d215e067424080db00b6022c01d876f0ed64a2c40d8797253212e40e390a10d6a0dcc7f450818a7201ac0328f9d215e019c83b819d0902036c02d90810ede20dc2c0508180d600640458091011a40d485e908102de116c05550af80d201ac84a8279050a0a1c85090af218649ee1c186cb1fd128b6062806b0116024481a8a2d2179426e1ff909aa42708c491547478e8e1c2a8f9c06b00ce1bbc29050a7a14e409e1ff902721533d4c39250a780d6019485385091f2e42a420290aca14f0ffc813947e8b0720dc2c1502787fe406e2828a7e9ff71bcc2904fef8e8e13e27c6c0d9044609e442087390e9a000c03d4f53818a118ca1784d0947315bc1ef45f580325214056439f94720e7c1ff8065214e17d42d985bf0b7240247eb80650e1a3d4c3048ffa9ea7019c0328fbb031e03740628f5300ca405480c872500ca01a47f1827900d64084061805b004e5204342867708d2409c1228f8d090a3fbc02182512515405628490148beb429c1cf83ff00ca00a400c92130bea40ac20091f320313fa606182ce8beb0e7c51c90a724260ffc2da85b10bea100403280290032406c7f491f32001406e0348065005200648f98fdaa02b4f7c96f4fe980ce019439293df1f663f3c0c7870d042311fc03294891fd209fc2ff86410d8649ec368901b202a08447f954898186009ca4482450ce619d432054898d0619fc32053df8a124f7a2faca390b621c948538065200e1c341ff85f528171a04a444a8b82ba) (ReplayFast.packedGroup 6 0x1c401e80b500ce43f409d8f5723f201a48c5857b024a12a45368feb1fee0d1417b830f13293fde03591c7036a479c1c389d5275a0dfa7f5c28700e2019c03588c121fa04ec1ff803d016a3d5c8fc857b095201a485d918a9eaf01ac06285bf1fd6135482c88e3019e3d5a7e1cfc314fd3fae062801921464aaa460c3ff11823f963868029003229fc300850507c2419c32048c1816a01c408283ff0182230493e81d311d315d41cf48c1816a16ec39280b511820e14a2448c1816a0a1c0388fe50e1a3fac09d88eb036a233c460852311b1239617987b69183421c474870b110a223c42287f111ca23047f9c2ad06820e02472c6650d0619e447089c311c93fae035806720a644427f2c3ff1113031406087b50b7e074c368d253099d04360618029003250bc16686850d060f82074c0c10aee4c4a05ac28700e201ac05a915b01d24544086826b018600647fb80a8841f1c94100c6d105950436035810528d200f482380cf021a1d7404e824d00d6019c86c80692286030c16383130706231417b9164821b01ac03390d901ca01a48a1810528d200f41ff8775260e04341a884f322ca29fc8ed9169080e45c2074c071016a0a1c035806721b20394082946900d24edc8a140b580e20a1c01e83ff00d601a4033813f040222247f280b5031e064487e90e5222243cc203941d0446441c3a6874f0e1a4bec9718a7f09e6043400880e9041e4e7c4754fe5850e01c409f806b00d2019c7f2919f222247747f4cf5128393f961438071027e035c01e83ff00d601a403384071132070c3ca933f0eea3fa4a0e90e51fca465a7f4c06b00ce47448798fe594fe3f860728fc389e60432444c28700e201ac0828fc31fc23f9444492d50ae21a5c98787249fcb3f8444c8287080e3f0c038813f01ae00f41ff8fe501ca063ca0c48998b4622627f2c06b00ce00a400c91070e1a46143044fe19f860804143807100d601a403391f9233e44440728fe106e60e0c860936e9fc30ffc06182c7059e19fc38687250ae23f762ba85369f870a1c0388f9d827e22d27a8c0e51ea13e4e28283de9f1f15a423a49c791322432444c201050e01c409f806b23f2226446e47e38eb602721dbd46523c108061438071027e035c01e83ff018a030403580250fc6133c26a89c7147247842b985770ad211840b188a7120a3e3c1db82010eba0d4c36a9055044623b2100c13f01ae00f4035806700b64cfc03d941d04021b548794201a60e039444482010e6d3e3e06180c100d6019c830910722620d4c07293830eba482498383509f0f4de4a0e4a39818a0ffc4cb9339099d271e06283ff09aa133c143806b00e201a44e3904d1453119c8f049c780ce01ac03490e501ca00f41a9875d260e22023f1c7e307fe17d62dc85f48fc70a1c038813f020a1a5c45a428780d6019403883ff00ce400c7da80e5050e3f4409c818f02564c1c3ca87e3138e407c2dc8a3901a228a251cc5a300ca01ac0338fb5031e04e40e14a298bea3e1a4e3c5a300ca01ac0338fb5031e039409c812b260e1e5406f81c28fc7019403580671f6a01c480182871fa2063c072813902564c1c3ca877b07fe1f8c80f80df038622662d284a88fc7031426792e30eb6019403580671f6a3f4409c80e507123e1c232943b2025140e04781dd0e690e26020835381a2027a143c06b00ca019c7da80e5050e42d41b9806500d6019c7da8385201e066c0348fdd07123fd413c82f7025e1e043f18352850f01ac03285bf00ce3ed42da9021033a407c24080e50a06073c2b880691fba030c4e38fc3011a0a1c5148ff501c22264982900f05e645fa514cfa50e490a1e032806b00d23f740618279050e3fd49c69022938f0194035901f00d23f74061805b02de3e1c392808b0082035404f8fa50eb23fd413c88408a0701a403580651fba019c7da80c1004a1f4c0e881d320420e241c285bf033a3fd4807901f04f2038417b848111324c147e188ab208602e211cc029003215b451c4211808a271a038c071042228a411c83ff018a133c38685031f1714dc516c573073f13842854239818a08441ff8a2909aa08e4038839f00d601a4033806500b600647cb90031fb23ebc800848b033a0e5479586d5128e3fc430383f5100e3e7c7c1943723c128a611c807100d601945149003200210048034a2980e208e45168211073e15ec1ff806b00ce1c345144f8580d601947aecfcf1faa10047e847df88023f823d8cf8b08023e123a0cff308023fe2108c23900e20e7c06180c100d6019c032805b004e168c3d88f8f1f263d7410890131fa23ed47ce85bf0e4a067480f87df09023e1c045804301aa3e947fa82790e824a2c35b824d04a2408c7f58653048908467ae83ff00ce01947f28fb31f9e06742df8725202e14ac1084fe59fca16fc3868f5d07fe21ce392857b10e53f96200848b1eba168c06180c100ca016c5168a771faa067439287df1f163e947fc85838b063e7a7d2c6d124c13e7e045827901a61dba7c9cf8f047201c40358065200640047e584010b7e401a7c8c06500d6400c24585828beb1c9406284690bea13427c7c39f0af606d403882391eba1c941ff852b10e509fe13c827e9ebb009400c85b90ada15c40908a2c94ef019c0328fb3148310047dc4a2d80ca29047d048738e4621cc2e0427f84fe3f9226ec3ff00ce))) (q (ReplayFast.packedGroup 6 0x16cc2c1818f01ae08248cd8fe9041508262d1807105f204ec05a840301ca122c14385230f0614ac46c883711d61604104870a8b0701a402d916d2282067424580e91f1a453a17cc12700e200541ff80650eaa04e4386878105f216fc2d985b90f650be603280b5024e01c400a875502721e047c285b505f24064200902a85f301c400a81270eaa1ed409c87811f0a16ec39280b50916067403887550272049c7c282f9002a1e042d180c300ca016c7d287410f72160c3d847b9803250523dac1390f023e142dd870d07fe502c39247b390e63f5a3c0c10507fe0314060870d0a6e138428585750ae6074c2678f848eab049c00a807107fe1d5493e810509c2142c2ba88b48eab1d5429588ea8eab049c03880e5016a148c46c870b110a207c3aa840108fe17f42d1806511b6161480c819d1eb51d56385888b1016102429188d911ae0eec47086998d02490a2fec56109b613e2040c0e511ba14dc2d684f301020a1a281c4d90a410826442856109b60822254d42f0bfa190211cc3ff04710f668ba85ae876f063c06e873885f301a403287df1fb503a606280e885eb16e426a40e98e1a1b5430280e88417063c07292f3050e0d448eb412d87fe406c2ae80b5080a100c00a807101820094386812d0aee15a42b98163226a08d449189050e16136c7f74209903e13e2096c0b5080610140349199031e035c2ae8071007a0394062805b005204b42b5844724360244242839b11021ce43bd87830e6a201c10583f4825b005405a8403080a1c347bc8f7b00d246640c780d700b60064055906501162434491870b111a20fc2d4848b025a3e3417a920d23aa49ec90f408181021dea00ac071020a00544cc8065016a0ffc03382091f5e100c20290fb09524c22104c071002a04ec093806500e2041400a8999016a0ffc7cd8401200e16fc93b412780320ffc0148fa2802b02d4038806700ca006401380151f5e03940939007080211fc8008209033a0be47f883b700821ee47c143b780ca00541ff8071024e401c05a840120020edc3bd92e314fe01940338fe11f5d0be603280671f5e01a47ec827901c247d2104c209002a019405a8127200e100480080691fb201ac03390090b6a3f0417c8995061e1c9c805830d0c0e1bc43118a6285f3049453680652012019c7d780691fb201ac17b82f91ffe1c144428727108a402c3038a6328fa188a1dbc209002a019405a8127200e1004800807100ce3ebc07280691fb201ac1a88fff050e40242da8fc1024a29b4393900b0c0e298c31186f128fa0c34424899511160be43824209802a0194093900700e2019c7d780e51f96063c06f88990f6601940338faf031e04a63ca81c2824f019403380151f5e0f6409487810f064a3441a82091f9622940c781270b4616cc7c89008824f01940338faf031e02d40348fd907fe0314035805b09aa3cac09386d5128e3fc424680dd0ed5082605a806500d23f641ff80c500d616fc26a8f2b0d6a049c4a3848d0d3104a61ff80c5076e16fc2678065002a0ffc1db85bf018a13541048f83242e04a2104c46704110ede032801500e2019c7d780e51f96063c0954209818a4aaa094c0b500ca00548028485012201c41ec9001008a0e540338faf01ca01a47ec83ff018a016c09482091f961ed42df84d5024e1b541db8ff11f7e034c0ca938487b30ffc06283d908c21d54a39420980d201947ec80c300b6009c407875b0a0610d47f38643048a0934130809d01a63fc2094c041011603940c7835301a21d743ac93070e6e210410481288eab01c4032801507fe1d547c1804100ce3ebc07285bf1f96063c1a987b30eb90f661ff80c5005200641ec47559ea6031423284cf047308e43924015802a01dc45d4695805200642358f92802b02d4202807107fe01ac0348019004e005434a912b231e50748e58a7f0c02141495381fc8d2b01c400a80b508060ffc06280c300d2409c8c4941d238a4e6436a826d01d33df426a401581d2005403880b5080a019c88080e50e9e4b8c01e83ff1f850056074801507fe12a606285bf057b133ca3384d4802b005403880670e9a4c0405a840522be440415cc18f021b0394095401580e2041403383ff0e9e1d6c05a8405080600f40628f531efa133c26a88dd08ca0ae4086857b002a5034442888d108a20fca2185a8857343541a9903a821b01c43a6930101ca04348b08287833a04aa086cf5100e103a63a69301016a1014201807100ce47c487d80e501d216fc440915881d302d42018069231210148f887550e7a1d3440692fb07fe0314061806b00ca009c26a8f2b0d6a1b544a391c5091a181c13e822305724ca434a824d244646b205ac07107fe0314035806900ce0a1c05a88c1231643f409d810d25aa47e42df84cf09aa3cac35a88e30daa47f48e3827d01b250743aa873d057a0dcc07491e0821b01c4033806b118243f40728287027600f41ff810d0ee23f0a086c8c1050e01c4033806b21fa04ec07283ff007a02d47ab91f901b612a42da91fb033a12043e485bb1156471c1c3810d0e4922ae03580692316016c111827928c512a6460828700e2019c03590fd0276039425491fb033a04ac14388c100d60ffc038803d00ce43f409d80e50ef64b8c7e147c980ce01ac87e80692316016c18791e7050a0bdc45587c88953230403583ff050e) (q (ReplayFast.packedGroup 6 0x42fe3358667198d42f6333866b1a5d1efe3df87eb06f20e041a281b5066a0624115809b04b542ee16f8367066d42e616f8367066940ee388903aa16f1bf437f8db8a1673d3c3378d40a15f158c2af8efa84ff00dc172827ea15342a477850ab8abe4a1a854c66f1a1d429e853866f0cda34ca853cf430ce234fa7d3cf431a7e3e9c338935aa14b04dc29050a39dae157c77050a1980a157c5fe412d825a0cd21ecc34107b1427e19d8337052a091284dcda70abe367284cc67d22dd42565de855f177d424e16f89caa10f0ed4285480b8cd2202a840c56709c6016402a850aa0ff0a9c92c507b9e02003c68b50798cd23b0a6c6cd8d0abe363a68acd150abe345a431c67f10c52fae5f5855f17d941ae0da8a388e871d0c38250658cd247bc8f150618ce2218282cc3bb20ab28f48f150538776238451eca3d109541462b88163067521ee380887aa09f1584767504d87763a12823c5610ac63c725fbc5610ac62fda821c8470fd5410602c83e2a07b08ac19d503b89b6407a81cc341112d40de2b085631d99202e3358cea8f931c8c3e4880b206b12743945033862e0c22818c36b0e5940be4278882a05b171437e924aa05722149625027868a4b0a1ecc1bd07b1408e3f89372a03f1bec9b1501d8df21c1a80dc6890c951ee62b587b8a02f19a480b50199dca19c468750178cd6342a5f0cbdd0ac62f8280ac0510155404e3348ee8a01f0d14397500d89e205842aa500586ce1cb227fd0ab09fd3fde1d4849908913e1e26d8f869fdf00544fb4feb8e1e171c3348f57a50a17ba529c70f0b8e19a4529447985623d5a227c44f092211e27f4d04f0b55046e2b983db02353f961a38a389fc3005450249cd802a27327efc01513fd3f6e06481369f8719b4a304fc19f261c2a7dfc4af0d713ede1e888a29f4f48e46de4fa589d600da7d1d37f0e091f7633487dc9f3f129c4514f9b86ce1cc27c9c577110a223440f883f1fbd3e467bb86d69f1b129c35c4f878e1e173437e94829f0b175c3114f83904a212a439c49d052e092c01a844e902f1bf440b88729eff06a407c81629ef70d643964f798f46113a7adc86d0d713d5e8e5914d0b4a47327a9c03705ce3d4627686f49c3f13b40998520950703849d74839905220e2540ce132406383a53fc5af14ef4a7c3854a39950248e2516c1a101990f9e1f385ee938f199c7a348fd802a23f24e1c01513dd265e37c870f0cd2171c83c49819e9e19b47a248ad85e622b24a3c0db1505001613d8004838b01640e243eb81a20faa486c197203923ce06d8e1e84af501412b48e380c23e7a470c6691385237606a809e91830a3c91048ab81aa4f62119c2810465225609f88948fbf15ac3ef48a38aee4aba44cc2912719222633491e290e7199c4c048378ad647921aac0f906a9028606780a0906b19d483544b1835a12c2040c6150101204e38988f282cb06b40b247738cae1dca15bc293056d2036225844909c60e8c285480b8896112401a83af20a209223efc15d0aad1f2639187b982ba1554379833a8f6b073c4e047b385be0c223b4c35d0e55003e338911480031da4000800f0b791ec60f0821c8f0319b42f64779a33a19723b3c6c10eab468438547418de60c3234ac38522fd182616c83368c0b166488245f58b0617d43368ee48beb3bc42c1c6670cd23b9a27ec33b04c24a7226ec3bb18d500e601c86ba8963040440944a9885629421a9c1e303f90be6271855484ff1bd41d2820b8bc600da104c56326b9052e30b84a0825b07a43b341278cee179421f865a81d315c4a4240b5807a036403d40818dde07ac146821a80e30234075819525e9005603380650102005405a83ff025a01c40938fa9111203a2093c3ff018a00a400c820b07fe100c20281270182019c2bb814b03a643720a5c0671112118486b412787fe0314a3983ff01d33f940934071825a019c0408015016a01c41ff8069029600f42018405027e09fc10480e928f243a4820870d0c120d4c7c390f681d30ffc033806900b61c8c2b4944b05f2118422990e3207a433488480e90116121427e90f085f315cc1ff8a7f024d09fe1ff80c500520064105c4cf20fe049a0a5c1b5025a020405a8071020a0ffc062806700ca00a400c820b0296133c0938fb907be271c2828188829701c4040806700ca082c7bf8041011601a47d581b5025a005405a810507fe0314061805b004e0d4c3ac93d10fe608e44e38fb9132e13548f084610ad2114c7d9944b1f6e0e547d38485086a039c0c688a30296190c074827f063a092a11cc5770311082e040812d016a08261ff8a39024e1a5425892e8825b020405a807107fe04b41048403007a16e42d985bf0b46019c39285f51ea6435c886903d01ae04fc0c98778841304b40408015016a3df41ff8f5309b904b60408015016a0ffc093870d095202d40408239024f019c53b8403080a442a040c0b500d6049c17c8403080a082c040812d22d616d4907819d041104b60408015016a0be42018405024e082c38683ff00d24664038813b031e3fa410491d5243a18142d887248103005405a82f9080a049c105870d00e204ec01e810507fe14dca0684e1111a142c41f812d0101082e1ff888900e2049c00a810507fe031410584cf145a49f22c0c5730a15082e03882f90276229405a8403024e00541ff80690b46) (ReplayFast.packedGroup 6 0x3efe24e8f78897b12f40664ebf86d21cac14b889290134a4c4044b238aea05749fc480983723efc40491e51d9d20267df8b2323ca3b4a204c80908112c8e7df852d0e1e4dfc8b886f90372405c955871f0aba479416c8e7d164631e475f8d0700f20a9c08e82290f521efa8b8c2d91c7245c471d52ab85b24aac97a91718ace04740ae9170a6ff1c3c7df81b90ac61be480b91e525e93efe0dc937f1dca1be40dc937f0abe14e47df5389868247a41bc81bd054e2aea9bfc1b90a5a4dfc80b9388a71b157c3888d191916408c59953898abe1c4429392aaa7070e941f0537f8df6405c9c184db0df6157c82c937ea707157c3888b271c7e31f48118d0aa6ff157c3888e2926f333d4588902318d5405e80b90189f7f40647df536f9946408c5a753638ac61bec9b153658df23faa7dfced30e223efa9b1cb3d192a348c8118e56a53f3c347278d1b166e4a7c64652ab964238e46828c771d864a7e37c9022a3fb13ec411881f0e8a20ec35c91e7a6b616a281cc2d925393fe6387866b207106e68f2937d0371288637b94608c8b1d143f645dd8df6158ca3043d9868a224a0dcc1f5037e06e416c929d02b20b640fd9199142217720dfc3591126438c12241b9a32e191476386451da6191416c83d9253a05640a391990c62343c7fc871d1c82430c5118a251442320492b82a723ea0e4c6c386ff0fc21fac416937306f221a43e281b9037e0d2c2be93bf08693fe68cb903707b21914388863105b24a740a393631c8119161ec9197206e19147fc91971a093fe63878631232e47f47658e3918ee1bdc1a082a70e4249643e1834512b73fe412c464585b20f6494e814712b6479c3358c1d0c62430c8fa862519721c2c68686ff040e221444585cd105621543e286450c15256e37d870f232e40dc4ad929f1a0e31e48118b22a53f38ec4adc70f05b20f648cb929d02b2051c0fd9199206e18c4955936312b617762ee929ea6c71bec1a0886110fe1e9c442882910d215ec50590050e1632147778d8b054e489a9adc689242d4ca637b834110c221b43f482ad28524dcc86786bb24b21bfc0c8848301be1a3c9cd43d987b24a4e1ac92619126438c41943d987b242a49308ed31a1e390438886f705b207ec8cc9197206e46e48fa899d25254bee1588766a4c3498416c919903f6256c949526187b242a4387926125570b648cc81fb139e4a4e2ee92faa4c31bdc8cb903725550f661ec926125263b82930c3d91d9a47dc8cb90371d8242a476f86fb09b6342471e926106824c4e43f925910520d14304872d028e4fa21ecc3d91da60f6498992931dad4c4e38783d9232e3afc8549197206e1bec97a4b4196821bec77e43d9a32e40dc1ec931325263bca989d1971d8e1c4485486fb1f7f343c6408e4120462caa7aacf151a7e39d45a98cad0df6408a1ecd19707b20d6444992930a6e1cac7bd8297094618a435943d9a32e0f6468283d9232e2c841ec931303f6465c76590a9206e0b4429684d724ca39ec63b8079095e3d549944acb855a0aac62d43d987b22b2c1ec93131f7e2cba99cc3451ff308ac4494fbfa32e40dc29686fb2152189c7df8b0287b34c4c8cb903707b2344c64286fb0e2242a48118e4487b307ec1ec8c1d0a5a0b4426b926519ea338c03c84af05623fe21ecc2d103f642a48cb90370a5a1bec38884d724ca4ca46358c59095e0f62994c7110556408c7148079095e3fe2989cef50a5a0b640fd919903ea4c242ee92b322c94c2600a8a00a5f7496c37a46bd855a0d0435e52f598f2341c59190231c752d066938c991682396c811c341037a408c39052e98936112a961c2ab0d754ace27586f4a55f0aac3b352ab8682518294fc6f5253313ac92b529385b20c64178929d0bfe05d43924871855a21c27dfc3411f7d4a2e18a92c0a50f20a42a3527da3f6014c0c34fbf8e1e2184436927d19ea3efc686527d855a48b435d84af0d163a0a7dfc68b1f7d49ee15686baa4ef1c0426d879c90d7213c43552619a120aac63d5223855a0aac62f50f186b243c290fc49b0891487639987f5078147d686691f52171486e2bd872ca42f15ec39451ef837a0e0281bd03723dd483e1568380a41b15ec50552098af63dea8fecec70cd63412434c4db10d147ee0568186a3ef1c443878f1ca3eb0d9c16f90050e561dcc28d86f4a3df3b042af8ebea3db175c37a51e79da619ac68345dd8bba176c8b251e58b3220da8edc34110ed3bee388870f1df5475e37f86fd1b25475615590cea39b0aac12c51af8ac6158479051ad854e0de28d0cf2109b63c228cfc5630ac239528cec093013202fc9c848d3802a234a8cdc55f1dfd466604a802d213d465ea35839ea30b112c8bfc49b20690e7e2ba811d073d45d62e6868b0c9945c6898833722db06940c1516b85160b2a19cc3370672025c1725169812a025c19c516585ca00dc173c159213d0b9617282e7006d448e04a9122a2bb02448ae516183ae0612878c339012e43c28a7c0cb05953f6e94a844b1fb6148289ac359071944c60eb8182a2571c443878f2ea23f1c443878da090cb223c432444f889e11da886c2ad06f144261458244a1e30d64959833921c70a5c39550cd85be0d9c09683109f370b7c7cd8367218b0cd43b986f4a15342a433586671a2142ce859866b0cce350a861cef30cd6344a860c16d2539)))) (q (q (ReplayFast.packedGroup 6 0x4c4a252c1b905ce0824449822b23ca19c425285dd1c764bd494f4feb8fe61d6271dc3410ce2158c37c870f1fd5177617381b90412129433891e525ea38ea252c6710ac612941a085dd0db24d72252c67125ea47942528e58a5eb18240a3889303c6091414b87310af621a441688470fc21b6c2f744a58ac651641f34209841212947d38d3f1ee6343a7d3c669262512f60a38868894b0d9c1b4836b05b246642b191e50cda4c4c6928cc512e6136c37f92390fc2221494e882d108a26cc90181470f8a151c67f8d0f1a7210c42bd84bd094939c642484b29b47498465e420986ce158c8f286f90ce208246d18e7106824a7c38891b91f4e3dcc6c3529f9e5a3dcc7694e719cea396e7b98e409b4719c43878e5b068217726bfcda31ee635fa72dc2090ce20d9c90086ff1ad23dcc6ad4e3b9cb63dcc71d42098ce20d9c1b4836b23ca4a7c73883410bba1b641044e7186ce0da41b582d92332158c8f28e591ace278426d86ff0e0a1f8494e8885105a051c42289b30a8e1f1472092031c6615ec21884bd1ce212961fc92f50d5e129294fc67105b246642b1870f07ce1774344868b06824a7c26d9059253a48049da81470dfe210c4c18d591aca356c41483f9097a151c3e2857b0862129497a53f9a6ee1c2a94fc6710e1e17741a08d5f24c31bfc90042e785ce49828fec4db112e1cb441893e89fd721fc42b945927110b9e10082e71fd6350c7b98d129fd708041738ad505ce08041b38cf3037a3fac61650c18b3e1ca27f5c6b505b20ac4168831b05e243048a642e7840219c41a291e52256158c37c944b05ce0d047f542e7a3ca158c72e929f05ce0f9e33886f907ce3faa173c6710ac6136c82c8e3713d20b6417391990d121a2c73983f918d20aac9da8843109a211441487ad10da089436081ff094e188c72286ef0bc617842bb91fd006e051c05283d327f21f12a25ce77068249641538caea79f3cc47b98ed6a53f39e47b98e4487cf0f9c920886c96774a4c59d91e5281a06e494f9313a6261c2a7c1c6ff1f0543c641588590a8e4e2477fc57b279d2cee10091e51dfe157c78b8d1f1df6503437c882f1ca62cec8118c90905f0b6487883591ef6051c39588930af61a24862822b09b24e244178546a81b19c43348d1aa7b30d049008d2ca6272214920c8452769459618d82f09f07480472747b3909a1eb491342219f062222100d293040208840dc87b31db1414e18a93d88f6708840dc82011cbe34ac799866b0aee419c79a82ad24823c6c8298f010aee419c79a82ad06820b6408e853316863a8c3df8c9b0f521eca829c3410cd61c3c37d856109b64c4a3d9c0790451080610085270f66088478290531ee63b72829c7b30442398c69686710df23cec92091f7208e45923d9d0532482149c10082211a123b0481b86690e1e1be429687b310fa21244708e7e8f670d0471e412d85be04b43d950538402149c2bb906724820884a2d940d2896345c2b084db20a5512e33493650ac23924a258f06a81b0884920857720ce149c100945b0e3e502c26d940d20a7414c2968cfaa8c319a4158803927695036110857720ce0804a0683411cca488c62f8669276a21343d6822900f214b4717545b8cd239546908f1f0682512e1569443a76a50ee42688450fe221b4a1bc379285f50cc35d42e780620b9aa0cd259054e31eaa0ac34124b246dc1538ca0a48313a40ae9240a81b2c1c1a08acca817345c1a08e48a03319949299018a7f7051c0c1483d908e20f2100c2d9063240e4178816d02ea0e441c68725051e08029fcc43108e14f7e1dd901ea7b3047417853b780aa4f3295dd2bb0bf94ebe15686bd0b4a0e021f3c5c70d76093c1f39388a3df0ab41a091eea41f21843f4920ea14f429c333866b0cd234d29d6c5631a294e262e3864ca5bb3d549da524185b247f696e909ea3c71c3c94291e29eab1f0c4264221a5260882652c5630abe3be25a0c5630abe3a2a110c52704412b2e1a082ad245a20263228378844347941104409877640ea110c2210a5a2024929867d0cca06e420486fb0ac62b2c8fa8b411eaa136c8fe9059194947f66808b1d18eb408c63a51f58e221c3c7964ca596a234d48118ca49597102481c852d159545961a08f49855a3bf68db8861068a516a75fc7110e1e3c9259cc4af1e911026110880924a619f433281b91df610247878efd1672347464786f90abe408a204c52d1012494c33e81b90c7640e404a84090e5215ec09282d90e1a143417886f5250604642f09164881314b440492530cfa06e43328221253e18ec16c90390d123efc30886f50aee1c3428692b305e2490439683e302e60d1423884a70d7221b443a88450fe24ed49c48d18844314b40dc880924a6199433e82211d7e2c2c7358e7518ca38cc1dd89b300f212bc2044ebf8a5a06e440492530cca19f4110856320724ebc565c80924a619f40dc863b0ac63afc16c86650aee47d43868acb05e2224c9668105023205cc0fe80352506079c1f184d9275a47f47df84a708e14ebe7368e351cb6136c82c4f5b93663d6a565c331048a4b94286872c844338ac7258e5119ca393c25785c71596088436053ad8e524e9628c8622a53f42bc77d929ea7470ac469f539b8b9a1c043459399840e182a9c8c72b26ff128c39652f582aa4702955c59d0872155a8b8c11d0311) (q (ReplayFast.packedGroup 6 0x4664381812d0ae21efc6928973105a33123dfc6f9055a0d043df911f1f851efe1a091b924721b8c442888723ee1efa65ec75525ba05543a191990e0604b472c8d6713c220b626d86ff0fc220b494e814727d240c23aad2dd025a1d0c8cc8755197a367c19186dc9b3f15846d1856102aa3ca44c886dd0dfa367c2c78f9b0fbe3cda794c2ad0e3e48e4445888f0e8a1fc4a1b4d5fa8660de265ec56114c2357a3aad2dd0e8604b43aa9261197a136c82c8529196d1d560969293025a0c8c90047438df23bec3aa8f151c9e346c1568d1b1c9e04b496e8d952372500c3a14eff8df23f0a3aad199025a055496e8eff20721c7c2c7821328923e6c34483451f061d546cb8a471e5228e23aac2ad0eaa1aea7c1cf831ab91d0e38f87429dff4b740aa812d2332258465d86ff2472419444283b510b2163c1098f9b0d123efc9c48eff20794b76096929f86ce512281ccefb0df204b481c929387ce4a1e3448212a07339448dc8d9680730b6401c469586b2506c1c744098b1e282a01cc0390d2a04b435e9039219a1024895c359289110260968529025a1af480b8ed71a2639142048e88a07300e434a8eca906f1a1c39246bd8b0a20da34ac52b0259088611085fc80734664096858f042647940aa94491f361a241a283590a5214ac0dc912b250e00e46a08e771e5e3aec1a0856109b64f7a01cc12d2332163c0aa8f9b04261a24a24834506b214ac0dc9287025a512429581b90a520d64109868923ca1a542b093cf1cba34a475082ad0072238234acf7323ca04b42c79449200a14ac89581b902aa46647cd835904261a2437c90390d2a270425387df13d225f435e8a908d2b05b434a82f0a50f347c5258e5306823f6c3ef8f1913820ab40da86bb0c8a0df28fed28710fd47de40f840a9eab3d5412f51a1825a44362b88724a1e30c641c6440986821022866ced70ac23b2a0aac36b02aa0cda818cf9b0fbe27040b69164a03b0da480cc6a70e553fe61dd8e7c9fb71a943944f9b86d20cd414b872e9e6f1ca44e086af14f93ca63ef8f21836a270278ec68b07cd3bfe2b887df08e205bc4e0859301991f7e25f80cc8f9304b48cc857102ba162419b909f20621f7c3928369004e1f2495580cc9df314841fc85369d7f04748b24e71a18a1cc2096c2d90259366e2b08d9a9cab4ba47ed4e3b8dea082e2f0820a9677057419b4a618dfe1b7252ec57b0e5d20c61e5850a905f1384285852500b20f84383c03503f9080673885ee837f158c643412d825a06fc10044a5894a0c6a36ec66924010806252811d05e2080418d41bf837e191e1ac81e30669129686684e10a2a3e6a173c7bd0fd10826275912e837319c43348d40825b06e410482e7025a3c0494981b9193606e46958f330e1e19ac2528f1b0ac2397c5308a5d063a4ca479a8f731db1129616c8a5f02ba15ac304833b06d63b649559152825b4a4c17382090372191c25281b90dba0d9c85d90b9025a055459d8d0a8dbb0b646609239110a20ac8f28d23253a051c4348d0b0af63dcc8538d35106233ac6609239111e1fc41a28c2505624bec2d2837e894b0b9c0dc82090c8e158c37b81b9094a39ac80c91e51d7e4dba252c5630dee06e4387866b105e0d0471d8367217642e40a3815d04561c1c9b186db0dba129271dc6f70e1e19ac1a0887d0f1a46e46c18f731b6a219c99c91b6905f08040dc882f06ce42ec85c812d02aa38fc59dc2ef03c607f442fc0a503ae08e2417d1e5105e395a418c89310be1cc2417c2d91ac61bfc2b184db0e0a221440f84fb020a4592323ce4b1a32191c6528ec302ba42ec6c89239111e1fc41a086091ee60d148868f0e8c8f392c68c8f0d0e1e19ac3238ef90dee4e32323c6f702ba42ec8dc8d9085cf082410081b91e224a4c0dc82011a6e3d14335870f1e6e158c37d8e6f06823fe443088310fd2479479484db05ce1824449814704561f1443484a51dd2191c7b993af1e8d0b9e1a0834524b20a9c6534209a52620bc173820923ca2cec6968d210cd2158426d8e3b197e0d9c85d90b9028e08ac77f4e3b85ce082459d8ce91a5a19a48f28d21105e47dc37f85610df21c1444293d910c12cee41782e723ca08248fb86f90ce238ec30481471caa0d0459d8f1d208e47f259dc893045619c47908561206e3dcc59d8f1e9e43171c1a08893045619c437c887f10ae51643264e55912608ac304814723ca398c72a856109b63bfe878945e9c770d9c33891e523ee38ec1a08367068a19c437c8eff1e423dcc81b94189e433c7c2b094149dff0d0433882ad1dfe15846cd87438dfe1d0a77fc6f924b138ee73192611ac134c637f924a905f4a4c4174b3ba5ba219a417c2091c92502ca068d171e0a0b9c8f291f7105e224c1158ec11ee63c1c15692dd04b120be72491e5068a0d9c6c786ff105e40dc7b98f07055a1d0a417c3671b1e1bfc80e42e7a3ca08248fb82011e7a3c2479091a1235e19a4173882f04023cf42e386691a621be473386091126051c11584a586823fe443f883110ae151c77f864c85cf08241008f0923ca08041ac8e67068a3cf433491af1a6247dc37c8ee1236e3dcc79f420996760b6410483591ef61cac28690c4841347940dc82e70412129471d8d2520324bd271dd1e505ce06e410484a51c7619a497a8d271ee6341a71dd1e50cda4bd469285dd8cda) (ReplayFast.packedGroup 6 0x22c610288b1149e19fc36b801513ee259c1024a5f85aa0d1c17d4a4f802a27dc102863314be183c5278a62936b08144da860f14c600544fb863314be293e37e869f14ce4114508c669108a44524dac8b1040a00544fb886312cf132450848b18c1e298c00a89f7040a18cc52f85c50dfa259c338924a8d7f432c39589b5068a4e22307c205002a18b44fb42058d7e297c30782050d1229ac00a89f70c5e29b445892ab132922c6307801513ee18bc53686bf14be081437f8705110a2114a3d86a914cd1afe30786291fdd183e307869194da005429689f68c1f29ac53182050d121bf4382888b0e8a183c4ea82b10d7619bc336896703f2297a307c205018a030c3598a630dfa1c1444588550d12221478993930c16171452f867511061f2c4ca86e905f6173c373860f1056005432183450e4a1574396857b0b32293c2a2848507de1ffc4078434840b1a4410286bf14c61bf438288830f961da44ca939328560bec16a89b506b21caa44fc679113d1afe535801513ee01a4035862914be19b410286230ed2170c6988994840b01a403582051f0a297c535801513ee18bc536920126ae2652102c2050d2329b490b8124840b29ac4ea8a630dfa1c1444787f111161d143d5801513ee030c16782b1116251ac1128015056201ac033806500b6081435f8ff521e6477c21490b508461a448ee915123a2036c0c7813d007e4b4235fc01500ce019430386bb0d7e43e47fe871d0846036c1c091d9027a0e54a0f546b8e0617ac31c520194d617ac381920114ce18e403580690bbe188a900c6ff0cda48029abc06b00d2019c9ab86230de20c441a2870b111e432c3b487f1136a27541589389867a0de29abc68925574aac4ea8f1386263c4a955c66d0e160ac48d148f388fe23ca15cc1390571482e339946a882b029c20a44a58cd21292323c56b0c8d42de2b492aa97ef19a49c44beb97ee2faa439c65910e541ce2b290729ab715ac6ad4473806a482a238c4730e4611c22dec407007e01f2001c13d11e6101494688810026000c2de50618df241826dcc6f926ad29f615f80cc9383163c4e0499d8b1e170225fca7d097e163c4ce499f8aca52624cecdb90b8125be4b78728897f361c26584bf0ade129c4cf899d289252742958d671b7e1c2c4458745216d52a63f2869aa94b1ac439554a38562496229fc53f0e5d42de6de922d24d633127bac05707bd36e62b78d8694fb42dc5cd94a51b7a16d43968729053a528c6b383450d1206d44cf899d14fa1abc6dc92c51eea222c38e87450d760ac461d54a7836a2482a52c5b5133e2674394872d0eca0a7453e8b9aa16f14ac6df4f75a16e3dd21bec341055a0df2a51c1cf173552861c5949f85224862a4ec36106be0332a4dc35f0e560a449aa54998b121702026c04d24c9525e32e9495856e188a8b0c09501264582a49c093013211daa48c1330619513e2438541289d523e1708f50a9170d1c1bc400581a6001228fc56b0a3d40ee2b0903a9f5b04fc09c8faca9131bc41855487a5f21d3aa40c1cf0d2d147e6d085590a3e06b4066547f9cf6158c73f547d89c6139c3e8547983421f42171c2e30fa151d601b8159067151be27583b2a5eb07ec97a512f85ae44ba9c3c23104b141ce2c291049f2f41cc7e593871f2d51b61e784e50a1551ae34e865ca8d33b2c2b18ee0a2c302ec8b054658fa206129f4c09927d1518e0d98336a8bf056408a8186a8b733942b18ce8a8b3158c2d74e398ac638e26adc15b1ab5512e27486f4a86f031c16348dd80862372a0dc1e30491506616c82f0a82b0cfca14540d899e1b5aa05c1ab0fa14fa61d18036a7bf32241038f02a7b30a5412553cf875e111a94cd3691ea24a628d6c34123594ed614c821aa75f127c0b4538d9cee08c46ea536f85ae0c229b4c2d70de94d8e21e846ea513521c7e5521f8ad613c40ad9289243e1562944c56b1b421554224815b25114ca60ab8554a5eb495c88392dca5d3441c37a52dd822a0bc2949c03d00f9498642b864ca3fb0e8488351f7837a4dca8fac50d25053e1e16a86f71f0d470608a8036a20f0b6c16e803685c30b8488351b980a64da28ccc5110de9447e2748da0a20f0b8c01b5059892a133a81ec015125d40e614d821a9b47368c8985031868e0cf451c4fbf89da0b8c37a47af814e1eba7d9c6f30611000603180009f370b5c1d24f83826a148279bc0f501ee1bd2794d0ef05ee46026d1c1a7030510562bb84149b4315ac2a94d9f83ae06026bfc70d23e1356e2788554997b12bc73e495789de112222ac4550e4920de26d856123f91efe8858fb3080a441a3aac01512ad191e0ae8558898b13148e044a58b8e192a01cc039025a15c416c811d094a073c0c480510c8e07f23a1c3590669129601c82d9023a0bc40968531094900e601c912b025900e616c8743007205543e4812d233215c496e87251ee619943aa8837197a3b4c68785610e221be43df4cbd8ae21c943328f7302aa1be43878cbd0ac21efc9308cb88f7f46e44c487be997b1ad45308d7e906f3dcc96e8ec71ee629846be47559ee61d5472047bf8b1e3f6a3aacf7325ba29846ad4743a14e00e409685710f9220dc3a1812d25ba1d543df85611e5a36846928e5924720ab44458745105b4a1c35d47bf8eaa4b743a186f9197a1efc8fa8dbd237234fa3dfd2dd02aa))) (q (ReplayFast.packedGroup 6 0x488614e9220aa7b0144056925326c143ce07990f287db0374a9e404980920fb2146c28d25964804163554581260294a3a55438832052aaa0c2d7062101fe01f840700fd4c0e02e93028f3f1e7c26852a78c020f72107d2a7041d54fe202807eaa7b09f498d541188fe1004a0853058d92125c98255278742549a924c193249154ee32c94b688670e6c2195539866e092aa9bc61f0de954d632b86f4a4f3127432a9278aa67120c144931a94d7088c535513d81fe44f29f7c40100951d2e19e874aa6874b94125530588524fba3cfd24509a9085623e8397086900368de81688017066c02f82f700164c6c982934300220852005c00b001a1e7a541c6b7150554c60478281263544e61d29138aa5f4c5c83e552d834a4bda03fc0db00fd460e1459182aa57181c1ca848d07e954a62da8520aa4f103c0a549938cfa264aa92c0cd0d4a1d9424a86d6aa3b1c3ca8e5523a582548602a81208c1b4b14817860caa3f143c37a460d8b8a1832994c56b2651547638887131c0d11be2bb846eaa37514480055198b261d92a8bc48f1081545602c83e4a6d74dac25b5513867606ac19a550faa1e2a52a88c56316c5543e5b381bd16bd543607f80b8aa1719c492c5509867a2e8aa83c3191c5154161a08b76a56b1bdc92c4a79867a0b541a38a78921f0cfc11882ad0e95241e91c92b524550f4626483d09207241c2b1890312ca243a53ac665129a29d2a81c31306ba0c2a9f5d3eb22c10f4604c809307a211c2529c6f914a546ae118868b2355292604c809714914986598823124c21eea8dbc66f236d540699e922a9fdb024c04b8feca9ff1a048ce83d1292553f63e088f6a9f702f405d802306e153e628483e2a9ef201ca5c47c1812e02543e04fad90b61e1c23a4ba79756158c5d347a1806613bc3d08fad0aa553d65fa856318092fbe2b18beea9e72ea42af8baaa9e3025c04c80b6a9df1c3c3339428a9db166439454a1a8320154a5054eb8cda1aeaa74c4310949539ea2b8022a9cb039414354e3a78241f2a70c457092213421e1c7f50785537e3fe87f4a9bb11943cd54db81aa1dfc83e54d9833604322dec0db0b79478e33491e2a9af167c3b254d58c460fe432054a1847e09040fe53998e024e629c8c3192721525e0d38f7aa7230d649c8872d292e1caa199c33302ca4312a4bd4a122694e1e2ef93278d521972969c3471549454628c94ae954b1c4c19e9258887710ec5524acd959a188a5a5c55b085a1482566d2cd05ae143437a478f85321e3a552caa524a62c9221dcb250d0a2b3433b8b4708762d24a6a92d316862ae4155947b109a1f0c5988af5025a2a92598c33f270d0c1637a862303d707ac182444f803e4c9a182c299060a086221dcb4b076a10ec2ef85e30bc21bbc50592d31686237c102862d162a0eec5928b310cfa15cc2c08599089e013c08b8036969710ec2ef8b4725a62d0c4448849111618ac3858b4a887710ec3158b4a887710ec33e8b2488774b4c5a186a31f4e2d1c7ad8a0b087607a4698c5130c4510ee3a48f5b052a10ec3518a0b06ce525c8a8824288772c9410288df0c562d2c3a48a0b036653549698b4308762d1c2e394d7019a0db46988ae0a9af19fc505849509361ebc552443b8cfe10eaa6ad2d31686081433286690cda2c945a38b490bbe10ee34e8f5b14161d2421d94d38366454aa67c1f905a14b4e3138629299e4b4c59254d1867a522aa67c6811649523ea478036a93f0d744dd8769071a0e2c251c4a3293d53363548728a997168439654c98946126c3665463835a518aa63c4e9279d27de10389f6a98b0174a6240e181b203740708fd4a98b017c0318fb4a987017406c82770ed5530649289230df2495c60554bf8aca15c40b147f9872e10d43fc83c0a97b0144056520b8bbe482aa5dc5750a151a7634e86cca973064406f876ea6ff4dfc35954b7852e092aa5ac701040e297a3a5d22b068e1d2aa59d49d0e5928d651a80cc843707ac10d40eb81d604aaa58d2e5048552be972844ca95b099416554ab807601f2a4cc66f0cda33f2a35c0c909a14f1600e93c4a83f00cc00e86770cea0f827fec2d5064d3eb60d680b89f2b3ff47d68f94a78b00cc1f041e983d20a4c10c5393a262068c0c1538985ae0c4c02a82f0a6ef123c24185a89feb19d47fa535780be018417f534188821e822aac5650b121552985c29b043d4b462b38604a5570474960524f86aa1482913c49b088d414e16b9052a4030c4c96051df80b24fa2269c45709a5447e2cc911ea3bb068404a930aa3b3068405c51d181c24f128a8c51925c943ce0b98162a1bf182436382970cb21274439824b006a4ae4224508f807a039c06b814d290e01f283ec48507360fba838c0e7031a05320f8c247048607c432d412f833a04ba813c42b0b6641627fec13f027a41c27fac5d90cb93fbe81386d69eb71a7c32e42f98ace0be2536c4af0cda3d6a535c0d900fd299e033924f14ce423c09e907c94cf04ec09f90de94c7157c4844a4fa90a04b2077c0ef01ca13ea4fbc2d505f5275606b81c1268201f24dac5631fd12656035806712cf13a449bc5990a4122c633882008d7f3f6430390028d23036406b837e840b24dc10286908c1f4ddc38242058c1e298c37e8205136a2754382888b0f5622c414f86cb0d7e489c4ca46bf8dfa1c1444787f10d7d) (q (ReplayFast.packedGroup 6 0x186c280810b225a1dc43bb930127a21d4c543918f0efa50748f5814923952a1e96681e923d6418c8d9461ba15a00f4072810b0eea1d740b7905d019e027a280c2f105ba4b0485681c9026e4404072861b225a05bc82e804102161dc43bb93010ea64d14803850129b247aa30dc61b268a401a30dd0ad01ca4b0401e810b0ee21ddc98093d10ea614048f5877d20c6463c0f491b28a030e1c8e5941d033f4b348c740b585e20b7496090ad016a4b04a0c937500ce42b489680e7011a00f402e82f105ba07940858771033e033c06c905d23960144135828d242a00dc8c791b307264e520cfd0ad007a44b4073810b0eee1d4c178807d00e6067c8f88403043b145c8fc419f83ca01642804113a00e42b4880955501ca4652087ca8702d501ce1ff81f700e649948034073802a0bc40fb92c128324dd4883839305ba0ffc08781f300e613cc0fc90ad007a145c8fc840323e24fa41ee91ff0f5e10b489690ad01ce511c08592050ee21fcc8bb410fa15a021c0879006816b04fc05a407387fe42b4932900700e6043e09f9555016b04dc0d1915e80e70ffc9329007007a044c12683ff24ca401c01e87750eee1d743a9807320ba033c04e4073849a0ffc932900704ce09ac8d991cb016a005403980790446463c9668619043a47ac903861b23f2100c24691f127d247fc324810f033e066c90285152201043e06c805d04ee530c9a587770022043aae4c08f04ee4c6aabbc9bb06ba0c4cabb41b9837234dc3358f44a73f162439652bd868e4af4a5a4ffd874245e40b446cd8d521b321dbc1a5299508d61a382d5247228e49cf8885111e04e40c980e505721f543f8930724563ff41bc8795011e09dc11a80dd076e15f40e155c7834a55b2081c6f10dde04cc08155c580b218049de460d8dfa1832ae1c3471ff95706a8692b1017156fe5dd8563177d56f663e866d190556ee5998669166d56e60de8baa9b7b36d43348dbc969f2d3c5a8866916a52d3e3368667169d56de9e2850a85030a14140917c94ff29fc6005235802a48d2adaca9f176e06f45e855b3936e14542169104ab631a7ca7653438de64d0a8bcc59f22f11de63548778811303fc04455a9831a56a293dc66f24f556562ef9594a5b750d496d508f831a423a93cc3b124f11e8621e87a0966319ac59853918f824e42a61c08f298510760d3841ca3a3120c8e8521f8062487a01cc5eb007100160cb8004a7df11fc9f755af8d0a4ae28b5c26322d54afe13392be906315cc41854ab819e52aa269c49109a53d6e3398f5a9fa7159c7e955ad82f25592ad5c42b266d1a76339869c82d706a40b54473805e11ca28fc4e90a3d219637b8864a0ab19a482a407180be01c290fc01d243d438e1af90e2a55f19bc95750518aca41429b1c56926c54eb62d193ac87570e841d5850a8fcf01543f355a981a2070a075c19501d5569e135953c8cb30a5c32c8832a2af455c8fc4a7f955206f45e2446f8b521514253843108dd0dde1bb8a7eab4b15cc9354a4f8ad6293aad1c67f22894b6e92a812ca3cf2184257883b23ce4b6a2e8c5c50ba24872ad0c70113ed567e3389285a50a003a9ffc6a30ed116762ce8764a7f706f45444b398ac62ce2824c6fb2091468e8d187048a8f136c9ff8547020a4feaacec5c52731566e2719081279547362c48728a2c719bc8e65103a2c6440c09e900aab330c2409b55978cd219c4677459b8b364ca2acac6a90d9a198c33c82b6ab271be437d8e8eab23531c37a45e38bbe178c125534b811e4d2aac7c5bf099d53e602b94f88533053c185421b86160c3414c821aab1b1574833558ba27e438409e8fd8ab1345f41909186ab0f129c4cf44e589ca139c92b5585a65e13ea9a3c35d268d560eabb872ca5330b5c94c55598e5619741a29558ab031c4c16a887898370ac460d505f8b3213a482f557fa35e1bbc9a0557d80be01740a1530b8852135a001c47f00051b1e3638724a11f04fc84746a5a93a532c35246198c324c2aabdc5932af31abc3945577871a0e2c251872a97432e845ba833d16e52e861a0833f174147f603591fc89ff1bec27f44dd89ba31f23bfc0d500761dfc9d8401f803e00c40905575853246a2ab9c119022a082aab8c0570821137626e8c76aadf1a7c3b4556da5fa1cb2059c7ff0e9e0fbc059807caad737740de8dc2aa7f12442235177890e45daa03d53f08fe501aab4c05500a2061a8d2c1dd234a08ca7d2c23122e903de07b8fa4922f193448b8324aacf03cc0b15565809e02aa41cc5ab1072151265eccbd1da9162e2c59328aac700d41218249052e049aab0cff12396101c8e249938cfe264aaafc33109615576018801d03f93d567aa85eea97f52fc392555b8cfa490a2c0c69f0e550f6e1ed8580aab308ac19255578e1605043c2888c9013202435d534785ae0c4c900838b061201549a34645855a0df432286ba9f0716847c152198132126c90c526f898e49baaaad101215a04ec80342e385be0b8aaa9d0390cb940ce162838a810340cc185838b01024662aa8c1a103a5553e0de909caa9b19fc34284d0a2eb199c8ba554b8d123fd2aa4c3b50be5551600e811523f5179e01b85e7048246be220943e87970f2c01b40a5814a55141e5d231079652ea8cdd1af23363c2241bc6fb106d1ebe34287aea4c319bc34585cd24c1551e240819f1081) (ReplayFast.packedGroup 6 0x174429a80c10052234c2988205024a075ca1181bd0af653e439486c30a4e4b7c4e18a1722b114c62e888d3018214c42d886c30f8a266488681d08b6318c400c80270e5216c4a4281fc88f3174403380650c7611e4394857b024a14c42da88d31f2e17fc3e244798ba218ec06182cf0a6a030429588d3040a3cac09281d70af63d8423c8940915b081429a847988f24c223e2c0250032443409045d1818a030c06080250032009c31786350c6e0b3c2e885330af655b4394941905b21acc09081fd02ae05cc836457d820a45ca29ac9cd119e277429a89e90dfa1f1431c89e51256030c167857d00d601a40fc89510cde0aac8e391810c0e468a29ac92b119e27742be80c100d2019c0328a711306081c29a88ad03ae562a467c7c513ca15f4317862913d227643368f6b13061bfc92585c70bba27823e2c7c513ba18b44e647c5939e1f1400c8027139a18cc0fe867f119e132436b47c58032009c4e6863303fa19fc4ec88cf0f8a1bf42be91830e4a273cad7857313a6274436e870513c2221432e881f0de24cbc8b948cf919e260c2be8f6a919f1a7c4f085cd0d12273449593990c66214450889d88f8b273431b89e88afb273429685290a4a27a410290b513a21d1c47c899513a615f44f289cd0a5a27a438588850f8a15ec394869f0c6627844ec87f98cd249023e2c8851056157c2a38577139d15f64ca89d30afa1f144f487f90b1e08142af80c30d6a0b3c4e6806900ce0194292870b119e0c6c4e88885111a0b5c40f883f062245cc2d585a90e4e04147ca813f02721adc7de47f9932a274c4e68529216a1494467870b14ce27444428105103e45ca3e2c57d139a174629a81248afb27342be852d13d115f62be89dd0bba17444f045dd80d601a42ef86a90c4517462be89dd139a18a42ee89d88afb1bf438288851056207c42286030d6a273400a80c50186030490b86b30c86265429289d30a5227442fe9173040a041402288f90afa273c2bb91312406051c3fc87c48b9f173c2e8464780d2019caa0831a833f05746a1906d033e191a6a1c6f304ee090419d4a87a93a560a541c059024528b619f8b76912b3abc9f08cfc90d7196c33082972961201614a93428fc7081c7ec477d90d61aea255c68d09561ae23bbc36f29951a96352949d0e551dc61a389f7272e4b12324c3670b01187e0d987288c37025451645878f862cc22a8c499298d15360c0812d0fa114061ca941129be0f02171c55105c511562a6849b279d0b8e17183350fa1110e3248214885b0a9c1588d4287e31be437d8f1087d3187c39543c385620ab45ac43afa462142a1a8c39506a10dd6959948e86a3018c2469318865f114c22a42cd90820f0a15bd0eb21f2192487a428d8dea09de27884ef006d099e6e08e79068e389a11bc3af225d08766588c2d055a31a210cc7e30ffd07961c382cc83bb0b3c06584d4833f11141724177a0e2521c03d4157847e4f6a0a4d0510b81044e15b92d90611034e0d5832f2a190226962880522e901862418a82800b15942c38556800342b40009419011210b4896806725820bc49ba81e505ba00148e59361242a4b2c82e91b3231e01040ee806101a60e4c01b805923e20e5410e410f835e068c1c6943681a7039c04687370f16418c069400585e20b7404492c1000a034e8f58073835e04da002c2f105ba4b040009419011210b489680730226417400291b32422031c09b407385e20b74960800128320224216912d215a07dc0398137034649cc8af8895200d02260009419215a440407280d30126043c8e592c105e2014408990150de2079416e824d04ce09c404491b3225a09dc0ca9345200e555406c8149234a0c848c780690f620864301829b240e19740ab877b0255055e99692f9046e0544324853923fe4a548ef91f923e212341f84149807a47ac9669381231d043e069800126c1034e856905d008244040728177049a043c8e580d302ad043e0878001283205dc17882dd23b244b4960824d2202098496581492366463c0cf91a523d505de856905d0082043c88080e5283205dc8e5828d231e05240cf91eb262a0d420cfc1a5070e0a3c7b1837082ef043c0009419053e05dc0f19211089a031c1c581d082ef41748d9825101a642b4020910101ca055e04e875d0eea042c0a4d3452aa9044e00080510151043e856910122be04e400092c1021e41749b091cb01ba4d14803803d152a0dd4111819f23d5043e09c80e50082034408587750eba027a000d345000102d6087818080030bc416e81e50292457c9609419215a401c01e813f01ae14048f5819102260dd488080b526ea05ac2b5818900a2441c049817702d6511c902851723f2122c8af900701ae42b409f815707d2477c22191f1019a100c13a800086eb0644072810b25ce1dc41ba930123960d44965918e822742b4803803d00ce005408945018292457c8569007027e0bc416e94190eee140430d4777830206242b5940a8c37506496092cd231e05248af90ad200e04fc01e82f105ba186c8e5941d0e9e4b8c08580e501ce440489681a9288e4bf20a4d3450291140630d85010721186e028826b024602b4340953c8227401c0a4811301ae457a044d50d011203042b487a1220d01ee01e80d7027e01ea0a4d00702924b041aa80b4829342b4803803d25825064880955501ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2634014872501860304012899513221d1c3e8869522f652b40884747830604143a391728edf00a406180c1004a44d41c889950fa206144c9826f05951b0e03480650dce1ba427d82ff027204ec7e3439da7de05041ce84f88c8f048490045b18032009ca20453582f64aa2298c3590c110dee789802882230b643a1402980521c341bd8019004e04447f0862903fa00a438681111fc2108c2148923114628ba088c0290e1a191c1a2831b002a14d4385888f0fe214c4490837f067a044486589a6822314d408882b100521c341bd831b0c5a432c4e24531822214d4014870d0c8e0d14385888f0fe246b429881bd040a16c429487548b6314d429881bd040a16c429480290e1a16d60fc86408b630dec31685b086f714c429a837b0d8616d40de820501d2556c48045b580521c342da86c306f652145178577124516d6014870d0b6a01a418d82d70a6a019c188834512421c7419e90cb137240b44de46c38b6a181e00c802703f916d61bd802902221c3400a85350c6619ec502870b111e1fc40fc875526e648d488688fc8b6348d407488fc86f700a438686390b620dec0fc896c86f714d42d880290e1a2a14385888f0fe2044418d82d700d2019c1bd45b1822200a4386863f0c72030c16785310a6a019c03285b1056207e417785ff0bf23e54303837f0fd21fac3f687bd110e1d14962897d10ce49ec11586890cba16d2303c0290e1a019c18d82d700d21b0a2dac0c3004e091429a8111056200a4386831b219616d44be8a8d235627222dac53502220ac4385857f111e25cc3f891ac8b6300a4177853500521c34548870b111e1fc40618111059e14c403380650b6207e47ca937312f116c60888535054e0ac431981f912f116b62ff87248a6314c429688d28a6300a418d85352196232419e871311d6234c4ca88db0a4a23642b08a21116a235c332925286f71b0c8d64111822222ea097c68b24f5044681e8529207a10a40888535040a06f406081d7207a019409784231f9d050623f83ee825f081406081d70a6a06f4088903d028204ec01482ef08464222088c535040a06f406081d7028200a4035806502223f4409d82ef2115044629a88b300520194385888d107e1e1410281bd0182075c0a0837b1faa0514072804527de1ffc401928d02224fec472812e82234b8c088437b807e0e5429a88b3207a0194385888f0fe2223441f8205037a03040eb85310282005402d8525280e16b42d7819d09161c7c2b1804b06f60e044578807050a03843b74531802a14d4060806b00d201940a1820503ae06f48a18fc70a62451c2d89141007e233a2d8c423207914c6214903c828714a481e414180d2019c03281431f5600a40a0813f05de41ba0a0c8b30a621bf4382888d0f0a01a4033806502863eac03590e5002a0304868814103ae4cec01e85a3125643a2298c5b11279050e2d8893d207a14d40a181bd0a61050e45986fd0e0a22343c28015018201ac0338141028600f430390d903ae4cec2da85a32222444c24089468c0f030401488b30dfa1c1444687850286050401e860711f2075c2da933b207a005403384231276446c885911d0916226487b8a6b0e9a1ff4025493b818222cc37e8705111a1e140a18141007a23e40eb85a3002a24ae23f894691f340f400a80670852108c86e90d7119f0e54a0348b3928a14b481e46c3868a0c422d8c015125e16c429689448b63180c00a85b10e1622142ee893b0ff224fa348c1b706a116c649e8629125d15fe37e86670d16468a23cc683221902be057807c818b29dc5444029818a00a423c88d8846b0cf4ae14029818a00a411a88ea8a6314a410242798ac2151a11ac2350a62081211acf6b0a6a031445a88c50dfe48e4442881f0afe0414a0c88c9067a08d413c457f818a45cc4ca88da88df1c9c31142798ac61c14442888d103e20ac41f899511b61c4426d85fd28520ed4332846f11ad0316062853508f216c434886c304f23dac4c64279915e019c0328f7100d2562c1ff9239111a223c41f87f11166122c2948995040a28cc0de855f0afe43547e585af05ee036c13c837e916748e4446883f0a522654102954f14651b0e29a86910b62266408280c50d8614a41028563207e4fea456c2d916751f1616c956c8d8715ec34885b11332041403380c500d614a410285630a4213649fc46918b622664082806700ca3dc4034958b08f203141ff80290a6a292c1768531040a158c0de90d51f961b0c2bd848b033a47cc37a88b300d2019c26c874109f6269441382f70fe20dfc348827984f2088c98146c3933204149fd883b103e45cc4ca8a588b6303040eb85318a52031223cc525018b00a423c83b50a6203142e888fc818b270c2d881051fc2005436180c511091b0e00a92391ed6261a062c81f22e60312298c479076a00a47f085350182075c0e885310ba304744c594ba8a6306d400a8f6b130e48e444787f10a621d547f98a012ab627aa298c3b503f25234342925d114511e67b580291fc200544c386ff0e0a221440f853108f2270a298c5310182148c0eb453180ce01942d8853113861424800945111a516c603380651f2e234a298c0291fc200544c386ff1fc200543828885103e11e62fe80c5932a27ca014ca71018600a431582cf0ba20314060852b024a075c26a857b115a40f2014c4790c62) (q (ReplayFast.packedGroup 6 0xf0437a851b06220e121e0c7110782080a1f9c7110e1e3a7434f8e9f0d523a6c344820d1c5a080c19a83c185be0e12137c7110e1e3a74101839d04de164ca16439d86d20e66356872a84df1c44137852b1d410e166b88c6f06f71c5437082b10efa4e62137c0150e221c3c74e89f5040609bc74f858106d60332137c0150e2227d413786890e521cac0d980cc861f1794913426f8db21c441068e2d0e2a468c1588c6e841b0054101870f0e220d648b4820d04de16242ca85931d3a1cac35680cc84df1c44137830f1d421c3c74e8e97041a15ec10183590e2e1b6438a872b0b021a2474f91a30e0a0a7c446838f107e06d42d5430f802a4e44101426f8b320832107c015272108367bd8202840b44141aa89b684071c4c3878de10e22376c82f87131bad077e3f8886482c719cc36b4143a4aa3332092d3292ad9030e3f785ae818300543dc905b047a09da035c72d0e520d1434483250dd21932034d4790311019e388925080cb0e1ca964029802a04648e040198bbe19e4a4a8662802b00a400c8319003214ac00a8019024a15ec102837b00ca00a40358067130e149c290853113de13641788563020a13ec411881d10921f2c3968f7b068a269c03489fd2b4224ba034c0190c4e17744fc947b13fd0196296801880b71c4c2e286f7258a50a444288452b0213d4a384025872a0efa00cc019128a0dec493903d0dfe00940828525018224ca012c019028600644a2903d07fe22ec0128029040a149449980c307060dec4939239110a207c37f88a902c6486c2b1806b00d2019c032805b254226d409f81391f563ed47d8839d08fe0a14a7b41638dfe030638480c08187081400c8945207a009445d8525126600a40348067133206d41c3830f124e1bfc06140c58db21b8c3074025818a14a40628525004904ae0e98390804b0064499812b0032009426d80c1932a24d2012c2050ac60dec0608705110a207c0148025072206d47f4857b0a625612060c6ff124d00964ca837b0e16249c49a88850dfe1c24415810511da00942bd8869136a051c0da8162804b00a44ca80c1004a1cb47bd83850fa2058e0c18577126104ae00c8944818b40f400cc0191fc2006400a837b130e1bfc0958163040a23f42b88725018a19e434286831fbe523483289f882c700649ce812b802a006409580c502c504ae00c80150256058e8b789ea8257005400c868513d50316332801500320dec4c386ff00d601a43aa80c5140248e4155888b2346215434486070cea3f7c9cd8f8513f9031600a867b0ce627e45308fde818726d42bd853105e100660618923018600642bb8a2e8187006406188b50aee235a061c525132a006406185770a5208141bd89892472223441f80c50aba00a40da817b0b5615ec298872d070a0bc2062c577141215dc5069239110a20ac44186ff0dee00a426d80c505b23dec94d857b097903163e5881f0aee15740629581135503163618207143a177431491bf1445030e294837b0dee00642ae83ff0182016c0e9816311e21bfc91c88851106207c3e58909120a229c47a917309b617f408481072b021b0c0ef8399040e1ccc48987f50bba0f042e389188033149400c40279f9640242d2900680330314294820507fe0304012801904de074c09085030a620bc42d880c3004e04ac45a806700ca04e42148fb8825701942148fd4804f009400c812100ca04ac7eb8481041a23c403480651f8e019c7d4806b1fa200a400c802705ee081c7e683f30706201c3928fc911c617fc7c0827103f904ae035806900ce01942d280df14ce40847dd8fe3114a231423f818f01ca080c39c40c38b6203147ce80c504de16c432385290182074c03480c302564522061c0c500ce16c429480c103a6030c11188b50276083c869412b80d601a403390d122860674072813b02564a3447946478a5203040e98f9d0c8e030c1118429041e4552323c0690852451a2d8c0c504de14a4102806b00ce148449184e914c613643858885103e13ec482453180d6019c7fd4503a3e61a52137c0c50052009400c86470af603142948163132a081406081d304de0d1445a88f112461bfc91c8905110626d43e588f512120b54384813905f909be014872b0d121c941c78665053e1b1c49188f10dfe468c48e4163818200944ca81630a6200a2062c529040a00a413781b50a0616c48658f7b131a26942bd80c48d2b00a4034806706261d049b445b18a0609bc0da8529040a00a42d886ff2472223441f8695241226d234ac02906b21a52281c5030b631c943a385b08a0709bc29485028d2b26543968a330af64272281c5030e4a19942d885ff0cf228fc9898a428a0708143928563036a03040358067004a16c4a1e870b132a221444687d1103e20fc0c385ab020a15ec28184fa84df14a401487250cca081406080250ede1a545258563132a296438884db04de45ec3e889c903060414824833f12fa1d1e92a8a2e84df00a439280c3018200941c1872b0d8e0b2c132826f1126519234ac52900521c943b7837b0d2a199410286ff132a1d1c51987110abe50a444c829f07061cac34486c72346291a44cc02922f626bc19f896124aa28223a3c99524722214415881f0dfe00a406080250ac61d1c8bd87d126a11d1e01487250cca0a7c1c1872d0e5615ec34486c70a8e468c52a4695934a) (ReplayFast.packedGroup 6 0x21c4033873324561a242188bd7045619dc32f440b84b60b542b081f124a619dc2058ce10e6638ca205c56102ae0d1c8db936519fd0df6411884928f5096e0ab856103e219b444b882509b6102c2b081f10cda055c43087e910fa1e3426d8d590dd226145c78871055a019c9298689091219dc39587291aee0d142bd823123c61a3c1be825b106d1fd62b081f102ae3ac47188cfd29323d223f7c24d0e2a49545e98bd90d0a1c942ae925503e219b43f78157176e2d841a394a28fdf136c34287250aba09340f88157112e209420586e88f73377c6ed8de31b8619b42b0815702861ee47a48ccc8f7349545d1440b88164a2a0a1d5090682050a3bec6e70bdd1dbe748867724a62f323aac33f19ee1d1e92a8bcc8e7f0b5494389168e6751541f34717867e340c92a8bda8e2b33e492a8bce8dd332dc92a8b8e8dcb29846f046d9a4a62e8a363d25317a51b0e19f8cfd24aa2f4a0f8c3c10d0a07c212dc25b077a51da34ac33d02ae199c5108eb28caf494c5e7464782ae28821f9c1571f8507c619e9253176d006600a959300320fcc0f886471d0a39f44f68dd71cf63a0432b86c31ad9195e26d86570c563a0a32bc6950b8e1c0432b46c3862e527a323c69f0ce648dc2c08729061e07ac43184950632198a0f8c0191cfa375c73d8e811c5207c43238e848c9b003c15385878b0e21320f8c0151bae38a419e8e7d0ac227b434f86730b021ca41a281b3061e0a540f581f11cfe535c7bb8b110dae06f425380c283e30054a8c93c71f2107ae14a81f103d652ba303c10525810c3e9eb830f1eb50fce00c95931cfa3a246eb8e7b1d02136c1f98e290d2a193435186070ed23a146b686ff0b8e195a326c69509b63a047448e830b8a1bf432686571d091a564f682d50bce35b232bc1570e7e210ca3d464d9d123a0c37e8e810b8a136cab78d6d2b0240aa1f9c0151cfa15847408dd713da3a2419e863d14161d240d986071d0a19a41f986ff1ada0db4a6b80cc8c0f1d2435185df0d3a497c0f583048a6307ac37a4019803239f47428e7b1d0215849b280190c0e39f46eb8e850c9a38a44f685310c76195c2cf8663802a2a1a32bc0150e521abca59464d8c9a3a02329d3fb1621193673d8647867a15849b2460b8c161aea303c0190bea564c73e8e891bae3a1473d86071d01182e1588c6a8c0f055c2b084db1442171c4f6833d1c52179c6b686ff2b0241122f3c0152aed177680783268b6348e46ba415f802a1ca4abd872d0d120a747c68a5a8033057c0f5863b299a1aa4366820328ba006433c915083d74f3c22a942c82bf057c39181eb0c7514c619e950683d7177c35486cd0e56497c182415fab26055c0af843124be45fc22383b10dea0b4c0f58e7d1bae3a1c73d8e811d06136c2b0866d0b8a4f8c67a833f00ce38a439286510e521da42bd8d6d10f61512033c87126b6019a0f5c6f50d52188c0f5872a8a07055c8db44bda7c633d21f9c1572851057e0af945d27c639f46eb8e871cf633d47418561067e3a04337959302ae4a121e0c33f067a33820afc15f0e560b96329872484071aa439541ff867e1bf4a14415f852a1c9433c94b082af1c3c172815f0406055c0ff8a4f17ad057e295815e83ff055c0ff83858b321cb2137c70d2941057e38782e502ae0e140af8eb50d4653b20afc3850e1e0b9475d815f1d22055c1378eaf122215ac5eb426f8e1e09bc8268f7317ad0e160ab82e5070a0f042eb820309d20b6437a43c185ca1c3c75d815f1d22055c10187171d6a4b1444680c5107e04141e0857b0b123a9c5448bd7036a48fa1e0c2e502ae0e1410184e905b207e40ff8e70870b1c3c75d87170db21c5438c935d1d5d0b960ab859902ae56c40ff872c859315942c486ef0aa619548e6415f82ae420400a815709c6159c0af850b280a080c164838528da0b942fb86f4870b1c3c757870f02ae138c2b3815f0a160ed436c87150dc217b4424888b0e0a149c75d42c982ae159c4ef820302ae138ca02856702be142c16483a30b323f4a164c01507c24d040b085e684df1c543708a132589087e37a820d802a0b220afc1570406420400a92d102be159c2cc900d1fa6501427182d91c761e8c4db803725da4b9485c41ff84060d9c0ab82d903fe13a410694ed06aa54d419d420d89d21664a7685210dea1aac1d641ff82ae53b43878eb9041a38cc1a2868903fd03060fb80c083ff1c3c38a871918e60ac440441578e221c3c74e81571d3e2f3c2c087110e1e3a740ab8e9f0ce607fc1e087eb070a0a7c36b84a704de3a5c38b86d9043e3a8490b92a0843f1c4410183671ae20da43878e9d02ae3a7c33991451d1618c43158f731d3231bc10f8e9b07ba3fe41038f6887831c440ab8e9f03fe080c37286d9110e1f3c3828ea10e5618ac1a2836718de3a6c95b8d70870b1c443878e9d02ae3a7c1068e2d0e320de41a2858082af1c441068e2d03fe1ca41c287110e1e3a74101829f055a33e433c823f113e1c940ab865f0bca117491343858e22080c0ff872b068a1ad41378e97041a38b438a871906f21fb43a286c1197a4b6c5e741ff8e220834716870f1d3a080c34486a90d3e3a6c74f81ff06ce0e120ffc1ff0e221c3c74e82030cae224a0ffc72d0e221c3c74e869f1d3e1aa474d8689041a38b410186d90dc20fcc11f8cf924f621bc429860b03fe))) (q (ReplayFast.packedGroup 6 0x1a24a7582b118e10dde00c81270ad21624a22854706ed0f068e6872d068a0a741b787df294e267a1bbc01900ce049c1be866d06ee00540dd94450b1215a437e86ff239a1cb43448345053a0f041b787df087255ec3548a5b14f62f5a21cc01517aa0aa452d43c18b1255b45c784e90b150dde0dd85890cda1c14445874506ee1ca4396956d0d120694ac386b886ef0054382888b0e8a51142c4866d239a1cb41a2829d06de1f7c4cf81b506ee057c4908bb686ef0054a2291cd0b121cb414e836f0fbe267c3828885108a19b41bb83b520ca51c45ea8eb50d56296a1bbc56925461acc21c90b708e205bc05141bbab5e0f02093ce89024e06ec1be806700323a1ca3f866d0cae0ddc3224657867e33d44f68bcb0bce15ac3928d6d0cf21bfc7428705110a2164a76911f0d1253a2093c1271d0d19160ab94290dfe35b2093c01903760df4744866d0b1226ec2b294451ada049c5e541bb837639ea093d23911161d1409341bb86fa06ec7148e8700ce0cf4744959328fe0fca0ddce8700320df403385b11d1251142c48bcb0c8a35b48e684e90376295c9b446458cda1bfc382888b0e8a057c02d8e828b630cf4714437d80ce0064ac98e8f1d0215a41be86451d46158c48a8eb302ae1b0c43b888713f6179c2d846458ad227ec2c48547937608141f3c0152af652ca1bece3100323a04747806706fa3a8c75885630d2a417c757437d802a38c400c8e811d6227ec03385892b5e33f4156905f1d5e08c43a58d7502874734396829d06de0aa4066412782be0812033c019024e377c00c8de300ce26a46ec8dd7000a37742b192b92b5e19dc6668de106fa0f9a002c0150ad216244b7872d06c252cc3ef917f000a1ed405140679bbe378c03380192b26370c6eb852b028619b40ab8dd91bba158cad78ccd08df21c41bec68929d9019e00c8067024f375c33e92b880cf37946ef801900ce375c0938d4706ef16644dd4127a0be1b92033cdc31bbe378c3368de51bb20064ac981571bae019c6a381271bba158c1bb95091f850dde6ee85631b8619b40ab8aef2ad61c2c7e18885111a0d04846883f199a07961da8f9f0b5d049e00a89a90b12473439695af0d120a741a2836f199a19143ef81b5133d019e3368dd902ae1bfc38288851116223c3a287f100ce37742b19429211a46eca8483b5199a228c25383770ecd019e2c495af199a48b47f98ba3094e3c8200cc06703ca006418c812706ba40cc9a34127802a18ac47b85468033006403381271ee62f32093c65708de079400c80672b262e8c1be81f12b262f4c3158bd517d6055c093959f16ed049e00a88ff0c560b5c18a928b00aa07cc9b28bd70d3e049c2c08037276a52421bec62b179e2f4c5db8bd509b617140ab8b61171e0b54380937b2969079632b846f17d6564c00c806706fa197c0f28bdb17a628b40ab8b7711fe19c42f3887714e62e3a32fc06706fa181e00a94570a8f535c352437d80ce00641be846f0a8e195c5f5959317a6181c3388b768caf00647b980668a8f11bc1be80670a8e00622c3c24b296e0a5439545478a8e52142ae85872b2619f492986070cd22f5a303c67d24a62f6c0f8867d24a62edc33e925302ae21dc44b8887107e4b1430384a717a22f5490685a88c0f055c39087f10cfa494c5ea86a31fde1d222c3c0150c7a282c3a4869d2416126ca6945478cfa1b1a237c0672ab600621bec01900ce079633e86d880cf0064ac9864100ce07946ec801513e20c642f395831ade0d1416a874719ee14ac7468b4127c21dba0f2c0670c8200640f28eb1002a378c74f837d1a020cfc2b084db14060c649a395831af20d1416a8bd90aee4eec2a38eb886fb49545ec42b78cee4c9a0f2d59300321904033846f03ca52649a38023056e005418c93470046560c1a2837d0b0e33e46b882d50c0e3a7433b86568c0f08c419287d7108e51ea2c3c01506fa0c649a380232b060d140ab84db0ac2161c5c782d510fa21fc824860710924cf40828677064a0bc411586f10cba480c3548bd48c0f0b545bb873317ad161e1be8319268e008c0ab85868a8f08c482a8325076a1f5c2a388210af9161e2b084db209240ec1da81050a8d0df618c934700461c7c19f8a2d19f215dc26d93bb19fe41541da8547020a0df48b94547802a494c2bb958306c20bc437882db05ba44ecab48037030e527422f917928dd0ade00a83192b064d1c74c8d750ac22f4c16a83450aee4eec44a41e59bbe2e8c6ed801513520c64ac1857727764b646f0801515de26a418c958306be158426d8ccd07ce1a24394857b0a2a310c155947b1086212c4268829104a1eb42a291730a8e08a421881e502760ada237c0190c82019c92a824d17a61c5433680150632495447f95830bce18ec966846f020a45cc411884928f617bc5eb85c3299a1aa4698446f802a560c1b085e705e21bcc37882db05ba07dc01b813707f611bc29040678c82019c7498e8f0cda00646ec87551d16564c3a38cf70b0e157c2958e8c8b0f161c71540678c820064ac980670f71161e0ab8f48881719dc36640678fde019c74c8e9f1c5a33e41568bcf24a619dc74e825b8b0e51ea033c1f10ac21fd40338e351a0219c412d8d7914f23ae433b925317b1096e18a856109b6055c303904880cf096c2b084db081607c40ab866d10fe4cf416a8b77176e) (q (ReplayFast.packedGroup 6 0x4e6200cc01900d62f3400292db1cf501ae00c806b179901ce16c836721d901ae00c8e8f0ae200140398e7a803300645db801900d6001496d8e288033067c5ec819f00d611bc1e0866d06fa0064002959302ae56d41f98125241e2dda1f9c66d049a56bc5b0871505620fcc8b98105094b1c34a0c43f39046209c3a287f107e511be0cf8bca86d70b641b594630e590f065e9819f800a01ac96d8e87000a01ac96d83c1060e51fcac98157033e4de473f44398bca4aca0cfd2db033e39fc7428b1118d606f415887f90fd221b41f9d42f06fd067e00a81f70f820b6433c823f20da067c0ac820d0a6219821e0c00525b63a021bbc0731d0d01ae29580198a6e00645db806b0ade0014a24836b06d20d142c7801907822f6c0029005002a15bc47f8377171d0f06935812480d72f2c00cc0190aee3a2400c85771d0238a400295931d0e15dc2ae83f3068233d41e082d9047e41b485c8175064d006600291e5003201ac2b085631d2d01ae00c800525b63a047148e892b263a1c1f9806b07833e9c742406b868212f200cc015000a47942c79449200a0d141b4836b00321c7c2b0806b13ea38b47508d7106ef1f7c83585c0803300141bb807306ee00142c790052b263acc7188d750dfe00621bbc0050b1e40148f283771d1238a41838645068235b467a92390e4a221433c87f91d090dde002858f200a3acc74c8d750dfe1c24082832786365062183c66d1d0d0496a828bb680e749aca1a803880d7158473e401982ae494c93587e10cca476c67e4005824a001400c859d00d615a427485992b6253b43968a0b064e156c93c8ff7089256442908033060e01ca035c125000a01ac00c4327835602e427895c0864716242aa89570aad04960028019024a3dcc2cc8322824b001400c8f730ad613a42cc94ed223e1cb4505812514ae094c4db406b8b3201aa164c2950b01095e2b590da83e33fdc2ad4127867a2eda035ca0b2b65019e00a872d06de3f6a02dc4e92892162c1a740058032016c093800500ce2f3400a856924d650d44f8831900d5019e002812700320ddc5e640058032016c0938067000a07c482f801504ae15a4935806ba68e560c1af806a83e3016c18c806680d715a42748599055253b430286b30c2e493a002d4450009019e0358bd9059201ac1be812700ce07c400c959302ae0c9c718866d0e4221f43e188492b5e338462b866d22c64d942f7822b1c66170c8d74327859201ac1be812700ce07c400c959302ae0c9ca4c846f00d60c9c5bb437d8ac62f42193c0192b5e049a035c2c9024e564c92a806b1d6238d47548d010ce22c742b1815718e901ae09392550592019c0f8959302ae52640358e2f0ac61c843e1925519c207c4929867718ae38cc118916280d7564c00c8067024e0b24035925529320c9a1bbc4e90b32417c15494ed024a25bc39686b30c2e18445474327a4aa0c9c2b1905f29da3a9c344946118e10c9e193834507090c9e0ab91b719f6158c60d8aa480d74954a4c81f102ae3a8c67e856310fe4cf442b859920be01ac757412780321664093801917960c8e274872d06c226ec3948da10ad6356c39281370ca23fdc29042c98a56016a051c0a30aad049e743805b024e14aca3f4143802a0324a358a5a824f39ec71480671d02006409385890af6564c0ab866d0b62218441d86531cfd049e71480671d021ca434495930b62055c336886110da182a02dc0670032564c1be812700b6050c2cc8e9505923aac2b187170ad249ac1938d028593281c1bb41439d7a38dc0a185990cda3a5475582c90646340a193c56909d2417c2a98ebb086208c44cb432382ae158c281833d0cda0d14398868910e10b2674a8563059235ec19e815710fe215c99e8877104215a4274905f0c0a154c75d81470862171c32586890e620d1419386eb09f213ec1da810506da2f6c00a80a7222e228c20a91dd030d0b2619e815710fe4cf42b495c3028e18120a1c66d17b600542c48a07028638dc19e8d7b068e495468182c906463aea164c5890ad211041648557235e449c39643238b8e08c439f405b80321664191805b1d26049c1be80670032055c4dd8d790dfe0f047548563087250a42b4891488733aa42b1871d067e1c14680843917b10f0650183778ad2151a191c0190b32019c02d8e35067a3a4c00c81270ad20df4ac9815706463aa42b183770dbe13a482f86050aa63ae40a384310cd2294c43f8689267a17721bbc05b1d26564c00c806706fa049c1918ea90ac638d419e8157285219a482f8eb88647005471a833d14060c8c1e08d7886470c8c19e9239110a1f54ae1922b028e08ac2aa957f09b23ae40ddc5c72b01016e093837d00ce0064ac98377037616644dd866d094a016c6b786ff0e0a22143ea88592b5e417c67b8e9100d708c4035405b8cda195c2b18d730dfe016c3828ea5110a533475385c720ca13d4ac044a5867e129437f95af196d129619f8705094a221221cc6850871129642c85692b5e1ba482f8cff0b8e560426c8553086253b434484a4837700642cc83770032049c03381bb06f9197e24084b48873029c4428f93108a1df20ddc1bb087238ac746872d068a268c5894439837619b42b484390dfa1ca43968689068a195c2b18ea5299a13a45378ea68caf19b432344398cda055ca1487050ac6222c71787450e52) (ReplayFast.packedGroup 6 0x22ce79b8120915f0c0c396429b86d60a6c39548a98e261c3c6e8429b85360c42453c5990ace26da1b6c36d2031137e2cc84de914b19bc686489f96a619ac56948999d92158c76f4897868a46b244ac0f3253921ee06382ca90d332842b18c8e90cb48bc6154857a692554a426d01504e5212eada8bb716ee4dcc5b048478782176c2a34843a55a3cda236c36f08d920de1a08b80905333ac19f8dcc904f33b419f8dce904b4ab47df4821806a00840fe481d89c214822cdc4e90b35203601a8242824b049437a44c38ac631ea1b2c4c301990d8e1b18365019920261a08cd488e700842394801889e195a3f3c11f0fcd1fd62b085631c051fbe37786210a411c5638987148fcf045c01b47e186ce2a2a3efc6b10d5e03323ebc5631d851f0e70f820a8f732fbc5ff47b381ee1bd23bec4eb0d8d1cfe07981208e2b0cfc8304249a5ca0922039d0050a2a01ca1ced1bd1141006634f867300321602093c7b3001d005634f85810e5206cc1b88295061d001638a8015000a42640938bca83d706f47f241278aea047486d94850e4a04b433e873f09c2142c9e2875524f900660f5830e802b00142938127003215741ce80150e4a2f2c33b8bdb14c22f5a093c127002a23fc2f38b8e8033006400a8bd88c8f171438089f728664e621b5d37f0e55006600c801517b6191c00a839d11fe2f6c09385e7171e1bfc3828885108a21643be8359022208ac1b5872b0d121aa45fb8bd686d708ac5ea917517ae08fc1b5477d802a00145d18a2d2b4a2f2a00cc0050cca45bc00c44598d5250aa11cc4e10d8d049e0028527002a2f6c1ce8bd90cda049c11c8004873b00545e94127800a149c38a8015024e2edc00a8bd3000a1be40ab8bdb17b22f4454f870b0cda3f0c4d1855f110a2f2c1a28bcf10b2417c2cc8fd317ae1cc421885c720350dde2cc95b2824f54240938dc2860f1aa439840a58192074200cc3071d01005600a801906b245a4002837725b6073c0524377802a006400285750e4a0ddc343845922e20d648b481c91ef60e74374c59f0199116622c86e922f51166ad6931111d10dde0028377003300142938015000a006408e84588edf0d74a7d858a8bc716542f144b1a8161f44236c5950e5911662ba87250cee448c25894bb08da11640c38189223e0724a3c913b0dea4ab42738767819a162ca5244e78b3e55e2258c5750e4a12c427184e700d211b47c5406980d2061a258c575039e52040c1846d08d2142c25887b4803300142ba872500321a1c08e85750e4a1384a5d941f24fa1d54328d11f0ca253b23aad40b29961f4200cc0050aea1c9433c80190e7f04742ba911f29da12744064019800a04742ba873f030e06240d0913b00311cfe002857528790eae35580cc802b1cfc00a437785b2006200ac3ab000a0054758857506ed005600283ab002a52643aa8e31047238da3aac0050756005438a812d0eaa1dbc0969499000a055c3b386f904722c7c7558d031d4206f41a0855f241d1dbe2208b228ecf3acc58b8cfd1d460d0415681bd1f461bf437f8ead1aea177c8494755a93200147408e8904730b6410085c31395029608e88930472078c0524557823a506200ac3ab000a514c2ba82d9023a07dc75f81f306ce155c1d280148e8f0db4a5243ab87561cfe293800487570014a2983aa8e67129c7c7440b8882102a1d5c005023a0eac38a85750e6612c46d14733800a0eac38a87330e8e04742ba850b076a055c39f85990dea170c2f8884911161c2c75e8eab21563a823a3c3ab0e2a3acc718870b111a20fc751857b162e16640de909d1d311cce3998de5067a38da399c7330e3a001408e85750a160ed43858885108a17ca39fcda3035a44f2399cddf067a38c238bc2310e951b960d785208bc71acc39843ab800a04742ba85e307560b5c39884e10a164a0c1d286571c3e42c425043ab800a1c542f1811d0aea1b9428587310e2e14841d584a1216201648fe471786aa4e4a372c11d0dc9178e00287150e6615d408e871706da0b5c9609131060651f4941850b0dea195c1d280590a4255741f08685222e029c7d680650bc625fa399c0050aea047438b92fc828702ec06380c9035606940a186cd08d24fd238bc1ab22d91c5629180048dcb1bcc8b24019a8a604742ba925503ee07cc9c18014800b001400c820f0dc91a76a6b869c8dcb1b9429b46e9873a0b2a372c005225600621d7d4d701990dae5ea800f16ed006600c800529ae0dac3e0901d0199005600a83ae8c37005430d428d802a0a3213bc01504ed0dd600a83748dbf00543f344e5802a139236cc015243103de00a80f68d9b005452d420b802a082a363c0151c751b0e00a95728d4b0054974469d802a1a92052c01501491a5600a930c8caf005489c4653802a477a325c01524410f2e00a83ca8c8b0054a924611802a4042305c0151ea5177600a94b28b63005451a459d802a29f22c5c0152939128e00a84a28aaf0054a3a451f802a147a2aac01527d1154e00a92f48a8f005494c4531802a3f6a281c015220d13d600a87de898b005426242e1802a0b8219cc015067109fe00a827e89e300544004473802a11ca25ec01522a511be00a88c087e700547bb41d5802a0752161c01505850f0600a925686fb005492d40cd802a03320cfc015247900de00a8036824b0054918406b90a2)))) (q (q (ReplayFast.packedGroup 6 0x106421480f322b2456c8af84fd007e0e541428223229907a696681e911250bee3818a610e1e0c6c4d382fb128e26d4aad8ded118a342a4dac9970dfe1c14442881f05b250648d0955b253a0414332815d119246ec68c91731a45251e37f8705111e1fc444287d5025a251c5048a0d19ae31348fb8e0c85f703a492a8a610e06269cad181f703e60c6c17d82f10de60b74a42856b1caa280c04a89b494071bc437989050e0614dc1fb89e188460eca4dac093017602f47f692f703010bee37f870505f6221440f8105290a15742b589b522e6381478d899d167926d638790791bf60cf4a1842fb8cfe1c0c18d81f7283244340f9811505f61bac26485368dd7228c2aa87ae85f707dc381831b0f8207cc4829419022a041433f910d05b21bfc382888d107e220c3e5888b10aa221440f89b509d61b1c8f287b113c245cc27d8f1b167a325479186e70dd64fec103939914060bea4f0c67f221a50645998c8b1e023c2c0de8207227e05eca4249a794c2287a4cbc11d150617424c4c573290925ce5c895af132d24ce385888b111e1d143f889330ac632fc6d6812f1b5124ce4c48d9691d71bfc382888f0fe204b44e98973134e23ac49983470cde2b444d18d2c934f2d4c7118f3b133b06f48184973966e346c78a91ef1e0924ce4e986ff11d61c4c1a389f712e60de2475ccdb15f647bc70848a99cc604b42b188a913b250a2265c56f099651242c795c71339210e421812083cb079470b48db8cd6199c67840a5842624cc24b80a5133907ae096870f0dfe236c4d389f70cd6227c0f58cdc8113216438786ff025a022447589e10cce27dc6748e611f4a372a4f0c70f19e2236c33589f691d733947288e4d1f4a371a044c6ff0dee1c7447589e1104e1734345881701121aec218824f223e332c67384db2b01287e7b98e3e943b251ca144a17867a0d046674a1399c60cfc6e24957820a255a506c8c5068e268c69548a7914e0d543024a09959e484c57b4a078b421ba2502cdb5198204bc6d84a038d120d1452e49ef93de2e32500cbc7037a300a1d6d17907591ac6a2286b08edf0d643b740c1a21e03023b8c6fd0ee1000e06b800289cb514c27243c9a8a60f223d0c66d28e115a62b487a093ff0b5ca8148058066487a1f8c6f707e10cb6196880493fb158c7e043178ac63e4a040c317010127ee37b94c093f319c47aa48398abe20e24fbc5632851018613e8060850b1014a03400b850a002a4facdbd0cda199c6d949f394fe19a44f8cbc1154e06f45ff49ef972e06f454c49eb970a0cfc5d849e997420b6438e89cb0b86175c100883693cb0d0419e8ac493c32784672833f1b8d27861a0833d19a1277654e833d1535079619e871f0e3a38444e48afb211a06f40f28df093b3274c677833f1ba1274e1a0833d19b527465e283411709273e19e8e3e939b390419e8df0939337f419e8e4e934b26945dc49c5867a2ec24d2c33d1749031651080c51df520c637889a50a050bae37982eb1061270ea8e9037144125b64b68a20937b0eec59049b9aa3a28824dbc1f727051abe3578662936b3b0c5f191e5209d26be1dd8d7c935755242e849a99b5a158c6cb49a79ca2365c78a8d1d118a37fa092c20b024926961fd8622933f4e2c27486c68be70bbc84385f284ff1f0413f499989aa11c24cbcb930ac22e524c5c6f3106320c44c54995911e1fc4445874513230ab46af927a931b36442b18da692f3411c4bc498b85b61f9c1ed85029313363c56e8d5d23de32ea4c3c8bb130e411c11887f4930f25e411889859bee157c6fc49839b1a158c6cd497d994a3c024bcd0af1e0924ee2b5893a92e70ab4696496f91261824396833386661caa49dc3f909d224ea4b6c7130e1e2ec2467c8cf16b9167e395859f0b151ece18d82f103e61eca4b0cacf067e2bda4abcf0f22e647947934951825a23aa3d9c6c30f65251e0968828928b2ecc19f8b868987130c63b44e5823a1394a5d49418bc251ba2c2c58512111ac62c4957b0e521ac4366493fa80646b249ecb9d181e2e1c5e39213176505960b286f48ba717542e9921c9277166492791048a7f14fc1c743e78cce32020cfc4c10b160f9c2ca94a5033d24d65f98563180524cea248a1f042524c616c8930923b0cf448e493187e60984a89492fa26a525c0e94827904e0d0419e8cd892571c4c3878c509193413c76148c191823642414c8c91051249e72f85631c95248e2cd85992ad92476a1486ff0dfa36123ebc7d71db120de41b8bc092332e0c19f8bae922f034c0d590ff05e10f5e19f8dca879304742e882f107ae0f2428149139226360248acdab0ac63652489c5631af924262cd84e91ab64292482c0290a060bc2480c90106820cf465949019a8a0cfc65a48ff91fe33043348cc491ff19ac3388db290670b6441983349017565c4058e6a91fb0bc4aae952091a7234ca888c8891f332a461c8c27189e231463148f583f20012478cf431b6a34d470c88c51cd923b619f943091d723ac19e834119b923ae678833f1ba523a634092b891cb331c19f8d5491c713b41e048db825a3cec7328dad1a5e231470948d98e261c3c71148d791ae3ae43358d0091af199c3378cfe91a7158c5b348cf867e2d62464c33d0682335a462c231120d016e8f2805a918315846ce48bba75a34542b08d20916b3fd405b86ab088d) (q (ReplayFast.packedGroup 6 0x199c044805b0dfe1c14445874510aa1c0c18d8ab327362c241248ac705561aec037827f8d1218a410985368493016c341910d011223444668ab303d6199c02d86ff0e0a223441f888b0e8a1c0c18d8b0704921b0435c82a305661a3413f806f160909fe2b194592542064c9784249894e12bc5818fb7160107ae044805b050a1c3c58681f915a6227c8dd855d0b59022637f870511161d14044824904fe199c28081ea80eb18fc12e83ff085e10642118ff1238e471403a8350836f0d340db837e83d707ac124827f0112016c37f870511161d141e7866710590f3e1568699183909fe124808904fe016c14286ff0e0a223c3f88885103e1f54381831b07260f3c23a8629127e175c2b88d1d12f634042a9837d00f200cc01083fb24ca16148018d270d8e1c242fe82d9020a0ed420080690766538400044758e060fde294863e879f1c3c6478c2b10ca484c8dd8c530ac20b643e48c98872707e402d4249811209fc02d82850dfe1c14445874510aa221438181eb11b609241e7939b0a5218fc1c982ab10590e4e387870306361bdc4a78ce512a625546708553095601e4019802107260fec93285852006339c3be83f509b61c2416987ff0212041c43c85d50e690f3e02d827f011207ac37f828504921c0c18d892d18b630642a98033004214a431f877d07f60b642c28c4118ba0cfc2b094ee84931c0c18d8c6713ce33c42a9803300420df42948e3524ca01e431f877d05b209246e982311fcd07ae044847900b5022613f805b050a1bfc382888f0fe2222c3a288550e060c6c04481f905a207ac33383f705624e6c35d868f0a6e106431483ff08460f3c8e3825d238a0ad615a869107010fde13f808900b607e409681eb0dfe1c0c18d84fd29de157426191610aa60f3429b85db0c520fdc47c946f0862205a0f5c28512a207aa044c27f00b60a1437f870511161d14442870303f20f1c04443cf825a209c1e3c6290a6d09fe02d8703063601be2e89453079e154a02dc28500de016c53086ff0e0a222c3a28bc11812199c2808b6880b70f1c530827f00de1bfc382888b0e8a11d4333858300b616bca778501191631342b088c5192a56bc61245afa4aa20a22c1c475078e298413f806f0dfe1c1444287d500b6160ca778ded119208d40a390728b07298413f833d1bd9016e381831b2832041413f84750cce0f1c530806f0dfe1c144458745110a207c02d8501856220b202dcc8b22e6016c64a4475878e298403782850dfe1c14442881f0e063c3c7738475248a23c223ac31b283204148b986bd1e4d0f4e347868d28410f1e291806e862f14a4320427f80de0a1437f8705111621545308e6d18c2199c9cd827f1cd1057e2c4815e84ff1bfc382888b0e8a276c2c7815e80df1bfc3828885108a09fc037947b154d01be381831b050a09fc03f81d914c227c43208639085e10a420c842307fe180c7e5915f22b64564037850080ff0764a8786410c7210bc21484230832180c7e5915f22b2456c03f93c1282109fe14286ff0e0a222c42a8885108a1c3c381831b0fc60f1c5a788370b5e29845a8894716862ccc2c192fb273627dc2578577014e1a142538b4d067a001418b847511462bdc26c83a307a6517c13f45afa8f62aea1e3c2850e06229c29b87e30dfe1c1444288450f5e1c0c14288a70b5e1f8c37f8705063629842c1857722c21ecc33392fb094e228c1e383d303e624123d9c685014e223441f8f0f1e6a0c5c0de93fb09b640c42bd8f27018238622c1c7030dfe1c1444787f111162154387831b0b0624ec158939b29a21c0c50d8ee31bda0b640fb87b292771bfc3828885103e2264510833d1c32255ca0c48a7863620de1e486408b5f1f8c37f8705110a21142d787afa8f6251a2d7c6ff0e0a223441f86dd1936322c0de8563206216bc63e8c4d094e15dc05381f728be228c3d781f30aa91f8e38182850c821c0c18d86ff050a1c3c1e487e3214e29844938a1c8fc71c0c18d83c90dfe1f8c382888b10aa29847368e4b273639a471f8e5f014e1a1418b84db1276395a3f1c705110a2114a3d8c60850b0a144d387e3106e1c3c50486ff0e0a07e4453888b10aa102450f8b82914f1c3c5048b58906f269c0ec87e3106e1c0c18d828503f21bfc382888f0fe21c3c4258a23141a229c5048a96914f01e40de88a694471bfc382888f0fe2543c5ac903123d22d741a2901d10651f8e41b8285134e07e437f8705111621543f18b5f143e18945e14a1f8b9a4a1c9cc49e9974226d60fa82d9283226d484f47e38e061f8c29b48a7a68a3f2a3f1c6ff0e0a22145af870f0dee2dd433587e3177221842b990950c4a229a3f1ca9d176e01e4381831b174227a40f48bc3010e1f8a506c70f16fe28261a0866b2862280e2ae8910936b07ec39f49a7850a19ec3818837122244347ee48378c660a1227ec33d0682305a1eccab1118a2ab217dc57712210a16381831b14c20bec14283d909fa2f045d688c5170113f637f8705111e1fc4a0c955b00aa0d4c44983451c7e2e048d68c7c87b3298417d8285106e1bfc382888f0fe227c41ec8bc120620e0466b82a718990f664f888370e060c6ca0c8bc100aa28e41a983d8850b0bec5308285290a15bc5f1428594c20bec5e08703063607644f89031175a19fc16c941903ee4d147e581e9227e4bbc29b81210846) (ReplayFast.packedGroup 6 0xe40f29403049346b49d1837883cb30a46568c51055a522a01cc03905b2506494e810502ba1c2479241b780b61bfc3828885111e1fc403a80891ee603043de9017036e328c69982a7235a0d141a3895b1c2d06de01c8c811a1e37c41a391ac81c33c346468d1b007246b41a38dfc8183274c1a080391a6502260fc805b00ea1bfc0db808901c207943428249018209fc14282b10cda3e8c0de82a2850b016c0db8075011203840f286850492490c05386851e7627f489b84db1e5909fe651866d1959030605386850dfe030413f82850547490c79942858dfe029c34280c124861bfc382888f0fe222144228a691e76299415892fb1f460de48d184a709060d2c45194b9076a1f94a38869a84ff1a149218c9e84931bfc6468f1505623e8c0de92431e09079637f8705111e1fc46408ef105623e8c1bc81bd068a0d1c76e8df10ae21c94134889281c306dc381831b01c102260db805b00ea1bfc382870306361c7419e80e1049215dc053808919463d0c13f8e1681131c0c18d805b050a029c3428577067a1c7c38e888d107e2214422908d13620ed4002926f2926079416c941903e600a404485ee850b029c2bb871d191a272478a827f83ee517c97d81f3094e1baa124c7030636016c0db80e11dca1c7c38e805b0dfe1c1444288450e060c6c12489cd283204142f786e70c1d092602d8ec6836f016c03a8703063603a40db8f731dba06f44d19031068a37c4304941902ea52120dbc0e92b4601d419e871d00b61bfc382888d107e22144228703063607943e082d9283207cc0828029011217bc786870923ca3c92044c5c3256501d637f805b0e060c6c63289e300ea33bc044815f1c9e396c1688e75255e0aac33784a71ede22a451085611cb239040db85530d020f349b141b78e060c5a0c8c67b2219057e03789968113276416c9419253a041408e815d1c9e1c2472c407580b61c0c18d8075011207e473a86ff0e0a22144228e6b0cda26ac7278e410d0a029c060910d1cc503064fb86e313f9022602d808903f239aa044c71f0e3a016c37f8705110a2114381831b1356393c84689b11c820ed47198685014e49bc73185ef0dce27f203ace5b00b7016c03a8a9900b601d456b8aaf0e16223c3f880c1158646b49b981910cd61c3c1a08a2111161d1446388c301122ba497d927b01be169c1e940c180b601d456b8aaf01822ba454c82b10cce15fc57292fb1f4e2b8c341910d0c522b842578ad88183016c03a8a990113016c03a8fa715c60bec56d407581821c2c44787f100b602245ad807526e646b4a0189ee80eb016c03a808916e10306044805b1719022603a805b0e1e1c0c18d82490e16223c3f88089018242fc168815f00de06dc1a091ad14420d14a248703078e24ca0dbc94b198e154c158857f0042330c3148cb724ca01e47f8415f8112030485f870b11161d143878997036e0d047d38a21133626344608a0502be36d20dbc2d10e16223c3f8888b0e8a221442287031292331c6608cbb056200e444488e129d615fc320841912021a3c15a91c68183030433588ff05f632e2060c70f01821c3c4cb81b706823e9c510898d2ab6360a0dbcf73197102263878c15068219ac51080890aba244460a866b036d092603a805b0e060c6c6178cb50cd609246b4870b1f4e0aac4458d630afe1d140378d6504fe1aea124ccb50cd61c3c7d38d63018319ec8d0890114062882044c70b111e1fc44458745187a264460a407583f201d402d80c113ea02220dbd313186d030602d8075036e1c3c0608973144219a45cc41b78e3a0222060c07500b6022433489891b0502269898b9880eb07e403a805b018227d40449313221a1a146c140e18e0620da044c0c10e060c6c453808881831c0c18d867f221a568c04486691ee6360a044c70b111a20fc442881f0e1e4c4c4c68d911b4e28849fd833d0af6353c06094190afa367203ac05b1f4e07e46b1405b850a022402d8393153a2aac33386ff0e0a223c3f8888b0e8a0f0c54a8a970d7650cc8d6405b8112016c142870306360384124839300ea1bfc2d689e90aba53ba03ac5230e060c6c16886670dfe1c1444787f111161d1442a88850faa076415182b127361aec0db914d0d1e01d40de85d716fe484c4e582d92b710a8e37f8705111e1fc4a878ff316b10926070808900b61c0c18d839304920a8c37f95bf13d253ba124c52304910a8e34c8bb884931bfc382888f0fe2222c42a8b5f273609244258b75177e12bc95742498c522f0a070c08900b60a1437f8705110a1f54381831b072603844da893c81c303841248089050a0e4c02d86ff0e0a222c3d5852f05462f645c38079054e08a2151c6991905038612483930112016c14286ff0e0a223c3f887030636280481882a3136a1bfc382888f0fe2280481882a3123e48cc51c834b069a0e0444687852afa1c0c18d81d901c218fc16c82b38bae272a151cb6d26e63372070c4f30bd60ffc1ea8429085e10648ac915f01c23f2c8ad803f08fe0e54166424981120a145e341eba1621482044c05b0dfe1c144458745011207ac333824903f20a8c15892fb0d761a2410986ff0e0a223c3f8812d13ca53bc1bc8381068e169c57a42a38dfe1c1444787f111161d1445e83d911722ab409683411fe60ab493d922d0b460de406f868f0d1a0d34a10424983d6))) (q (ReplayFast.packedGroup 6 0xbb408b811f02360bac0fc812b047218f2095c0bb02550bae08b84e10d0215fa162c2eb058a4d1c1c7439f8416188a1c7c2eb07070b1418cc6810d390bae08d838b0b5e0e42138d4252751046e1c1831904e215dc833811b0d32190208dc27107064df41c18271087a0c641c785372756138408d82eb24aa557494083ca858715c499882c30f690e3e18c8383073e14da138c44f071e09c2227c2710706113c2b893d30bf5113e1c1827109ca0c6429b4271887a09c49e2844f05d2195a138c38306320e7c29b8271039e2702138c38306320e7c29b8f7d0efa1e1434382ef04e252023c2c6790bf51df621e869c8bf70bbca5e948087fb395401983fc8b23118c8e1438f887a0ba42fd8448870710f4174858307050b0e2c8858d05850e0e1c78383063218f43a486408e4f184ca8f46eb824203dc45980f10c261482373c0590a010e3e21e82e9071e160e2fc84498dea4acc471438f863219041c7955b213214da1c7c43d05d20e3c0fd81f50b060c64373413982721122373c69d0c7d1ae62ef8734871f0e3c18c86b90c811af60fa85838bae1cd21c7c319071e4a44267853705d213847ac84e105de0ba418c863d0c82160c41789b70a15160e39193e70dad0e3e174843d06320e3c0fd81f50bf2160c39a863f1222512c2bc4583871e17e437341398dd63d7409c8726871f0c6429b82e9087a0e3c9e28800871f138418c8641071e18f435e82ef05d2142c39189cb27ce184c36b8583003a4d3c82c881c8b071904270850b0e4618f49f386d725060e3c0fe858304e60d649ec46bd86321af429b47359ea21c1e3be80368d7b0ba427086bd0bb21bd2250c85b094220d2375c13b0dd61c1a393c9a11f411c1e844840321151bae09f813d20ea100c83b46bd85d21af418c863c8dcf0ba44e546bd8bbe272a1bfc37f0a411ae6204863c8d3703dc9f3469180660f8a347cc7b095e320a346c83107f61c9c40e41438366050a341c49309a9162e2ba857707b90f8684c83e08a7f162c29f45ad8b5a2c92282c50527c51756965878f0715169e2d38fd888931efc22485d48d031f040114621a5924cd41c54609878600122eaca411f6916be0d281d287af140c1eb45ad895e2cb2182c623060a1e241c545a7a31610148c74589935e360a2c2c0571165160e51480aa8aff015494186f50dbe176c0fe43818702457a2bec6010a0115668e391c508063fc22abc9eb1371140638383e289df4b2c966838a895700cc0108120893f31b482b8c4288d711aca264479817e1abc394849f060911d658e8b19159249845774449880e100c888443d86261f042a143c3a2ae0f0c7af9006885f032c948896287b34fc487843d78fce0bc21eac2ab04b50f4e1ee90fb1f5e01e426e43cf8462347a1e6c56117f90f0e96a840120010e062039158869b0e041a6439585e2015493843938c420c321c0c52d18210dfe393830486a3499c9828728869b2f141968c108697015ca7c803302410cb6607852717e22f5c295832d18020ad4603432d8a560c6449786fb04fe07e4196866f17090cb64f58c0116d62e145d884af0e264752191c6fb10fa21241dd85ed0dce407a17dc61527690ad659c935b14d9019e2c78066814711b42b282b50b124734051849d08920c8c01980b8859b2d942b08b62856b0d9c9cf42a3a3ca248a142ccbb0ac632fa13fcbf10ac63002124cec70ac63b720f2c097036f024c47d419194a23f6203fc07f067a20220aec97d194a158478d4145a96e0cb439540e1912e224a060c5611779022619d95132acd01fe1eb8ce880b704b46fc403980b600e461d8d6715ce1c2c44787f100fe33149b981bd097e36aa03fc05b00722e6c02d803924aa361a01cc05b0e060c6c37f8705111e1fc401c8b0b157a01fc56882a7235a0d141a38afb03d220cc449860905160d54485407f80b600e4585870306362aa437f8705111e1fc403f8afb067a0d1c483837904560a7c4bf8b2a80ff239c37f8705110a207c2ab8b37283207dc0f98105120a45cc59f8b2b0ad60574277843d0ab100e637f8705111e1fc402d8703063600e403f89d1011203041a28347176203844da805b0dfe1c1444787f1007201fc4e8808901820d14381831b01c20514a0c88330c12045c06385ff297d05160a2803900fe022402d86ff0e0a223c3f88a7f26e62e120a2c03900b62daa070c70306365064449805506a503061bc8b6b054e2e1203fc0390dfe1c1444787f100b6022403f8b6b018203842658be481c3016c53f9031176103064e28bb1068e0de41588c0e80ff00e437f805b0e060c6ca0c810500fe2fc45f287092b5e2fe203fc7030636016c01c8089283204140fc81e900ea01fc29787030c8101fe37f8705111e1fc444687850e0629fc0ec807f2aae051489f822305ee0dfa044c03900b62f1203ac67f25dd00e637f8705111e1fc402d8075011200e406089d301c206dc0c88249068e1a646f841b78dfe1c1444787f1036e4dcc8d681bd068e38420dbccdb133a34b2070c9d30dfe1c1444787f118a207941a381911346327a060c703063602240af803900ea1bfc382888f0fe2016c09682d903d2506494e8191020a0d540ae82d101820d040708249054e3ca2070cc8d0e12325a060cd1b0e12349201cc08900ea1bfc382888f0fe2016c381831b02be030407081b711d6) (q (ReplayFast.packedGroup 6 0x43c01b45698ad217a4a2545b5841a00dc3d1865b0cc21ab412145b1837a2dfa2d7c70b0dee16b2060c0c10e1513fe38586f701832e842d680c109fe26545f9856117f516b644388770e221c4c1618dc9132a334a2c6c6a9299a55d439545898e261c445d4457d8e221c4c6f44567a85250c437e8d5086ef159c292837680331a7cad880188a971c4c48e45358d3e006600c87288a03171424f44ff96f615845be44f78ac63832277ce130ac637fa272cdcb0ac6371a24fc6f709b6520a23cc1bd018511d68098ef287030e045c4444f868221c2222ce77067a3892194c72124b21f6c1948dd4869714241a5442f855a1d2a1e9c42f07a510fe992898f1ccd0f3e1e78df4887b02b403443519f960d448ac442f867e0d046ea43d9961e0cf457f43379e32158479842e5866e0cd40ba82e487a7337c19e8cf2879f39146c58d1324263bca1e6cf17079e38021d9c87d09fe407c42484f6873f1794087d563021d0e4e50b8a1287230f345fa40c181822eea1c7d3d512bd07c628981f087071be437d8b3287030d045e4435b8b8a0cb21a8c40322b50cb637c8f56864b0e047e5431986aa4fcc19b43058d56430213bc59929da09dc9ee84450caa1a9217dc7110e26382a175c7110e263812161c7110e2638220a5cf4f26ca3d1a08dc6f303661b92087c43f287d01de70b833f1a650086010866f0cda342a010cee70ce2344200fc15d130e1f744bc400b810e002c900801f023600849a38535290900d6288830c8043002c00f811b25560b5c9c4802103f2104403b8099017e10543cf863b13da0b5c01a40778bce002a010d3470017007c005811b265614ac2b8940f058600849e986408043503c99582c3021e41a2005c0770c0e07e403b801f02361904293925509ae0f74010809701261f0447b89ed001651341e1912305da1c9a005c11b0c82007c03b92550a4e00843e0937513da0bac47b8603017602fc05e85b1005e0e1c1ee84d70786052c289800a85d701dc01087c111ee007c32092550126025429383dd09ae046c0c0800505da00d639383c28043007c320852700ee49541ee811b039a00d4019802109d618ec10583fb060a51bc24e8662839b07cc0fb890480ef01dc340801f0236154c2ed837d0dea18040e6427185da112203bc6810d3a007c08d827105e2046408e811500ee1a0432090e7082205ec0bc83510e4a0bac36f863b09de143c357839e85d713ac3d186f508e2179434342718de21bcc03b811b0c760e2c23c876e839b1bc4379866322fe45e41d940778632073400f811b00ee0bc408c81fd0a020f4c0f3951f0c1101de96586f104e22084289807684e30bac31d41cd803e046c4cb412b9e6a0eec78340b787763b0200fc01f023602dc9009389039a0e4416b85232a460e5427695290256086a0e6c0b7003e046c17d81cd04e10bee05b801f02360e341ad82718a460b5c9c492012a4622cc1ca802b061a4cd42eb87ef089e16342ce40b7816e09c421e869c84e30e0c05b411f85ba04da05bc01f0a5616d400f811b0a561a0405b838b07220734138811f05e21bcc378952909de45e432582fb03f620c431f42fba2f213bc41081690a5611e432594d4823f046c00f868105da015408f86bd05eb14ac31f411f8a4623f205bc0b7021f0a3c16540b7a892007e08d811f0a4e02dc900938905ae007c459839529120bec18640b7823e02dc31594fd0d3902de08782f5016e23a431d40b7823e149c1c781f9016e0b4e02c857c816f046c08f838f0a4e07e421784d505ea53f41be810f03f617e437a88b305a60b7416c85032ac60f641af8361068a04dc05b86b30e5215ec289946f08620e4c0da832d0786235c1928ddd1bb637641f1c4db10710c965f58a2d16ee08c424f83250fb21e3442e91630c9e173475b43938236439c7cb829f065a0f0c23a40b7887e02da1c7c63b05eb046c08f8527021e189c2a586852b5e0e3c1789571003e07dc17a873509ca1bac2f0927f07261f4c873438f821e047c08d854b03ee1bcc2ea854b0d0a189c293838f005e0f8c17a454b8c4e149c47e86f30de20b741ec8361026e0f2c1bf42f581260bd48ce44e5929a1ae2247c093013202fc4cc42f5813202fc17a8470889f0b5c47e443d8f823fb401143d3a29e13521c9d36124ce11c208fc11f0a6d0b1617691bc823f043c08f857320ce18fa08fc57320ce190484182ed0565043e08d810f24024e2416b811f0a4e22cc1ca830d0c2a1882095c2d711660e541c9411f858a18fc08782c50a6e0b5c095410f858a046c08f8527021e143c28983cb0c76216c0fd85f90bfe22cc37a872528320b742bc855b01a6476487843cb8a26185c394407782961ca2005c4d70796002c2d6807907a63ffc7ec82f70879002e90392052202401c8f5918f091e01dc005443d8b1240021e5c4d709ba1a3c6bf410f823e046c162810f252e439a087c4ef0a4e043c0fc826d03ee18ec392857909d224dc9ba8395071f1abc418410f8a4e4dc41c7863b03f60df42fc85ff0c021bd439282dd0a0615e4a37854b0a42043c09b438f89de149c31388fd0de20bae8148622823f14dc162863f0236047c96582c505d60bc432081f903f64dc4814883085d70b14176812b8566190208fc537058a047c2da86810c7e046c17882dd0c8207ec1e0838b09de1a34a098390823f) (ReplayFast.packedGroup 6 0xb04164c62d0a6d034e00d80d329ce034c34e801a835b19cc9af40d38582006c069951d007210bc1c88bf5035a132c5da8c0d059207e46058bfd173e304426d82d50e0219a49f242c980720b220d6c0d30072006c16081ad0af25214164c7a30dd506b6069801b29ae112c01c831b0426163c6fa81ad0cfe155c365884c835b00e40d682c90fb22e2411891b1224a46d42a08ed681a7006c33985fb0b021a7c069828f052a3fd436b84c90c790b0600d82c10b32282c1bb42c18ace006c84c801b01a600e45f441aba5ca161a069c5350bf6160434f82c12909006e0d5800b01a60fe416685250b9a006c01580bb26ea150c09081d305e20e3437986f106fd17360d580d306bf0d7c2738a070bb9155e0f1858686bf0d7ca5240d381a618e2281c5c7093d0d368b985fd093e011408385ce81a706ac166800b01a614944748beb0a0654741a68c130dee1c2c4428c0f03f22e1c335894510c10d36a8e800b0a4a0dcc2ab834d176a303434585cd17fa2dbc5cf8bf509b60b5438082070df61e722abc00b0a4a1e3c33385572a3a2fac510833f0fa607e45b887e712311f4e0fc87dc8aaf2fac0fc85568ccf199c33781f917091e3e5d886672a3a2fac51081f90fa624643f387dc8a0706ac06988f70bb207e41cf81fb0a061122069c0d317d106ee2ef86a92b2a535208fc00b07f2177c35494cd159a1caa069c1ab00161e3c1fc80d309d21664a7685210e5a4f9c0d7811e81a71f6c0d582cd01a615e43928ba517221c4c3328be10dfe50a419f8bdd17be136c5bc867903762f8a3edc56703551e3e31c80d397d206ac005862901a62f9a1f3c8d92861034e0d582cd11ee159c06985890af20f9c39293d30cca1e3c48c89eb0fce1f4e5c5833f16e11e3ea8e8be114411626274859929da1cb414e86b322f212745a543e783560b3447b856701a624ac1f38be10dee15e49e988cf104d09de64389f71925034e33a85d90e4a15e427485990dea1cb416d80d303f609da2b3c52500150b36294800a83570b340d585670f5e00e460941ab8b122f243e985890ace0b343d786cd0d0206ac32794f50f1e2dba327c5250c8106aea24852303560d141f892450722193a3c7c2b10f1d1f4e2c48be88f5f177c354858d29a9159e2c4856717911c5e1558cf28acf1ebc2c4856703f21c5a3d7c58916dd159e16685d70d5216347fa85670c45162616680390bbe1aa42c6862329aa3fd42b3c56703f2143ca57456787f61aa452485df060e14640fd86a4859b23bc166803918260b3401c90b316de159c73987db19e5159e16680390e2e2dba166c2cd18260b345e483f7059a2dbc2c4905f17120aac85085670c7e1e3a2c4c2cd17d1159e3378b88859b0b345b68bc7173a1bfc3828883111e1f2c3f887d3235a0d1c5d942cd87ee2e84166858906ee417c5f085670e263714168831b0f5d16261fb8ba10b122074510863f17d52076166866f16e22e8491c888f0fe22dd41588379068e2dca2b3c77114410b361fb8b59059a0ddc469866f10390b362b3863f0599159e5d083f716b219bc2b387130dee209e43b888728624b1461c463f8a4a18fa2b3d4f318921c442b344679106223c3e587f10fa646b472142c18cfe0b0414a884d04e6119c36b41bb8dee1bfc3828be5037622123eecbeb16b61bfc3ee481d974228843898b5c902f2e842c48a2090131a048db8bc89003171c19647ef85561aec7b6936c8fcf48e4817939a80d7171c508806a8fcb19b46c443d783ee07cc1eb47e39dfe37ca1b0c35f06c20d9443147c9999234f438087c88fbb233c49594288fb71ecc73b47d980723042330c70511061f2c3e9877128521ebc33047d399e2337469d94b5198d1f266648d3d19be5604428939a8f7f3bbc3d9c2ab0d161aec436886f10b2214c7d2939b1aad1ebe1588f6e8ee322943378cb9199e1dc467146558caa320a3c6c78d19611e8e5e4871797120a9c38b46eb807224ac6578c69185a53d433586ea8f3f00e46b58e731cf24e6c73b4717976a2e7c38b8c108dd732bc6488c3f18aa08c437d86ea8f1f2fd45da8b9f0df64b4a3c6ccaf195630b462a821d24c1178e15591a28193031c06483610bc5181e3038d128f1319bc59646558cde30722f2d0e3242107ae109858f03d515be15685e48357512483981ab069d050ea24910d0a52050a217c65517910cde1e683370ac23694705842f1cb9113e337844e814b15bc05246cd930219a44e3442f9a52243c79743cd9c0236647298d1f1e320f3421742c9a8360b242fd46c5842651242c794d70d4e1b14a7d86cc8f0b384c73283471b591df69f9814e8bf71a7c2fd85808e4339bc7a28e1b1b6e29e469b46618e221c4c6e4465b8cc2196c35692108dd71954a80887e8dcb3fdc48446af89c21494adb46ab89da4ac2310c3d3264a188413341f18b3213a4ab6872d0a4206ac0f8468d8a2a55b2262c6fb1d95052619a84c502910f3e1e786818e261c3c71243cf87a651a41f890c30e421f6c1e7466395fe2d5c56a8aeb161e243c5aa4655867a2ed2327d1b7171111362278d128733090c22683988c9752bc439872a8c431c8499287f11fe6337c1a38cc88c1313b428d934f0e5906b60b381ab035a1cb2303c66f1de917ee8d487288bcb3e548428fc90276434a2adc9170ab51756a8e9037202e0e4c510410f841a))))) (q (q (q (ReplayFast.packedGroup 6 0x3fa200fc6ff2a3a429c37b8705110a057416a81ff0b8e560400f8c1f093e308200fc8592a3a0cfc38a82770a76007a0ffc9790e2a30a20aec6dd18a104260f8807700360054069937d1ee615dc9dd92550ace04240ae870b110a222c441884510aa1f2c323947b12f21c5469c415da14e1c2c44288452626445470e41098dfe54748538705110a1f5442c810905aa07fc38f801f130e09dc29e832a8213314c6238c4f182e31443fa8f1c80ef005400d80d30aee4eeca8e937d1ee64954853800b00ee353c660833f0212426c51041098a5e23045104077802a006c0698577277654749be8f7324aa429c01186f700160ffc37f824f0ace057438588851106207c3e5827910c2258403b82c105aa0cfc9ab896b1a46042468c42c19c32335c2f186890b3e1ca213cc6f7189a309419f8860849f15dc0e7852f098e1ed4385857b0b261654442881f105621643b3824f04f23c9c7028d231e463e94792424f9e163c3464587e71e1d034e00a800b049e18b400a80d3049e159c08f85f505820b0c9898d8685870b0c069824f023e1bfc38288830f962214a8e801503e2159c16084e70bea40dc175908d077a0ee419b82d526ae4c4c382888510563bc47698a27144a2cac38484db093e041c2e582ff002e4a842a28815095a10d219bc6dd1be10bae2fa93131d8d0b0e0f88d8103e2093c00a80d30ace047c16086ff2a3a37ac16a8ec11d9a140c76e42c180160ffc175870b110a207c6c186ff1d8637b450c8ecf142a2c9c77282d502131c242fe849f0212041c2e9411f823e0052127c015049e23dc34e424f81de00540f880d3049e0b046c187e5205a3612160c6ff0afa40dc47b800b07fe1c14442888b11062234422881f105621543e5883f05820b0c16a93570c8e097476d8ec516523b4424f91730bfa136c2e385cb0b9204240838eeb0e6e0c14408831f85fe4a8410a854485ff15ec2ee42c380160ffc1b98df30fc637ac6f78de7040e003cace87a1077218341a1937726650b0644187cb110a207c37f857d1bda0b549ab8ec31dc62864767834d164d093e2be8c4518620b5437f8c7d18ee31fc2808c7881df159c00a40d3802a002c31481f901a607c400a8567206e03bc0af90a9049e0b0469d8dbb067e0f9a160c6fd05820cfc4728d3f1a3a3e1c69342c1a152547481b9428849f057c0778df282bf18cc00540efaa3a40dc35a90a901de07fc0af86b5215240dc1278cb90fce343a127c6fd12d107fe19b81ff182a307c6108f87185103be6228def1a921f9c6f840d383e200542b381f90586002c1ff86330582093c0778713206e034c6868cb91a0e342437e923913ee2214441882b0f960bfc18f95a085ff19d42ec84db0a9210c432d40d38e26034a161c01500160ffc0f8856703f218cc160824f01de475c81b89691a0903be81b82c3069e362477682d50dfe0b0c10392c5110a220c3e582ff26ae207c37f90370dee3b5451580ef09b645cc2fe9581008a173a1a7c6f70cde229437e8cb912b2257468382d5040e48e426d88851106183c40f95810f9613e417f804501de173a161cec90cde3412127c2c1001618cc3d888f7069e37bc00586330bb21bf46f383710586355466e8e13040e27dc962888b0f561794224822505d2093c8be4371a58a222c3a285e51fea1a2435d82ab199d0d3e667866f1be50cde61388ed18710b066228713001618cc32a903714420cfc60e42678d1255620f8c2cd0029057e510833f1a19034e19f8a2080df505468d403990c21f34a5a401580360c6c0378f7303e20054505874909ce16841b8828f03ae00e44c987d122764b7201cc6a301a5005600a801b007201bc7b9815f08ea0c6c0a1951d1c8a37d4642833d07e2433443087cd1b1652d477741f1803601bc07486c52219057e00d831b00de050c33d910d0c6614da0a1d5a302bd01be00a951d003600e418d81f100de099c2bb82c107e2050c9f5919b066e029c0e6803306fe082219bc6cd0cc60f4c3908337069e200473b434f837a188219bc8011e790b0600d806f0d320f1a133c01b03e201bc00a80390636099c0a193eb0a6e0b040e683ce85830fe42f084eb07fa2782133c01b03e201bc1e381438286006a037c31b079201bc32041f18c72006c00a80392a3a0c6c03781f9066e0f34859866307a61bec0f8869910c221443c6879f0c4206f479f8f391e7a4e6c6d741f1802a006c18d806f007207e41e686fb07a6198c85983372a3a32140a1886110a21e7c31081bd1dc1005600d81f11ee600520f8c31b003607c42ef86a90b1a1ebc3118a4907f6154a0f8c639003607c40a1834f23364fac17d831b0bb20df433a81f9058221ac168860707a6192c32e8ecb1a261a2437d83770fde39e4133907e86ef181c658844d18d10d3e31c834f0636006c0a181f129e207e4160903706ee0e4c2d74377a06e0b4438e87711b121c2c37f888d08ce198441f83450f0a1e243968e431d9215ec9fd434f8036050c0f8834f286a0dda1bfc2ed00d10dde81b95bd18b2152c622434f8dee006c0a181f1063653c40fc82c10caa40dc1a787190b5a1c2a1a7c65518b213f45104143a892050c1a742c183f20e7c2a941f18636057c28285d081a718b4a06401b8036034c9a9869d0036034ca7686a70b321cb4ad8831b06e2245c0d7926303e1034e00d80d30812) (q (ReplayFast.packedGroup 6 0x1ddc2bc8f79099207ac01783a502c211c20f5c1b90192044428684bb1fd906e621c92372b6204420b3c8ef002d044601b816706e9029600b81f903d500667d986090621005e00a80a506da48443bb9201033e0b5c088955d104202e408f834503d6006406484e917d607c40dc8c0b002e2dba0f8d51d17d62e840f8880b144107c60f8892080330fc400a836d0eee480400c92370ce655fc7ad81170b860a7c0ff8c0b17920bec5f58ba12a162e220ffcba127662f044588b7483d714a431e4111814a535c00a836d0eee067c0ff853702224d4c0664111802a48045d081eb17d6204c1e8811083ff029433d8fc5014a084c34f801524022e840cf81eb2a3a2594481811083e327cc51040a5814a18e20e7c599023e53b41b78a5701724f72052c01524020b5c0e781f1014a162400a9201033e2fac0f593b9102e24920f5c2d703d507c600a82d7039e48045d0819f07ee2f84854896d0b1207b600a82d7146207ae42381670a8d073ea78815c833f067c0fc85250c79059e081813302ce0dbc188419f89c2005416b89cb0c7e079c0cf81fd104203241ed8018833f005416b85f9139503061f880c10722067a0a7c5df029e1bd20cfcc1310122e220b2c02d005e17a20b0c68504d619120afd3651821056e063836f06d5053ea66845528b904c61b78131062105264d28a20824b0e94a8a411f829e0c42088ca31071e2882044c5df02ca0c1a00fc18106621caa00ac015003e0b643e08089023e044419d831b02ea04940fc81cd290a082431c4125802a007c16c811f01120cec0ba811523ca1f042bf86ef09d60df4092812d21b60c143bc8638824b005408f87c10112007c08a82d90afe0df419a8369067605b40aa858f0a520524320411f802a0b640448319003e04643e0811f047a08ec01480f7237a281c290411f8112007c00a82d9024a0c6c1668359025a0b943954089802a007c16c81550f82506418d87431ef6438c374401f802a0b6404484e90b323dec00f833b02c20b643e0831b06aa506429091bd0dbd022600a82d9003e04440ad401f82be0054044823d047e047c0cf948503ee07e40e7862d003e14da0e7c5071085067e00a815f05b20c64044823b047a047c3e081f903ee03dc31c801f140e3be20afc089002a506411d87c10636281c7bd415d8bb21122044c01505b21f040ae811106760c6ca0c8055011203cc39f84e30afd057600a82d9024a0c6c94d835906663dea092c2d90f82506402a81e301ee0d4c37a857f0bb2225208fc11f002a1f04166852305b20c6c1ca81f9283207cc0fb80f70e7e04840f5906d0d55047e0928015059a148c2c782d90aca13a429486f5023e175c1024125802a0b3416c812502b702241934125802a0b643e082cd0a46084c3b986f506fa047a00bc38126ca36e473b87e9002d047e18d88fc822f1a7c36b83650c7904262168e79020f10b438b40efa86a04b2069c34104b20b9c8d6401f85b21f040fb81170249006e167884c802f46b45c44015802a007c154905f0b32006c7b98909002e002c39483f9137d032694190c680df55a48fd40238ad6056caa2401f802a006c011806f003d01de0f981f705d20a32037c01b002a19e489b4023803600540118257003d01ae2b18d048047008c00d80150ad61c9432886868047006c00a856b0e4a19d400fd11f0b321b9200bc01b0546005600a801b00d64954011835f002e006c00a806b24aa15dc9dd8f7321664df417d856707e2007c8cd806f00ee034c07785c7021203247988dc11e9a041ca3d40c98b8e0bec0648d2909b61f22084cc2d19623c7465540efa1663d2c6df8f2f1a820b5438084db067e4f92069d0b31a3e3c5c064c33f100101de8598c5500ee337a037d0b3194e3d0469b8f450f663d1a00fc015003601ac92a80230aee4eec7b9800b003e03242c9949b019901ae00a801700d628c41af406b8036005400b806f01a607e400580ef11ee32140848eef1b163ba4779806b0d120d843954109990a37d41f882fb1dde362c76b8ef51d963bcc507868b040e0b5493b40efab4618e2069c11f003601bc33c914503f20fc400b82fb190a37d47778d8b1dae3b2c77485c505aa1c0426d86ed10f207b4428864680df005c68980d300de07c400b80ee820f1c0416a84db25c103be6fa90a305f60cfc8618ee910023bca069c0150016005c037815f0c5232146898ef521861efc77940779c4e38843d98e2480df00640f8801700ee047c303806e80ef005c6c580171a26005c77a8017002a159c64280d3067e3b2c15586fb01a60b5400b81f10bb2181c03b872321460bec43e887f0e8a4cf413386ba81a7005c6fa407783e2005c39286650cea047c037d0a305f637d47748d13067e0d6c777401fa81e073c3da819f099a130429f876f26aa1cbc35682ca802f006c0698577277654749be8f7324aa429c03b8017003e03bc4c1870b14422214422806f067e1fe4662406fa8f6354a00fd313097d005e03b80150036034c2bb93bb2a3a4df47b99255214e008c0f881090ace007c0ff82d50dfe25e403794290e0a0cfc4428d2d1a4a2b444ba8971103e20ac84684db22e6127c1de83b9020e172c00b84e7102a0c7a00fc01f0dfe429c0ae81ffa14e4c4a0aec9791bfa384457d8e071c46336c38287090556178c44586890f561ca4114857b027e) (ReplayFast.packedGroup 6 0x19c00c80170036568c164401b8042019c00c8015002e01bc05e831306ba006c9b740bd812e458439181b680df005400b82d7003200842f381f703e61cd40378067041200dc27681331df21ae40fc857b0bea54742e190370c2a0c441a280bd02ce3b84774832d07b206f472240bd8bea0fc481b80c1029e3b8477484450b5620f4a3d406f823a15d48cb81f70d5e08e2010c0170042008c03780b9802e15ac0338019002a0b5c4cf84e92896447c2cc811914ae1cc477c8303258101be8cb959a80430084033801505ae005c0378095268e02ec05e810527d6006404b8107071e40dc1c980c4804300640448021002e01bc03382c88113005400c82d7003a13b405c402180ce00549a3801905ae082400b806f00421b0c0148217017e0584a6a8689011102fe16b8209078100860338015268e006416b8209002e01bc960884700420fc42738755088e06ec05f87290e5615ec1a2830129aa082c0288181036a0e4c060d51d206e270c21f40bf8d12006400a9347002e211c16b820909ce111c0dd806f00ce0226a8e83f1004240dc1c9886113860302037c11d0aea465caae80fc80cf005494f8067002e01bc074831680df019c00c957b002a1d1c236801700de557404480950fa213d435840898ae255a40fe802d019901be886806f08121a1a037c6a90425019e00b85ff2219006600a82d700320d9c85c9349023d007e88b81870342075a00cc01700323dcc31c801926fa005a00cc019002a005c16b801f06da4a9403782ef06120c341b794d70112019c0f994850b0e05fca2683f302ca4662033c06f002e047400a82d70112007c1b692a505de0c241ae8119020a006403393cb09b213a42ea81388113007c03782ef002a0b5c1b692a5061a17e48cc406f802a00640378825002a480400b8019003e019c1b680890ad61ddca6b8755019a02f60498d9e811301bc00a80170032007c16b948501fa208427480c880df005400f836d254a0b5c037802b02620eba037c017003e24442b581f9002a480400c806700de02ec044406f908e0052033c2d70ae211b4074891110425574064806f023207f4016806680df15c4891806f01fa153c298401f803e18e2051c7d12261007e00c8015002e0b5c00f811505de211c05e80bf254a1acc18685150e51007e00a81f9268e0fdc00c8017232e0b5c00f855d0ad6028c7df81030266051c14d83450726547485489c30212131492c8329271a33ca051c0150032056c00b81f9268e211c044c09303ae153200fc017002a07e49a383f703ea0b5c0fd806f003e054c05681d70311007e07e91230145006600a801705ae02243e090bb02aa42e411f82410bce05649a4929f0872211c01492bf03ae42e41b3801f00324312044c017002a0224080836d1ee6436c2c08673246e1a7c2b5836f0e52045c90a830e837313a49e5415f8232057a0cfd1990619059e510814f8402273c6f64101802e0054044863881fb01a4028843c8113053c16b81fb03f207d433a85d929e24d1c044828d10ae1bd4019811501fa0c44080839906de44c42bb88b4829f0b5c8868f890cf219d4aae814f02320bbc0afd3cd006a4f2a0a7c46d0ae2448c03784b1239a1ab41d54139a8d2430c3408138829734bc2b18d1c8293308c2b18c1e8213042410e413987a641247654111841a512a083c5df056e053a060c14b10da1aec083821c817347b49e540898cea0222051c61105190226a7885b4802f005400b87c121720b5c85d836701460c449a4808903c60a4c12281f704120fa430540a3a1763dfc2cc900480370b5c3b489bb13fe146ca9b40178036005400b80b903ee028c06086151165030616b8615139502e600a80170036028c9db82d70bae0acc0fd88b28147006c00a82d7002e4b04180872b0e5a1434a9b401b802a0b5c00b801b1416028c17785150619028e05c81f9002e006c351862d000a021c505801502ce16649ff84090e9207dc0f982d704124b0408883030a6e076484c9059136e184c09c88b68037005416b80c100360bbc1ca830c803702e40fb8017002a0b5c05183f90036512c2cc93530f85006e00b8015240202e40f981f703f20584060801b05ae0824a8e811117d6025c04980bd14ea0b3c1398685029226940af8c0a8147005400b80b903e607dc0fc8161018214dc00dd20105ae0824236858f0e8e55ec92285570146044404982cf03a2006ca2685c10a525532060c0b903f2193a05cc01505ae005c1049347174202e41b6840914161a8c908859902ce18b4905951d0dde175c9e5955d00aa016429b86ef07b6142c80b855d13f628845c48b6f165e30148118bc88173005c0e7955d037200549a380b92a4603042748599115e3be2060c161033d02e60e7801702c2429caae81b9002a4d1c236944901720d1483980c0839f005c0dc86290a6e005416b801703f61af4a7881b90bae22cc9a393b923da13a434c84ff03d906e600a82d70566193a0cfd51d07e22e845f590a710fa212440b8c0b28f630420b3d3a526d105862ef86a929a9005e00b80a583c201d69da90390e55005e00a82d7002e0294177830d072a272c03a81e700aa17e40fe40a591de005c00a82d700aa0bbc1868511233217e49e54017802a0b5c0cf801703f207dc0f980a502ce52140dc86ab02c2512c2b481ce82c314dc0dc94d706da))) (q (ReplayFast.packedGroup 6 0xd8c154956483e314441aa80f100da00ec04a918b25060154423865727964624494824d0432012a0f7d317009507b604582432a7609348c9809d05124c8a0dcd121230e00ec045919100ba06fc025918d0ffe4c5c3ad9531263602748be827b051209348c0919321be0b2a0a5c6f10a1216120a3c13f028d00468c5808d22fa0a0448695310eda004c0089317271e08cc1f7824d0b4e46e4494414785da424208ac51721c1044e2129336822302147ec40fd8a26462c28a800321c103be20c850f0739034e97982b8818b463c2d3918b080201348c440c18bd6001205bc5152b150226289919080ef0cc48be40738a2a4382038d13f1fb2562c09f92ed212101ae39491a90e55010e33c94cd270e1aa4a64872b0c3e12f2011c06b00860454011808900e601c4062406b80ee01ac0608231008602dc3a582a710d2008c33e806b00ee02dc06082310e960a9c044913701f9030602180d3004602244bc807103d901de021808900d60934069812d004607c427780718cfa44da021c08900d60934069812d022a008c38d871f008613940f782ad26fa510c0a54043822a034c011806b0112010c03b937d01820f544934043816e034c16a802300d6022438d871f055a0d1c3a58379046208bc11687e90fd61fb442287bd0faa1ea43e7874526fa08d40fe820512ee4fdc1148acb0bde49ec02180db09061b6c2e4807105f9034e0119435011102de011806b049a022405b898301de06e4088811313520ab40ff898d04b6051c48a840b01a507fe044937d0045051e0358111016e044c4d482ad0112008c126898301de06e438d871f24061714930884513f22454436809b0cee110439986c0822702247b98022822302dc08a820a81a702dc6c985631b5102e616b83150226469a03bc11500ed003e821800e816f008c044937d022a01ac12680890aba034c00a916105ae0c54945955d1042046436186df01724f3405b874081a7008c04480151ee64fb2011c01500d6045410084c3054e0934044871b004604b412481ff04622cc43dd933d041a244c0698345062a0b5c14c402380d6045410084c3054e40dc12680890aba1c6c38f802322c20444489820306f2034c3f4822b0f7a1f5412f809b212e07fc11a814703ae0612088c31505ae4b0402a8110841b0454100806b049a02240968249242607fa093c2ab024d081679985631e1907f664f8563191907be044806b049a04b46fe85631c2107b678a85631e7506e66a585631a99052e27b8dfa829318bc005406b80d604560e7801480d70054102945b022a0a140f7814b02921c7c04481fd00d603bc0f6834726b21fa43ea8235028e15743024115840a07f4044855d22c24a2c18a8119022a083400c81b8841b0b5c4cf420583de022492a8204841735742b18d60840b22642618201056215749e987d727c609242e3871b0e3e50ec2f7420381120d141a388ad03fd080671c8e3c83ff37ac2b18de683af0edc0eb41fd811240dc92a88ba83df1574a4281ee83e31fd44c241ef81123dcc03541ed99a2158c66a408997c2157404494170f7102264698beb17c256bc04481ed126a0aac38d871f113619dc13f825b28f62e9ca1d80292b7d07b6ac68be083d7280455541e785c20c220f0c66f236e4ce492341cf8a5a002a0e5c0d7284106fe1cb91771fd6027a047c08f249906ee33792c2836f2f64002937d1d0d0626313800481ff1bd494180ff0ca5061e0318091090a4c6a0c0c3a50dbd059e63081bd1935056628a81590e5905961a0907e82c704b412341618a3222820adc0150c620d4c0ad80550016078c8c184a50486506c350816282b70d4c02a800b00a2056c34b81cb2675056e02a81e3094a090ca0d80cb0ce61b420acc1af0d19055623e889c82a7054c56382b1054e2b4a0a9c2ab054e2c320a7c28f059d051613682d081a70a9c06941398c321cacaba8728826b075c06382ce8267007434840bf817e3182098c6f90df6322a08fca4509a9045ea28813d080643f2084d18b0916464200cd2c100aa07d400c854682072afc55682ad156500de4df872880331bbc2ed82e1003200da080c66f26da4b0a07ec0fd1912158464940fd8abe06fa07bc1f303ee4b0416b80f706ea0eb47c180fd043618ec28a853081fb1b1c30a9490818b39942b18e508183316c2b18c5e811302245bf40bf98b60eec62b40b986160c2430a919881471be41dd80a2816f1444129408185be0d5c04040a78cda0c8a051c3b30dc21b8c51e85ec80d701ac68440898ac62dea039d19f00e501de72785631cc501ce723855f1c9101be36c903480d319c41964067937a2c42032c1ef028900d603980148053083c00a40218f8224c200fc28f00c9006e05b8ed8803304cc10d40178e06005600a82d7002e0064033801b0f8242ec85c8159003e07dc11e8706803f0d9c101812c8037019c00a8017003615dc00f916124d64d1a00fc0170036006400a8021003e045416b81f30052195c11b8414803f006c00b8021014e00542f3857700ce007a010c017002a006416b82090112008408c80290d8e085c17780348043022400c801505ae179c00b801b0aee019c42380210b36217c4cf402180d2028c028836f026a4f34188401b80364d4c00d8021002e01bc08a811d017101be00a8019002e4b0403b81f70416177c402401b8042) (q (ReplayFast.packedGroup 6 0x54421b831d04960952012d40100ae00949b3402b8026015c1d083df26ce15dc030802d005653fc3128a4c80c3004c02b93670742154a024c01300ae4d9c0798095004b0e841e040138026463c27985092312012401280518ea23f62012c033001200fc2de874f0fee009420c918a8093004c8c78509231200cc2798009266e3f6401f85bd0e9e1fdc06083c480671004203918b00923f62009c0130852135ca6b84ce803b538ca5540138ae613cc00495ab0a123f648c4803f002600748c58929004a1fec3ab801fa95601f482580d9269a460200ec4130926426426a4013a31256ac7ec913f01ae004c00e8929092651ca009c0d7007e002403e874d0e9e4c043fb8025077e462c00985171102438200ec03f00120ffc209807d23161d3c3fb8024802314ac00a40098012463c2148011227e00248c785bf00c2004489f8009231e16fc00e904b268a3f6401d80cf0066007c26a84d7019611ec2498491092e462c8c6809f07361d643f984350c86095492a8162803f00cc00e904b268a3f6401d80cf00ba022c004918f002244fc35a93050daa464c8c0827d003e02743ac87610e7a0aec1b9933b083a062ca8b9190803f0934128815b22f90076004918f003e11a4008913f2266007200fc01f002244fc00e817d0012463c01991e109ad00ce0048429231d007e008913f001216fc8c7401d8012463c008913f003a16fc0e9401da7923f6402e8009231e53748c48011227e062c0d081a7034a068c8909191230e4384046813b21224d34ad6918108ae036413d918d072e121c9df91768013002400e93c91fb1007600e801f002244fc01985bb03a500ce00f8009002244fc0d281a3006643840ec813b071648ec848403380124f24008913f034643840048fd902764244ad69245259d007601985a3003e00748c5847f0012129c0288fd90b4e036c04b80a900a612d48c481ef1031025ea1e800880a3165c9359320806700249e48011227e007c0e981a321c200247ec813b212256b493592ce803f0024008913f02f2424400f8fd9027643840be87250a2201442ff943d2795007e9e48008803b00249e48009094e004489f8fd9003a007c84895ad259e1a14019806f88ba1c92030c00b03b100ce96781792b5a1f1c9b08890803f007c7ec401d8012004489f801d2122007e09d8114803b03b4ad6400980c24624004811921c1002628b904b002244fc0d1800925da424402080c7026e00ac05b801d01aa129c8c58063003e4634a6d83ff24ca169a00fc011227e068c976909100820d54890813701c600cc00e8031003e461c0cb890d22fa0a2c19c81ec803f068c09b802b051e01bc2374009a09601848c480c70012424402084a7002244fc04285172316169ca6d918d01320e8c00f805903cd0026008913f018e01848c4904b010a3e6c0918095012e0264890917d231a3f6401d80d5094e459c004875d23264c5ca93918b0b4e41f2091c057003e079a063c06123120214253813f21c2031c07dc5170b4d031e0a380fb00c24624063918d01320e8c02c8601039a048a063d04b00c246240428fd90076460406a847d22ce031c3ae86b50d6e4c5c8c984230c02549c31d918b0c064ec20a3c13f21c2412c0309189010a3f6401d84a701e2015c28b85112506462c2d3855529b6463209fc061231204660428fd902764244284904b1fb200ec25395c52316169c08c847f0d6a031a08cc4231fb2412c8c5860129f218ec1d186030efe463207dc0612312108c0309189010a3f64008913f0c020d2c848813b21c2068c00581d0818f03549b5809e80c301841ff8407010e3f62030d04b076a129c008913f268a018407d801f018d03ee008913f016e3f6402e80d50116007c8c38119049a03ec3b1875b1036227425b85a30d6a04d409f81d303164e141308280827f0afc008913f049a03ec3ac9187016e07242ce813f05020a2413291930e4a4464251849d02e242448c8918d0422448209fd18701aa022c008913f1082551c0cd819723224384890849b01f20d5428f959905be51e208cc011227e007c8c380b71fb2017406a808b11ba1d643b187f3103612dc35a82cb10f609d414582911082551c8be91930336065c8c8844321c244848c680f905c60d52063d187012a025c04c9169224245f42388321135901869a28fd92302412c030875d1022206405091d1049a09448c9917d03c6196414b8245231a190c10a4061a3023f640459317018e42449f7918b0a2e0174870811900c2464c16295428233067404440c7827602ee87093ef0a2e462a05bc4830902464c2519190802300449a28fd881374f248254011836a01b4ac58517028e01b40da80b7027e4244ac581f1013606bc06380bb2322064c07880d70a22060403689292312461c8908109231603c402e85110372412c0278011043e4b94a9c409b83e201b40da80b70212051c8c88193027e4244ac580f101ae017403885112332026c8258093009e1844049918b25064afc9e5826b0cae45f48c09189125207bcae4409b81e24664288919101ae06d401d81ff0136448408c92ab0402061401780990aee46340df85f907ca4622100d2830dbe195c1d89189037e46320ffc39503fb149c00a41f180da06d405b8109028e04fc848958b01e2035c0d483552b3207f40f8904a83fb0254157817321e6) (ReplayFast.packedGroup 6 0xbe00f8007231a000c8488541211e00b200fd1910a2600bc00f80c5003e46440178007231a144c8c5848500c602440019091092a16cc26a8051125200fc36a86c92302464c06e827d00664e12028d191092a00bc2d982bc803f007c8c8404f81a2035c0c8904a807f063c03940338eb60e24528904a803f144c8c58007231a000c00f9090805f144c8c58007231a000c84883ff003f145483e805121c1001e00380330111001e017904b00064244020801f23120114004926d000e3f62019c03f227e064c017904b00064244020849101a200242098517009243843bd80d30eb6168c02784ce805f00bc22f806e805f00bc8c7803f227e007c8c48003212200cc28985152316438423f84010096014694782b8806700fc89f802f231e037c0049191032616940e1808b0f2100be01f913f0066104c01793fc807f014482580850922115c01f4085a31e007c8c4800901161d342de80851fb1022e00f91890ffa4c049f7918b0a2601248c8408581360146028926d008101467ec80cf0006424400f9189008a002402880079252001a028c0032122007c8c4804500a100961438783100e012a00fc025003e412a030d4e300f9015e23084cf0ada0f72026c427224101060268085231e462446e875d0eea4c5c00480032122010408580032122039405d40518a2646448948048809b000c848804100123f64003918f1fb203542d385132322459c3ae93070093000c84880090a2e5394870402588b61e6c04c83a3039a4c4200fc423000642440048025003e144c28b919121c20674086928d0ea652ac0884025804a463c24884510066563c89f4025804a011e0268fd8804b035401284a7010a169a00fc51307fe4644023804d003d011e1ff885b008e3fdc2a885df01fd011e1ff849908a2116c8c7904b01aa120402390e1009a03ea023c08b0006424400480e5033a1ce408682750ef6186c3ad8389227d007e7ec851307fe000c848803d00124484023845108b6463c07d904b01aa438400f809e808f0e8c92f82f900b20f7a01fc4292b1d00ee001909101ca01040049315057100ce8c58491006600fc7ec842b204e134426791910076412c02380ad01d2165a01fc0d7007e1d4c3cb8491009210a426740498012168c2d981c30326464201fc0d70006424401e806d001201f449483a3038900ce8c581b500064244004912101ce06340198fd9007a035c01f87950f264cfc97c807d029a0124494403f836a462c0198fd901ae000c848803d2242063424880090386168c26783ff083e01f48c4874d267e1ff4980803f01d6012c87081b1021100ce8908491000610ac81384cf232216e4019904b008e060c055404f8006424422b8389209500fe34a8491000642443c58799007e4604278828f2b1100fe001909101ce06343c5814d0a721a540279193001200fc8c3829500a2462c1d48413252a452c2ef878680a306340468063091a0fb2027c00905220a748c0803f230d012629c8420807f03749e1403b8b4600ec2df913e8077022c245806300064244004819301a250840e182750f2a1a5498381a9021a4382019c00321220104045848b00c6168c00480e7033216fc89f80d12b520faca108793049a09d497c814d0f3214e418e822d2a7e20348be40318b7a4e9c0aa402f84261b2430b82f480070044001402da58e3f62015d19304fa4602003d4ab019e4b5a001c0030852001a012c0090076473a00fc6d301d5004e98795a68007463c00980510006462489f80df000e0ffc00485bd0eae206c07e91910b4a197a001d13f01be001c0048425081a3f648c5800321c214548c881930b4a070c3cb88f28007001c206918b084a000c7ec4013a31e001c00984232311004e02880090049001e004800723124cdc7ec8013227e007c8c780258b7a1d343fe930127de462c28b90e101d644840b69550803f0094009913f000e462499b8fd9007e00ac8c5801f0e9a1ff4025907d08f6463419784ce803f002400f402b89260bb40774025802644fc99b8007231200cc4948025231e1b3c36a93fd11221c92009d3370056001c8c48013005a00bc0198929004a463c31584ab0f0d00be0048a9f005b4cdc7ec800723120024016918f005e22ac825402f806606d4027817302fe4484024808d031a06dc93280df00123f6402e803f0b7a27543a6875306e61e5c0e184ad108209d415282cf230100b60da95ab1fb2035c0179121006205fc016874d0fe6012493384d509a64644249918d289e462a024c9930e4900b600391892b563f6401f8009005a01f2018c02f000e4624ad58fd9007e00ac004904b27ea027c3ae933f295624a4012862b27fa216c2bb8476805f001c8c495ab1fb200fc004817502e6412c04f875d267e52ac016d1e1004900ae0098536804b001c8c4803312521a0c8c740078026044c0038f75074e00bc13883dc800f00ac0098fd9000e463c23180571525001e012918b00121014003913f01fa46442d28b14800f0024012918b01b6101423f802b00ae004c0038121100e05e43ab94ab2095001e012918b0026002483e83ef231a001c864807d25ae412a015c013026617dc79b402580ae004c9b38049224200ac012803101c603d407890e1005a175c7a8402d832a0e84004885b02d24ebca1384a1231a032c23d919101d615043bd92f9101e)))) (q (q (ReplayFast.packedGroup 6 0x746fc80090c923c1200ec009068228dc51d80230e260074783866f055a007c78486f72852077c95a844f219e1bf47f98349090652a4a5c401f803a3c1c156866f0e260d041b9824d00460c541688f6d1df9007638980150682008c318862b1e023c0c2e2806880130054004801d191218c43158f010c9a3c0a004c01d00463c1c00f80091e11007e15682310cd61c3c1a086f7248d0076321824d00b62fb2009c2ad06820dcc12682d11eda0782004cf07055a08c418e864306e6093416880b8800f42f4696866f1e75000e00184190039000e9a28fd9003a004c89f8007231a024400190910012007c8c480252322121c0168407231e145c24985bf21c21354072819d00561b5439c80d9230100b60129191003e46240019091268a3f6400e8013227e0024024928d0ea616f4949918f01b2124c2df91d323010096289801c803f000c84893451fb2017400e8013227e001c8c680910012549c8c98489003e463c06d85130a2e4644870804901ca06743bd930722ba54cc047875b04ea09f48c3917d23020e1c163824d04c60284825401f803a045400e8025209600b400f9190805b4d147ec80cf0006424401e8009033a44a4086402588ca014c019401d804a49b40128fd9003a24a42c88013227e00b40128fd9003a24a42df83ff26161b3c8a292a6803b000c848803d005a001c8c6918b0736004c89f8009003a02cc82592e302de0132012c025005a004c89f8041209605f40b783ff0b4e4c7c93240258082412c8c780250062036c0174031800e46348c5907d100e1d5c020904b004a000c8488009252600bea048fd8805b0094009913f24ea168c9a2802f231e001c8c6918b090a3f642d3802c805f004c89f85bf002644fc93a8024805b000c8488009007a036c041807c804b001c8c6918b21c200b483e83ff010e0092016c00321220394003918d0736121400487ff1006203c9468435050e03aca6c8643232244848c3809503aa0954aaf833103550096870918b000e4634001909100123f6401e802d004a41f2016c02d000642447ec803d21c20394003918d23160e6c2428063002644fc048800907fe169c9829193003e46440ce82870e761dec3c181db101e201c21a83f50c860954349873901b2033c8c0904b04c6442200fc013227e007ca339268805b000c8488fd921c2001c8c6918b090a00248c48929008a012c012c803100e4a343ab80af0219007e2db90588027004c020904b004a007c02e8190803f007c009918f0b4a037c003918d090e064c04880092842004c020904b005a46240298025012600bc8708031008e00fc8c9827d00764602023c02500260104825918b008e29442d34047800e46341cd9317002605048c7403f8742509c30e851d0d4900c6009801f231e169406f8193001204a2017c2750026007c8c785a501be064c004802f230200c435a803f260e1e5497581c6807f000c15c90908077004c020904b005a4624029828322fa03b4914403180064244009801f231e169406f8007231a121c018402f8006424400f8013231e169406f8007231a121c01780318972206498382b8805f000c84880e5003e004c8c785a501be064c00482a5038e1e549838286805b009400980412096007c8c785a5000e463400480310321009600f8013231e1694003918d001200948c5802d231200c420d8fd8805b0094207918a804b0ffc003918d0736007c009918f0b4a037c24384b510324c5c0a04013803e064c003918d00064244004801323120114012802d07fe10ac2098fd92316035c03e933f030d00b600f8003212200b482583890eba1d6c983802f0092462a016c013005a462c01d84a9125100b60128007231a007c24381930122145c02490e1251a017c016876a8077009400f8193000e4634027952f030d00ce249803327fa4434055403388d25534056402f804a001c8c6801f090e064c0488063009e4e12016c0d70321009605880032122004c8c48045000e4634004802521c24d147ec8517231624a40304025802646240019091003e0ae40168fd90076412c528800321220394003918d090e00241ff8417004a462a016d28d0ea64c1c3ca80b104ea000c84880132312011400f8193001201b403e807b12520ffc249802b09aa168c0e38373005d00ae36a86c90055004e00f819300064244004801321c20ae4983928d0f2a1d4c0168275016207041b992c71fb201ec017c2a127424602016c01f00264384001909101ca00b41ff8007231a121c0c9809100121ce406b8046802700b41ff8007231a007c2438193012200249638fd900ba035c00991210352145c017918b0a720e6c7bf816b0066072c0c385a3262e0fd43018f9925b6135c8f086310b1500ce04a8275019a125c8c98289050601dc8c3402fa58e3f64009912101ae0174003918d003e121c0c981b50122145c8c5843301f206a404a800304ea033424b919304fa0a241419181230e45f436a8331244a45ac05a40139fb2035c0019091007a0174003918d003e121c0c98091001215040bb907125fe4f443af876b0f2209d40e08373054246041638013049a0274825402d805e448404a8033035200b4003918d003e000c848800900ba00f406b807d0e9a1ff49248275019a124c83e918a8067000c848800921c24b1c7ec803d01ae01f43a693010571) (q (ReplayFast.packedGroup 6 0xf74025801f0786144c0128039080e009c00d403980ba5582012c3dd00521374a8d401f876e0f0c28987c501dd003e00a800f0a4e0092007c00f05b2007c8bc80ee801f0004253801500960f0c02b80150c6218ac31b8045075a144c42d91790a2e05a4287852b0a4e4da439484ab00a2008c0ec869f2a3a3e5cadd8029001e0e0c5828b3500722b7202bc001094e0054318862b0c6e012c02284f300ae3ff428991790a2e05a4077852b0e5212ac16c81d90d3e3e5c4ee81d909e6008c19289f113e6028a02bc4f3003e009600084a7002a011431b8631004a004c01581ad07ba1b9c8e4948500ca11aa015c6cb0e560a3c035401f802a000425383c30095000600080150d921ca424a86310c5618dc015801f00ae52140fe86e680570b5c28685150435007e00a800124da011436487290e5606cc99d85b30c56144c36a804b0f62145402d802b2206546c00f8351002a18c4025804502ce543c1dd85271ee631da00fd4c500f23f2c7f88faf200601c400f818f04fa0374246952b04ba4c72015c01524da1b2439486370c56144c36a8631009600a40fe805f0056019c1dd8f73154500ae0158b4c80bf156402ec0030446400202dc01500021b2439485b30af618c4025805b15c62b840fe802315ba16642d483bb25762b7a02dc0150d921ca428a862b0f6249b4022872b03664cec2d985130c62012c02d951b0776149c6198d9300f2007a02dcd631b4e06f41a84001802a18dc025805b00ba144c02f800080bb016c00a863700961d9402e82d7000203bc02fd3370785017600a876500b618dc025805d05b203bc04383c280bb005402286370c561ca436587b10e5a55b41db81af010e472c8808003200e457c111813d0051009616c8059074a009202dc0150c6e18c4000850907ba55c47b9814a80a3447c1c285990ab5003e00780110061003e54d800f15f650d4578400f80a2003c57c4051802a14b4023805315ee19a45789255158a51ec422886d00a218ac57e40538c4e0052028c4af0d820aac014400f801e2bcc2af805115ee014c578400f8c06190c00a88cb0ad6137c1c2859922fe0d1401b9485158a1a74318802915da003c57b4053a4aa2b1478e8f7315f901469be8af0809b1c340014039867a00e2007c00f2359002e57088df0c6218d43138b49168a00a4380820700162c1c15882250f4a1f2c4278a5f273600c45a382d902b9011e00a804d008e06da026c0150016013447a8ac8809b2c0401482b106820144577804d15b24af40c48b18809b1ad40268b1b11aa0b5c0c4815d0c750146028803515b1014635a824d05a22c040268b1b00a215744ef800480a30144344818905e619bc01482b102ae2c64103872b0f620d147b3816480a30bcc1a080290562013458d8157000a189c33a8b190f621c94103855d1ece0402026c04d15b2016c0148051036e23d45648015037621b43ea800b1602484c577852b00a62c52026c04d00b7016c002404d802a001402688f5159200a402881b7037621d43f8886d10b200547d2917515de08ac04080e11601016e02881b7002a1a2c026405180a20012029c6430b4604b454f40518c620052026c627163100a60288ab5009a2aec54a802926ca50e2028c01115722a5455a8577009a2aec02880170cda22fc011855f023a2adc4c582f109c617cc293884909662b02028ca951ee62ad2014c051155a0d0419f802880a3014454a4029956200a45594051a4aa2ad2026ca9526fa2ad200bcb6d002e32c42938abf00b606dc0088ca1191e1bec011805118ce013461e81bd00a61c4c19e8347264a030c33292530d1d016e00b852d1961014e62992db1905014600b81cf1961013e31a800a809b005c65881cf002e32c4293801719620c549608c67002e32c418a82d7002232844a1852d036e2afc0de803b003300642eb854680774cdc31d95710e4e0d4401d83c2809718dc0234049800a2d849be8c6a808f18c4002403f85ae0c540af928a807716fc08f403382a6040a018c0150a5a00cc01d8631006100ee0188ddd1c26312c01d8cd50556011c7078af500f208a43d387ad0f7a21d401f8867025e49ec115954b1c21011e3138030807f002c6e5403d8e1a3fc2018ce0d1896002c00a8047006200fc01e40478016372c6258ddd062a011c9558af503b256e403c80871f95011e18a8ddd1896383400483bb15ea01e40098041a68a4002018c0171c2a010462580171c2a18ac01840458c6e002a01fc03b00fe189c70680150a4e372c70982b10cda008ca1d803f1c2600243c083bb008314b46ee403f8cda1be437085c724b21164708403d9c263534707812719aa00ee6f59255175500ce00b8e148063353470785c50062211454085f11bd60eec84c80088063081c3d3822700f22bd2017cbe717722a842b78b78805b14cc18d83c88057081c001402587c2410200fc6bf201500763d880028013002468b8bed24aa3b02009c05905ae1042004c0150012073c7244009802a004c7838c89054e00246c7824d0c6218ac78193df123641ea009c01319121c4477b80091b1e53b43878f050d121aa41bd8f0280270ab433786b500120d041b9824d00463224168801324b250cc08040139b1e1be4780862727be1ec47b34009803a37e400487111dee1f845f64009803a37e400a80091e0e008c18a80128013) (ReplayFast.packedGroup 5 0x4d147f8402b85ae4b0423983d680130c5400480130776010200cc015039e005401587b1000e0062015c0150e1a001c00a814918be10ec00e862f000a01e40158d610006007c72f89d7268a3ebc17b8fff0a4e00241dd90012b8a01648e4883102361f7a015c015029200860f48138803b014c00d800b000e00543d880188037013c00a401998be358473082070099001e0008373003a533c00e80070017005418a862705ae07d42fc8075033d001e010801506e6001c0ac801d003200049a2870d03f2002c00d803d21de04f48a6401d802a1c3400e402186e6075a00ec0150a4e00549a28019003a10ec317800500f20dcc000802b05ae004c0109001078604ac0ee82b11fe100ae00a801d0c5e4d1400c843b000a01e4003837300020564015803d026a0b440a781451f2e07cc0fb872b03ca0bb434d402b80120054317800500020ac400d8f350256010c0fb90011e764ef411089671e3d007600a800127d9001e00a8001000e00b416c87c12832160c31d853300561bbc01892db003a3b6a018c055279612ac39f906d019100760168007006a006496d801d040e3602015c01500020b643e094190b0618ec29980090046015408286f51166136496d84fb1046212476f8ed924063b6a00dc2b1054e34ba003c2d9002a001c313826f020d001e00a8373000e076409684a505b205ec0b6872504d20cea003c007002a00ac96d80310c5e021c00d4031894a005200dc015006a149c16c812508760c64386862f2a36006c002402b80561bbc00a8527094a0154459402b800e0054293800908760b641b986f5005600b638680148057005401a85270f820b64000801f283218bc3618005004a00ec1dd89f0800f00641b98001002a07e4168812d000e25bc1a2802d005613cc01186fb02ca2dfa016c37303b21c3c79d8a7f05623d9200cc0150032327431380150002005c0fe80230012326c0168713067a029c2968048804b005431786270e1a000416c9419010e008401d9571200206d408b40199272000400a8603004a30d418a801927d90096012802d80622d9c96d8c7a8057149c0044025868e1c4c179860306e6000400b8b670056008c00486fb236e0094611402b805a465c31d4025a4aa31ea008c1eb05560042010c20909ce185c0b08728801b45e40064011952e16c45ba400f868e11e2000c001002a0c5402287b68003005431b8087002a18ac052800f1ee6005431b863102860f7400084a70096004416b830d0a2e0f0a008c0150c620114a6b801f00221b2c01587292832008428680552795007e0ac877d283100460078f73002a011400084a729ae004431b86310286))) (q (ReplayFast.packedGroup 4 0x27c415a8aa2801f002400a800b268a052400f800d0c4e18bc0028079000e00040079007095e075c7cb8fcb004e0bb402a81bd03d647d410489e71209003e005801509ce18bc00084d4801b005400586270c5e00140048149003e001c0008017005212bc0fe80230262004c0068c4d18c20cf40078c36801b000400b800d0021004e01480150c4e18bc002814900020b64a0c8025007606f405f4011895e311c62089b310764092006c001002e19b438991e7067e0cf460c8b5f24aa3162005c01500024fb4300801b0012004400a8635232e0a8c000937d2616021c00f800703f200341e1804713da154c1be85f900160bb4a3785211f2e5554218857b036a39ec1f18cbc801b0eb4006885b003219d416c865a8023002400d801f002a18d400081d900221bc416d82dd05b2021c0fc85ff0c0207ec17687251f2e011c009848f021e0f0400c83c308a651ba00cc0010a2645e401b40138036000400a80090c6a0044043801f03f2076417682d1005d00460fc8009001717e437a84490a1a1f04a7d872c8013002c00a831505ae00040e793ed0c5e00149a281fd0026139c07783c32616047c0ee848f06a2156407b803f0022543a003c001002a001c00e8019039e0c5473289d71cbe2c1c62f93ed0c5e001403c800920a600ac1688ce92446) (q (ReplayFast.packedGroup 2 0x149a2800f03fa000c01983cb05a20b4c2ac4003802a002c0a480090c5e07f400182a30c4e00040219255017a07341ee918507f62502001c1fd001a002400a800b0292008400193450c4e18bc002800103b2001c7e58223229a077494495c50649001e0fe800f002a002c313862f000a0524003800103d6) (ReplayFast.packedGroup 0 0x150a5600543868001002a002c0a486270c5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40577 : (runProg 6 (evenMask 217) (s40577,get4 s40577 0) p40577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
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
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h28 h38 h52 h64 h72 h76 h82 h84 h90 h94 h107 h108 h116 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s40577 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,(R Z6840 u28 28),(R u1 Z4 1)⟩,⟨Z919,Z4502,(R Z7756 u28 28),Z919⟩,⟨Z1819,(R Z5038 u14 14),Z1819,Z1819⟩,⟨(R u116 (R u82 Z2602 82) 116),Z5549,(R u116 (R u82 Z2602 82) 116),(R u116 (R u82 Z2602 82) 116)⟩⟩,⟨⟨Z166,Z3854,Z7061,Z166⟩,⟨(R u7 Z1143 7),Z4699,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1986 7),(R (R Z5144 u38 38) u84 84),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2815 126),(R Z5657 u38 38),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4078 u14 14) u38 38),(R Z7252 u28 28),(R u65 Z431 65)⟩,⟨Z1372,(R Z4826 u76 76),Z1372,Z1372⟩,⟨(R u108 Z2164 108),Z5255,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u57 Z3033 57),Z5768,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z699 u94 94),Z4316,(R Z7578 u28 28),(R Z699 u94 94)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z4931 u14 14),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2423 u43 43),(R Z5457 u38 38),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3428,Z6716,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3710,Z6866,(R u65 Z23 65)⟩,⟨Z969,(R Z4537 u38 38),Z7818,Z969⟩,⟨Z1857,(R Z5065 u84 84),Z1857,Z1857⟩,⟨Z2655,Z5579,Z2655,Z2655⟩⟩,⟨⟨(R Z270 u38 38),Z3879,Z7121,(R Z270 u38 38)⟩,⟨Z1187,(R (R (R Z4740 u14 14) u38 38) u76 76),Z1187,Z1187⟩,⟨(R u71 Z2022 71),(R Z5175 u84 84),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2855,Z5685,Z2855,Z2855⟩⟩,⟨⟨(R Z488 u76 76),(R Z4112 u14 14),(R Z7322 u28 28),(R Z488 u76 76)⟩,⟨Z1461,(R (R Z4849 u38 38) u76 76),Z1461,Z1461⟩,⟨(R (R u107 Z2241 107) u123 123),Z5285,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨(R (R u62 Z3194 62) u64 64),Z5821,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),Z4358,Z7618,(R u71 Z733 71)⟩,⟨(R u65 Z1689 65),(R Z4966 u14 14),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z5484,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3505,Z6743,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,Z6912,(R u1 Z40 1)⟩,⟨Z1067,Z4570,Z1067,Z1067⟩,⟨Z1905,(R Z5102 u84 84),Z1905,Z1905⟩,⟨(R u116 (R Z2718 u84 84) 116),(R Z5604 u38 38),(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z3982 u76 76),Z7155,(R u71 Z327 71)⟩,⟨Z1212,(R (R Z4766 u76 76) u84 84),Z1212,Z1212⟩,⟨Z2061,Z5216,Z2061,Z2061⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z5710 u38 38),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4178 u84 84),Z7415,(R (R Z569 u28 28) u44 44)⟩,⟨(R u62 Z1515 62),(R Z4880 u76 76),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2310,Z5308,Z2310,Z2310⟩,⟨Z3328,Z5855,Z3328,Z3328⟩⟩,⟨⟨(R Z779 u14 14),Z4404,Z7677,(R Z779 u14 14)⟩,⟨(R Z1735 u38 38),(R Z4985 u14 14),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2504 u128 128),Z5506,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3531,Z6771,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3818,Z7009,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u82 Z1103 82),Z4651,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1961,(R Z5121 u84 84),Z1961,Z1961⟩,⟨(R Z2770 u125 125),Z5633,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4026 u76 76),(R Z7217 u28 28),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),(R Z4806 u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5235,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z2942 57),(R Z5736 u38 38),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z644,Z4214,(R Z7450 u28 28),Z644⟩,⟨(R u127 Z1589 127),(R (R Z4909 u14 14) u84 84),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u62 Z2354 62),Z5436,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3378,Z6245,Z3378,Z3378⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z4454,Z7718,(R u82 (R u65 Z840 65) 82)⟩,⟨Z1761,(R (R Z5005 u14 14) u38 38),Z1761,Z1761⟩,⟨(R u121 Z2547 121),Z5528,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3610,Z6813,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3653,(R Z6845 u28 28),(R u1 Z11 1)⟩,⟨Z928,(R Z4514 u38 38),Z7769,Z928⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5044 u14 14),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2633,Z5563,Z2633,Z2633⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3861,Z7074,(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),Z4710,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1993 7),(R Z5150 u84 84),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2825,(R Z5661 u38 38),Z2825,Z2825⟩⟩,⟨⟨Z455,(R Z4090 u14 14),Z7266,Z455⟩,⟨(R Z1389 u123 123),(R Z4833 u76 76),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u108 Z2177 108),(R Z5261 u38 38),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z5772,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z704 u94 94),(R Z4326 u38 38),(R Z7589 u28 28),(R Z704 u94 94)⟩,⟨Z1649,(R Z4935 u14 14),Z1649,Z1649⟩,⟨(R u127 Z2430 127),(R Z5461 u38 38),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3443,Z6725,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3733,Z6873,(R u65 Z27 65)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R Z4542 u38 38),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z5069 u84 84),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u116 Z2695 116),(R Z5587 u38 38),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R Z294 u72 72),(R Z3903 u84 84),(R Z7130 u28 28),(R Z294 u72 72)⟩,⟨Z1194,(R (R Z4747 u14 14) u76 76),Z1194,Z1194⟩,⟨Z2035,(R Z5183 u84 84),Z2035,Z2035⟩,⟨(R u127 Z2862 127),Z5690,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z514,(R Z4136 u84 84),Z7347,Z514⟩,⟨Z1471,(R (R Z4854 u38 38) u76 76),Z1471,Z1471⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5290,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z5826,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),Z4376,Z7637,(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),(R Z4971 u14 14),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2475 u44 44) u64 64),Z5489,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3510,Z6749,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3780,Z6940,(R u65 Z63 65)⟩,⟨Z1074,Z4580,Z1074,Z1074⟩,⟨Z1920,(R Z5107 u84 84),Z1920,Z1920⟩,⟨Z2735,Z5610,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z331 71),(R Z3994 u76 76),Z7162,(R u71 Z331 71)⟩,⟨(R Z1230 u84 84),(R Z4772 u76 76),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2068,Z5220,Z2068,Z2068⟩,⟨(R u116 Z2910 116),(R Z5714 u38 38),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z615,Z4195,Z7420,Z615⟩,⟨Z1555,(R Z4886 u76 76),Z1555,Z1555⟩,⟨Z2320,(R Z5420 u38 38),Z2320,Z2320⟩,⟨Z3339,Z5863,Z3339,Z3339⟩⟩,⟨⟨Z787,Z4414,(R Z7691 u28 28),Z787⟩,⟨Z1740,(R Z4989 u14 14),Z1740,Z1740⟩,⟨(R u57 Z2515 57),Z5513,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3550,Z6782,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3825,Z7022,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u82 Z1109 82),Z4659,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1966,(R Z5125 u84 84),Z1966,Z1966⟩,⟨(R u62 Z2777 62),Z5638,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4038 u76 76),Z7222,(R u1 Z395 1)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z4810 u76 76),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5240,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z2946 57),(R Z5741 u38 38),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z650,Z4228,Z7461,Z650⟩,⟨(R u127 Z1594 127),(R (R Z4915 u14 14) u84 84),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2382 126),Z5440,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3385,Z6419,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z849 65),Z4462,(R Z7735 u28 28),(R u65 Z849 65)⟩,⟨Z1766,(R (R Z5010 u14 14) u38 38),Z1766,Z1766⟩,⟨Z2556,(R Z5534 u38 38),Z2556,Z2556⟩,⟨Z3615,Z6821,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3665,Z6850,(R u1 Z15 1)⟩,⟨Z940,(R Z4526 u38 38),Z7776,Z940⟩,⟨Z1848,(R Z5052 u14 14),Z1848,Z1848⟩,⟨(R u116 Z2640 116),Z5568,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3866,(R Z7097 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),Z4722,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2007 71),(R Z5155 u84 84),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2831,Z5668,Z2831,Z2831⟩⟩,⟨⟨(R (R Z465 u14 14) u26 26),(R Z4100 u14 14),Z7273,(R (R Z465 u14 14) u26 26)⟩,⟨(R Z1393 u123 123),(R (R Z4838 u38 38) u76 76),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z5265 u38 38),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z5777,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z713 7),Z4338,(R Z7594 u28 28),(R u7 Z713 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z4955 u14 14) u38 38),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u107 Z2434 107),Z5467,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3469,Z6733,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,Z6890,(R u65 Z31 65)⟩,⟨Z1032,(R Z4548 u38 38),Z1032,Z1032⟩,⟨Z1871,(R (R Z5091 u38 38) u84 84),Z1871,Z1871⟩,⟨(R u116 Z2703 116),Z5592,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z305 7),Z3947,Z7139,(R u7 Z305 7)⟩,⟨Z1200,(R (R Z4754 u76 76) u84 84),Z1200,Z1200⟩,⟨Z2048,(R Z5190 u84 84),Z2048,Z2048⟩,⟨(R u127 Z2869 127),Z5695,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z531,(R (R Z4146 u38 38) u84 84),Z7370,Z531⟩,⟨Z1487,(R Z4861 u76 76),Z1487,Z1487⟩,⟨(R u108 Z2280 108),Z5296,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z5835,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z749 71),Z4384,(R Z7646 u28 28),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),(R Z4975 u14 14),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u108 Z2481 108),Z5494,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3519,Z6755,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3786,Z6976,(R u82 (R u65 Z67 65) 82)⟩,⟨Z1079,Z4624,Z1079,Z1079⟩,⟨Z1951,(R Z5111 u84 84),Z1951,Z1951⟩,⟨Z2748,Z5614,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z336 7),(R Z3999 u76 76),Z7189,(R u7 Z336 7)⟩,⟨(R (R Z1234 u72 72) u84 84),(R Z4780 u76 76),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R Z2079 u72 72),Z5225,(R Z2079 u72 72),(R Z2079 u72 72)⟩,⟨(R u116 Z2917 116),(R Z5727 u38 38),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z625,Z4202,Z7437,Z625⟩,⟨(R Z1577 u63 63),(R Z4891 u76 76),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2336,Z5426,Z2336,Z2336⟩,⟨Z3353,Z5957,Z3353,Z3353⟩⟩,⟨⟨(R (R Z805 u72 72) u76 76),Z4430,Z7705,(R (R Z805 u72 72) u76 76)⟩,⟨Z1750,(R Z4995 u14 14),Z1750,Z1750⟩,⟨(R u57 Z2522 57),Z5517,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3579,Z6786,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z156,Z3829,Z7042,Z156⟩,⟨(R u82 Z1121 82),Z4674,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1972,(R Z5131 u84 84),Z1972,Z1972⟩,⟨(R u62 Z2790 62),Z5643,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4062 u14 14),Z7240,(R u65 Z415 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z4815 u38 38) u76 76),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u121 Z2128 121),Z5244,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2962 121),(R Z5747 u38 38),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z682,Z4237,Z7469,Z682⟩,⟨Z1600,(R Z4922 u14 14),Z1600,Z1600⟩,⟨(R u126 Z2390 126),Z5446,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3412,(R Z6545 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z856 65),Z4476,(R Z7743 u28 28),(R u65 Z856 65)⟩,⟨Z1788,(R Z5017 u14 14),Z1788,Z1788⟩,⟨(R (R Z2584 u18 18) u52 52),(R Z5538 u38 38),(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,⟨Z3619,(R Z6829 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,Z6860,(R u65 Z19 65)⟩,⟨(R Z964 u84 84),(R Z4531 u38 38),Z7786,(R Z964 u84 84)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5060 u84 84),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u116 Z2646 116),Z5574,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3875,Z7102,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z4736 u14 14) u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2016 71),(R Z5169 u84 84),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2850 u63 63),Z5681,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4106 u14 14),Z7282,(R u90 Z483 90)⟩,⟨(R u90 Z1433 90),(R Z4844 u76 76),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u107 Z2226 107),Z5271,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 Z3183 62),Z5786,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u7 Z720 7),Z4346,Z7607,(R u7 Z720 7)⟩,⟨(R u1 Z1669 1),(R Z4960 u14 14),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z5471,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3498,Z6739,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3758,Z6896,Z35⟩,⟨Z1049,Z4562,Z1049,Z1049⟩,⟨Z1899,(R Z5097 u84 84),Z1899,Z1899⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z5598 u38 38),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z3977 u76 76) u84 84),Z7149,(R u7 Z317 7)⟩,⟨Z1205,(R (R Z4761 u76 76) u84 84),Z1205,Z1205⟩,⟨(R Z2054 u38 38),(R Z5211 u38 38),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R Z2899 u52 52) u64 64),Z5702,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨Z547,(R Z4164 u84 84),Z7383,Z547⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z4865 u76 76),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2295,Z5303,Z2295,Z2295⟩,⟨Z3322,Z5845,Z3322,Z3322⟩⟩,⟨⟨Z768,Z4398,Z7661,Z768⟩,⟨Z1720,(R (R Z4980 u14 14) u38 38),Z1720,Z1720⟩,⟨(R u108 Z2491 108),Z5499,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3525,Z6759,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3803,(R Z6994 u28 28),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1098 u18 18),Z4642,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z1956,(R (R Z5116 u38 38) u84 84),Z1956,Z1956⟩,⟨Z2761,Z5628,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z340 7),(R Z4010 u76 76),Z7195,(R u7 Z340 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z4801 u76 76),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2083,Z5230,Z2083,Z2083⟩,⟨(R u57 Z2938 57),(R Z5732 u38 38),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z631,(R Z4209 u38 38),(R Z7445 u28 28),Z631⟩,⟨(R u127 Z1583 127),(R (R Z4904 u14 14) u84 84),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2346 u125 125),Z5431,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3372,Z6079,Z3372,Z3372⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z4446,Z7711,(R (R Z810 u72 72) u76 76)⟩,⟨Z1755,(R Z4999 u14 14),Z1755,Z1755⟩,⟨(R u121 Z2538 121),Z5522,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3594,(R Z6808 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z161,Z3835,Z7047,Z161⟩,⟨(R u7 Z1135 7),Z4684,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1976,(R (R Z5140 u38 38) u84 84),Z1976,Z1976⟩,⟨(R u126 Z2807 126),Z5650,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4070 u14 14),Z7247,(R u65 Z424 65)⟩,⟨Z1361,(R Z4821 u76 76),Z1361,Z1361⟩,⟨(R Z2157 u44 44),Z5250,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z5762,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z689,Z4242,Z7478,Z689⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z4926 u14 14) u38 38),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2396,Z5451,Z2396,Z2396⟩,⟨Z3422,Z6609,Z3422,Z3422⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z4490,(R Z7749 u28 28),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u107 Z1799 107),(R Z5032 u14 14),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u116 (R u82 Z2590 82) 116),Z5544,(R u116 (R u82 Z2590 82) 116),(R u116 (R u82 Z2590 82) 116)⟩,⟨Z3635,Z6834,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R Z6841 u28 28),(R u1 Z5 1)⟩,⟨Z922,Z4504,(R Z7758 u28 28),Z922⟩,⟨Z1822,(R Z5039 u14 14),Z1822,Z1822⟩,⟨Z2613,Z5559,Z2613,Z2613⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3858,Z7062,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u7 Z1145 7),Z4700,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1987 7),(R (R Z5145 u38 38) u84 84),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2816 126),(R Z5658 u38 38),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z436,(R (R Z4080 u14 14) u38 38),(R Z7256 u28 28),Z436⟩,⟨Z1373,(R (R Z4827 u38 38) u76 76),Z1373,Z1373⟩,⟨(R u108 Z2166 108),Z5256,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3071,Z5769,Z3071,Z3071⟩⟩,⟨⟨(R Z701 u94 94),Z4318,Z7582,(R Z701 u94 94)⟩,⟨Z1637,(R Z4932 u14 14),Z1637,Z1637⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z5458 u38 38),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3430,(R Z6721 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3712,Z6868,(R u65 Z24 65)⟩,⟨Z976,(R Z4538 u38 38),Z7820,Z976⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5066 u84 84),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R Z2665 u123 123),Z5581,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z3881,Z7122,(R (R Z271 u14 14) u38 38)⟩,⟨Z1189,(R (R Z4741 u14 14) u76 76),Z1189,Z1189⟩,⟨(R u71 Z2023 71),(R Z5179 u84 84),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z2856 127),Z5687,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z493,(R Z4114 u14 14),Z7326,Z493⟩,⟨Z1464,(R (R Z4851 u38 38) u76 76),Z1464,Z1464⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5286,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u126 Z3207 126),Z5823,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z736 71),Z4360,Z7620,(R u71 Z736 71)⟩,⟨(R u65 Z1692 65),(R Z4967 u14 14),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,Z5485,Z2454,Z2454⟩,⟨Z3506,Z6745,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3775,(R Z6922 u28 28),(R u1 Z42 1)⟩,⟨Z1070,Z4574,Z1070,Z1070⟩,⟨Z1908,(R Z5103 u84 84),Z1908,Z1908⟩,⟨Z2719,(R Z5605 u38 38),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z328 71),(R Z3989 u76 76),Z7157,(R u71 Z328 71)⟩,⟨Z1217,(R Z4769 u76 76),Z1217,Z1217⟩,⟨Z2062,Z5217,Z2062,Z2062⟩,⟨(R u116 Z2905 116),(R Z5711 u38 38),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4180 u84 84),Z7416,(R (R Z571 u28 28) u44 44)⟩,⟨(R (R Z1521 u14 14) u26 26),(R Z4883 u76 76),(R (R Z1521 u14 14) u26 26),(R (R Z1521 u14 14) u26 26)⟩,⟨Z2313,Z5310,Z2313,Z2313⟩,⟨Z3333,Z5857,Z3333,Z3333⟩⟩,⟨⟨(R Z780 u14 14),Z4408,(R Z7688 u28 28),(R Z780 u14 14)⟩,⟨Z1736,(R Z4986 u14 14),Z1736,Z1736⟩,⟨Z2507,Z5509,Z2507,Z2507⟩,⟨Z3534,Z6772,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3821,Z7010,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,Z4654,Z1105,Z1105⟩,⟨Z1962,(R Z5122 u84 84),Z1962,Z1962⟩,⟨(R Z2771 u125 125),Z5634,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z387,(R Z4030 u76 76),Z7219,Z387⟩,⟨(R u121 Z1277 121),(R Z4807 u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2115 121),(R Z5236 u38 38),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2943 57),(R Z5738 u38 38),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z646,Z4216,(R Z7452 u28 28),Z646⟩,⟨Z1590,(R (R Z4911 u14 14) u84 84),Z1590,Z1590⟩,⟨(R u62 Z2360 62),Z5437,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3380,(R Z6255 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z4456,Z7720,(R u82 (R u65 Z843 65) 82)⟩,⟨Z1762,(R (R Z5006 u14 14) u38 38),Z1762,Z1762⟩,⟨(R u121 Z2548 121),Z5529,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3611,Z6815,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3656,(R Z6847 u28 28),(R u1 Z12 1)⟩,⟨Z930,(R Z4516 u38 38),Z7770,Z930⟩,⟨Z1845,(R Z5045 u14 14),Z1845,Z1845⟩,⟨(R Z2635 u52 52),Z5564,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3862,Z7075,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),Z4712,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1995 7),(R Z5151 u84 84),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2826,Z5664,Z2826,Z2826⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4092 u14 14),Z7267,(R (R Z461 u14 14) u26 26)⟩,⟨(R Z1390 u123 123),(R Z4834 u76 76),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R Z2187 u122 122),(R Z5262 u38 38),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z5774,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z705,(R Z4328 u38 38),(R Z7590 u28 28),Z705⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z4952 u14 14),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2431,(R Z5462 u38 38),Z2431,Z2431⟩,⟨Z3445,Z6726,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3735,Z6875,(R u65 Z28 65)⟩,⟨Z1023,(R Z4543 u38 38),Z1023,Z1023⟩,⟨(R u108 Z1862 108),(R Z5070 u84 84),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u116 Z2697 116),Z5588,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R Z295 u72 72),Z3915,(R Z7131 u28 28),(R Z295 u72 72)⟩,⟨Z1195,(R (R Z4748 u14 14) u76 76),Z1195,Z1195⟩,⟨Z2036,(R Z5185 u84 84),Z2036,Z2036⟩,⟨(R u127 Z2865 127),Z5691,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4138 u84 84),(R Z7356 u28 28),(R Z515 u43 43)⟩,⟨Z1472,(R (R Z4855 u38 38) u76 76),Z1472,Z1472⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5292,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z5829,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4378 u38 38),Z7642,(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),(R Z4972 u14 14),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2477 u44 44) u64 64),Z5490,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3512,Z6751,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3782,(R Z6961 u28 28),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1075,Z4582,Z1075,Z1075⟩,⟨Z1921,(R Z5108 u84 84),Z1921,Z1921⟩,⟨Z2740,Z5611,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z332 71),(R Z3996 u76 76),(R Z7178 u28 28),(R u71 Z332 71)⟩,⟨(R (R Z1231 u72 72) u84 84),(R (R Z4773 u38 38) u76 76),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨Z2070,Z5222,Z2070,Z2070⟩,⟨(R u116 Z2911 116),(R Z5715 u38 38),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R Z620 u14 14),Z4196,Z7428,(R Z620 u14 14)⟩,⟨Z1558,(R Z4887 u76 76),Z1558,Z1558⟩,⟨Z2323,Z5421,Z2323,Z2323⟩,⟨Z3341,Z5864,Z3341,Z3341⟩⟩,⟨⟨Z788,Z4416,(R Z7692 u28 28),Z788⟩,⟨Z1743,(R (R Z4991 u14 14) u38 38),Z1743,Z1743⟩,⟨(R u57 Z2516 57),Z5514,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3572,(R Z6783 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3826,Z7024,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u82 Z1114 82),Z4662,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1968,(R (R Z5127 u38 38) u84 84),Z1968,Z1968⟩,⟨(R u62 Z2781 62),Z5639,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4042 u76 76),Z7227,(R u1 Z398 1)⟩,⟨(R u90 Z1317 90),(R Z4811 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5241,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z2947 57),(R Z5743 u38 38),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z651,Z4231,Z7463,Z651⟩,⟨(R u127 Z1595 127),(R (R Z4917 u14 14) u84 84),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2384 126),Z5441,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3386,(R Z6455 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z851 65),(R Z4470 u38 38),(R Z7736 u28 28),(R u65 Z851 65)⟩,⟨Z1768,(R Z5013 u14 14),Z1768,Z1768⟩,⟨Z2560,(R Z5535 u38 38),Z2560,Z2560⟩,⟨Z3616,Z6822,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3668,Z6856,(R u1 Z16 1)⟩,⟨Z942,(R Z4528 u38 38),Z7777,Z942⟩,⟨(R u108 Z1849 108),(R Z5054 u14 14),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u116 Z2642 116),Z5569,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3868,Z7099,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),Z4724,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2010 71),(R Z5165 u84 84),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2838,Z5669,Z2838,Z2838⟩⟩,⟨⟨(R (R Z466 u14 14) u26 26),(R Z4102 u14 14),Z7275,(R (R Z466 u14 14) u26 26)⟩,⟨(R u90 Z1421 90),(R Z4839 u76 76),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5266 u38 38),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z5780,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z714 7),Z4340,(R Z7596 u28 28),(R u7 Z714 7)⟩,⟨Z1659,(R Z4956 u14 14),Z1659,Z1659⟩,⟨(R u127 Z2435 127),Z5468,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3470,Z6735,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3754,Z6893,(R u65 Z32 65)⟩,⟨Z1044,Z4558,Z1044,Z1044⟩,⟨(R Z1893 u38 38),(R Z5092 u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u116 Z2704 116),Z5594,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3967,Z7145,(R u7 Z306 7)⟩,⟨Z1201,(R (R Z4755 u76 76) u84 84),Z1201,Z1201⟩,⟨Z2049,Z5208,Z2049,Z2049⟩,⟨Z2874,Z5696,Z2874,Z2874⟩⟩,⟨⟨(R u107 Z535 107),(R Z4150 u84 84),Z7371,(R u107 Z535 107)⟩,⟨Z1490,(R Z4862 u76 76),Z1490,Z1490⟩,⟨(R u108 Z2282 108),Z5299,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3317,Z5839,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z751 71),Z4392,(R Z7647 u28 28),(R u71 Z751 71)⟩,⟨Z1706,(R Z4976 u14 14),Z1706,Z1706⟩,⟨(R u108 Z2485 108),Z5495,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3521,Z6756,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3787,(R Z6982 u28 28),(R u65 Z68 65)⟩,⟨Z1080,Z4636,Z1080,Z1080⟩,⟨Z1952,(R Z5112 u84 84),Z1952,Z1952⟩,⟨Z2749,Z5615,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z337 7),(R Z4002 u76 76),Z7191,(R u7 Z337 7)⟩,⟨Z1235,(R Z4781 u76 76),Z1235,Z1235⟩,⟨(R Z2080 u72 72),Z5227,(R Z2080 u72 72),(R Z2080 u72 72)⟩,⟨Z2920,(R Z5728 u38 38),Z2920,Z2920⟩⟩,⟨⟨Z626,Z4203,Z7438,Z626⟩,⟨(R Z1578 u63 63),(R Z4898 u76 76),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2342 u125 125),Z5427,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3355,Z5959,Z3355,Z3355⟩⟩,⟨⟨(R (R Z806 u72 72) u76 76),Z4438,Z7706,(R (R Z806 u72 72) u76 76)⟩,⟨Z1751,(R Z4996 u14 14),Z1751,Z1751⟩,⟨(R u57 Z2524 57),Z5518,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3589,Z6787,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z157,Z3830,(R Z7043 u28 28),Z157⟩,⟨(R Z1126 u94 94),Z4675,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1973,(R Z5134 u84 84),Z1973,Z1973⟩,⟨(R u126 Z2800 126),Z5645,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4064 u14 14),Z7241,(R u65 Z418 65)⟩,⟨Z1341,(R Z4818 u76 76),Z1341,Z1341⟩,⟨Z2136,Z5245,Z2136,Z2136⟩,⟨(R u121 Z2963 121),(R Z5748 u38 38),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z683,Z4238,Z7471,Z683⟩,⟨Z1606,(R Z4923 u14 14),Z1606,Z1606⟩,⟨(R u126 Z2391 126),Z5447,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3413,(R Z6547 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z4482,(R Z7745 u28 28),(R u90 (R u82 Z895 82) 90)⟩,⟨(R Z1790 u43 43),(R Z5018 u14 14),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z5539 u38 38),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3620,Z6831,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,Z6862,(R u65 Z20 65)⟩,⟨(R Z966 u84 84),(R Z4532 u38 38),Z7803,(R Z966 u84 84)⟩,⟨(R u108 Z1853 108),(R Z5061 u84 84),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u116 Z2649 116),Z5575,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z247,Z3876,Z7110,Z247⟩,⟨(R u71 Z1174 71),(R (R Z4737 u14 14) u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2018 71),(R Z5172 u84 84),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2851 u63 63),Z5682,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z484,(R Z4108 u14 14),Z7284,Z484⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z4845 u76 76),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u107 Z2228 107),Z5273,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 Z3191 62),Z5817,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z722 7),Z4348,Z7609,(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),(R Z4962 u14 14),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2440 107),Z5481,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3500,Z6740,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R Z6907 u28 28),(R u1 Z36 1)⟩,⟨Z1051,Z4563,Z1051,Z1051⟩,⟨Z1900,(R Z5098 u84 84),Z1900,Z1900⟩,⟨(R u116 (R Z2715 u84 84) 116),(R Z5600 u38 38),(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z3978 u76 76) u84 84),Z7151,(R u71 Z324 71)⟩,⟨Z1206,(R (R Z4762 u76 76) u84 84),Z1206,Z1206⟩,⟨Z2055,Z5212,Z2055,Z2055⟩,⟨(R (R Z2900 u52 52) u64 64),Z5703,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z548,(R Z4166 u84 84),Z7385,Z548⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z4866 u76 76),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2300,Z5304,Z2300,Z2300⟩,⟨Z3323,Z5847,Z3323,Z3323⟩⟩,⟨⟨Z775,Z4400,Z7667,Z775⟩,⟨Z1726,(R Z4981 u14 14),Z1726,Z1726⟩,⟨(R u108 Z2493 108),Z5500,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3527,Z6761,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z88,Z3805,(R Z6995 u28 28),Z88⟩,⟨Z1100,Z4644,Z1100,Z1100⟩,⟨Z1957,(R Z5117 u84 84),Z1957,Z1957⟩,⟨(R Z2766 u125 125),Z5629,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4018 u76 76),Z7196,(R u7 Z341 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z4802 u38 38) u76 76),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u57 Z2089 57),Z5231,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2939 57),(R Z5733 u38 38),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z632,(R Z4210 u38 38),(R Z7446 u28 28),Z632⟩,⟨Z1585,(R (R Z4906 u14 14) u84 84),Z1585,Z1585⟩,⟨(R Z2347 u125 125),(R Z5432 u38 38),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3373,Z6149,Z3373,Z3373⟩⟩,⟨⟨Z811,Z4448,Z7712,Z811⟩,⟨Z1756,(R Z5000 u14 14),Z1756,Z1756⟩,⟨(R u121 Z2541 121),Z5524,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3596,Z6810,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z162,Z3837,Z7048,Z162⟩,⟨(R u7 Z1137 7),Z4688,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1977,(R (R Z5141 u38 38) u84 84),Z1977,Z1977⟩,⟨(R u126 Z2809 126),(R Z5653 u38 38),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4072 u14 14),(R Z7249 u28 28),(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),(R Z4822 u76 76),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2159 u44 44),Z5251,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z5764,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z691,Z4244,Z7567,Z691⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z4927 u14 14),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2401,Z5452,Z2401,Z2401⟩,⟨Z3424,Z6611,Z3424,Z3424⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),Z4492,(R Z7751 u28 28),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u107 Z1805 107),(R Z5033 u14 14),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u82 Z2596 82),Z5545,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3641,Z6836,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,(R Z6842 u28 28),(R u1 Z6 1)⟩,⟨Z924,Z4506,(R Z7760 u28 28),Z924⟩,⟨Z1825,(R Z5040 u14 14),Z1825,Z1825⟩,⟨Z2629,Z5560,Z2629,Z2629⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3859,Z7071,(R (R Z189 u72 72) u76 76)⟩,⟨(R u7 Z1146 7),Z4702,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1990 7),(R (R Z5146 u38 38) u84 84),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2818 126),(R Z5659 u38 38),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z440,(R Z4082 u14 14),Z7259,Z440⟩,⟨Z1378,(R Z4828 u76 76),Z1378,Z1378⟩,⟨(R u108 Z2173 108),(R Z5258 u38 38),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z5770,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),Z4321,Z7587,(R Z702 u94 94)⟩,⟨Z1638,(R Z4933 u14 14),Z1638,Z1638⟩,⟨(R u107 Z2428 107),(R Z5459 u38 38),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3437,Z6723,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3713,Z6869,(R u65 Z25 65)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z4539 u38 38),Z7834,(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u108 Z1859 108),(R Z5067 u84 84),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u116 Z2693 116),Z5582,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z291,(R Z3895 u76 76),Z7123,Z291⟩,⟨Z1191,(R (R Z4744 u14 14) u76 76),Z1191,Z1191⟩,⟨Z2024,(R Z5180 u84 84),Z2024,Z2024⟩,⟨(R u127 Z2859 127),Z5688,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z496,(R Z4116 u14 14),(R Z7333 u28 28),Z496⟩,⟨Z1469,(R (R Z4852 u38 38) u76 76),Z1469,Z1469⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5288,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z5824,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z739 71),Z4362,Z7622,(R u71 Z739 71)⟩,⟨(R u65 Z1694 65),(R (R Z4968 u14 14) u38 38),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2463,Z5486,Z2463,Z2463⟩,⟨Z3508,Z6747,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3776,Z6926,(R u1 Z44 1)⟩,⟨Z1072,Z4576,Z1072,Z1072⟩,⟨Z1914,(R (R Z5104 u38 38) u84 84),Z1914,Z1914⟩,⟨Z2722,(R Z5606 u38 38),Z2722,Z2722⟩⟩,⟨⟨(R u71 Z329 71),(R Z3990 u76 76),Z7158,(R u71 Z329 71)⟩,⟨Z1223,(R Z4770 u76 76),Z1223,Z1223⟩,⟨Z2064,Z5218,Z2064,Z2064⟩,⟨Z2907,(R Z5712 u38 38),Z2907,Z2907⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4182 u84 84),Z7417,(R (R Z572 u28 28) u44 44)⟩,⟨Z1553,(R Z4884 u76 76),Z1553,Z1553⟩,⟨Z2316,Z5418,Z2316,Z2316⟩,⟨Z3335,Z5858,Z3335,Z3335⟩⟩,⟨⟨(R Z782 u14 14),Z4410,(R Z7689 u28 28),(R Z782 u14 14)⟩,⟨(R Z1738 u38 38),(R Z4987 u14 14),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u57 Z2509 57),(R Z5510 u38 38),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3545,Z6773,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3823,Z7011,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1106,Z4657,Z1106,Z1106⟩,⟨Z1963,(R Z5123 u84 84),Z1963,Z1963⟩,⟨Z2772,Z5635,Z2772,Z2772⟩⟩,⟨⟨(R u1 Z389 1),(R Z4034 u76 76),Z7220,(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R Z4808 u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2117 121),Z5237,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2944 57),(R Z5739 u38 38),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z647,Z4224,Z7454,Z647⟩,⟨Z1591,(R (R Z4913 u14 14) u84 84),Z1591,Z1591⟩,⟨(R u126 Z2377 126),Z5438,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3382,Z6307,Z3382,Z3382⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z4458,Z7722,(R u82 (R u65 Z845 65) 82)⟩,⟨Z1763,(R (R Z5008 u14 14) u38 38),Z1763,Z1763⟩,⟨(R u121 Z2550 121),Z5530,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3613,Z6818,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3661,Z6848,(R u1 Z13 1)⟩,⟨Z932,(R Z4522 u38 38),Z7771,Z932⟩,⟨(R u108 Z1846 108),(R Z5049 u14 14),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2637 u52 52),Z5566,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3863,Z7076,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),Z4714,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1996 7),(R Z5153 u84 84),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2828,Z5665,Z2828,Z2828⟩⟩,⟨⟨(R Z462 u14 14),(R Z4094 u14 14),Z7269,(R Z462 u14 14)⟩,⟨(R Z1391 u123 123),(R Z4835 u76 76),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5263 u38 38),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z5775,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u7 Z707 7),Z4330,(R Z7591 u28 28),(R u7 Z707 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z4953 u14 14),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u107 Z2432 107),Z5465,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3446,Z6728,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3737,Z6886,(R u65 Z29 65)⟩,⟨Z1025,(R Z4544 u38 38),Z1025,Z1025⟩,⟨(R u116 Z1863 116),(R Z5071 u84 84),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2698 116),Z5590,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R Z296 u72 72),Z3927,(R Z7132 u28 28),(R Z296 u72 72)⟩,⟨Z1197,(R (R Z4751 u76 76) u84 84),Z1197,Z1197⟩,⟨Z2038,(R Z5187 u84 84),Z2038,Z2038⟩,⟨(R u127 Z2866 127),Z5693,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4140 u84 84),(R Z7357 u28 28),(R Z518 u43 43)⟩,⟨Z1484,(R (R Z4856 u38 38) u76 76),Z1484,Z1484⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5294,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z5832,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4380 u38 38),(R Z7644 u28 28),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),(R Z4973 u14 14),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2479 u44 44) u64 64),Z5491,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3515,Z6753,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3783,Z6964,(R u65 Z65 65)⟩,⟨Z1076,Z4584,Z1076,Z1076⟩,⟨Z1922,(R Z5109 u84 84),Z1922,Z1922⟩,⟨Z2741,Z5612,Z2741,Z2741⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z3997 u76 76),Z7180,(R (R u71 Z333 71) u72 72)⟩,⟨(R Z1232 u72 72),(R Z4777 u76 76),(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨Z2073,Z5223,Z2073,Z2073⟩,⟨Z2914,(R Z5725 u38 38),Z2914,Z2914⟩⟩,⟨⟨(R Z621 u14 14),Z4200,(R Z7434 u28 28),(R Z621 u14 14)⟩,⟨Z1559,(R Z4889 u76 76),Z1559,Z1559⟩,⟨Z2332,Z5424,Z2332,Z2332⟩,⟨Z3351,Z5866,Z3351,Z3351⟩⟩,⟨⟨Z794,Z4422,(R Z7694 u28 28),Z794⟩,⟨Z1744,(R Z4992 u14 14),Z1744,Z1744⟩,⟨(R u57 Z2518 57),Z5515,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3574,Z6784,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z141,Z3827,Z7026,Z141⟩,⟨(R u82 Z1115 82),Z4666,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1969,(R Z5128 u84 84),Z1969,Z1969⟩,⟨(R u62 Z2783 62),Z5640,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4050 u14 14) u84 84),Z7232,(R u1 Z401 1)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z4813 u76 76),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5242,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z2948 57),(R Z5744 u38 38),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z679,Z4234,Z7465,Z679⟩,⟨(R u127 Z1597 127),(R (R Z4918 u14 14) u84 84),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2386 126),(R Z5443 u38 38),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3388,(R Z6493 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z853 65),(R Z4472 u38 38),(R Z7741 u28 28),(R u65 Z853 65)⟩,⟨Z1771,(R Z5014 u14 14),Z1771,Z1771⟩,⟨(R Z2581 u52 52),(R Z5536 u38 38),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3617,Z6823,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3670,Z6857,(R u1 Z17 1)⟩,⟨Z943,(R Z4529 u38 38),Z7782,Z943⟩,⟨(R u116 Z1850 116),(R Z5058 u84 84),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2643 116),Z5570,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3873,Z7100,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z4733 u14 14) u76 76) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2012 71),(R Z5166 u84 84),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2848,Z5670,Z2848,Z2848⟩⟩,⟨⟨(R u90 Z472 90),(R Z4103 u14 14),Z7278,(R u90 Z472 90)⟩,⟨(R u90 Z1424 90),(R Z4842 u76 76),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5269,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u62 Z3181 62),Z5783,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z716 7),Z4342,Z7599,(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z4958 u14 14),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 Z2437 127),Z5469,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3471,Z6737,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,Z6894,(R u65 Z33 65)⟩,⟨Z1046,Z4560,Z1046,Z1046⟩,⟨(R Z1894 u38 38),(R Z5095 u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u116 Z2706 116),Z5595,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z3974 u14 14) u76 76),Z7146,(R u7 Z314 7)⟩,⟨Z1202,(R (R (R Z4757 u38 38) u76 76) u84 84),Z1202,Z1202⟩,⟨(R Z2052 u38 38),Z5209,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2878,Z5698,Z2878,Z2878⟩⟩,⟨⟨(R u107 Z538 107),(R Z4158 u84 84),Z7372,(R u107 Z538 107)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z4863 u76 76),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u108 Z2285 108),Z5300,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3319,Z5840,Z3319,Z3319⟩⟩,⟨⟨Z758,Z4394,(R Z7649 u28 28),Z758⟩,⟨Z1712,(R Z4977 u14 14),Z1712,Z1712⟩,⟨(R u108 Z2487 108),Z5496,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3522,Z6757,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3789,Z6985,(R u82 (R u65 Z69 65) 82)⟩,⟨Z1084,Z4638,Z1084,Z1084⟩,⟨Z1953,(R Z5113 u84 84),Z1953,Z1953⟩,⟨Z2757,Z5625,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z338 7),(R Z4004 u76 76),(R Z7192 u28 28),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),(R Z4782 u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2081 u72 72),Z5228,(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u116 Z2923 116),(R Z5729 u38 38),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z628,Z4204,Z7439,Z628⟩,⟨(R Z1579 u63 63),(R Z4899 u76 76),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2344 u125 125),Z5428,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3357,Z6009,Z3357,Z3357⟩⟩,⟨⟨(R Z808 u72 72),Z4442,Z7707,(R Z808 u72 72)⟩,⟨Z1752,(R Z4997 u14 14),Z1752,Z1752⟩,⟨(R u57 Z2525 57),Z5519,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3591,Z6788,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z158,Z3832,Z7045,Z158⟩,⟨Z1129,Z4680,Z1129,Z1129⟩,⟨Z1974,(R Z5135 u84 84),Z1974,Z1974⟩,⟨(R u126 Z2803 126),Z5647,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4066 u14 14),Z7242,(R u65 Z421 65)⟩,⟨Z1355,(R Z4819 u76 76),Z1355,Z1355⟩,⟨Z2141,(R Z5247 u38 38),Z2141,Z2141⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z5750 u38 38),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z685,Z4239,Z7474,Z685⟩,⟨Z1614,(R Z4924 u14 14),Z1614,Z1614⟩,⟨(R u126 Z2393 126),Z5448,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3415,Z6577,Z3415,Z3415⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),Z4484,(R Z7747 u28 28),(R u90 (R u82 Z899 82) 90)⟩,⟨(R Z1791 u43 43),(R Z5019 u14 14),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 Z2587 116),(R Z5540 u38 38),(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3632,Z6832,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,Z6863,(R u65 Z21 65)⟩,⟨(R Z967 u84 84),(R Z4534 u38 38),Z7809,(R Z967 u84 84)⟩,⟨(R u116 Z1854 116),(R (R Z5062 u38 38) u84 84),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2651,Z5577,Z2651,Z2651⟩⟩,⟨⟨(R Z268 u14 14),Z3877,Z7112,(R Z268 u14 14)⟩,⟨(R u71 Z1175 71),(R (R Z4738 u14 14) u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2019 71),(R Z5173 u84 84),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2852,Z5683,Z2852,Z2852⟩⟩,⟨⟨(R u90 Z485 90),(R Z4110 u14 14),Z7286,(R u90 Z485 90)⟩,⟨Z1447,(R Z4846 u76 76),Z1447,Z1447⟩,⟨(R u107 Z2230 107),Z5274,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 Z3192 62),Z5819,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z723 7),Z4354,Z7612,(R u7 Z723 7)⟩,⟨(R u1 Z1674 1),(R Z4963 u14 14),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u127 Z2441 127),Z5482,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3501,Z6741,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,Z6909,(R u1 Z37 1)⟩,⟨Z1054,Z4564,Z1054,Z1054⟩,⟨Z1902,(R Z5099 u84 84),Z1902,Z1902⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z5601 u38 38),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z3979 u76 76) u84 84),Z7152,(R u71 Z325 71)⟩,⟨Z1207,(R (R Z4764 u76 76) u84 84),Z1207,Z1207⟩,⟨Z2057,Z5214,Z2057,Z2057⟩,⟨(R Z2902 u64 64),Z5705,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z551,(R Z4170 u84 84),Z7387,Z551⟩,⟨(R u62 Z1504 62),(R Z4877 u76 76),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2304,Z5305,Z2304,Z2304⟩,⟨Z3326,Z5848,Z3326,Z3326⟩⟩,⟨⟨Z777,Z4402,Z7673,Z777⟩,⟨Z1732,(R Z4983 u14 14),Z1732,Z1732⟩,⟨Z2495,Z5503,Z2495,Z2495⟩,⟨Z3528,Z6763,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3806,(R Z6996 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1101 u18 18),Z4649,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z1959,(R Z5119 u84 84),Z1959,Z1959⟩,⟨(R Z2767 u125 125),Z5630,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4022 u76 76),Z7197,(R u7 Z342 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4803 u76 76),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u57 Z2093 57),Z5232,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2940 57),(R Z5734 u38 38),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z635,(R Z4211 u38 38),(R Z7447 u28 28),Z635⟩,⟨(R u127 Z1586 127),(R (R Z4907 u14 14) u84 84),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2348,Z5433,Z2348,Z2348⟩,⟨Z3375,Z6151,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z823 1),Z4450,Z7713,(R u1 Z823 1)⟩,⟨Z1759,(R (R Z5002 u14 14) u38 38),Z1759,Z1759⟩,⟨(R u121 Z2542 121),Z5525,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3604,Z6811,Z3604,Z3604⟩⟩⟩,⟨⟨⟨Z163,Z3839,Z7050,Z163⟩,⟨(R u7 Z1139 7),Z4695,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1981 7),(R (R Z5142 u38 38) u84 84),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2812 126),(R Z5655 u38 38),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4074 u14 14),(R Z7250 u28 28),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),(R Z4823 u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2160 u44 44),Z5252,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u57 Z3020 57),Z5765,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z693,Z4246,(R Z7568 u28 28),Z693⟩,⟨(R Z1630 u64 64),(R Z4929 u14 14),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2403,(R Z5454 u38 38),Z2403,Z2403⟩,⟨Z3425,Z6713,Z3425,Z3425⟩⟩,⟨⟨(R (R u82 Z913 82) u84 84),Z4494,(R Z7753 u28 28),(R (R u82 Z913 82) u84 84)⟩,⟨Z1814,(R Z5034 u14 14),Z1814,Z1814⟩,⟨(R u116 Z2598 116),Z5547,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3642,Z6838,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3651,(R Z6843 u28 28),(R u1 Z7 1)⟩,⟨Z926,Z4508,(R Z7762 u28 28),Z926⟩,⟨Z1831,(R Z5043 u14 14),Z1831,Z1831⟩,⟨Z2632,Z5562,Z2632,Z2632⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3860,(R Z7072 u28 28),(R (R Z190 u72 72) u84 84)⟩,⟨(R u7 Z1148 7),Z4704,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1992 7),(R Z5149 u84 84),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2821,(R Z5660 u38 38),Z2821,Z2821⟩⟩,⟨⟨Z444,(R Z4084 u14 14),Z7265,Z444⟩,⟨Z1379,(R Z4831 u76 76),Z1379,Z1379⟩,⟨(R u108 Z2175 108),(R Z5260 u38 38),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z5771,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z703 u94 94),Z4322,(R Z7588 u28 28),(R Z703 u94 94)⟩,⟨Z1640,(R Z4934 u14 14),Z1640,Z1640⟩,⟨Z2429,(R Z5460 u38 38),Z2429,Z2429⟩,⟨Z3441,Z6724,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3715,Z6871,(R u65 Z26 65)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z4540 u38 38),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R u116 Z1860 116),(R Z5068 u84 84),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2694 116),Z5584,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z293,(R Z3899 u14 14),(R Z7129 u28 28),Z293⟩,⟨Z1193,(R (R Z4745 u14 14) u76 76),Z1193,Z1193⟩,⟨Z2030,(R Z5181 u84 84),Z2030,Z2030⟩,⟨(R u127 Z2860 127),Z5689,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z499,(R Z4130 u84 84),Z7337,Z499⟩,⟨Z1470,(R (R Z4853 u38 38) u76 76),Z1470,Z1470⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5289,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u127 Z3257 127),Z5825,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u71 Z740 71),Z4374,(R Z7633 u28 28),(R u71 Z740 71)⟩,⟨(R u65 Z1695 65),(R Z4969 u14 14),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2469,Z5488,Z2469,Z2469⟩,⟨Z3509,Z6748,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3778,Z6939,(R u65 Z62 65)⟩,⟨Z1073,Z4578,Z1073,Z1073⟩,⟨Z1919,(R Z5105 u84 84),Z1919,Z1919⟩,⟨Z2731,Z5609,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z330 71),(R Z3991 u76 76),Z7160,(R u71 Z330 71)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z4771 u76 76),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2067,Z5219,Z2067,Z2067⟩,⟨Z2908,(R Z5713 u38 38),Z2908,Z2908⟩⟩,⟨⟨Z599,(R Z4184 u84 84),Z7418,Z599⟩,⟨Z1554,(R Z4885 u76 76),Z1554,Z1554⟩,⟨Z2318,Z5419,Z2318,Z2318⟩,⟨Z3337,Z5860,Z3337,Z3337⟩⟩,⟨⟨Z783,Z4412,(R Z7690 u28 28),Z783⟩,⟨Z1739,(R Z4988 u14 14),Z1739,Z1739⟩,⟨(R u57 Z2512 57),Z5511,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3546,Z6780,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3824,Z7016,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u82 Z1108 82),Z4658,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1965,(R Z5124 u84 84),Z1965,Z1965⟩,⟨(R u62 Z2774 62),Z5636,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4036 u76 76),Z7221,(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R Z4809 u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2119 121),Z5239,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2945 57),(R Z5740 u38 38),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z649,Z4226,Z7455,Z649⟩,⟨(R u127 Z1592 127),(R (R Z4914 u14 14) u84 84),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2380 126),Z5439,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3384,Z6405,Z3384,Z3384⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z4460,(R Z7734 u28 28),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1764,(R (R Z5009 u14 14) u38 38),Z1764,Z1764⟩,⟨(R u121 Z2551 121),(R Z5532 u38 38),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3614,(R Z6819 u28 28),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3663,Z6849,(R u1 Z14 1)⟩,⟨Z938,(R Z4524 u38 38),Z7773,Z938⟩,⟨(R u116 Z1847 116),(R Z5051 u14 14),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2638 u52 52),Z5567,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3864,Z7079,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),Z4716,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1997 7),(R Z5154 u84 84),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2829,Z5666,Z2829,Z2829⟩⟩,⟨⟨(R Z464 u26 26),(R Z4096 u14 14),Z7272,(R Z464 u26 26)⟩,⟨(R Z1392 u123 123),(R Z4836 u76 76),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z5264 u38 38),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z5776,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z710 7),Z4332,(R Z7592 u28 28),(R u7 Z710 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z4954 u14 14),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z5466,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3447,Z6731,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3738,Z6888,(R u65 Z30 65)⟩,⟨Z1028,(R Z4546 u38 38),Z1028,Z1028⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5089 u84 84),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u116 Z2700 116),Z5591,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3935,Z7138,(R u7 Z304 7)⟩,⟨Z1198,(R (R Z4753 u76 76) u84 84),Z1198,Z1198⟩,⟨Z2047,(R Z5188 u84 84),Z2047,Z2047⟩,⟨(R u127 Z2868 127),Z5694,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4142 u84 84),Z7364,(R Z519 u43 43)⟩,⟨Z1485,(R (R Z4857 u38 38) u76 76),Z1485,Z1485⟩,⟨(R u108 Z2279 108),Z5295,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z5833,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z748 71),Z4382,(R Z7645 u28 28),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),(R Z4974 u14 14),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2480 u44 44) u64 64),Z5492,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3517,(R Z6754 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3784,Z6965,(R u65 Z66 65)⟩,⟨Z1078,Z4622,Z1078,Z1078⟩,⟨Z1923,(R Z5110 u84 84),Z1923,Z1923⟩,⟨Z2744,Z5613,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z335 7),(R Z3998 u76 76),Z7182,(R u7 Z335 7)⟩,⟨(R (R Z1233 u72 72) u84 84),(R Z4778 u76 76),(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨(R Z2078 u72 72),(R Z5224 u38 38),(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u116 Z2916 116),(R Z5726 u38 38),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R Z623 u14 14),Z4201,Z7436,(R Z623 u14 14)⟩,⟨Z1574,(R Z4890 u76 76),Z1574,Z1574⟩,⟨Z2334,Z5425,Z2334,Z2334⟩,⟨Z3352,Z5869,Z3352,Z3352⟩⟩,⟨⟨Z800,(R Z4426 u38 38),Z7699,Z800⟩,⟨Z1746,(R Z4994 u14 14),Z1746,Z1746⟩,⟨(R u57 Z2521 57),Z5516,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3575,Z6785,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z155,Z3828,Z7040,Z155⟩,⟨Z1118,Z4668,Z1118,Z1118⟩,⟨Z1971,(R Z5130 u84 84),Z1971,Z1971⟩,⟨(R u62 Z2787 62),Z5641,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4056 u14 14),(R Z7238 u28 28),(R u1 Z402 1)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z4814 u76 76),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u121 Z2126 121),Z5243,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2961 121),(R Z5745 u38 38),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z680,Z4235,Z7468,Z680⟩,⟨(R u127 Z1598 127),(R (R Z4919 u14 14) u84 84),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 Z2388 126),Z5444,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3390,(R Z6495 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z854 65),Z4474,(R Z7742 u28 28),(R u65 Z854 65)⟩,⟨(R Z1787 u43 43),(R Z5015 u14 14),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2582 u18 18) u52 52),(R Z5537 u38 38),(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3618,Z6826,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,Z6858,(R u1 Z18 1)⟩,⟨Z958,(R Z4530 u38 38),Z7784,Z958⟩,⟨Z1851,(R Z5059 u84 84),Z1851,Z1851⟩,⟨(R u116 Z2645 116),Z5573,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3874,Z7101,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z4734 u14 14) u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2013 71),(R Z5168 u84 84),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2849 u63 63),Z5680,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4104 u14 14),Z7280,(R u90 Z476 90)⟩,⟨Z1427,(R Z4843 u76 76),Z1427,Z1427⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5270,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u62 Z3182 62),Z5784,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z719 7),Z4344,Z7605,(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R Z4959 u14 14),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2438 107),Z5470,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3472,(R Z6738 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3757,Z6895,(R u65 Z34 65)⟩,⟨Z1047,Z4561,Z1047,Z1047⟩,⟨(R Z1895 u38 38),(R Z5096 u84 84),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u116 Z2709 116),Z5596,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z3976 u14 14) u76 76),Z7147,(R u7 Z315 7)⟩,⟨Z1203,(R (R Z4760 u76 76) u84 84),Z1203,Z1203⟩,⟨(R Z2053 u38 38),Z5210,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2888,Z5699,Z2888,Z2888⟩⟩,⟨⟨(R Z540 u76 76),(R Z4162 u84 84),Z7377,(R Z540 u76 76)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z4864 u76 76),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5301,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3321,Z5841,Z3321,Z3321⟩⟩,⟨⟨Z764,Z4396,Z7654,Z764⟩,⟨Z1714,(R Z4979 u14 14),Z1714,Z1714⟩,⟨Z2489,Z5497,Z2489,Z2489⟩,⟨Z3524,Z6758,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3801,Z6986,(R u65 Z70 65)⟩,⟨Z1086,Z4640,Z1086,Z1086⟩,⟨Z1954,(R Z5115 u84 84),Z1954,Z1954⟩,⟨Z2758,Z5626,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4006 u38 38) u76 76),Z7194,(R u7 Z339 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z4800 u76 76),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2082 u72 72),Z5229,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R Z2928 u128 128),(R Z5730 u38 38),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z629,Z4206,(R Z7444 u28 28),Z629⟩,⟨Z1580,(R Z4901 u76 76),Z1580,Z1580⟩,⟨(R Z2345 u125 125),Z5429,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3359,Z6077,Z3359,Z3359⟩⟩,⟨⟨(R (R Z809 u72 72) u76 76),Z4444,Z7709,(R (R Z809 u72 72) u76 76)⟩,⟨Z1753,(R Z4998 u14 14),Z1753,Z1753⟩,⟨(R u121 Z2535 121),(R Z5521 u38 38),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3593,Z6790,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z160,Z3833,Z7046,Z160⟩,⟨(R u7 Z1132 7),Z4682,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1975,(R (R Z5138 u38 38) u84 84),Z1975,Z1975⟩,⟨(R u126 Z2806 126),Z5648,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4068 u14 14),Z7243,(R u65 Z422 65)⟩,⟨Z1358,(R Z4820 u76 76),Z1358,Z1358⟩,⟨Z2145,Z5248,Z2145,Z2145⟩,⟨(R u62 (R u57 Z2966 57) 62),Z5761,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z687,Z4240,Z7476,Z687⟩,⟨Z1620,(R Z4925 u14 14),Z1620,Z1620⟩,⟨(R u126 Z2394 126),Z5450,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3417,Z6579,Z3417,Z3417⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z4486,(R Z7748 u28 28),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u107 Z1793 107),(R Z5029 u14 14),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u116 Z2589 116),Z5543,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3633,Z6833,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,Z6864,(R u65 Z22 65)⟩,⟨(R Z968 u84 84),(R Z4535 u38 38),Z7811,(R Z968 u84 84)⟩,⟨(R u108 Z1855 108),(R Z5063 u84 84),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2652,Z5578,Z2652,Z2652⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3878,Z7120,(R (R Z269 u14 14) u38 38)⟩,⟨Z1182,(R (R Z4739 u14 14) u76 76),Z1182,Z1182⟩,⟨(R u71 Z2021 71),(R Z5174 u84 84),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 Z2853 127),Z5684,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4111 u14 14),Z7301,(R u90 Z486 90)⟩,⟨Z1450,(R Z4847 u76 76),Z1450,Z1450⟩,⟨(R u107 Z2233 107),Z5275,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 Z3193 62),Z5820,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z725 7),Z4356,Z7613,(R u7 Z725 7)⟩,⟨(R u1 Z1675 1),(R Z4964 u14 14),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u127 (R u107 Z2444 107) 127),Z5483,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3503,Z6742,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,Z6911,(R u1 Z39 1)⟩,⟨Z1058,Z4566,Z1058,Z1058⟩,⟨Z1903,(R Z5100 u84 84),Z1903,Z1903⟩,⟨(R u116 (R Z2717 u84 84) 116),(R Z5602 u38 38),(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z3980 u76 76) u84 84),Z7153,(R u71 Z326 71)⟩,⟨Z1210,(R (R Z4765 u76 76) u84 84),Z1210,Z1210⟩,⟨Z2058,Z5215,Z2058,Z2058⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z5709 u38 38),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z557,(R Z4174 u84 84),(R Z7413 u28 28),Z557⟩,⟨(R u62 Z1509 62),(R Z4879 u76 76),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2308,Z5307,Z2308,Z2308⟩,⟨Z3327,Z5850,Z3327,Z3327⟩⟩,⟨⟨Z778,Z4403,Z7675,Z778⟩,⟨(R Z1734 u38 38),(R Z4984 u14 14),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u108 Z2498 108),Z5504,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3530,(R Z6769 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3809,Z7003,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1102 u18 18),Z4650,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z1960,(R Z5120 u84 84),Z1960,Z1960⟩,⟨(R Z2769 u125 125),Z5632,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4024 u76 76),Z7199,(R u7 Z343 7)⟩,⟨(R u121 Z1274 121),(R Z4805 u76 76),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2100 57),Z5233,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2941 57),(R Z5735 u38 38),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z641,(R Z4212 u38 38),(R Z7448 u28 28),Z641⟩,⟨(R u127 Z1588 127),(R (R Z4908 u14 14) u84 84),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u62 Z2351 62),Z5435,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3376,(R Z6195 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z827 1),Z4451,Z7717,(R u1 Z827 1)⟩,⟨Z1760,(R (R Z5004 u14 14) u38 38),Z1760,Z1760⟩,⟨(R u121 Z2544 121),Z5526,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3608,Z6812,Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z164,Z3841,Z7060,Z164⟩,⟨(R u7 Z1141 7),Z4698,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1984 7),(R (R Z5143 u38 38) u84 84),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2813 126),(R Z5656 u38 38),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4076 u14 14),(R Z7251 u28 28),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),(R Z4824 u76 76),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2162 u44 44),Z5254,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u57 Z3022 57),Z5766,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z696,Z4248,Z7572,Z696⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z4930 u14 14),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2405,(R Z5456 u38 38),Z2405,Z2405⟩,⟨Z3427,Z6714,Z3427,Z3427⟩⟩,⟨⟨Z917,Z4498,(R Z7754 u28 28),Z917⟩,⟨Z1818,(R Z5036 u14 14),Z1818,Z1818⟩,⟨(R u116 (R u82 Z2599 82) 116),Z5548,(R u116 (R u82 Z2599 82) 116),(R u116 (R u82 Z2599 82) 116)⟩,⟨Z3644,(R Z6839 u28 28),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40577 ok40577)
