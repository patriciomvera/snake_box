import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s27889 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 57349) (lf 57349)) (node (lf 15637880999) (lf 112162266251316) (lf 15637880999) (lf 15637880999)) (node (lf 98531217821735768226848774) (lf 891813890684928012) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 827437) (lf 8560226107782356140102) (lf 827437) (lf 827437))) (node (node (lf 253969) (lf 1116994970222805003) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 9372062982216054931510) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 999900282278887444) (lf 1712209) (lf 1712209)) (lf 17249018041)) (node (node (lf 3691241495) (lf 1026915279751708700) (lf 3691241495) (lf 3691241495)) (node (lf 12416639157) (lf 1117018059967332424) (lf 12416639157) (lf 12416639157)) (node (lf 120410684874907) (lf 7453250302382673575962) (lf 120410684874907) (lf 120410684874907)) (lf 3490077)) (node (node (lf 35736342732817) (lf 15435874332) (lf 35736342732817) (lf 35736342732817)) (node (lf 9371810785588751483038) (lf 828743704692031500) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1859747) (lf 999900283486847014) (lf 1859747) (lf 1859747)) (lf 3457357))) (node (node (node (lf 1597579) (lf 136348770959388) (lf 1597579) (lf 1597579)) (node (lf 10994520702000933650442) (lf 837769591081353270) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 99739700883462732043010058) (lf 8781587004781436207116) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 974947)) (node (node (lf 927837191354318986) (lf 13690830855) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 3557187619) (lf 116560715481146) (lf 3557187619) (lf 3557187619)) (node (lf 6107603027) (lf 828747003898052630) (lf 6107603027) (lf 6107603027)) (lf 140204310388927)) (node (node (lf 85231410240267290920763402) (lf 981884780365135900) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11584834533905444192282) (lf 1035944469373567060) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 53332690001999) (lf 7305703374689027883040) (lf 53332690001999) (lf 53332690001999)) (lf 3244331)) (node (node (lf 11208532131) (lf 8412553061706957799468) (lf 11208532131) (lf 11208532131)) (node (lf 106115557171361) (lf 8559964867118130970636) (lf 106115557171361) (lf 106115557171361)) (node (lf 9003056068993060733092) (lf 909828291610361904) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3359067))) (node (node (node (lf 10000375941) (lf 98960878764043) (lf 10000375941) (lf 10000375941)) (node (lf 103915728511147) (lf 9150449851752004452406) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388872717) (lf 7674539170375017906196) (lf 44535388872717) (lf 44535388872717)) (lf 1728691)) (node (node (lf 14027071633) (lf 139646433148939) (lf 14027071633) (lf 14027071633)) (node (lf 1387137825643986964) (lf 105558888218688) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14295916693) (lf 828759098526138390) (lf 14295916693) (lf 14295916693)) (lf 3195139)) (node (node (lf 10477894764999764770828) (lf 1026926274868150300) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953559221) (lf 1117019159478976598) (lf 12953559221) (lf 12953559221)) (node (lf 1144037465621479630) (lf 7674737335355692335136) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3424567)) (node (node (lf 15369281699) (lf 954857684774584364) (lf 15369281699) (lf 15369281699)) (node (lf 14161584323) (lf 6272613637970259607564) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526599) (lf 999903583229689918) (lf 131407143526599) (lf 131407143526599)) (lf 3457383))) (node (node (node (lf 1155211) (lf 100061329932299) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 1116992771199778870) (lf 3154468903) (lf 3154468903)) (node (lf 5302214727) (lf 6494001592850987663380) (lf 5302214727) (lf 5302214727)) (lf 7986667575)) (node (node (lf 7748434236364146507923) (lf 1117018059967332363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 125357211287616) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2031828) (lf 7674737329858134196246) (lf 2031828) (lf 2031828)) (lf 3293455)) (node (node (lf 6375858207) (lf 1144030862041055260) (lf 6375858207) (lf 6375858207)) (node (lf 140200686117051) (lf 136354743648356) (lf 140200686117051) (lf 140200686117051)) (node (lf 123710025113761) (lf 999900283352629284) (lf 123710025113761) (lf 123710025113761)) (lf 3547567)) (node (node (lf 10847144912193109417990) (lf 100067638165556) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 117111747289283) (lf 7305658327697637818380) (lf 117111747289283) (lf 117111747289283)) (node (lf 1621353597059760200) (lf 1044957171689521246) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3252619)))) (node (node (node (node (lf 286727) (lf 102258473926667) (lf 286727) (lf 286727)) (node (lf 15637815461) (lf 9371900851529957670964) (lf 15637815461) (lf 15637815461)) (node (lf 15436669122) (lf 1044936278015803404) (lf 15436669122) (lf 15436669122)) (lf 69826438291503)) (node (node (lf 647215) (lf 954868679756480523) (lf 647215) (lf 647215)) (node (lf 1369129474381430800) (lf 864793388808405050) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 12396576851988690042896) (lf 7305793440084505690132) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2105533)) (node (node (lf 100066162565266) (lf 1144008871808172060) (lf 100066162565266) (lf 100066162565266)) (node (lf 16711622839) (lf 116561923440716) (lf 16711622839) (lf 16711622839)) (node (lf 990912328639266970) (lf 8560199061995336056858) (lf 990912328639266970) (lf 990912328639266970)) (lf 3277089)) (node (node (lf 87046201075363972919820304) (lf 7822230229749414133804) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356162593) (lf 7453151215494289850380) (lf 35738356162593) (lf 35738356162593)) (node (lf 6778806309) (lf 8560145025396877279270) (lf 6778806309) (lf 6778806309)) (lf 3342673))) (node (node (node (lf 873787397950750852) (lf 837764092583575563) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11745452195) (lf 8264979114614571089974) (lf 11745452195) (lf 11745452195)) (node (lf 13893214411) (lf 7305586274501646270484) (lf 13893214411) (lf 13893214411)) (lf 811059)) (node (node (lf 5435957261) (lf 1144026463994478603) (lf 5435957261) (lf 5435957261)) (node (lf 12148170915) (lf 1116994970223034426) (lf 12148170915) (lf 12148170915)) (node (lf 14295916691) (lf 8560009908611962896406) (lf 14295916691) (lf 14295916691)) (lf 1153061708850118846)) (node (node (lf 120407194820755) (lf 1116992771199516700) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911276715) (lf 123159530176596) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825364451407) (lf 882806692772347936) (lf 69825364451407) (lf 69825364451407)) (lf 3244337)) (node (node (lf 11476983971) (lf 864785692227010604) (lf 11476983971) (lf 11476983971)) (node (lf 9445602264933595545776) (lf 6272586616372495335436) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61029942616135) (lf 8560145030894435418160) (lf 61029942616135) (lf 61029942616135)) (lf 3539291))) (node (node (node (lf 13221666949) (lf 981883680853491723) (lf 13221666949) (lf 13221666949)) (node (lf 103915460059277) (lf 1144014369366540342) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082885) (lf 828750302298767380) (lf 114912724082885) (lf 114912724082885)) (lf 2007253)) (node (node (lf 1812111379) (lf 14630469643) (lf 1812111379) (lf 1812111379)) (node (lf 103915996995733) (lf 1144019866924679232) (lf 103915996995733) (lf 103915996995733)) (node (lf 14295802005) (lf 8781442895090918227990) (lf 14295802005) (lf 14295802005)) (lf 3547567)) (node (node (lf 1279038238836817932) (lf 112155286896668) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564735) (lf 123159932829786) (lf 1564735) (lf 1564735)) (node (lf 1144037465621381278) (lf 8560199065293870940192) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3391803)) (node (node (lf 15369347237) (lf 119858310889516) (lf 15369347237) (lf 15369347237)) (node (lf 15235342531) (lf 7305631306099873546252) (lf 15235342531) (lf 15235342531)) (node (lf 9076870068535266394310) (lf 909834889216999492) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342697))) (node (node (node (lf 1155085) (lf 12214255627) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 119858981978166) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 6494019607249497178132) (lf 7449731143) (lf 7449731143)) (lf 17114783975)) (node (node (lf 5704491029) (lf 16643981323) (lf 5704491029) (lf 5704491029)) (node (lf 101717107859607) (lf 136352327729216) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909840411) (lf 6051252716781923729434) (lf 52232909840411) (lf 52232909840411)) (lf 3277079)) (node (node (lf 14966595743) (lf 704540) (lf 14966595743) (lf 14966595743)) (node (lf 140200686117039) (lf 9372063008604333998182) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101206689) (lf 7674728330355460833316) (lf 15101206689) (lf 15101206689)) (lf 3211591)) (node (node (lf 15503581351) (lf 8043618184630142189620) (lf 15503581351) (lf 15503581351)) (node (lf 117111747289221) (lf 6494019602851450667020) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712016101) (lf 8191237178713918963774) (lf 16712016101) (lf 16712016101)) (lf 3449251)))) (node (node (node (node (lf 286739) (lf 116553869918219) (lf 286739) (lf 286739)) (node (lf 1515697) (lf 1116991671688151092) (lf 1515697) (lf 1515697)) (node (lf 57729259987013) (lf 7674728317161321299980) (lf 57729259987013) (lf 57729259987013)) (lf 17114718439)) (node (node (lf 1433745) (lf 1026926274868150283) (lf 1433745) (lf 1433745)) (node (lf 12953460909) (lf 105565599039546) (lf 12953460909) (lf 12953460909)) (node (lf 123709085556881) (lf 7674737328758622568468) (lf 123709085556881) (lf 123709085556881)) (lf 69826438225983)) (node (node (lf 100066162565266) (lf 1026919677798285340) (lf 100066162565266) (lf 100066162565266)) (node (lf 16711688377) (lf 119860458373196) (lf 16711688377) (lf 16711688377)) (node (lf 15101305045) (lf 8560027928508030550048) (lf 15101305045) (lf 15101305045)) (lf 3162407)) (node (node (lf 123156108132496) (lf 7084369473998944649260) (lf 123156108132496) (lf 123156108132496)) (node (lf 175926222913568) (lf 8781316788803793485836) (lf 175926222913568) (lf 175926222913568)) (node (lf 6778560549) (lf 8781650069469870669862) (lf 6778560549) (lf 6778560549)) (lf 3473749))) (node (node (node (lf 4630618117) (lf 981879282806915083) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 9150422830154240180278) (lf 1417261) (lf 1417261)) (node (lf 13893198019) (lf 6125012668180596998164) (lf 13893198019) (lf 13893198019)) (lf 2007267)) (node (node (lf 1187981) (lf 1117009263874179083) (lf 1187981) (lf 1187981)) (node (lf 12282388627) (lf 9371954898024021098554) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 7674584207470803320854) (lf 1744981) (lf 1744981)) (lf 17249067257)) (node (node (lf 981871590588432522) (lf 981886979388424220) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 855787295844221098) (lf 139652204838996) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 105785658223678075989245982) (lf 999900283084193824) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3375413)) (node (node (lf 1351717) (lf 9150449846254446313516) (lf 1351717) (lf 1351717)) (node (lf 9445602263833815416992) (lf 7231817308207136849932) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 56631493189671) (lf 7674737344151785357360) (lf 56631493189671) (lf 56631493189671)) (lf 3408225))) (node (node (node (lf 581639) (lf 12080734260) (lf 581639) (lf 581639)) (node (lf 846773498580123788) (lf 8043735279319965663286) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 990906280989769868) (lf 7674566191972782178324) (lf 990906280989769868) (lf 990906280989769868)) (lf 8121147495)) (node (node (lf 10403094675) (lf 1144034160575987723) (lf 10403094675) (lf 10403094675)) (node (lf 103915996881045) (lf 12885606464) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104422856248672326) (lf 936849887629803542) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3244301)) (node (node (lf 2214846487) (lf 1026932871938015260) (lf 2214846487) (lf 2214846487)) (node (lf 69823350956087) (lf 136354072559706) (lf 69823350956087) (lf 69823350956087)) (node (lf 193520556818512) (lf 8781695102167609573408) (lf 193520556818512) (lf 193520556818512)) (lf 3309887)) (node (node (lf 99517413499013) (lf 9150611975841031946284) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412161093) (lf 828752500785184780) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266164902) (lf 936857586492899398) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3285391))) (node (node (node (lf 81000834017446539126980612) (lf 102259413696523) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 8486529194683838267446) (lf 12819243183) (lf 12819243183)) (node (lf 14966989007) (lf 7305703368091958116372) (lf 14966989007) (lf 14966989007)) (lf 2039929)) (node (node (lf 117110136283269) (lf 810742494416699420) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505322647) (lf 13690830920) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558297154224209946) (lf 7231844337501482516506) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3522841)) (node (node (lf 12819095703) (lf 1035947767908483100) (lf 12819095703) (lf 12819095703)) (node (lf 140200551866551) (lf 1103509461987557396) (lf 140200551866551) (lf 140200551866551)) (node (lf 15504023779) (lf 8560226089090658467876) (lf 15504023779) (lf 15504023779)) (lf 3342663)) (node (node (lf 11879637157) (lf 7527136372163099492404) (lf 11879637157) (lf 11879637157)) (node (lf 954875284410613892) (lf 8560054939110678544396) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040681643) (lf 8560181067388035842110) (lf 16040681643) (lf 16040681643)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 125351036682251) (lf 1204357) (lf 1204357)) (node (lf 1044936280432230564) (lf 126455917625396) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1477237857281687620) (lf 8560181039900245147660) (lf 1477237857281687620) (lf 1477237857281687620)) (lf 17114718383)) (node (node (lf 1695883) (lf 1138760) (lf 1695883) (lf 1695883)) (node (lf 864788446912544912) (lf 12482838586) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123159329751184) (lf 8560226080294565445652) (lf 123159329751184) (lf 123159329751184)) (lf 141304358953199)) (node (node (lf 1269787) (lf 1144013269854748700) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629418) (lf 126457528238156) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1826911) (lf 8560036935707285307424) (lf 1826911) (lf 1826911)) (lf 3309863)) (node (node (lf 1335331) (lf 100067101294636) (lf 1335331) (lf 1335331)) (node (lf 106115691389105) (lf 6493929530858903093260) (lf 106115691389105) (lf 106115691389105)) (node (lf 125909316706469) (lf 1044936280029069354) (lf 125909316706469) (lf 125909316706469)) (lf 3408215))) (node (node (node (lf 1155205) (lf 1116987273641295883) (lf 1155205) (lf 1155205)) (node (lf 26941055082509) (lf 8265006136212335362102) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 7010456383720266088468) (lf 1679437) (lf 1679437)) (lf 2023635)) (node (node (lf 1319057) (lf 125351037157387) (lf 1319057) (lf 1319057)) (node (lf 1482805) (lf 9371981919621785370682) (lf 1482805) (lf 1482805)) (node (lf 1531270608053633044) (lf 7305658333195195957270) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 17249018049)) (node (node (lf 18143888236565) (lf 105557948629020) (lf 18143888236565) (lf 18143888236565)) (node (lf 855786745484361882) (lf 15033172054) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140202833862863) (lf 7674728328156437577760) (lf 140202833862863) (lf 140202833862863)) (lf 3506485)) (node (node (lf 10773348923200854310916) (lf 918828887755554860) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5570601027) (lf 8559982881516640485388) (lf 5570601027) (lf 5570601027)) (node (lf 108203214755541699262988326) (lf 882809992917844030) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3539297))) (node (node (node (lf 106507) (lf 837769590141796363) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 9371900852629469298742) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 828752501322055700) (lf 5436465227) (lf 5436465227)) (lf 8523800663)) (node (node (lf 12013723795) (lf 1144037459110920203) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 8412724209487914467392) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711950549) (lf 8560145016600784257046) (lf 16711950549) (lf 16711950549)) (lf 3162383)) (node (node (lf 4228112411) (lf 981901273039798300) (lf 4228112411) (lf 4228112411)) (node (lf 96114251522628260181950494) (lf 9371981940512506298464) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025212065) (lf 828759099465662500) (lf 123710025212065) (lf 123710025212065)) (lf 3408193)) (node (node (lf 56628540137507) (lf 7084369478396991160372) (lf 56628540137507) (lf 56628540137507)) (node (lf 97926090784102505085681668) (lf 8781388846397831544844) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273498697) (lf 936859785516154954) (lf 57731273498697) (lf 57731273498697)) (lf 3359091))) (node (node (node (lf 774698310208405636) (lf 981886979388424203) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040452267) (lf 9150620988537844842550) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 855785094202769428) (lf 16040714443) (lf 16040714443)) (lf 25233924200)) (node (node (lf 954862087049461892) (lf 954857684640038940) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076626847213796245654) (lf 14630469704) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610379350171) (lf 828752501724708890) (lf 122610379350171) (lf 122610379350171)) (lf 3326235)) (node (node (lf 1318945) (lf 15033171996) (lf 1318945) (lf 1318945)) (node (lf 140200551833759) (lf 6051198665889813790732) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892579) (lf 882806693175001126) (lf 1892579) (lf 1892579)) (lf 3162443)) (node (node (lf 12416589991) (lf 105565196386356) (lf 12416589991) (lf 12416589991)) (node (lf 56630151028807) (lf 8560081960708442816524) (lf 56630151028807) (lf 56630151028807)) (node (lf 15973564586) (lf 8560226103384309628990) (lf 15973564586) (lf 15973564586)) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 94560953008139) (lf 155653) (lf 155653)) (node (lf 1908903) (lf 8412670159695316156468) (lf 1908903) (lf 1908903)) (node (lf 98531217821735768159698950) (lf 909828289194442764) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 630829) (lf 8560289158177139441734) (lf 630829) (lf 630829))) (node (node (lf 647185) (lf 1116994971498381370) (lf 647185) (lf 647185)) (node (lf 35737416605713) (lf 864793387868880954) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750395977) (lf 1044936278552674324) (lf 53331750395977) (lf 53331750395977)) (lf 16712016057)) (node (node (lf 5838921751) (lf 1035922479140667420) (lf 5838921751) (lf 5838921751)) (node (lf 136901614297269) (lf 15435874376) (lf 136901614297269) (lf 136901614297269)) (node (lf 999920078253867210) (lf 909828290133966874) (lf 999920078253867210) (lf 999920078253867210)) (lf 3522845)) (node (node (lf 53328528777233) (lf 16643981340) (lf 53328528777233) (lf 53328528777233)) (node (lf 9371810785588483047582) (lf 7010429357724455305228) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1876069) (lf 1044936279760633894) (lf 1876069) (lf 1876069)) (lf 3178833))) (node (node (node (lf 1335443) (lf 139646432673803) (lf 1335443) (lf 1335443)) (node (lf 11745468587) (lf 7822257256844736544822) (lf 11745468587) (lf 11745468587)) (node (lf 12175202411205714526218) (lf 8781695091172493295628) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 974931)) (node (node (lf 1187857) (lf 13690830859) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 9150539925943575281722) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 7010456384819777716246) (lf 6107619411) (lf 6107619411)) (lf 140204310257855)) (node (node (lf 85232590831888008332066826) (lf 1026920777309929500) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105016045559979) (lf 14227783764) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825498701911) (lf 7674638256163890004000) (lf 69825498701911) (lf 69825498701911)) (lf 3309867)) (node (node (lf 11476967587) (lf 102266124582956) (lf 11476967587) (lf 11476967587)) (node (lf 106115557105825) (lf 8781325796003048243212) (lf 106115557105825) (lf 106115557105825)) (node (lf 1099004218327990436) (lf 936849889374634032) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3391835))) (node (node (node (lf 11074117765) (lf 918833285130780683) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292621) (lf 100061330079798) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436448781) (lf 8559982885914686996500) (lf 5436448781) (lf 5436448781)) (lf 1108019663920054450)) (node (node (lf 14027202705) (lf 1008926169741606923) (lf 14027202705) (lf 14027202705)) (node (lf 169328347742228) (lf 1008911876090298432) (lf 169328347742228) (lf 169328347742228)) (node (lf 117112149942421) (lf 7305703369191469744150) (lf 117112149942421) (lf 117112149942421)) (lf 3318163)) (node (node (lf 10477894764999764770828) (lf 1035933474257109020) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953559213) (lf 1144040757645852758) (lf 12953559213) (lf 12953559213)) (node (lf 1008928926708908190) (lf 8191246169420499304480) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3473719)) (node (node (lf 125905692565667) (lf 116559775957036) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235326147) (lf 828750301761896460) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526567) (lf 1044939579503476798) (lf 131407143526567) (lf 131407143526567)) (lf 3539303))) (node (node (node (lf 1269899) (lf 981884780365135883) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 1144014369366655030) (lf 4228243499) (lf 4228243499)) (node (lf 6375989323) (lf 828753600833699860) (lf 6375989323) (lf 6375989323)) (lf 17114800375)) (node (node (lf 1220629) (lf 1144039658134208523) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578646) (lf 9371972915721065496640) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2031840) (lf 8560181045397803286550) (lf 2031840) (lf 2031840)) (lf 3326223)) (node (node (lf 10805829787) (lf 119852807929884) (lf 10805829787) (lf 10805829787)) (node (lf 106115691372719) (lf 139653278580836) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305041) (lf 1044936279626416164) (lf 15101305041) (lf 15101305041)) (lf 3178821)) (node (node (lf 88859811120685952352403462) (lf 9371765743541136310324) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840311491) (lf 7453232280287582666764) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835916005) (lf 1071984267011932264) (lf 136904835916005) (lf 136904835916005)) (lf 3375481)))) (node (node (node (node (lf 155659) (lf 105557411463179) (lf 155659) (lf 155659)) (node (lf 1515685) (lf 1026919677798563892) (lf 1515685) (lf 1515685)) (node (lf 15436726471) (lf 1071957875780075532) (lf 15436726471) (lf 15436726471)) (lf 1648378493358686254)) (node (node (lf 81605370723245044590002182) (lf 105558888153099) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702701) (lf 8265006138411358617658) (lf 11879702701) (lf 11879702701)) (node (lf 12396644407632502292496) (lf 7453367392674450538516) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1810621)) (node (node (lf 10604437650) (lf 819754091852234780) (lf 10604437650) (lf 10604437650)) (node (lf 12953526453) (lf 9150539935839179931724) (lf 12953526453) (lf 12953526453)) (node (lf 15101305051) (lf 828752502127362080) (lf 15101305051) (lf 15101305051)) (lf 3178789)) (node (node (lf 123708011454623) (lf 8412526040109193527340) (lf 123708011454623) (lf 123708011454623)) (node (lf 175926223028272) (lf 7674512144379207122956) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047258181) (lf 8781505954281794551846) (lf 7047258181) (lf 7047258181)) (lf 3375445))) (node (node (node (lf 1089541) (lf 918828887084204043) (lf 1089541) (lf 1089541)) (node (lf 12550791339) (lf 8412553067204515938358) (lf 12550791339) (lf 12550791339)) (node (lf 120410282221763) (lf 7674521155976508391444) (lf 120410282221763) (lf 120410282221763)) (lf 679987)) (node (node (lf 3288604689) (lf 981901273039798283) (lf 3288604689) (lf 3288604689)) (node (lf 12148170899) (lf 1144016568389910586) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 6493992586751244533782) (lf 14698569923) (lf 14698569923)) (lf 1153061708849987774)) (node (node (lf 120409073901723) (lf 1144014369366392860) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911276699) (lf 125358553464916) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451359) (lf 891813892027105312) (lf 69825364451359) (lf 69825364451359)) (lf 3260721)) (node (node (lf 12013887651) (lf 8043645201829859950636) (lf 12013887651) (lf 12013887651)) (node (lf 9445602264933595545760) (lf 6493947545257412608012) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 61029942616103) (lf 7305793455477668479024) (lf 61029942616103) (lf 61029942616103)) (lf 3277151))) (node (node (node (lf 13221798021) (lf 1026919677798285323) (lf 13221798021) (lf 13221798021)) (node (lf 103915460010125) (lf 8412634131997808754742) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301387) (lf 7010483405318030360596) (lf 121510062301387) (lf 121510062301387)) (lf 2007221)) (node (node (lf 5570207763) (lf 14630871130) (lf 5570207763) (lf 5570207763)) (node (lf 99517816152213) (lf 112163071557696) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002017000365523092) (lf 855785094336987158) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3383707)) (node (node (lf 1279039888305586188) (lf 125351037042716) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35738356244535) (lf 8486529214475047567450) (lf 35738356244535) (lf 35738356244535)) (node (lf 1144036915530023070) (lf 8191291205416773091360) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3440955)) (node (node (lf 12148056197) (lf 9150566939844758159404) (lf 12148056197) (lf 12148056197)) (node (lf 14161633475) (lf 7674566187574735667212) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394278) (lf 936856486981271620) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162479))) (node (node (node (lf 42334217805837) (lf 1116992771199516683) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449600047) (lf 8486511180285328752694) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 828755799856988180) (lf 7449862223) (lf 7449862223)) (lf 17114783927)) (node (node (lf 5704687637) (lf 16644137080) (lf 5704687637) (lf 5704687637)) (node (lf 135802102669479) (lf 139650862661696) (lf 135802102669479) (lf 135802102669479)) (node (lf 50033349713947) (lf 6125039693076896153626) (lf 50033349713947) (lf 50033349713947)) (lf 3293463)) (node (node (lf 10671579287) (lf 136347495612444) (lf 10671579287) (lf 10671579287)) (node (lf 140200686117023) (lf 139654620758136) (lf 140200686117023) (lf 140200686117023)) (node (lf 9445746397716005126304) (lf 8560172045895129923620) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3227975)) (node (node (lf 15503646887) (lf 102266661453876) (lf 15503646887) (lf 15503646887)) (node (lf 125907840311429) (lf 828755799320117260) (lf 125907840311429) (lf 125907840311429)) (node (lf 136355080093924) (lf 8560172060188781084734) (lf 136355080093924) (lf 136355080093924)) (lf 3473785)))) (node (node (node (node (lf 548899) (lf 5771591691) (lf 548899) (lf 548899)) (node (lf 15637881009) (lf 119858847760436) (lf 15637881009) (lf 15637881009)) (node (lf 57729796874311) (lf 8560172032700990390284) (lf 57729796874311) (lf 57729796874311)) (lf 16040911055)) (node (node (lf 1695889) (lf 12885426187) (lf 1695889) (lf 1695889)) (node (lf 11879686289) (lf 9150449853951027707962) (lf 11879686289) (lf 11879686289)) (node (lf 123159329751244) (lf 8560181044298291658772) (lf 123159329751244) (lf 123159329751244)) (lf 1720444884563640414)) (node (node (lf 2214780949) (lf 1035926877187244060) (lf 2214780949) (lf 2214780949)) (node (lf 1116998273120780468) (lf 123158993305676) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101305037) (lf 828753601639006240) (lf 15101305037) (lf 15101305037)) (lf 3211559)) (node (node (lf 123158188531870) (lf 7527091331768779194412) (lf 123158188531870) (lf 123158188531870)) (node (lf 106115691421881) (lf 5682272791614206427148) (lf 106115691421881) (lf 106115691421881)) (node (lf 13134550210374361710628) (lf 828759099868315690) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3490133))) (node (node (node (lf 2483200005) (lf 1008900880973791243) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131685) (lf 864791188845625398) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698537163) (lf 6272586620770541846548) (lf 14698537163) (lf 14698537163)) (lf 2007251)) (node (node (lf 10805715085) (lf 1144030862041055243) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 125356808634426) (lf 12550824099) (lf 12550824099)) (node (lf 186922681647172) (lf 8781388851895389683734) (lf 186922681647172) (lf 186922681647172)) (lf 17249067233)) (node (node (lf 981886983952621706) (lf 1026922976333217820) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 855787295844221082) (lf 9372062998708729348180) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025195727) (lf 1044936279357980704) (lf 123710025195727) (lf 123710025195727)) (lf 3391797)) (node (node (lf 55528894275619) (lf 9371810775139363586092) (lf 55528894275619) (lf 55528894275619)) (node (lf 1597507) (lf 7305604284502109274124) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 8560181059691454447664) (lf 61029808136231) (lf 61029808136231)) (lf 3440993))) (node (node (node (lf 1187973) (lf 1116991671687872523) (lf 1187973) (lf 1187973)) (node (lf 846771849111306380) (lf 8486457137089800208438) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990904631520952460) (lf 8560009907512451268628) (lf 990904631520952460) (lf 990904631520952460)) (lf 8121147479)) (node (node (lf 12013707411) (lf 1026943867054456843) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 1144019866924793920) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104422856248672278) (lf 999900282413105174) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3260685)) (node (node (lf 4228128799) (lf 13690830876) (lf 4228128799) (lf 4228128799)) (node (lf 69823216705591) (lf 139652607492186) (lf 69823216705591) (lf 69823216705591)) (node (lf 193520556818464) (lf 828753601907441700) (lf 193520556818464) (lf 193520556818464)) (lf 3326271)) (node (node (lf 125905692565637) (lf 126455380754476) (lf 125905692565637) (lf 125905692565637)) (node (lf 55530505183301) (lf 7010501415318493364236) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870067985174806694) (lf 999907981276201030) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309935))) (node (node (node (lf 95117487743109) (lf 918836583665713163) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040468655) (lf 125356540198966) (lf 16040468655) (lf 16040468655)) (node (lf 16040730831) (lf 7674638249566820237332) (lf 16040730831) (lf 16040730831)) (lf 206716307161192)) (node (node (lf 98966046916740) (lf 819749693805658140) (lf 98966046916740) (lf 98966046916740)) (node (lf 7010591510958326464662) (lf 14227767368) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558295504352788506) (lf 7305631313796454940698) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195163)) (node (node (lf 14966579351) (lf 14630469660) (lf 14966579351) (lf 14966579351)) (node (lf 140200551866543) (lf 5534689831825006821388) (lf 140200551866543) (lf 140200551866543)) (node (lf 1876195) (lf 828755801064947750) (lf 1876195) (lf 1876195)) (lf 3424585)) (node (node (lf 12416508069) (lf 8043645206227906461748) (lf 12416508069) (lf 12416508069)) (node (lf 1026932878448541828) (lf 828759097855049740) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15235375275) (lf 8781541996272953114686) (lf 15235375275) (lf 15235375275)) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 229387) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 136351522422836) (lf 1400875) (lf 1400875)) (node (lf 1477237857751474246) (lf 8781541968785162420236) (lf 1477237857751474246) (lf 1477237857751474246)) (lf 140203773452495)) (node (node (lf 1433759) (lf 981896874993221643) (lf 1433759) (lf 1433759)) (node (lf 1466419) (lf 1144016568389795898) (lf 1466419) (lf 1466419)) (node (lf 123159329734800) (lf 8781587009179482718228) (lf 123159329734800) (lf 123159329734800)) (lf 141304358953183)) (node (node (lf 50029859676187) (lf 837769590141796380) (lf 50029859676187) (lf 50029859676187)) (node (lf 1414164371814629402) (lf 136353133035596) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690034775) (lf 828755800662294560) (lf 53332690034775) (lf 53332690034775)) (lf 3326247)) (node (node (lf 2617548835) (lf 9150404810258172526636) (lf 2617548835) (lf 2617548835)) (node (lf 106115691389089) (lf 828744804203675660) (lf 106115691389089) (lf 106115691389089)) (node (lf 128108474179749) (lf 8560145027595900534826) (lf 128108474179749) (lf 128108474179749)) (lf 3424599))) (node (node (node (lf 1220741) (lf 819754091852234763) (lf 1220741) (lf 1220741)) (node (lf 3288703013) (lf 8412580088802280210486) (lf 3288703013) (lf 3288703013)) (node (lf 44535388921925) (lf 7231817312605183361044) (lf 44535388921925) (lf 44535388921925)) (lf 2023603)) (node (node (lf 1450129) (lf 125353654517846) (lf 1450129) (lf 1450129)) (node (lf 29140480991253) (lf 136351925076026) (lf 29140480991253) (lf 29140480991253)) (node (lf 186922681532436) (lf 8560036930209727168534) (lf 186922681532436) (lf 186922681532436)) (lf 17248821441)) (node (node (lf 18143888236557) (lf 918839882200645660) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559227) (lf 1144037459110920278) (lf 12953559227) (lf 12953559227)) (node (lf 140202833862815) (lf 8191237162221244547104) (lf 140202833862815) (lf 140202833862815)) (lf 3522869)) (node (node (lf 10773348927598900822020) (lf 8265060173910305767468) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5033746499) (lf 8781343810401557757964) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777123) (lf 891817192172601406) (lf 131407277777123) (lf 131407277777123)) (lf 3391845))) (node (node (node (lf 221195) (lf 100060390408203) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 1008906378532274230) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 7010501419716539875348) (lf 5436465223) (lf 5436465223)) (lf 8523800631)) (node (node (lf 14161207443) (lf 1035953267949748324) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 8486511185782886891584) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16644833492) (lf 7305793441184017317910) (lf 16644833492) (lf 16644833492)) (lf 3211535)) (node (node (lf 6375596059) (lf 1026937269984591900) (lf 6375596059) (lf 6375596059)) (node (lf 106115691405495) (lf 136354475212896) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101321425) (lf 882806693040783396) (lf 15101321425) (lf 15101321425)) (lf 3440961)) (node (node (lf 10846928735012479320070) (lf 7822239241346715402292) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681079912863791333380) (lf 6272640659568023879692) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500755017) (lf 999913478834339920) (lf 66527500755017) (lf 66527500755017)) (lf 3391859))) (node (node (node (lf 918813498284261508) (lf 1026922976333217803) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819226791) (lf 9371981917422762115126) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 882806691967041556) (lf 14966972615) (lf 14966972615)) (lf 16712130793)) (node (node (lf 116560313360516) (lf 94563771711516) (lf 116560313360516) (lf 116560313360516)) (node (lf 9076653869361651826838) (lf 15033172040) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066955) (lf 7453223280784909303834) (lf 122610245066955) (lf 122610245066955)) (lf 3375389)) (node (node (lf 2214846493) (lf 1035953265466703900) (lf 2214846493) (lf 2214846493)) (node (lf 7084410014100092207262) (lf 6124985642184786214924) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15504007363) (lf 891813892429758502) (lf 15504007363) (lf 15504007363)) (lf 3195211)) (node (node (lf 1450151) (lf 9371810779537410097204) (lf 1450151) (lf 1450151)) (node (lf 56630687899719) (lf 8781442889593360089100) (lf 56630687899719) (lf 56630687899719)) (node (lf 15168258218) (lf 8560289153779092930622) (lf 15168258218) (lf 15168258218)) (lf 3408255))))) (node (node (node (node (node (lf 286725) (lf 98959536390155) (lf 286725) (lf 286725)) (node (lf 12416589989) (lf 8486457135990288580660) (lf 12416589989) (lf 12416589989)) (node (lf 13826056386) (lf 936849886958714892) (lf 13826056386) (lf 13826056386)) (node (lf 1957999) (lf 8781650087062056714310) (lf 1957999) (lf 1957999))) (node (node (lf 385055) (lf 1144016568389681163) (lf 385055) (lf 385055)) (node (lf 11215908654132681342992) (lf 7527136375461634375738) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750363153) (lf 1071957876316946452) (lf 53331750363153) (lf 53331750363153)) (lf 9445854497302812360888)) (node (node (lf 84023517546408279781031942) (lf 11543085084) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526455) (lf 16643981384) (lf 12953526455) (lf 12953526455)) (node (lf 999920078253867162) (lf 936849887898239002) (lf 999920078253867162) (lf 999920078253867162)) (lf 3211553)) (node (node (lf 53330676293661) (lf 17046683676) (lf 53330676293661) (lf 53330676293661)) (node (lf 9371806279240076607646) (lf 7231790286609372577804) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 7047258211) (lf 1071957877524906022) (lf 7047258211) (lf 7047258211)) (lf 3211601))) (node (node (node (lf 1597587) (lf 810742494416699403) (lf 1597587) (lf 1597587)) (node (lf 11611234467) (lf 837769592020877366) (lf 11611234467) (lf 11611234467)) (node (lf 12175256455500754599946) (lf 828744804740546580) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 974899)) (node (node (lf 2214731789) (lf 13691347020) (lf 2214731789) (lf 2214731789)) (node (lf 12282405043) (lf 9371900854828492554298) (lf 12282405043) (lf 12282405043)) (node (lf 14698586323) (lf 828750302432985110) (lf 14698586323) (lf 14698586323)) (lf 140203773386943)) (node (node (lf 85232590957989897410068490) (lf 1035927976698888220) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105016045559963) (lf 1117009263874195540) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690001951) (lf 8560081971703559094304) (lf 53332690001951) (lf 53332690001951)) (lf 3178801)) (node (node (lf 12013838499) (lf 9150422824656682041388) (lf 12013838499) (lf 12013838499)) (node (lf 141300197630113) (lf 6051225687487578062860) (lf 141300197630113) (lf 141300197630113)) (node (lf 1099005867796758692) (lf 999900284157935664) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3440987))) (node (node (node (lf 13221601413) (lf 954862082686615563) (lf 13221601413) (lf 13221601413)) (node (lf 103915460059301) (lf 1026920777310076982) (lf 103915460059301) (lf 103915460059301)) (node (lf 5167947789) (lf 6051252713483388846100) (lf 5167947789) (lf 5167947789)) (lf 2040053)) (node (node (lf 1204243) (lf 1026940568519524363) (lf 1204243) (lf 1204243)) (node (lf 101716973740181) (lf 1026926274868215872) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832804037) (lf 7674638250666331865110) (lf 14832804037) (lf 14832804037)) (lf 3449251)) (node (node (lf 1279039888305635348) (lf 12885426204) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12685058221) (lf 16643981398) (lf 12685058221) (lf 12685058221)) (node (lf 1144037465621479582) (lf 8560181050895361425440) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3522871)) (node (node (lf 12148121765) (lf 1026915279752052780) (lf 12148121765) (lf 12148121765)) (node (lf 13624729795) (lf 7010483400919983849484) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941383) (lf 1071961177267748926) (lf 135805726941383) (lf 135805726941383)) (lf 3228009))) (node (node (node (lf 1400971) (lf 1008906378532012043) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 8265123229802647207990) (lf 7449468971) (lf 7449468971)) (node (lf 7449731147) (lf 7305658332095684329492) (lf 7449731147) (lf 7449731147)) (lf 16712130791)) (node (node (lf 1946329093) (lf 15435874315) (lf 1946329093) (lf 1946329093)) (node (lf 11437512780695877238806) (lf 126456722931776) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16644833492) (lf 8781541974282720559126) (lf 16644833492) (lf 16644833492)) (lf 3211543)) (node (node (lf 10805829783) (lf 123151745466396) (lf 10805829783) (lf 10805829783)) (node (lf 106115691372703) (lf 136354877866086) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101304993) (lf 8560145024297365651492) (lf 15101304993) (lf 15101304993)) (lf 3195205)) (node (node (lf 12282290339) (lf 7084387492795500675124) (lf 12282290339) (lf 12282290339)) (node (lf 125908377182403) (lf 8560036924712169029644) (lf 125908377182403) (lf 125908377182403)) (node (lf 15638257893) (lf 7305793463174249873470) (lf 15638257893) (lf 15638257893)) (lf 3408249)))) (node (node (node (node (lf 286731) (lf 4832067595) (lf 286731) (lf 286731)) (node (lf 15637880997) (lf 1035926877187522612) (lf 15637880997) (lf 15637880997)) (node (lf 126457663250626) (lf 8560145011103226118156) (lf 126457663250626) (lf 126457663250626)) (lf 1648386740299874350)) (node (node (lf 1187979) (lf 981890277923356683) (lf 1187979) (lf 1187979)) (node (lf 106114751783085) (lf 8412580091001303466042) (lf 106114751783085) (lf 106114751783085)) (node (lf 12396644407632502259728) (lf 7674728321559367811092) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 140753864720572)) (node (node (lf 12215050386) (lf 864790088797028380) (lf 12215050386) (lf 12215050386)) (node (lf 136902151184565) (lf 13690912844) (lf 136902151184565) (lf 136902151184565)) (node (lf 14832853205) (lf 7305649331493499338784) (lf 14832853205) (lf 14832853205)) (lf 3195173)) (node (node (lf 123708011454609) (lf 98967589650476) (lf 123708011454609) (lf 123708011454609)) (node (lf 175926223028256) (lf 8191020978444014092300) (lf 175926223028256) (lf 175926223028256)) (node (lf 7047258149) (lf 8191246172719034187814) (lf 7047258149) (lf 7047258149)) (lf 3391829))) (node (node (node (lf 1409392645) (lf 954857684640038923) (lf 1409392645) (lf 1409392645)) (node (lf 12550758563) (lf 8486340043499488362550) (lf 12550758563) (lf 12550758563)) (node (lf 13758980291) (lf 8781325800401094754324) (lf 13758980291) (lf 13758980291)) (lf 1666396739890462770)) (node (node (lf 5436088337) (lf 14227767303) (lf 5436088337) (lf 5436088337)) (node (lf 12550856883) (lf 119859250413626) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 828752501456273430) (lf 14698569875) (lf 14698569875)) (lf 1153061708313116862)) (node (node (lf 120409073868947) (lf 864793387331960860) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911211163) (lf 126458065109076) (lf 105015911211163) (lf 105015911211163)) (node (lf 105785658228184424664121374) (lf 909828290536620064) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3309873)) (node (node (lf 15235113123) (lf 8265006130714777223212) (lf 15235113123) (lf 15235113123)) (node (lf 9445602264933595480224) (lf 828747003226963980) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 57731273252903) (lf 7674728336952530599984) (lf 57731273252903) (lf 57731273252903)) (lf 3318163))) (node (node (node (lf 188423) (lf 12080021511) (lf 188423) (lf 188423)) (node (lf 846773498580123812) (lf 112162400469046) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 112713566560397) (lf 7231844334202947633172) (lf 112713566560397) (lf 112713566560397)) (lf 2023543)) (node (node (lf 1812127763) (lf 1117012562409111563) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447573) (lf 116561118134336) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641470487) (lf 882806692101259286) (lf 52232641470487) (lf 52232641470487)) (lf 3178765)) (node (node (lf 1302559) (lf 589852) (lf 1302559) (lf 1302559)) (node (lf 35738356244527) (lf 125358956118106) (lf 35738356244527) (lf 35738356244527)) (node (lf 1843297) (lf 8560226086891635212320) (lf 1843297) (lf 1843297)) (lf 3506491)) (node (node (lf 15369412773) (lf 123156845821996) (lf 15369412773) (lf 15369412773)) (node (lf 15235375299) (lf 8560009903114404757516) (lf 15235375299) (lf 15235375299)) (node (lf 8781695141208057757862) (lf 1044942878038360132) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3244399))) (node (node (node (lf 80999653353768227677749252) (lf 1116992772475125814) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 123157516910646) (lf 11879702699) (lf 11879702699)) (node (lf 14027448523) (lf 7453250299084138692628) (lf 14027448523) (lf 14027448523)) (lf 16577781943)) (node (node (lf 46732801187861) (lf 17046683659) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669463) (lf 9372062987713613070400) (lf 135802102669463) (lf 135802102669463)) (node (lf 1558297154224275530) (lf 828750302701420570) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3408153)) (node (node (lf 12819095707) (lf 139646433148956) (lf 12819095707) (lf 12819095707)) (node (lf 105015911309487) (lf 1103463281961631756) (lf 105015911309487) (lf 105015911309487)) (node (lf 1859683) (lf 7674737337554715590692) (lf 1859683) (lf 1859683)) (lf 3260743)) (node (node (lf 127005875298467) (lf 9150422829054728552500) (lf 127005875298467) (lf 127005875298467)) (node (lf 125908377182341) (lf 7010528436916257636364) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040878283) (lf 7674737351848366751806) (lf 16040878283) (lf 16040878283)) (lf 3506553)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119852807454731) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1908913) (lf 123157382692916) (lf 1908913) (lf 1908913)) (node (lf 57729796874309) (lf 7453376395475658784780) (lf 57729796874309) (lf 57729796874309)) (lf 16040911023)) (node (node (lf 1302667) (lf 1116998270033264704) (lf 1302667) (lf 1302667)) (node (lf 106114751766673) (lf 102260353335354) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229322190992) (lf 8781541973183208931348) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1720444884563640382)) (node (node (lf 153933775552532) (lf 12080021532) (lf 153933775552532) (lf 153933775552532)) (node (lf 1531963) (lf 125358016593996) (lf 1531963) (lf 1531963)) (node (lf 14832804045) (lf 7305658338692754096160) (lf 14832804045) (lf 14832804045)) (lf 3227943)) (node (node (lf 1008911880453079184) (lf 8043600165833586163756) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691421873) (lf 6124994649384040972300) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108474425541) (lf 936849888971980842) (lf 128108474425541) (lf 128108474425541)) (lf 3539285))) (node (node (node (lf 4630683653) (lf 1026915279751708683) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 7822284278442500816950) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698504387) (lf 6493947549655459119124) (lf 14698504387) (lf 14698504387)) (lf 2007219)) (node (node (lf 11879456909) (lf 119852807929867) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 9371972912422530613306) (lf 12550824083) (lf 12550824083)) (node (lf 186922681647124) (lf 6494001593950499291158) (lf 186922681647124) (lf 186922681647124)) (lf 17249067201)) (node (node (lf 981886983751221386) (lf 12482723868) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 855787295844155546) (lf 14630469718) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 140202833862875) (lf 1071957877122252832) (lf 140202833862875) (lf 140202833862875)) (lf 3424565)) (node (node (lf 55528894341157) (lf 11543314476) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294659) (lf 7453178237092054122508) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 8560199074089963962416) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490145))) (node (node (node (lf 1179780) (lf 1116991672963498036) (lf 1179780) (lf 1179780)) (node (lf 846773498580074636) (lf 116560447045686) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990906280989720716) (lf 6272631656766815633428) (lf 990906280989720716) (lf 990906280989720716)) (lf 8121147447)) (node (node (lf 14161191059) (lf 15033171979) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 8412697187890150195264) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104419007622332438) (lf 1044936278686892054) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3293453)) (node (node (lf 6375612447) (lf 1117004865827602460) (lf 6375612447) (lf 6375612447)) (node (lf 96111964126363120197550110) (lf 125359358771296) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 193520556703776) (lf 828755800930730020) (lf 193520556703776) (lf 193520556703776)) (lf 3350935)) (node (node (lf 8412526040113556504708) (lf 136350985551916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042054213) (lf 7453223273088327909388) (lf 55531042054213) (lf 55531042054213)) (node (lf 1908841) (lf 1044943977549987910) (lf 1908841) (lf 1908841)) (lf 3342703))) (node (node (node (lf 112711552868493) (lf 954865381221548043) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745452199) (lf 9371972910223507357750) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 8560081965106489327636) (lf 13893198023) (lf 13893198023)) (lf 206716307161192)) (node (node (lf 116558232961156) (lf 94562832187420) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653869361651925158) (lf 704584) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765570287405265141786) (lf 7674566195271317061658) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3244315)) (node (node (lf 14966841503) (lf 1026943867054456860) (lf 14966841503) (lf 14966841503)) (node (lf 140200551866527) (lf 5682263784414951669772) (lf 140200551866527) (lf 140200551866527)) (node (lf 15369789635) (lf 828759099599880230) (lf 15369789635) (lf 15369789635)) (lf 3457353)) (node (node (lf 1368229) (lf 8412580087702768582708) (lf 1368229) (lf 1368229)) (node (lf 1026937276495052932) (lf 7305703363693911605260) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15973761226) (lf 8560199081786545356862) (lf 15973761226) (lf 15973761226)) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 1138716) (lf 1597573) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 139650057355316) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1477237857751474244) (lf 8560199054298754662412) (lf 1477237857751474244) (lf 1477237857751474244)) (lf 140203773452463)) (node (node (lf 1695903) (lf 1008918473160097803) (lf 1695903) (lf 1695903)) (node (lf 3691421747) (lf 112162668904506) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 8560289130689348747284) (lf 1728595) (lf 1728595)) (lf 141304358887615)) (node (node (lf 50029725442067) (lf 864791188308672540) (lf 50029725442067) (lf 50029725442067)) (node (lf 1414164371814563866) (lf 139651667968076) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825498701915) (lf 7305676353091263610912) (lf 69825498701915) (lf 69825498701915)) (lf 3162411)) (node (node (lf 2885984291) (lf 9371765739143089799212) (lf 2885984291) (lf 2885984291)) (node (lf 106115691323553) (lf 7305586270103599759372) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099005867797004484) (lf 882806693846089776) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3473751))) (node (node (node (lf 1351813) (lf 837768490630152203) (lf 1351813) (lf 1351813)) (node (lf 3288702989) (lf 8486367065097252634678) (lf 3288702989) (lf 3288702989)) (node (lf 44535388921869) (lf 7305604288900155785236) (lf 44535388921869) (lf 44535388921869)) (lf 1859795)) (node (node (lf 1712273) (lf 704523) (lf 1712273) (lf 1712273)) (node (lf 169328347856932) (lf 139650460008506) (lf 169328347856932) (lf 169328347856932)) (node (lf 14832804051) (lf 8781397859094644441110) (lf 14832804051) (lf 14832804051)) (lf 1157564758855778496)) (node (node (lf 15944730714125) (lf 954868679756480540) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107381) (lf 15301640278) (lf 12685107381) (lf 12685107381)) (node (lf 140202699612367) (lf 8560172043696106668064) (lf 140202699612367) (lf 140202699612367)) (lf 3359031)) (node (node (lf 11611185315) (lf 112161729380396) (lf 11611185315) (lf 11611185315)) (node (lf 13356277955) (lf 6051252709085342334988) (lf 13356277955) (lf 13356277955)) (node (lf 135805726957799) (lf 909831590682116158) (lf 135805726957799) (lf 135805726957799)) (lf 3506533))) (node (node (node (lf 352267) (lf 918834384642424843) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 1035927976699150390) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 7305649324896429572116) (lf 6376005711) (lf 6376005711)) (lf 7986798679)) (node (node (lf 12013756563) (lf 15301640203) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 123158187999296) (lf 1499191) (lf 1499191)) (node (lf 1835220) (lf 7674728322658879438870) (lf 1835220) (lf 1835220)) (lf 3244303)) (node (node (lf 4228112407) (lf 1035944469373550620) (lf 4228112407) (lf 4228112407)) (node (lf 106115691405487) (lf 139653010145376) (lf 106115691405487) (lf 106115691405487)) (node (lf 17248821471) (lf 891813892295540772) (lf 17248821471) (lf 17248821471)) (lf 3506497)) (node (node (lf 10847144907794593103878) (lf 8043600170231632674868) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681115943859833552900) (lf 6494001588452941152268) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66527500738633) (lf 1044949475108126800) (lf 66527500738633) (lf 66527500738633)) (lf 3424627))) (node (node (node (lf 918828891447050372) (lf 12482723851) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040452263) (lf 136351656640566) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 891813891221798932) (lf 16040714439) (lf 16040714439)) (lf 16712130745)) (node (node (lf 1237015) (lf 981879282806915100) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 1035953265466703944) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066907) (lf 828753601236353050) (lf 122610245066907) (lf 122610245066907)) (lf 3391773)) (node (node (lf 4362346525) (lf 15301640220) (lf 4362346525) (lf 4362346525)) (node (lf 9371810785588751548590) (lf 6272559594774731063308) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 15504007331) (lf 909828290939273254) (lf 15504007331) (lf 15504007331)) (lf 3342667)) (node (node (lf 15637815463) (lf 1026919677798449204) (lf 15637815463) (lf 15637815463)) (node (lf 98530627489893313900199942) (lf 855785093665898508) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130857051963562) (lf 8781695118660283990078) (lf 130857051963562) (lf 130857051963562)) (lf 3441023))))) (node (node (node (node (node (lf 548869) (lf 100059182235659) (lf 548869) (lf 548869)) (node (lf 1450149) (lf 116560312827956) (lf 1450149) (lf 1450149)) (node (lf 126457663250626) (lf 999900281742016524) (lf 126457663250626) (lf 126457663250626)) (node (lf 69826438291535) (lf 8781695136252470034526) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 647199) (lf 918839882200645643) (lf 647199) (lf 647199)) (node (lf 1369121227842879504) (lf 7822284280641524072506) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 101553310987325458780586000) (lf 8560145015501272629268) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2105565)) (node (node (lf 100615985488019) (lf 1116987273641295900) (lf 100615985488019) (lf 100615985488019)) (node (lf 136902151184567) (lf 17046683720) (lf 136902151184567) (lf 136902151184567)) (node (lf 999920078253801626) (lf 1044936278955327514) (lf 999920078253801626) (lf 999920078253801626)) (lf 3244321)) (node (node (lf 6510092321) (lf 7527082324569524437036) (lf 6510092321) (lf 6510092321)) (node (lf 1581121) (lf 7305577262904345001996) (lf 1581121) (lf 1581121)) (node (lf 6778806341) (lf 7305766428382346068006) (lf 6778806341) (lf 6778806341)) (lf 3244369))) (node (node (node (lf 1597603) (lf 819749693805658123) (lf 1597603) (lf 1597603)) (node (lf 12550774955) (lf 8043618185729653817398) (lf 12550774955) (lf 12550774955)) (node (lf 120410416455883) (lf 7231799298206673846292) (lf 120410416455883) (lf 120410416455883)) (lf 811091)) (node (node (lf 3288473613) (lf 1117004865827602443) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 12482953274) (lf 12550840499) (lf 12550840499)) (node (lf 14295916739) (lf 7010483406417541988374) (lf 14295916739) (lf 14295916739)) (lf 1153061708850118878)) (node (node (lf 102815008776339) (lf 12214255644) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916399583387) (lf 119860995244116) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825364451415) (lf 855785095008075808) (lf 69825364451415) (lf 69825364451415)) (lf 3211569)) (node (node (lf 15235063971) (lf 9371783753541599313964) (lf 15235063971) (lf 15235063971)) (node (lf 7121298999747529801888) (lf 6125012663782550487052) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1892455) (lf 1044936280431722544) (lf 1892455) (lf 1892455)) (lf 3490139))) (node (node (node (lf 11074183301) (lf 98961818288139) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 12214403126) (lf 95119232770189) (lf 95119232770189)) (node (lf 12248998395249496195084) (lf 6125039689778361270292) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 2007269)) (node (node (lf 1543675923) (lf 14630469639) (lf 1543675923) (lf 1543675923)) (node (lf 103915996995749) (lf 12885491776) (lf 103915996995749) (lf 103915996995749)) (node (lf 14832803989) (lf 8560081966206000955414) (lf 14832803989) (lf 14832803989)) (lf 3514795)) (node (node (lf 1279039888305635340) (lf 1144019866924613660) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 864795044787683500) (lf 17046683734) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 9371954918371161129118) (lf 8781541979780278698016) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3359035)) (node (node (lf 11611185285) (lf 11543429164) (lf 11611185285) (lf 11611185285)) (node (lf 14161600707) (lf 7231844329804901122060) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941351) (lf 891820490707484740) (lf 135805726941351) (lf 135805726941351)) (lf 3309929))) (node (node (node (lf 1663115) (lf 1026920777309929483) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 8412697182392592056374) (lf 4228243495) (lf 4228243495)) (node (lf 6375989319) (lf 8781397857995132813332) (lf 6375989319) (lf 6375989319)) (lf 16712130743)) (node (node (lf 3557007381) (lf 15436177510) (lf 3557007381) (lf 3557007381)) (node (lf 105015777091763) (lf 9371981922920320254016) (lf 105015777091763) (lf 105015777091763)) (node (lf 1794139) (lf 8560226081394077073430) (lf 1794139) (lf 1794139)) (lf 3227927)) (node (node (lf 12819112095) (lf 125351037157404) (lf 12819112095) (lf 12819112095)) (node (lf 140200686117047) (lf 139653412798566) (lf 140200686117047) (lf 140200686117047)) (node (lf 17248821457) (lf 7305793448880598712356) (lf 17248821457) (lf 17248821457)) (lf 3227973)) (node (node (lf 12282355879) (lf 7822257255745224917044) (lf 12282355879) (lf 12282355879)) (node (lf 125908377247941) (lf 8781397853597086302220) (lf 125908377247941) (lf 125908377247941)) (node (lf 16712016103) (lf 7674728344649111994430) (lf 16712016103) (lf 16712016103)) (lf 3424633)))) (node (node (node (node (lf 548875) (lf 112155286536203) (lf 548875) (lf 548875)) (node (lf 1908901) (lf 12080300084) (lf 1908901) (lf 1908901)) (node (lf 44535120453701) (lf 7305793435686459179020) (lf 44535120453701) (lf 44535120453701)) (lf 13503584176538181550126)) (node (node (lf 1302673) (lf 1008911876090232843) (lf 1302673) (lf 1302673)) (node (lf 12953460911) (lf 8486367067296275890234) (lf 12953460911) (lf 12953460911)) (node (lf 123709085573325) (lf 8191237155624174780436) (lf 123709085573325) (lf 123709085573325)) (lf 2089087)) (node (node (lf 12215107735) (lf 918833285130780700) (lf 12215107735) (lf 12215107735)) (node (lf 16711622837) (lf 1144026463994560588) (lf 16711622837) (lf 16711622837)) (node (lf 14832853197) (lf 7674584212968361459744) (lf 14832853197) (lf 14832853197)) (lf 3227941)) (node (node (lf 105563922088080) (lf 6863008545114027376684) (lf 105563922088080) (lf 105563922088080)) (node (lf 1441187619047604256) (lf 8559955859918876213260) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 57731139018789) (lf 8560289140584953397286) (lf 57731139018789) (lf 57731139018789)) (lf 3424597))) (node (node (node (lf 2483134469) (lf 94563771711499) (lf 2483134469) (lf 2483134469)) (node (lf 6862972516324592599178) (lf 102266795671606) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698520779) (lf 6051225691885624573972) (lf 14698520779) (lf 14698520779)) (lf 2023669)) (node (node (lf 5436219409) (lf 14227767307) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 123157785346106) (lf 12282388643) (lf 12282388643)) (node (lf 981901281160872082) (lf 7305649325995941199894) (lf 981901281160872082) (lf 981901281160872082)) (lf 1148553160883421374)) (node (node (lf 837756402512576650) (lf 918836583665713180) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 102816351084699) (lf 136353669906516) (lf 102816351084699) (lf 102816351084699)) (node (lf 105785658228184424395685918) (lf 936849888300892192) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3326257)) (node (node (lf 8338730055520019054755) (lf 105564659515436) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9445602264933327044768) (lf 7010456379322219577356) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 61029808365607) (lf 8560172052492199690288) (lf 61029808365607) (lf 61029808365607)) (lf 3342687))) (node (node (node (lf 319495) (lf 12080021515) (lf 319495) (lf 319495)) (node (lf 792728653582860428) (lf 9150503894947532996662) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990906280989769924) (lf 7305631310497920057364) (lf 990906280989769924) (lf 990906280989769924)) (lf 8523817079)) (node (node (lf 10134659219) (lf 1117012563684425818) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 9371900858127027437632) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641372183) (lf 891813891356016662) (lf 52232641372183) (lf 52232641372183)) (lf 3195149)) (node (node (lf 2214846491) (lf 112155958018076) (lf 2214846491) (lf 2214846491)) (node (lf 69823350956091) (lf 126458467762266) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332689952801) (lf 8560289137286418513952) (lf 53332689952801) (lf 53332689952801)) (lf 3522875)) (node (node (lf 15369281669) (lf 125355869110316) (lf 15369281669) (lf 15369281669)) (node (lf 1613893) (lf 6272631652368769122316) (lf 1613893) (lf 1613893)) (node (lf 9076843046387410583718) (lf 1071964475802632260) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3260783))) (node (node (node (lf 81000833945388945089052676) (lf 864793387331960843) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 9371954895824997842998) (lf 11879702695) (lf 11879702695)) (node (lf 14027448519) (lf 828759098391920660) (lf 14027448519) (lf 14027448519)) (lf 1144050661371723958)) (node (node (lf 117110136283283) (lf 1144050653250650123) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642742935) (lf 1026932871938015304) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224275482) (lf 7010483408616565243930) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3490073)) (node (node (lf 14966579355) (lf 1008926169741606940) (lf 14966579355) (lf 14966579355)) (node (lf 105015911309471) (lf 134702523645972) (lf 105015911309471) (lf 105015911309471)) (node (lf 6913040483) (lf 8560181053094384680996) (lf 6913040483) (lf 6913040483)) (lf 3293511)) (node (node (lf 1035927981531652258) (lf 864790089333997620) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1026937276964839618) (lf 7305676342096147333132) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040878251) (lf 8191246185913173721150) (lf 16040878251) (lf 16040878251)) (lf 3539321)))) (node (node (node (node (lf 1138821) (lf 123151744991243) (lf 1138821) (lf 1138821)) (node (lf 1908921) (lf 125356405981236) (lf 1908921) (lf 1908921)) (node (lf 12101532530700077023300) (lf 7674737324360576057356) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 17114718415)) (node (node (lf 1433739) (lf 1144019866924613643) (lf 1433739) (lf 1433739)) (node (lf 12953460881) (lf 1026922976333332538) (lf 12953460881) (lf 12953460881)) (node (lf 114912791199888) (lf 7674755343157132083220) (lf 114912791199888) (lf 114912791199888)) (lf 1720444884563509310)) (node (node (lf 18790744084) (lf 1116991671687872540) (lf 18790744084) (lf 18790744084)) (node (lf 34638576050203) (lf 9150611993433217990732) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008927827197329612) (lf 7674593220167616217120) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3260711)) (node (node (lf 123158188531856) (lf 8412535047308448284716) (lf 123158188531856) (lf 123158188531856)) (node (lf 106115691421857) (lf 6272568601973985820684) (lf 106115691421857) (lf 106115691421857)) (node (lf 128108474425509) (lf 999900283755282474) (lf 128108474425509) (lf 128108474425509)) (lf 3359063))) (node (node (node (lf 4630814725) (lf 11543085067) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 864791189785149494) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043708269824413548682) (lf 828747003763834900) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2023651)) (node (node (lf 14026940557) (lf 123151745466379) (lf 14026940557) (lf 14026940557)) (node (lf 6863008549520194945170) (lf 126456320278586) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1531270608053633044) (lf 828753600967917590) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 17249018081)) (node (node (lf 8043618172539877081226) (lf 1144016568389681180) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 846779546229620890) (lf 1144034160575987798) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123710025195679) (lf 8560145022098342395936) (lf 123710025195679) (lf 123710025195679)) (lf 3473717)) (node (node (lf 10773132750418740527108) (lf 7822338316140471222316) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5033730115) (lf 7674539165976971395084) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118798886) (lf 8560226095687728234544) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3514795))) (node (node (node (lf 1138699) (lf 1144013269854748683) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 9150539923744552026166) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 6493992585651732906004) (lf 1695823) (lf 1695823)) (lf 8523800679)) (node (node (lf 10403111059) (lf 1117015860944044043) (lf 10403111059) (lf 10403111059)) (node (lf 9002839869819446395028) (lf 119859653066816) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856248573974) (lf 1071957876451164182) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3326221)) (node (node (lf 2080595991) (lf 116554004594716) (lf 2080595991) (lf 2080595991)) (node (lf 96114251527134608588390430) (lf 126458870415456) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101321437) (lf 7453250307880231714852) (lf 15101321437) (lf 15101321437)) (lf 3375425)) (node (node (lf 1368103) (lf 139649520484396) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 7674584201973245181964) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755045) (lf 1071965575314260038) (lf 66527500755045) (lf 66527500755045)) (lf 3482023))) (node (node (node (lf 112711552835717) (lf 102260353220619) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226795) (lf 126456051843126) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 8781442893991406600212) (lf 14966972619) (lf 14966972619)) (lf 25233924214)) (node (node (lf 116560313360530) (lf 918828887084204060) (lf 116560313360530) (lf 116560313360530)) (node (lf 9076653869361651925142) (lf 139646433149000) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610379350219) (lf 8560009910810986151962) (lf 122610379350219) (lf 122610379350219)) (lf 3277083)) (node (node (lf 8191210140627843104918) (lf 1035951066443415580) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200551833775) (lf 5903624713299868942348) (lf 140200551833775) (lf 140200551833775)) (node (lf 15369789603) (lf 855785095410728998) (lf 15369789603) (lf 15369789603)) (lf 3490121)) (node (node (lf 15637733541) (lf 8486367063997741006900) (lf 15637733541) (lf 15637733541)) (node (lf 1026937276964839556) (lf 7674638245168773726220) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15973761194) (lf 8191291221909447508030) (lf 15973761194) (lf 15973761194)) (lf 3359103)))) (node (node (node (node (lf 1204363) (lf 136347495137291) (lf 1204363) (lf 1204363)) (node (lf 10994466657705893576714) (lf 9372062981116543303732) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1663051) (lf 8560226075896518934540) (lf 1663051) (lf 1663051)) (lf 1144045712428351662)) (node (node (lf 1695919) (lf 1026932871938015243) (lf 1695919) (lf 1695919)) (node (lf 3959857203) (lf 9150503897146556252218) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 5903651740395191353366) (lf 5839167571) (lf 5839167571)) (lf 140204310388959)) (node (node (lf 50031738724379) (lf 954863182198259740) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414162721943142426) (lf 981901273039814740) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690034719) (lf 828759099197227040) (lf 53332690034719) (lf 53332690034719)) (lf 3195179)) (node (node (lf 2886000675) (lf 7084387488397454164012) (lf 2886000675) (lf 2886000675)) (node (lf 141300197744801) (lf 7674521151578461880332) (lf 141300197744801) (lf 141300197744801)) (node (lf 1099005867797004452) (lf 891813893100847152) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3490135))) (node (node (node (lf 1613957) (lf 864790088797028363) (lf 1613957) (lf 1613957)) (node (lf 3020201997) (lf 105565330604086) (lf 3020201997) (lf 3020201997)) (node (lf 42336231399437) (lf 7453178241490100633620) (lf 42336231399437) (lf 42336231399437)) (lf 1859763)) (node (node (lf 11879587985) (lf 136347495612427) (lf 11879587985) (lf 11879587985)) (node (lf 169328347856916) (lf 9372062984415078187066) (lf 169328347856916) (lf 169328347856916)) (node (lf 14295916741) (lf 7453250300183650320406) (lf 14295916741) (lf 14295916741)) (lf 3162371)) (node (node (lf 18143888187405) (lf 105558888153116) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107373) (lf 15435874390) (lf 12685107373) (lf 12685107373)) (node (lf 140202699612319) (lf 7453376406470775062560) (lf 140202699612319) (lf 140202699612319)) (lf 3408183)) (node (node (lf 12148056227) (lf 9150503889449974857772) (lf 12148056227) (lf 12148056227)) (node (lf 13624713411) (lf 6125039685380314759180) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777095) (lf 936853188446388286) (lf 131407277777095) (lf 131407277777095)) (lf 3359079))) (node (node (node (lf 614411) (lf 954863182198259723) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 12214517814) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 8781388850795878055956) (lf 7449747535) (lf 7449747535)) (lf 7986798647)) (node (node (lf 14161240211) (lf 15301959780) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 9371954901322555981888) (lf 34638307581975) (lf 34638307581975)) (node (lf 16644833492) (lf 8560172038198548529174) (lf 16644833492) (lf 16644833492)) (lf 3260687)) (node (node (lf 6375596055) (lf 14227767324) (lf 6375596055) (lf 6375596055)) (node (lf 106115691405471) (lf 126459138850916) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101321377) (lf 936849888569327652) (lf 15101321377) (lf 15101321377)) (lf 3522881)) (node (node (lf 10847144912192639614982) (lf 8486322028001467220020) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115943860034904068) (lf 828753600296828940) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1621361843598311524) (lf 1071971072872398928) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3506547))) (node (node (node (lf 139271) (lf 12483387450) (lf 139271) (lf 139271)) (node (lf 16040583343) (lf 139650191573046) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 936849887495585812) (lf 16040845519) (lf 16040845519)) (lf 17249018089)) (node (node (lf 3691175955) (lf 1008900880973791260) (lf 3691175955) (lf 3691175955)) (node (lf 106115288719541) (lf 15301640264) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610245001371) (lf 7305658335394219212826) (lf 122610245001371) (lf 122610245001371)) (lf 3440925)) (node (node (lf 6509830173) (lf 1144039658134208540) (lf 6509830173) (lf 6509830173)) (node (lf 9371810785588751548574) (lf 6493920523659648335884) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1859779) (lf 936849888703545382) (lf 1859779) (lf 1859779)) (lf 3391821)) (node (node (lf 1515687) (lf 12080185396) (lf 1515687) (lf 1515687)) (node (lf 98531217785703672605851654) (lf 882806691430170636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 827469) (lf 8560226106682844512324) (lf 827469) (lf 827469)) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p27889 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d543d747898eaa1e223d6c7ad0fa51f1e3d687c68f571f443d547098fa21c223b2c7f30ec91c363f9870c8c5b1f7c31646bf8fb218b200ac6bf00293d7e18b815904c60d52764c04f1d913be60b38ef89cd701947354e658c8a3992122c065048910de033843680fb018403e459f8c8e167a16bc64b05ad0b6632582d8845f019411741a980ca06a203dc06100f501e603080788b4b191c2d245a18c8e16822d1c6470b45132e32484ca85ab192c16a42db8c960b6a169c64b05a51a1632286849c37018c70d413180c604c2097c063025d04d603181349c8b192c7224e41878a39027aec03f1c753d6e359868c8e3b1c7410f4f598afe00a27abc0cf021904260b281088e4f0974055838905091c7e393871e9eab05940848f53803238ea7a8c0a7009e066c11c8e5703b53d3e01c80b100a9101e01284069e9b05a42af81909e9715a40c94f49818212627a3c1691c9615227a2c55f03251d463d68750875f1a1c34583a8874f0ebc34483a68efb1d543be4f4382ca028277acef504413b0e01f8e2c81173b0c0454f418472029c76341dd809e077236fc6df01153cfe0618f3d88e2028248dc91b06a224b279dc28f01413ce602e86e69e6f1bcc3b446db81161dec36d4f3587761092396c72d01153b261308ec89e671da43bdc7f30ef53cc6032826d01413cbe05f81909e5b0bbc1c24f2b84de0282794c15900b60334793c2df0dcd1c5e38b808a8dc71b8c0454f258d220d6236cc6d901153b0e76182889d973b2c0ee47db8fea1f6c3164ecf87120a22396c72d03c11b0600a808b1d9e1b02791c17302151d9e3f087668ee31d543b84ee19dc2022a790c6db01153c7e7898390843b0c5c10e4f1d8946146c2774f1b84e20e0278cc05d04393c5e1a7838a8e931fd43a44f158f121d5436b47238e461eb436a4f138fce1d6a75fc4a11d7d1b1e36387929e23126c2a94f0f8c9e19d2786c7fb0f471fd43d147e78fd21f9a370c6e101153c2e3cf87b70ffd1e363fa878c9d37044c15f4e55853e0afa38ec71d1caa0a123a3ce9b0e8d3c2675682bc9e0f196429186969e0b0a7c15e4f038e761d843f78e189e031cec3b087ef0ced3bfe151835306351fde3fc87f71d613bf623980a09df711fc2a34edd81623b72760c08f012a3b0277cc39b1def02e40c74eef853e3bba77ac08b1d9e1c7a779c7f10e393bc60cf85b303c51c563f087148dcf013404586e702093bbe15e8e8706353bb63fc87469dd73ab433a4ee98e3e1c9c1434ee7807638ea757ceaf0ce91b3e3f986ce9d8b3b141434edb80ba013c0cf8edb043e1c4c772c7f30e3d1cb639687149dc7013c76d4ee18db21fc43664edf814e08e41434edd80c200e403c46dd8dba022a3b5c7e10ed53b6e0cf81dc9db30eec26784029daf01b41428ed58d9e1c9e3f987269da7019c23680a08dcf1b9c396c7e10db91b0e361872c9da3018476046f78fa21bda379c7f30de53b3e3f986da9d9b0e741c047179d9a1b82099c06302651ba637487d10e2d3b360ed87198d861c62765c71901161b0c370413780c604da764c19f03b504de06b81369d8f0a14762c08b1d871c943f886d89d83010403c4e23811e02441c24e219c4219ca3a2c063026d0dfe3278e2286fb0dfc04d837c8d931b243a24e879d0e1d1a75fc4b51d7b1e4c33b86c78d8e1fb275dc64f1d621b2e36587f69d7305fc2a94eb7863618ac2774eb5823e0512759c793053e1b1c39c82be9d63193c34b4e779cee1d1a757c2bf1d5b1f94399c7f50e653a963258ea48d8b1f9c362875b07151e5e3cb86cb8d961f8c33b4eab85020e2a754c49f09693a9e32e83fb09a13a9615282d49d47038c15f4ea18c560afa74fc64f0ced3a760c285529d371b2c3ab4e998aa6127c3d98e978f1e12d274ac7b50d8e1d741c64e938cb61a5a748c18707193a3e3ab873d8ff21cf2746c78d0fea1ec2745c18507191cd639a838d0d8a1d6a744c7f71d0f1fe43984e85853a0afa741c50f0d193a0608182e28fbb1f743164e7f8dfe1e3e3f4878e8f431e843fc86fa9cfb198c35446ef8d8e1bba73dc78b1cf31fe43d04e778ff21f8a73ac6c50e820b8a739c7f90f2d39c637f8e6f8fd21cd2736c6610206134a735c277045d39a628a83e7089d399e287842f089d126e3f387e90f65124e249809309351676323859c9ccb1ac43424e638cb60d441704e61893e12ca72fc019004a0fc20d2c1a503460cda122c1a3048a08ba72ec361066538c61e28e309cb7033c0794e59962a2c6c2eb8b189caf0a1c388c7111cab1fc43924e53867e0cda728c47b02e6150a727c6b51c9b0d0c3464e4b812602740c84e498eda391e3e886e89c8b0cf415382d29c87026401441a7834a069c3214e4188ea101271fc68309c912be06a84ae9c7b144c2284e3b8172015271cc0cf01e9065e28984548327065c04781929c6f11c424c4e358cc619a42f54e3384e6187a718c06708ea10da715c067077e38aa2a2c3bd080d15062a2809d0a8138be23784069c5b02f402a4e2b889211b421b4e2988de10120d4c1a9045d1eee3fa87ba9c4f18cc712c5130d19388e33a86951c431f8c70fc7f90fed387632986769c37037c0984e198caa19da70bc4a7095200a270ac6771c27189415e4e1185460d2c18c4e0f835209d40f74e0d8a36382e25184ec9c13120c20bc3fb082d) (q (ReplayFast.packedGroup 6 0x114a780cf01057d41fe1a1907ea12f07241275095853a039c15f4f0381ce3c0c15f5093988a04ec5bc509186a60dfa847c7e50e663c12846c06700c614d4283508b894212d283ec06700c6143483e50898cc23a02843c4a101d6421625a9083857e420639d8794a0ff01840328250a0fb1294284507b8d6a1aaa625c5bb0c852ebe1a281c504a5189e3138bae978b195483d46278c4e312c09e8bc49ceb39d43fe4baf975e33ba83cd07905c541ee171867720f31b243f7500d8c96403283bc49908a141d630285f8a0e704fc09c8bb6a0e31f143fe502f868640ba61cc68b07612ebe61c813f175d189e09c813b17051886310862709a108fe399823f058541be0d581ad0c8541b63d187b10aa53cce23083bb08063ccc212506b8abe152200ac04f03360052834c465077616cc201506780be118c36c506582ce0282831c0bf20c305a4050505f88fa102a82ec1a3045d416e0b38271073a0dea82cc5dd1605415e2ed85d715fd1fde3fb87e2a0ab41240508063066d414e21e843b170941467f58e1899cb338c67285ab1971413e12d825f18cd3c661198f18a09b13a4210504b8d6e1a327bbc02f1eed412603282770141411e06e8744a08b012c01450438d661a9a820c57b0cda190a38fc295068601d4128428584b20a1438f8f18843f09640ce8233043d40fe23485a907fd3dde21e82391eee01c2088c16b01ae044281ec47b08150f1623a83c4a07705b4196827706f540e6737875aa06f0d6c1568330a06b11fc71950338aa640c63da87fea05f0a441d8502d838a0b4a815c5110d1940a63278ebe81f7034409740f781f6006407b5027893e052473f84b4a04b09dc1c143f784f209121e2c3c508190fbe1f7801d07ed408e022844d20430efc1f8501f8a3a154a80ec2a7066d406e29384f4a0331e342595017894a132a80ac34f0639404e1f384caa023148c2a9500f853a0d44171500d86821a32805c2a505ad40261f385a2a00f1d2c7378e54a00b089c72950038a321412800c5730be93ffe287842f0a053ff63c685231ff71ec42a84ff98aee00a27fbc51d09e13a5e02d805f1fa6128474b87a49feb09dc1c047858eca1e127f9c4a50a053fc631c85029fdf191c3464fed867e1a327f5cf1307191f9e3f38e189fd303b40a44fe79dda1bea7f2c2270bed3f8e2b9859e9fc3089c1984fdf853e0c7a7eec29107513f6e02d80591fb306140a34fd781d212d27eac7e70ced3f4e25084f29fa3013c3b7876b0e321b7400681dc9f9f018405980a09f9b143c2844fcb877a10127e4c04500f53f1e0b480c11e79392602684cf0fa239240824fc58af217d21aac25d07121b843a88354807300e403d410981ae04227e1c0630a7202827e0c16b01ae04ba27ec4fd1c353efe2d4860a9f7b04bc09980df0a053eee1198ed88e2f016c027826702b21c5a7dcc17102153da62388f689eb316047ac45c588e215222e0c5c10b8a190a390c19f04c20c5c11087210e2a0b7c7644fb79dc60c5c7dacfaf0e253ece09d8ef0853309c414c4fb18cd61a9a1e4c3c9078e190a77ac05d04c60c5c77a4faf9dca08827d6c03b00a90e961d283a30d193eae25084ec9f5318dc3424fa7854a0b4a7d2c3bd1c513e8e13982989f43185c3534f9f8ae616727cec09b031d3e6e0ba837a9f3314543464121862e0564090435f86be02827cbc27102ea3cfa7cac0bb00a93e4e07a80fb01a60b4a7c8c61f1f1f15e42fd4f8d8eaa1c6a7c5c02508093e2676583f49efb11fc7be4f8788f610327c2c5730bf53e0e2bc85ce9f03033c0854f7f877a11ec2024f7d8d4a3daa778c2371de13dee14f83189ef311040374f778daa1b0c1434c15982a16b460e4f75857a1ccc3ac838a9ee71d343d384ec9ee3009c1f94f6f8c8a1a3272bc25b0b56395c0ee4f6d899e04127b5c27f0c3d3da62ad84989e6b3cd41bd4f678bf615cc2c081d49ecb0c541bd4f6382e2043a2a2c47d0a893d8635f87309e8300f402a4f3584fe1a9a794c6d90f06122a76bc09f06f51f8612c8ed68f3f1a9413f83828e3b1e7c3164005846a096402e87e1000a1c72778c02f033a01b4391821e9db70174119819d0e393b6612c819d1daf3ba410f4ecf8ebe0e32765c3c30782190a3fcc27f0d3a0e0a3fac167031d1fce39e87308fe3096c3f4c0a7005e08e43f042fb816e01e2179c2f30c760bea38ec2590e391f8602c8ed68fbf01647a047dd809e3b2a396c04f0e59087602e821c8fb3097476747d780be3cd23eac2671e511f4e0288ef08fa3118c76c47cb84c23b6a090c05b0241076e02781da80e30164038421f80ba087a091c05b0245049602d812487ff01441ff406d80b201b2211c05f08450ff602883fc88070144201440180a210020efc04f03bd078e02781e283c3013c0f04105809a0412210c05f084101be02c806e84430174110442580be10923e2c7e90fb91e6e3f4879a8ee71fa43b947418fd21d023bfc7f50efd1bf63fa86fc8f6f1f843e2470f8fc21c3a36cc7f10db100563f880148ef31fc43e547618fe21de23afc7610ebd1d3e3b0874e8e771d8439d47038ec21c0a378c7610de11ed63db87b48f4f1edc3d3479f8f6e1e7a3c9c7b70f251dde3db87768e031edc38047c18fae1f023c0c7d70f011dd63eb87748d7f1fe435f47bf8ff21efa3aac7550fa91f263aa87c88f5f) (ReplayFast.packedGroup 6 0x4612813c0ed204d46b61a191aca36b46d433b4ead9d5a19e28f6c5dd13fd2f160818bc4a30f019c01480f3230d47ae0bf8940a3d302741c1449b8aa6126c33951dd82fa47728f3c30505e547961a18f6ea3c7034407951e1869641428efc6b1232547761a89050a3b705b41c04ffb8f463fea825c64520953c7e78f8676a3b3196c1a88694a3a70dc48e951d78d6643128eac6b50d4d474e33586ae9cef0d3c7878e771ef5474672a8ead1e1d473e33485d2a39b0a6c17a4f61853a3d8474251cb85ee47260b580d70261471e33b91c58fca470e399878d2255470631584b4a37f3c2433c51bd8e6a3a128ddc5e50b39466e2f4919aa253178c89451b9842209528dbcda31a3e153c6d251b58ba21f9273dc4a11fa639ec25951b387223c4c33a4ebf81d23afa8d8c49b0cf13a1e7ef8e871e0946be1a78aa6a35b0a4412a514781da06148a38ea8a35703f426951a98bca167a889d1131c31469e0c29050a34b0fac8d1c1d30b4546860b180a0a33f39bc742519d8e9238428cdc1c90b4946660e4859ea32f448c25d5195830a05128c9c6630d5546460c28ae8a31f0a4c12a513782f20d241d6512b9d4212d24f1c64f0caa278a77ac1591de9436e0559136851302bc1444e4982be39227dfc4691f7d3f0e0b78fc2800b029c00250bb805e44aa835c15b21b5416628790baa037175c82c4f7981523de23ecc16920d5098e251901a843b098c10e47d781561f623e9c4610fad099613287d28fa301443e8454782de151a89fc16f227d455605a9154a26700b489950998a2642628c6c16502153cb60b88f2ca3170d44749479f82ea1e7a8c4c0b700f5397619d8e5ca2e71ad48b95171854e45c2122c277048913f60b784fc9cfb1ac473e41a984ea06a28c3c3bf099521ee43d918580b601747ef518388fe09e405051819ce20afa8bfc63b06611b1e3638e1ca2fb39e427951778bd245da8bdc2ad05e945e62f38100a2ef0c44080517586c21aa28b9c36721b945c619e8330a2df18fc2e7516d8c820be28b5c2330e4d43560cf90d4a2d31acc3554b698cba194c32c8b68a2cf19b420450578cda15c42e44afd9602415c57e51658336099c0ed4039816200e28b1d16311ed33fe027805119fd458e48083d711f145862528504a2bf05bc07d515d8c863b2c710c57d00511a4e3278e210d25456e1c2838306760cda1edc5bf21c900de01b84150b1e0f6a7d8c3811f620dea2a3c47709fe151a8acc57f085a17d28abc227049945561219153808a01e28a8c03f00a9453e00e8404a223175c88850e78b66439a89bc13f226d4536368870f0371452e28a84caa293128425951478f1a1ec42aa513ba2761fb280cc4a120311b2e3658692a28b1b1433c51438ab645062738542a26b084c89a513f89fe04c2122c323048944f632390c0a2771ed42aa51398776108a89bc23900d944d6102859ea25b143c22847978ca61e5c26845638ac644b2899c13f014a01ba898c63d099544be2d6825b01563f44201800f002643ba896c5670d1944ae11c8070a25315c42ce512785ba1cb2892c4c50d19448e3ca873b058544860c28554a23f067c3ee4ee384c23b8a88ec3930d191fde3fb8f0ea23708e476251198caa445e7758e84a22b15cc2d151138fca1ccc74251118ce61afc3f1510f8ae2167a886c7770fd9442e3bd87128ba31ccc16145cd8ba218dc2e65109a21233cc09e8bc8a21304fc09c8bb2a20f1b1c73051058c56189426850138a2a404a881c64f0d25440621785f4a1ff066c87750fd8e660af284ed09d0cf1399639a8e548203198c73240ff820203fc3604f758cce0c1c8574e07853a3dd2702c34905f936460f186e90209363e263868c9b1b380c6c78d8d0b523642701ce071c0616ac7024e078b5a16cc70350fb86a23a4c1c590f98ebe200287bc733057d43d61b0833b075943ce2b885cea1e303ac75450ef84b61f72876ce8f071943ae19f8332a1d3066c873c26903b9439623e840ca1c7184c2bc85c89e5b09ec79650e1889a437e1df8436a1bb19ac35450db89d20492792c16104d63c92066c157019a041286cc04d02be1b8286bc0b300f10f361e68642a1ab09840f150d39fd619e2868c78f0eb5433e58c8f738c06274a326c18d092215aa311c6b30ca2194c3268b3f0c462cd429a90d08c4719443298b3f0caa297c867834906e22a9c86985190d4a15e431286231ee5434e359864d21a318443534f739f8a17dc20f821b1ee60c62865d0cb0e99433e329864d0ca22cfc81bc6b314071844354495b867640da488c91101ce03ac4ad4911922203a450150cd8216007c05050cb8f4e13ba864c4ef0f431e840a350c786761a32862c6690d4d430e3288672a1831aec72650858c461894842507b8cd60d9c83d50bf82ce412285ec311215d0fde2b98f8507ee17d285dc42f08a540862cf859d0096408285cc567032d42de15580ef05b142d61a8838ca167011403e4f8f80ce01947c750b18cca42be35c8684a15b071416d50ab9b32302411a8da6a153019c0308e3ca14f023400b8054a14b03a475450a386820b4a850c23917d53dbe35c8f6ea0ef0264046806700c241da67ccbad046e33e284cc06700ca3e140308021002e4262316c62d0f2612ca84fc06700ca3e1261bcc49186e04ec5c0508d8a16423284ec7e521371ccc72a509987ea))) (q (q (ReplayFast.packedGroup 6 0x39529a2c1c504a940b61a2902c8c3b19a430e86a8a68703b472a5341868a1a3299fc04907e14cf629d856a8183030477e533b9d6a4ce67388e54a66f1aa413c9265066a03740985335831a4cb27f5cfeb0ce94cce14f8f0181ce3c02815c6b320554cc625080e9096a39fc75a532f8752418e1399062a65b0dac1b480a0a65714d42b55269867649a281cd03925f94ca628e8e92a64f17dc0d485d2a64b01840338452a647018c0338508a6430bdc0f982fca63f18e431d80e0a63b0f9c2ce531b8cda07ac92d53198aea0f942ce53178eaa142298ac5a50b3e15d41f853138c7e18dc17b4b6983ca06ba2e3c5c70c852bb60ba8380957f2afc5764b4396d22d0a820c2a520810bb61768642a6230f9c22a530f8902105a850c3e5094e132a7bdc2331ef5364e0318065066d35566c990a11aa91d560338754a61b05d4199498f86a20d3c4c7530b8c72496a984c26d04e617da983c26d045d4c160b5810aa607012c2ce4f7980623de2980c2a705a91d561df80288ea7027c117460d8c1a1d543a943cb879610da0d0c4cb0c7219042548e1703424bfe17c8fb905e91cd639a82bca58f023c9635281a5021422807c65b201d2afe55f834b15014bf61a7838c8fe748443f9900ea0f3193c83c8e9ea5d319b4979864294834ba45204a21869e288297dc2f925f3036c32152f78122023c1c052f585520aac01452f3855e0ac401446cb8c9e1b2a549c27d03dd2906549835314814bc62418554a5df146434952ed8c820bd2512c34f06a22892975c34f06312a1e3378642946b2a1c1a98a34a5d30d441a78a30a5cf2c1c2418b1ca5cb1d043fe52e38cce4b82069c0d301aa190a74cc0eb1d314b8615882f4a5bf0a7c14e8a289deb067c77a4b438ca22d0a96eca01090627fa96dc6a10c850d7e1ae835e95832b040818a32a5b3193c3298b46a5af193c32a8a7ea5ab175c50c52d38122023c1c152d1877a1022967cf4104314b362ec8b6489a7196426952cba4f619ca806c6bb20194b2613883829e2b0d441c5448b9e2a122a767cecf23b11e763e0879ca493128c92452c78126152a4e0c4a113814b1620f84f2a58712842518b24a4cb0dcc9328330a583124424780a09c43129c92d4e058af63882269ce731c3e128c29384d30d2e03f470252bf87c2132a95ec6590206462c785cf0b09a54aee0df81cb00514ae63b086cca49319849245081a10212e2948d2910e614926081924887af0f5c1ea8af0a56f128c924d24909dd1e6615f879909a54ad614e80eb057d40ce8198696a1630c44858506d8a36061c8368e0ca56714742918b34a563462c7449210a55f0c441d552ad87aa4522955c2791cf94aa67489039a0720afa953c7330dd94a963588e7d08fe464a924d24909a54a8e2ea830f02014a8628d8552a497128c28d924b1e39420e0759082a53f03ac8cb529d81d648aa94dc0930a911b6e36d8422a533027c13c86b50a861ab294bc0db02194a5633486a8a527492470652919cf213ba7fecffd1cc14a3e1a491de9cdb128c28d8e6ca40b0a6c9025025866e4094199528d8bd242f290cc0eb24314a2e24085190aa14a26075908aa50f14643554791830e0e423c0c7810f213af632a8ebd22914a1600d802707e1294e32a865114a54a0e2d990eea50311dc2a4527fa4d60cc293ec4050b9949ee32786550ca229ea93cc10b05e549de2bb81c10b453fee78e851b1ff549d623b8479242949ce179866e840b0eac10283aca4e30ccc19a806524d549be0318065066949b60498542a4d70acc15a8028a3ff47fc930526986c20eaa933c453016e1262932c2790d51498e19885ef0c85498635a83610d55497e10485a29d4712743158ea2a4bb149c88151bb8ae246ea92dc5cf0b96496623e84049d473a8c26552578bce1a12858c5e72161495615683710665494e1568371066149463ac8390a49f08ec908524d8a463ae23ccc7330f31492e3d2879b1cd949263cd87a4a42b1ac490a4ead9d5a0b0a923c17f0289491613487dca3f30d4478351bd81ce05f48de49ad855a47e4068833693570fa422a49a9935a26ac70689a8a487120c2a851b3830a46ca920c63f0661460614e80e72302052291fc5770382167a91ec0ab21fd48ee336915ca4731434252804b246f011c26552358c8a0ab433386429383128c4e046c58d8a19d2919c2ad0671381e1a88e06a4631a2c22a4e7b87ae39ea905c1eb241548be07591c6a3f30ab419b91f9026148b62678b8ca457420c25d52298f8e1dba913c667060e0bd23dfc7bf0fc53d862b7865f1ec1489614e865f0d7d277e32889de9ff316942cf83eb1ff13aae1a48eaaa447484411d838aa443079c179521f8cda0be290ec5010c85486e0da91f3a3e63862160ce6f0f1e47041605219a10643c290bc3090d09485633186a6a427010c03e5211853a0af21e6c3cb07993dbe19d8f6ea41f04647ec520d86760ab41ad8332a41719b48bd520981da471a903c04300f5430e2eb90c2a38f42148e351bd86a246f21c7c7030ebe061419f8e53066204641a48fd9071e01a41408250a40b06c415e520380720952900c4ad025a14128ffc63b1cb947f61b8866b0d553a8675084b89d33148c74c4ecf9d9e20028fdc1c9049945fe8bf86aaa3f30ab41b78330a3ef394c8fac33102da04c28f9c29d1e1147c67f491ef9fce) (ReplayFast.packedGroup 6 0x2ede56891af168d2ec65d8813d02722f1a5d8cbb1027e33c25d1cba3170d2e865d08b7a97573e0c30f4ba9987604ec6264ba3989e04ec61e4ba1986204ec6234b9f978604e45d64b9d827a33b25cccc53171e04ec621472b827e04f467b4709805e08e48a690ba83130624384872a972b008c7354b93804603ca010c02107e51fc606980f28e5f41bc117470782da0cb47de4003814a000a382c47721bd16561dd84e90849123664e84cf19250c6e273813085df41bc735428982a6328a0ccc08f013a125a090c019024105ee151831a811705bc097408582e6043a025c04b00520f949c9400382f21aec2888649007e454404780bd017615ac25f8003260a4ea408583050562008c01283b1074e0d041a1836705e20bbc96392fb0a12021410c8595085e0fca043c05d00b62ea2042c5992725000e0bc86bb0a22454405e80b1099215ac7bf80bb070e15340cc81ff042e082c00185cd0e0a0214043808b02a2331c6628cc3196a16b42098b02811701640458c7318ae31d46308c7108b6066c2d69244811704fc0898189198e330c6558cb50e0e16b438a90e8810f33240898c76810b0214045804f04b6021c144817b19290a2609f81130fe232ca0bdcc9b18be116c3ef4087809e0164043825b009e05ec09f81130fe232ba0bdcc5d1922117c3ef408b811605ec6328113197105ee02c8051010f11a4043408b997a044c633408784be022a042c5cd010e05445ca808505121cbc5c9878902f612342098cba972717346148ce5027e2602042c151010a32c45c98c2a972b05440428cb3185a2e4e09f87e882f716cc0bd89808e0b17343828b9504b62e645c98151173e2e8c5d084130b662c0a5cacb7b02262e525c9cb9308b611a46104b99973a044c5c34b9397262e3c0898ba0972716b447293a321fe104c5eb470597322fd45fb8bfb17f22f740a8845b082616a413493a2800705e435d851122a202f40cc80b10ad602ec0478649000644743824285833a08cc142472196fe2de476d8b7c8e0b00fc1058217075a0cec7f18133025e13fc8968121804a0fca001c1790d7614448a880bd007e06642b5820b042e0c2c18284c9097e02ec05883870a9a1924863868d0e420e4c8278fe30d3e32841f984391c7a17c45c98bab029e04ec0c487050de61b3c03793b1000631540908c5a975730d46198edb185d2e4e09f91330da61c240c4811302a6053c651472182f21aec2889151017a00fc0cc81ff0ad63dfc105821706160c1405884c9097e02ec1c38649218e1a341c9904f0d3e32847f183f31c7a17c4308872124762edc67f8b9317562ecc5d28ba902a2116c763523b8272044c5ce8ba1275a2e52390cb8316e62dd45bd872116f9328601380251941413e0498091258e187c28491a9086a4d841f94199a2a202c4264819927662e6a650c2b71d95066601f9151017a02c405d86bb02f214442b584bf09924ed41d8833b074e023c048808d0c924edc1df81990d4a0e1497980e124763df20ccc51122a202f405880bb02f21aec25f84c9007e15ac7bf93b5276e01641d8833b06860d041d393b91cd606a40cc904f198232846678cd719a232dc0a7845b2505413e02c8151022631bc63f8c7d190a318c827845b0b661f729dcc5110bee18fc2c080e1230d4ede0bc86bb07620cec1a183a70ad6024428492c70d4a06b60d685f8a76b05e435d83b106760d0c0478091026604bc27f8023004a44b41178f8507e54ece0898b809d8f017412c82331d8d4ec609d802f00dd4ebe224849692ef25dc0c38942a75b16b44c04195817205940ca530581ae4c1272dc03b1cb503e601d80f8a75702e40ca53a9821e043404793a7803201529d2c5ab21d21c6c3e485e0a7473f441ff800f801e4e8600987dc927f061c0bf893e8aa311ac22f85508c1f11ac307539f809a013c172539d8a1614d4282539b81d643da9ccce711d691b1e3638e60a72f16348f95395836247ca244c45909114e4e02581d49f530c3c0e6939105a61a247d4859ea72318fc2cf538f867a0b629c6c0e9097541c68388696a71711dc21b50418c9641029c4c51508a94e1e24c842908a54e161b283a6a6fb0d049be53838522455a8d4c57323514e0621a8502a6ff0bfc752537d85fe3e9a9bdc04b0ea94a3e28c928f0719441e8838e9e8fe7196c3f953798b6616ac6ea4e758cb639d47495377815e1222766c1671d994dd621d80369e7b02f40ba8f3ca6e711841dd83fc819303240a78122835b08bc0d685f4873f0e7c1cb868c9edb057c7b653718ae617da9b7d3650eb145862869160a50f0d249434f119e2238729b6c5ed0c8532a63418ca8a6d715e47f253698cb239d47834dc59b8a16cc6dd53678ce2138a9b2c74926b54d8e33884dea6c310bc7e64f1d823e3c729afc0ed1d094d7614e8f00a6b70a7c18d535981da12ea9abc63f0c6e0be235fc29f0d7d4d56286868ca6a70a8c1a582e0a6a3192432184c105b13f8619f8fe0a69f089c8b8534da262168a86dcfe5044e4902016c02d21b50a2612f8288a4d31ad49345157867e455a85dc0a72175464e3589192a6030cf498040ff809a03fa774c25b1dd10d560a98354a4a308f411f9250851b0a5414680a0a6571acc285932aa10743c414f9082a697012472f80f48af715ec202534982fa4cc28c9c6630d4e09fc8c9534781ce)) (q (ReplayFast.packedGroup 6 0x17845c68f5d170a078c5bd8a75171e237c05c85ad08220ed423383ff0ede1dac38c87871dc62df413c800d16e605947a180c108f22e2c5c48f8d16fe02bc244400d96f629d45c785ad1eba2e1420883b50bc22e3423383ff0ede1c647718b7d0eda391c0f1801105be2e045c1820b0422059c5bc800d16fd00460ef80111ed9078e7ae8b91170a29d45c78b7b0b5633145bc90ff03c643a420a871b17161f242b493670bbd078e5bc90ff2749042671d801d24b1003613c8065017230845c581090141002e0ae804d05be002c36e86e70e2a00440f1400b801600346c846e9815e095c13d827716f62df43e68b791dc61c445ce40cd83c61ba40664c3781b24be255acb89078a2e1a3e3c1750d4a17c487e854a8f0b1f345bc47838b4e187a3bcc0bb01411da676590448bc33d745c2855f02d24eac3b48b87017238dc5c58f4116f2178436c4769a07a42c4271471788261b6653a8b8e8213066c12d845b00a202bc049847f08f22e345c4805f02122ddc0aa854f0db21e0c38b840f22a22e1238bc45b090e4544829410980be116c0288c4b0e2e1dbc3b587190dba076c0af815b05ba2dcc0848b748e2f0eec38b83ff0b5a2e3a392c4670ef22e3238bc3bb08c24dcc1ff8717172216cc1018b7a8e2f1c943b48b7302ca1c5a3b4c0b9099e3d345c647178172042c982810f219a00645ba82dd04e609fc13c827d1c5a2dfc5c18b7d16f62e2c057819f0e2d1c9604e847f171a133c5b98f53021517861da8c4b08b6237c3928f8d0b1e2dfc0578ab50b5a2dec13e85e107fa1da423c8b8909121e149ba476981723d0c0508b7302d248b22f0c58f076a1da43b2937517121dbc3e38c4b0e4a3e3423c8b7f0bc216a45c885ad16f609f43b588df08b601440578c37017202840a681670dba09745c14ab5956a0ffa392cf5d170a0ed45c8872516fe081c55f4fbf96fe3e361088b809e7b16b40ee4c4b881e3d745c24c3780be2e2402e8b7d0e4a17c45c84b9d84660a1a174c2e917012afe2d48b8521fe104481f8ab5a45217823eec04f0dc61f743be801308492a3602e911e8ef3118422d8b891716019c79e460b8b56096c305800d0ef1182e12d804f0dc21eb430547cd84162e023dbce4117111de63058f8d03b91c9612f85a908b61c943e6860a8e4b097c0578725050e16a420987b70c021782392c25f0e4a1de47df4a8ba1ce2e1a53ac217170128f62d983b508d2100a393d00726b50626393838902a606222dec5bd189528b61698ea5008e03d2515c8f90c0224424cfcb9d186d263e4c7899f0c02269a4d9ca3d15720d2c53d49a794ea2b8c1a58ab4933f18044cec99d14760d4c546499d86a20d3c5154991947a0d441a78a2c931f263c4c8899f06a626ca4c7c98f133a0d2c4d34a4194822afa4dfca3906a62a2a4aec33f12b926262ff89be91f3262447c80eb11e1262607380e9131132368298c8c992f44fc64b843f171544fe220843b1711122621d84889ca705b4070495d9ca605b4198491392ba03ac489491981d603a448c51318362455a514c34f06a228a2567c0dd025d2aae05e8fac94430d445104aa594b22a941a58ace94c72aac531834b15a544760c28eb4a21307348d4433980ce0194031833506721a2c32085089faf12847eb4baf80c201945d750938a2a0f9c992503998fe31646378c6b015e0a125e3cbc72315364e033806108a1315e11b823518ad33a619d8d92988b0a7c81c4c2fa12630ba5decbbd19d204f46224bbf827a2efa5d1d1091745237e84f88dea20718ec8b750ff96f2163c5c250fd8a92142c28450639f1e025c04c861f00ce01942fc504f8df21df4212501d80ce01942fd4feb89920fd27d3c66d1f4d3dc603280631ee13f761a18fdc9f4f07ac2e7863f05e93dc619d83349e6f0194031833d20391f463e88f3720d5172633485790b91237e7c788de91cf15e432148df91ce22642ec88de9e5f009c01282b69e1714541f39131201132a66548ca4811700942558fcd0116140a775c33f048609c419b816d01413b1e014812d24e1109e21385330a0533fe2b98025044e0ad47f28f851ca611e4096843699ef0fb48d1407b844e0cfc8ab8253016a01ea678c57703864022664c1c92011331e1a281c50499331605c8f409987191432484e0997b4b5450b4cbb8f7643f43148592997319547759210996b089c4ad4cb384b60772658cb550bfe2c4a657c6551fd532ae2bc85f69947058c7974c9d82d2058c8ff4c9586c24a948ef8e7d06761ad464a432f865e13f49314c9b86223f7264ad32f24d1324e2bc86110bed32461bc810a98ef034c0144c7581c64272639c64918e30bd417c817125f6042a633c6b506860d9c7ee4c6586c20ea2630cfcd22be140a2e4c6110b91317e00d8f7098bb18448b94c5b81720642629c47f20c5313e3089214988f199c90b4c4388fe11dc7e24c3d82de4c3261dc6690c22172a150c2a1057d1fa61c4825d0fd130d63249354986714748814c318cb23c2c34b4c2d8a1604c2615c35305460c625fdd21d066d2e7e1138335066218fc06e913f0bf52e765fd8b9d173d30a61808fa69843019413c80c097f704fc5cf4bf9827e04e45d34bf78c96190a5fac63925d92a3e2d693a2947b2b9c547835314792f76237840a97af1ad499686aa85c71d043cd82e30c5613525e3d0f92169) (ReplayFast.packedGroup 6 0xc5c16f80cd04ca16545c687130db21bcc5c5914302490e6613a8b8700222dec2d9808316e6031400f814d0a5a170405186d90846101c0508b8b16fe0b7c238846d17062e045c68b8907323d943e845c184ea2e1c234801116f616cc0418b7302ae016c02680890dc21b8c38c87710b2a439c00981030805165613a8b8708d2020c5b981570112016c0088b7b0b661cb2296c275170e11a40088b7b0b66020c5b9815700b6022416e872d080f09d45c3808316e6031400f814d01461b640508b8b08e211b45c68e4917110d5605e80a085e309d45c3808316e6016c0ab80c501121b9c2678b8d009a1b843a883171ebe0d541c38f4516ed0ba622b845b0eca0282142c27104ee2dfc5be8423151909ee0088b7a8187020c5b9801f029a3e5c0618b831e560b7c5bd42758b2a3e2a137c6f50e2a067c06cc2df03b5020e04180d9172209f45bd826f04f22df476482dd0ed909be04180d9172209f45bd80d716ea09fc5c1827916fa0c5c0cf80891f69036604180d916fe09b41378b7d16f609d4389827b0b4e3b8a13dc2750e26020c06c8b7f04de2dec1368b7d033e2a2c041809f080d09d606b8b75010603645bf8271170609b45be831704de2dec0cf80891f5d036606b8b75010603645bd827b170609d45be8317170600345bb838908460a140fa8b7881b3009406c845f08d22e2c7148b8681b3108c06c80d716ea016c0448083013e00940a68405170e16cc39682dd021d036606b876f16e9020e0128595010610145c3408381b22e4400f814d0b2a0284051808317060ba45bd80d716ea02242d984690c1d036629685950c3e2db40a680d701b2036c0418b8305e22e242d385c10f8e2e1a178c5ed0be20bc432147c7803e05342ca80a10146020c5c182e916f6035c5ba808908c2183e307876f829e0ffa307c05b0e5a0b747b1452d803e05342ca80a10146020c5c182e916f6013c06b8b7500b6036c06c8089004a2db435086a50c862e340ad85ed1712118c27486e30efa15e429642f18d420bc48ad4595803211f6049805488cb115c23e847f08f22e1c5c685951711020e1748b7b009e035c5ba805b01120564041818308ca115c23e847f08f21b8c5c38b8d17121df42ca44658106060c06b8b7502b20ba45bd805b01b60364044814d16da11942d385c1170e1dbc5be860f0be22e345c4846709d21f723b7c089033e3eda307c5ef0be2184432190fd0f911196041818301ae2dd41748b7b01b6036401284650c1e1dbc5c4460f804a020c3e390e5170e060c06b8b7500b602240ac82e916f6013c06c80db08ca1b8c3be83bb009e05345b6842509ce1f2432185ef0c1d1f2634f854a8f8f020c0c180d716ea016c044815905d22dec027802501b2036c23286e30efa2e343e38b8909d214b621283bb0a591f1e5ba876f809e17c4307cef516f911962328b8d08ce14b68728b8688cb2db48728b8708ca11845c444658c3e17b434f86428307007c0a680a30db202842398b8a8107035c5ba815905d22dec04480c5003e05345c8846501461b640508b8b08de11c45c38b8d0b661a4404187cf0c1d020e36c8b8b08e22e342368b8909d2020c37b87ab024614b42a681831c962dda232cb910ede11923d6d3a10805119606b8b7500b602240ac82e916f6013c23286e10f5a00943e38b8d0f9216cc2048b868f931a44044860e8f8f11940128f87170e02141748b7b0b66035c5ba805b01120564893446588d2119455a476f829a1dbc336810e8edf036c06c8b6d11cd0ba6174876d829a043a044c01101111d9605e8b8a8b8f41ac5c445c38b86171a130c6a50f8e12b42a5408996f6096c5bf814d003e095c3bc8b7b04c22df412d8b7f04ce2e0c1348b9104ae05345b6876501120e14766838105622ddc1cc85ef25f60bc49d98b72811309a45c88479171211f45c383bb08fe2e341308b7d04ce2e0c04480c5062a0cb45ba84e9209e41aa3b2c2690c2e2e42200c6a70c6e17d2066c269099e16cc06642ed8562036c17643b384b600345bb80ab08fa054402784010b4e10341e2903d07660ef45c48b8d170a419c82982170ec600dc5c7440184b602ac0a8819b03ba1c4c38c87650eda2e3422e90d9151a10023b6c47d207a39047bf84050b7e2e245c283b326ea2e3a3b5c5ad042e2e3a386c71921a905360a68b87013a023c2f084048db302b41ff45e1803a01522efc05d0803017c2448b7c829b00445bd804f0bc22e2c2008b7302ca2ddc056845b02d62dd402d814d02e22e0c13386dd0e2a177c16e93a8880317845c5845b00222dec027814d001a2ddc0568401099e2e340ba816f17062dd413382df00b61b7438a85df80222dec0478f410bbd10062f08b8b001a2ddc056845b00222dec027814d0e1a2e0c0b68b7500b61b643b686dd0ed6100420987118e222e3a3b6c01116f6096c7df46d980221b645bd4711842e4eca386c5e1171600345bb845b015a00445bd826700161b662d686d88bc33efc04e808f09320664289801116f6096c53a8b8f1d8601547a090ff0b4a00740158b79033617840ee87130e1a06e41198b7d08a617c493e8b5e8bc3169c2d68e2f170d177e8b28b78891317c45c4442381560ffe0068b7683c7144426541df868a3a92084c459076e108a060cb85076a2afa006c00d002307fc5c0400d83c600340848b86801b)))) (q (q (q (ReplayFast.packedGroup 6 0x7f41d4426d82c60642132c0ed1d6612ea130c50f04af192c9a042218c0a4dc20f0c3530546040c83c41dd844e17ea0e8d05907c2067e0148581045a060e21785fa829b074407882d8816f01e405b8e66824b1a1c091c44f05f6114a082c63f0c6e0bd206fc1c92351033613f9064818b0344098400788ba02a421e84e902461be437b877d0da61084003806e81870d049bf40c195fa406c58240898c3e11e42fd408388523f12040c2a7271d004623693ae801b3bcc10f400b9f7e1f3453a8b8f01022e4446f800b171602f40a6801108de02845bc827b14ea2e3c12b8423001a2ddc2d5819b03ba395c38a82330e522df43eb82771705020653a8b8f11be002c5c580bd029a004423780a108460a040068b7704f209fc5c183890f9a1c82008c00b171602f453a8b8f11be00345bb814d170e00440408b9108e6028413e827904fe2dec5be8b831dc61c54394916b0f0902065c3800b171629d45c787cd1d860302008c0bd14ea2e3c46f814d0b5a16a45bd8b9104fa3bf2005c27b00160534008810b16e5004612d842314ea2e3c0068b7702a200445c3845b08262a3a008c00d16ee054453a8b8f084600445c0860b04162e441d98b78802311643db400f877a0f6a005cb6d04ea2e1c0668b7501ba037c005846908ce118422d8b91171a2e245c585ed0c861a7c2ad85468017002c0928b8d030607840088b7b04ea2e1c0418b73011200345bb8151001e1dac9d9400b83c200445bd8275170e020c5b98089033e02041108b910b66002c5c1827104ee2dfc5be86e91dc62e2c38d877120d228f45c48e2b1709020604f81e100222dec0928b8d04ea2e1c0418b73018a020436c842317162dfc061827304da04145c88b7d0dd616cc386422183c200445bd808316e60224062827f04f22e0c5be815d05be3ce20cfc1e100222dec0928b8d019a2dd40418b730112031427f8b8900be067c1108b9104fe2e0c0ae8f26844303345ba8125171a13fc5c484e703c200445bd8275170e16cc799419f813e07840928b8d01062dcc06280810db2108c5c58b7f01860414372877b033d07860088b7b024a2e3413a8b87029a078436c842303062e2c5bf809f0ab6030c139826d0a862e445be85b321aa442c0cf41e181062dcc0f0815107fd07860418b73020609945c18125171a07841108b910bbe11fc352878304c1099613a8b8701062dcc0088b7b009a022416f82211722177c36e871504c216b45c79165041e2de2130c08900221cb45bd422183c200445bd8275170e02242d9872d04ea2e1c0088b7b0b6618140928b8d019a2dd400f814d00ba017c4728b7d171211dc27f80a1258e17cc8e741e180222dec0928b8d019a2dd413a8b87029a027c0f0805d00be2df45c4827909fe2e442a585f30b66473c47241e180222dec0418b73009a022436e871503c22e4413c8ec916f9078613a8b87011216cc0f0419f819a2dd413a8b8709ce13fc3e98b888307007c0a680a30db202842388b8a824b09ec7df808316e6057c13a8b87099e00345bb912f0e21003e7e8800f0805033613a8b8701062dcc026808900b6055c0088b7b03062dfc0cf84230b4e03345c684cf08ce1b8c3b887ac819b09845c1818316fe099413a8b870e4a03345c8826117061a9400f818316fe09940a68423044202840418b7302ae016c0268089018a3c84379826f05ba0e1418a812509ce4b1a137c05b00222dec0418b7302ae060c5bf8423033e169c044872c84c3060c5bf801116f6020c5b982df04dd060e0668b91003e053413981830ef208860668b9101062dcc0ab805b04ea2e1c026808908ae11e423f84730dc62e245c68b8b0ee208820cfc0cd1722020c5b9815700b609d45c3804d01122dfc21182f10dc61dc40cf847908fe11cc5c48b8d171608861dd84cf0e2e0ff20cfcb7f0846020c5b981570112016c02682f10dc61ebc7908ee500222dec1428b8105be2e0c16e8265019a2e4408c80250032007c0a68261171a0c5c5be82e900222dec0cf8275170e020c5b984cf019a2e440ab8089004a05345b6868f0d3a14c429784e709d22e2421b8221062a0dec1cd839316ee1a342a7844b17150c5e13a8b8701062dcc0a68119019a2e445bf8265050a0b740088b7b05be2e0c5c08261171a133c21181570112016c02682f10dc61ebc79086f3018a0c5c347853109d2122218bc14d070a17c418a85c684c3007c01280190d4a1e7c1c2839324d6098419b42f181062dcc0088b7b050a0b7c5c182dd16fe09940668b91023209d45c380250032007c0a6846708c22e345c486a50be20ba61c2926b22b50a165bf826504ea2e1c1378b830e4a2dfc1378b83084603345c8808316e6055c02d8275170e022406286e7099e3df45c6426f84ca108c0668b9100222dec0418b7302ae016c13a8b87009a022400f814d04de3c8437087d505e21dec3a884cf16fa2e3423280a10be22e241dd842509ce4b1c2a1868f0abe0d5c1c48b7684df09d45c3801f029a0ba2132c423019a2e440088b7b01062dcc0ab8275170e0224062814d04fe09e45c18b7d05be0c5c13782f1024a119c22d84e7171a2e2c30c855b1df503360088b7b01062dcc0ab8275170e02242d98469073203345bf84230b2a0b7c1428b82819b0e6404f8275170e00445bd808316e6055c062814d04da09c45be8b83033e) (ReplayFast.packedGroup 6 0x12b42558028a0cf152c35986a8a0cb15cc79c8784a0c317a4623505383ba11e47f2504f81ce4272677c28515762ba450d8c4516d5329e1fd8ba2993f0d0c1a28983128a261449a8e7712290a26563894d030a2bea0aec55d0126023c34d854882b3160411285f682af05640ab815102ba33ba0acc289029e056465342898512327a826ce0f0bed411619f822704a140fe1a290aca06301948c1502182da0cac5674ee5811e027424c491b92363b9449b501b9cce4a2c7ff5003a11e19ca7f9c6491f313fae1b0833b066131de01d8c768a6710cc2994c5798ae002a299c50b0a66141a5f7ccd1022634ba37ac05d00b22fba17fd07b06ce0bfc37a4fe7844e4dc258bc63b0c7e172a4e8c45122a6113a4c4c989162e180c4e849898c0226227e8c6010bfe26f27dfc1b11e092da6112858116d13ede335853522d13ed611281ae9f5f1b942e9472d8e5a0e327cec0e71f3933262b98cc89f5305fc99849f393e6243408f89e49f4b05bc0994f9da67244727cbc34b25513ace0758eb29f1b107c7c24edf8296097476ad0bb1daa3b7a7c5c3911e3e1d6431290f69537288454d4f878d561ed45dcc5191d391cae3958bcd02722ee2010c01700413dde20f821b1f093db63d88759030e3a4494385529ecb4dbc1c64f5f928a039c4fc4f5380c2093a48cc91912c2039c5044f4d803e03ca7a2ca9d0bfe2aca3e7c11f01da1f3a79cc6151f893cd608f92911ca93cce08f84a1219605ea48dcee512353cae0de81c700513b96772894706a624724f3c0e701d2279a793ce5502fa4e62759ceb3211527664f28eff13b10606235825f02aa06047624f1381ce311277ecd890f96366a77dc34b02f53bd68f68a1a9dcb0d3c1a5892a988b05f46224ee3885e44b2766c5e920411f3e99c87ce9d7715cc2f491989d732a8449a80ed13d53ade8cf86fe9d1f31e4693811319953a26999893a9c93347c6528d271a26342c5e180d984b6066c38a80d89c8f3d3c22a4e379f92093a717cb5b2322260a715c13925f9269e4fc8a1d069e3aea4cec99d134d364608c900299370d3c9ad46e98dd21422648c0dd0269319e251852709a110ae291924284cf0d4c74940d984ce0362045c42b01152e7e19f8b9e98cb0d0c64d4c6188be4dda5c5c63d17152e2604d8b88821310ec084414d868a0532625c515257d109e285842698770c146334c218af230ea5e3c2711d99032609c80c8968719c45a1464d8a26193237bc6b30ded05ae2868ff2810f0164043413782d604da5cec5e91f51068628881a097230dcc99b4b8f85624bea5c6c0a71eed2e2e255930a97130da494c4b438c9e2d0a326c6bb0c992e1e1de83c709952e167208fa508a12e0e0598fc8970301141df844d07e52dfe053911a96fb18e48b64b7ba3623ae25bcd2fd1e263a7a5bbc34b14e92dd610585a496e7148c8fc90311d392db61828744884b040c21247458d6a1d1259bc103151d2bf6332910f03e643ca564c49d23560c5a55fce3708e2023c2a44ab59a9a1a0c6974a8f86a60a8c9b44a8d830a2f1a545c1ed035d29d61519088947b19641a78f1721f21a5a51bc5131eb528163359255055a0dc48e5493d83d6479a489c5131fd91f761a5817b027241423ebc28d07591f560be8e1d1e264bf23e9c343052247ea3e8c641055a0abc09793168f9f03b40a247cd87de0fd40228e3c8f9311cc24c47158e2a1ca476f47c7885e04ca0a9c15502a61fda3dbc6111f891ebe33582f519220be23d6c42f18c212b407a8049008241623c2c5fb0bea09e430f478380923faa3becf2f07911dee08182e48ee305fc3b7c1030b811db611681ae8ed717a47ba4765823e05f41a58eb51fce05ea3a2c6f50d551cb674782e08e4b0d8437a92608e431ad419d8c648e370a8c3ed471983061c5e31e93608e23423c74f470d90021a5a1ebc3d715e60f4c58446f9852e0ec2123c0e701d624f205bc5730306445482c8043048e02da37bc6690a72186c35346f58d6a0eac1d48c530d511bae3fd87490f463ada374c12f026a05bc28146e780d208d46aa46e587921012371c0911f391b760248f888db3179c62346d3922603a40738a048d4b1aec863469d8cd21aaa307cf350d55182e1a583531591118e231904c8bbf0cfc1138cff23ed171e187902c8b83039c08a92a71d0916561e484088a8f192c97a86428a5f289451b42538bf6094c23c90e08183030429785dd0bb62d7a297d2cd16c114b6013822f04f2456227fc227067e094a274cc2d1eb512261a5817d195d11969088e8923b1112e1f4914a884705f48694407880e108a212c679022a1bbc3f644238c9e194c59b4421868a071461444078c462d22201c025003a03ca1ffc3ff01d203ac48a43ff92be039c50342f180ce11dc83042859306039c50d427b84f60bc414243fd962217fc5a643b38a3a2ce21d2c51b168d0a161428f7509c509ee06882851eea04c409a8163067609ec1d5439b96924acc5a9439986760eaa1abc16318b50bc61428f75062e1aec178816f02c60eac345856b1c56132c27042f18d7604c409982b106760bdc1d583a90c5e15941d2428585e60a1415682b105e21d1218bc6390c820bda178c16303fa0e9a174d30509c6199c17b4285a3920bdc179866703fa0e9c0b1813306760ea413dc6bb09c509d62bc85730bd509be35c8f75244e)) (q (ReplayFast.packedGroup 6 0x45a40f582ff0a7630dc17949fd958e2a6452382a306962912244c4890612138c244918304c2144435989fd15323ccc12b8b0513fe413c4a649fd952e252c1808f6101ce27f2244c5bb04c2122426c8c2f160224e45618a33158205fc2e08ca9254627ba580ca9915ea2bec53a8a468913322485984890baa030437b869d8c221a72244d0b304c21454359831304ae3ccc2444ac581c2112c0144a45960a2f1457a4489952e2c04562894b091229127e7c28b052602827d8c1990ad538d604880548b7716ec0c9469da2b210142e445478c8218fc625844b0a8d16ee1308faf0abe1acc7ea90b31f7a3ec48b4869d0cd638d4060840b0b753ec635986e30abe3ec47d785690c92059c350818f06f63f3c0468e3d032e0efc25f83e925e64db27eac261216614547de86490326157c77c91690c7219ac1898f5b059a112c71d4fb18d5a059c7d84fbd89b2064a2ddcde11b8637542dd8f5519a93ebe049809d031d37666ec8dc99b9210f421d8bfe9b9337242208c029bb330146ec843f1b953e5e853932c9ec32c0484e89fc9e770ddc83547998cc21e6253ac34b030e43b453a4c95853e3e5a647d2f305f1322654c8b0522de291a626c5eb184f3e5410c4b03843200fc7ca4a959e5e1b92521c63d0c823eba2ddcac1099e2a541a58a4285ff16ec2f5426185fe09841b08f7109c20c4464a476f852e3cea27ec4fd02620ad493144e98a6a13a2378c17d0edd12e66448c8f099e309a130caf3158e1384358864505fe098457f894d13fe03b479987d7067e3a0c113904315f2494c58184a11ec2291a130c4b909c20bfc57f894d15f60a9c35887d71e6609841138af9071e1e547eb44b989c21ac432282ff15fe253437889ff01da12e42898fed136a2bd40da912321e112e617f84e10de22bfc1f783d715ea25344ff80ed0d62127c25c87950e763a1452391fd01ee05f42af8c4c8de3253457a80e902fa0cf475487950de21c0c0a28119022a49540818a469ccb4c1417b4aefa0a20d249a78f3291333d647f2471ba5421c6c3d947d78bfe2bc238dc6531fa918b672085d28b0f3fc474a42ff85fe2bca29fc17d01ce399217fc2ff2166143c29f858723ca45b22c3d0b30a7e1ac417f858715fe2bec1448f33158e2534287826113fe03b457a8ea9228e1e542408703029610bc03484508b1710bc283458785fe1c1c85945859f7a141a29fcb0515de2a6417f8af320b21ad48c885190a6a14f429f8afb15ea127c3298587148e19ac1b3858b0182161418281eb2399162e44c849b0c0205e44da83430fad161e329849f0546161c2c2c5850b1618b22c3c653093e19cc3f2878d0e36161c7305191a0b242cc57782ff0a1e18044da8e4f0c663ffa82cca9905fe416428c853515ea194c8b78a4723062bec144849aa30717548b580c0a0b30bfc54c90b320b2136a8b7cac706960a2482850598d662b1c44c9059148e19ac74a9169069209fc1bc92c1265605e4869821d0181416670c87e50e921c6677d8e110232086c38c4b6d8cd62db2577c2ff15de3ace26d87078a6a143c217912f1ffe141c0c186390e0e45a2577d05915dd1f3e2bc932685ff2bcc3e782ff21662bfc57c8a991e6619141a18eb29d7b086c2fb47cf95e60bfc8598a9915f23af456389ff129a05f43e74ebd9d7a45b657f8f338c0226d275ecaf90c8a0d14759ca37129a3ea457d42ff95e63af48b680c111be2a6457f8af905fe3bd47598af885ff19a435a834105fe0c2c523874506922534799851904392db61b38b6ca2db2c1475e8aff153245b457c8eb313fd45b654c834115f2226417f8a470caa444625086730fca1e3480cc71b0b0e452275ecaf315f22bfc54c8b05158e40642ea80c10b1630840f58ebd148d40665828601136a12848888a47084227fc14f8679237e1f942c89018a223444432a8b030cea184465587e5043646728b5c1eb18414446328856f0546444217fc66b05fd3e869c585f488ef18e41e584771f41459630b9214a2b715e430885fca1672bc482cc5ff15fd1e7e31f82ad0f3e17da733c227248207720e8c1d107d2416203ec07d2166010c88a47cd8f9a399a8a6cf7d065a4d827bec42f030617e42bc8f7ca2873ffc31e850f085e060c3838506a27f41a49c08028a25f142c29a863d0c6e140c2f68e94833f0fcc9b0812d033d410e308936a9d2b14d4821472386e61864354422184360882274d2610c5e0cec8ff812d025613a210ec611218901b674a8554805f00bc11b819d00da1c8c10e4c37986e042a1ecc3b507b14036289900ca24f342c6b0854f1abd099e70f8266a23f1924815479982060a743cc50178a1a405a88ec4e7086d446e32084ca9be70a7490c4d8b9bfa362c2d68df2a2171acc94a50ff8902399a87ed1010c7a3ffa87cc4a51ffd43de1168336a1d3129470d472586760d849378724a1c3273c3018b148c431e6c31050d98bea17ec13c872ea1ab2a642418a9c985f02147b191de977b2ef46174c51a1aa04f409d8c50a1ab002c09c8bcaa19b018c8d04bbd977a04fc09c8ba4993335340898c98a197432c60280af17e5432e05380a91b452f46604813f1a6508ce1198bd0815b02bc0564bb580b2017c5da44fb8c8611de27d8477079502b60568d20a15b025479b8380a11f385c265507986a62a42833d0670a8541ae359861ca0d3) (ReplayFast.packedGroup 6 0x4652920c4a3244948ee0e185a2a3d723547ed881aa37f05f456c50ed87ca4bd27fcc63922d12dde804909321da3c2a212c0e3084924ce4b3894116ee24ca56cc945030e25e24bac97502fa47ac56c4c678cb2319a775c63b237d399e19f8e668117143c0454c658d72319274fc6b31d3d15d62ba8ff8976b016c5da4c4b894e312a3e8c25b0e29094e12985f684df0c1c13742b185621f423d6c50f0f5928b61528a2c9d8f018477542e38cc20b8a5c8c09b17212bf62f18afc8dcf19549ae418985021b9a0adc0ab0311001e0ad800683a341f40e8433986723b1a917d26f24fd46662f2919892eb25040c38974a45b37346ea840f1bb9290e31c8a42a31f01d48c752298ac611528fcc641058a47e28dfc641237e4e72913c6391c4148767a782549c0b19a47024ecb8c863b2c261933ea42f190425484a725760b5a5bfc05916fd42b6960856a9deb0d3c2114e059c0a3bd2571c097215925fe571842312fd482e32091f9989647e28fdc5cb25760b6a8fcc2a90b96112c97a505586ea0dcc82a51f796c6175c5b351ed821e3d8c0b283aaa3bb0a8c18f51cf818629cc2eb8a7699d72954904892697f3194c32a8a5e977f0a7451747f982da1fe2538c37d032605da4d9c6550ca229c24c8c99113652e865d08bf9177e33aa4efc65513bd29763288a5c93e727cc4ec4a5d8ca6195452e51cd853a473283ad07504994736076922a86bb19c41ae51bf8a6a46fa8e5c62325ad46fe8109168a343192428886a489fb05bc27e51998ae24c728b5c3e50552172a867c64f0d293f368a48a12941b142c3744769a0d204a47e640db8a16095a061c8df0baa030c32390cf0cd6036c2b98f9f26320fb49798643247e385a2ccc6470b32426a06dd0cf0cd6030c32388df0baa15cc8b58fe31f3e466491f81b1039a1da4158864301b64c841b88a0d23411da62b986470ed146c69829320a34346848da86770fca1ccc78280eb154146be33884e0941b194c3288a0ca3574dc47c28617086d468e06980f4a34327fc2ed8a18a20f17547cf50cf818617542b991991f3e441c1f390cf0bb6438e4da860315e1433e06185d50ae6466446f8f9f220e4c6491f90e307ce433a8cfc4a922e146763018a00a20f46748838b2d0bb62bca883d19f0bb62c1c06185d51f3e0f3c8838af4a33f467406185d51f3e0f3c5b39107167d467606185d51f3e19b40f5919188ea3f2c8795183839a30a23b4d17126f61da41e082ad21b145c60e781c1005145be1b182f2a1db15d42bb85caa1c715c41f6836ea1b705f44bb4949830a4bc247ac8f50c06252284dc4bf0c8541d690382509ff30f8c2ce4f7b8b4a0f8c7fc4b598a362d62590c5231d392836590922f14193a7e33583790a761aaa388ce9f0fde1d7c3f28749069e1c447bd8f16a0d731744e84f098a161a3277ace170c853176047929a986f192425286428b9b00ec265436f8c92385c974436d86da0dbc05045cb81e241aa2a4c54902de14222bdc5cd0b9611ec2bd4a21853e06c478447298e520a1a061c67101861774510894d0c9e317477a417185ea0be40b88579186d3bd677a84211e6540de31192d8a03741ec23f917293a718044e94c5d81ce16348da4b8b855a0d6c8e5920c8d97180448240fd8c02275a061cfd701fa030c62e8b62818703f459e866d0ca625f446f85d503d60c147ea8ab32666285c15280c320362e2c5a640fd967a19b44be86cb15c238740be87ef0ebe0e341a4903715c225f40be8b3d1c3a1fbc3af838d06921fb4377866d16c61f5455982ad03d6482c17e830101fa285c0738114a0d703bc0145059831a0c14827c297074d41061ad839897172e2c820501b8a4e128c17a82f9069203f4618501982324d927f8c57925d13f5e33880c09fab0d6c182920a81870a940618fd5019e0be2365c6710baa03045aa866d0af207ac2e5860522d62d8c59e85230d953f5695d937c9ec30f3c80d4c8998422f160d48c9295df0cfc86d435d95822bbc19d835d11be0304859916d0522322237cc18d0df127f606880f4824b10b4092435da2da291c1308a2113fa1f943998aef158242cc1ae8bc513fd0d76113871f06760a9c8b8895d06920d7482a837f085241d2644c22722ae4dac2bc85fb0e3e071c309842d06be49fa5e2c29d057a2c060d8938295df2b1c5108a4723ba2532375c3532652147408f86ea8007051400181489587128480c4ac183c22c120bdc3531c3e3bb40bd8e92952f040c9b4417b8a322a5c0bd4a9b8206149c73a4a9782324582524c511218107865238a9904c22c1c0f08af4948b03b47574a338a26095a510c261160d27f633a8f0f0caa29223d0c6130c2a0282316c3f5077e38f2305c62d146618b43058a8288eb184c87184751f8918b654d834b144229222ddc62d1f8912260be85c0865f0d8419d866b20f645cc197895a85131e84279426195fe0a24799834305121ad41308ff321650bfe140915685132b1c13082ff15fe0a243588f330fae0cfc7f9428995fe0bfc2448193160a0a24799833f2086089c06085eb24a634cc5238aef0625122657f82ff04c2192435985111fda3cca17fcac704c20bfc57f84d90cc61ac44a68a9915f63ccc3eb8ff3068a27fc7b680e721350bfe27184890b76253456389fd230627f433582610d661924582817d084634cc1a485eb21ba))) (q (q (ReplayFast.packedGroup 6 0x9f46c384e0821b09f40458f8f0af20c2c6c3833d06fa0d1434586890c962b042e292170996317c0df82c7131e3ce49bd8e4117020484214842f089207a482e85f70b861d4c08641e981361b8c0f4410d8af2169c2fb85bd021a3bf262fc08b0d1617147c7921709960cf42bc83450c960b5c31d82a90556436401f87548b8b022c345834505920b44185864b067a03c42e28db906fa37f471a8c5e9b7313248d14c5f98be36e271ac08b067a0d148724dfd81160d1434583cf0ed3468c87045c58af23e3c70b85c50bee38d411745c58b8616f4613427d9bfa022c13e82c7039607340df8345067a0c2c3258ed30b8a1da47c48dc187ea18dc2964769a2da263c2fe837d1b7e0bec05e8e428b8b022c19e834504fa06fc6fe868b20ee072c0e682d10616312c11a92bb131e17142a0837d073637022e2c42f1ffe1da42e2906a9da706fc19e83450d12495c2bc90b9085e136c2a08e4106160cf40e68ac10d1641dc0e581bf05a20df41a2908f0892263c1cd8df71bde083c2098dfa9bfb022c13e81cd1bf936fe10782d48bfb10342bf85fc94c708d426546bd87e604843aa857f14c50b7e345845508a63b9405e8ed284fb09f416b808b0d161af483b83451b7e3b7401f80531c8509f626e916b01161af4185833d068a03c40778f570d160df413e8edd155601542288c5d083e10bc16f51a39dba2aac22a427d9c1e1a2c64b92a704fa02228b5c08b0d12495c2714e438d164e1c22a46bd81160d1435e8e42994f246c305852f194e264204bc0971eb1390e72182d705560aa431f863b0c82022c19e83450c96438488a828b807e0a2a721c08b0592192c7218fe30bca15cc88a866f1d95390e0458dfd868a4382086c207021937e6834850495273e8c54982189b0f1adc92b4ab1813e47a2186c5ab0b52361a16ac30d05aa379420a8dec861b37c41868df8954b073488a4a898afe14b629692be94df2ac456f834b14dd298e3c2809f25d1289604880930c3d14be531852f06a628945444a358bd603046fe499d933a290451185dd07aa12ec3c987ed25ae19ca511caa5146a0d3c1a88a22878f15fc72083c721b1025e03280971c854396185898ea17317ec95485f485170a2c88a5029a0fa32cc8fd4d9b8a1648022a3c6011386272481489d684f347dc5b542358c7a407470b410d9b3636a411a8c0c81174b34029808b25220714966805301164a440e681bf017a3d3c13c810c861b103c6f542d5882610446f342cb93fa409213cd0e104f2065a045d2cd06163d3c047808b054e39149809025205a07340778b170261022e9668f4f01764d14966810d017a3d3c046830d05960b4c16a81bf039a022c2e542cba59a18ec046805325ea043428882cb0a8e428487042cba59a024432080bd1e9e192c31d872f011a014c97a82ab0552043418682cb0862022e047809309924384288808b217207a2836d02d21c129c6289904a8d7b2e7487042db8bfe2932145c75521b107a62a5856a821b043404692cc821b137416d902d05560a9c32082a9207e03c48d18cb3026a071418584c704ae1af433f810d0a82309c538921d05520a2c14981e903dd0b6e16d84dc9b7f0a9c97a852d2615103620690e5078a027c0d647539b76104c6df412587c204947f942db85b606fc0e591a3004a385c185906d054e4b340478c5d0ea6143489f506d8afe06fc32592cd041e07d404884e320da19942e78e4121b141b62bf92e89967009428684350dd12c5e0e890e08ea704c481242db89ba0b4c16d875322d644523a9c2d305b6391415480f119660244117930b21c10b7e1cd82df147e29b4534906d14bd17f620587530bf907a63d085e703d22c5a96cc6170d593ea696c89051346270c4e68fa913914c2e31f92bf25e9283621a8a0c9c8715fc9538e430c3d4afe21685faa5034a042824f398af23ce495f52fb9656422c5a652f9963617fc5b052f188aa43867e890e0a5db27543008b60a5d308bc04452d98c0225f45aa8ab316563ea45a652cd9e82015401d82daa54b0d745824cdf99be103c67143d387a60f544db50a3a60e17da64bd0771eb1323686f87849917325c6468c8a868300941fa430d998a4a92185c30b21460d04659829701721be418684e2a57f41742fd5283a41a0d6c98282f28bfb39042fe51a3a5ea4a0a857c51508a5428e1a0864b061642bc85182db0c7618fc01d91a2a56708540fd9102a15f083c857427987de0fd41df9159004a15fc2fd8279045e03d49804431a22a1d547c241e98f4207a47e28431014117f682f85fc811302242fb52a984f208ba953c5f70bf2019c7ac430d86820c3435c83b0a54b3b9c16d52a38d4219ba94dc04907e94a666a98bdf046e35ca16fcdc119a60b7c6c050af89c20c2c1a090af09ba18ec37c8f4105a54a56012801d01e94a467c982daa517024404d819099673d0402a80f105b51be635d86f8874b066c3e88cb287370e941cd52838b960b5293fd03d20be485293ec48316350e6e59c8b5d0a4e0e6a1d2d2b3074a0e6a71cc2d305aa011c71c527180921e0c01280f49e93392c7a452578cca0c3c92b47bf8f7e19d2937c66b1d29498e4be811f169938ae64d8e2b1ca9491608f8358a487490c9a64ac38f1a2b0a7adc50b1eb533c678583e719e2490e0e9908e948b0a745225195a0761ab26c8ce9d1b22) (ReplayFast.packedGroup 6 0x1ab2145c0d5039a3f8c10b828a9447186435649fd98ae31524dfc60312a51c1635986410c7643641df8eeb086e1c1404e860e851703540e68aa5213e0a2c2e2840c8d3f1a7c7d0499d886e1c1496c428b81aa0734552808d250a397c14582d7009210c43aa822f0c324002145c0d5039a2a949428e5f0ae6192c320863b0515254697b82f48a5b051429647e787a20f544a84229a01603bc0788f5918521a2c1528e450616129465985cb03ca06bc11487e724f20bcc0b98fc122c114b67ac852d00511f9e8ed8aed0a091f1e30088f686ef03c4077899c828b0254571901d02164c4a091c66b06ee079c17a40d5828a0a943e380d5024619b40f5857918e5048e06a87c702464c0472281bf0fcd048e1858123028a030c1e3897b13fa26fc5b149fd8d9603f421187d5176d26fe5598ef512f904de80580f10a5a172c0f28c4c8247051415287c7026e0cf40918e44826f051433587c701aa030c152867121c225ec28a89fd14460b5c0f481b1079e17ac33c87e5097e1eec5fb856d0b26498c6838137137d288e06a90e10a2a051415287c70c9603c4077899d09924c924fec70709c526fe17b83790265267633585479eb2190c63981e51c2d0cde83e8336824719ac92a8371236103564ce814501861f1c87086790fca1e34091833d260228b407180d501a24d842a34123933a051406186790fca1e3487087c712f6130c7d485130246072c80580e30a8f151c97d44c3854a192c3d6842f05ae06fc85c863d0c6e4d847ff8fc109864c4a4cec7c7028a267406190e112f619e43f289bf1f52144c09181cb0076402a4dfd0e10ce23aca4cec33d140a49540968a2c824743843c687a3133a2cac5a69263024526763d1878d0c02263c4e189c902473f4c8a4841f079e048a17dc2fb089d263e3658601023e2722261c2ef1ef90516261814521c1130e18584c28ba719a4308857923ae442c5e2853b0ba60dec720827722b525ee559860113451f1e87083010f8e0516046864b067a28dc0a247c786160c04261c08d0f9e29743e383c70cee1f8c39e84c3156605f48f08a728f9f19a43088fc51c821f3a3e3c3c70d9618040be89a323c22662198c5350a16366c89f4145828a1f1c72281cb054e0cf41a4833326020cc411689fd0fcf4384092c33d1e6e03c409285ca828b1f1c1a4814512f60a9c19e83490666046407186cb012e180492389990fce1bfa0a2c2a7067a0ccc185811912ea29cc4be8e190fca1bf40a280e312f7082c040493382fa0512491c69922b11f1e18587c7124618044cc86cb234e025a491c97520a229ca3e3c30b078d1d4e10681f318410f1e1e389ae8dc714640b546bd94de28a44df43379eb230da062c33705960312036c18700d915162b981af08610236013808d0893073410b8fe2844308841bf44458c062c6a1e3c60115c10e0e28c860521f90b3e21b85fa859b0cc41c182cb866205b419b427d944614bc3638a40836f18044e1408d804e0c3c13e80c10bd60c2c15c808d1e9e084410581ff01020df41e381b7007e4b444c780551be235946068da91b1228940cd87d121ce28d20dbc37d131e35946438c0d1b5236246f580350472066c0db870f0da2111485d42c5878a15142fa408d804e0c3c13e830b059e0b14166803b00aa02340478093254a0b642f5840b059642dc7ac866f26a10b2e16586e285b31324938427d804e07fc1058211042e09f4187830b1e9e0b641e3c34504a90b66325844901020b6431d91030af20f1c92d42d981023d3c32582d90d121a2c35e803f1d861d4c02a80b9097e15ac9638cb31dc60fca35ec57909c2489c26544499e9e192c01d82c5059a015404786bd089213243a944498c96112235ed02513fa03140688b168bfb0a9c79b8579038a455c7f28227052625743d045bd838a4bb2261c933124511268708513245109f6013830f09c509d64b383fb12f507a699285bc821b2d5404bc6011399022e2c08096804f022c13e810d0892009c2618b9d068a0cf4185864b09b20fbc0f482d703961d4a0f4c345067a1a2c344864b0c8218ec31f82a903d1009e224808b067a009c56081cd04e911260458027068a11245ce916c8893022c19e8027154a2b02013c30b01160cf41be8027068a06fc08685fd0c9607340e582c708921d4c4c786bd1b7d1d4e7c48dc107dd1af605e8f40889309f4045802705a20434185868b067a0d140df81cb14c60b1c0e686890c961af411a84d90cde07a404b8edd1e824ea4761808f01c21f1c71e402781160cf41858345021a009c5ce827d133a0b5c32084d90c961a2434587530c7618fc15483ef03d343649748449085210bc0f4499d84fa009c3a9808b09872e741a2833d09b2130c1f74753804e2e74086830b01160cf41be83450ea60b5c31f82a90556263c97480910136042c0c78e8e8ea7009c04583450d162aac76e8b9d25e1009e13a80268b8b0fb4876427584ea1382261ca89253509d6086864b0b8a09d42f5901d07da0f9497a82d709862a1a2e2c10d0ea6103626482d6804f1714086808b068a0cf41858aa50bd61d4c16b86e3081a009c2fe475381160d1419e830b0c7e0aa4974809126122a4c82682188dc70df4071899d15560b522e2c08b0d16170c07780f1021a2a942f58c271c1e4a9c51280548b87446c16b45bda42e132a086d109021a)) (q (ReplayFast.packedGroup 6 0x41c4ab84a312b1041e250849f12c503d638e8e6c81e303c4530865d14f103c632f8661168103be28890a081ab18fc3829114818b05349b8408d89ee4752045c44513a902065898b111c1a2c32013c02701160cf41538081060219b407a4081804e0234040830f22f1020601380810bfa022a040c10701aa009c04680810af21844880898881030204013808d0cd2022c153864b018a4a5425788e6818b192c013808b1e6e0cf4153808d010203c40778e05045a0312040c08b010202349808753004d022e013808b061e495c33286890d62023415280f583d6487c75280cf25fd022e27180f5004e19b4152808b03d6192c0b840f581ea009c04686b31466035488492ec81eb009c06a80f50245049635986111956087488582231335048e18580270ba60232083d109004d03d606f92f881170c2c06a83010eca035404581cd0b79022e06a80f5060202343598a3301164bb207ac0d501164be204bc6690af2087427d87b6811746a4013c027011603d404b830f1c8a0cf42e1402781160c3c04b8e45037e0a9c2e39301024a009a07ac08b012e0234358833d004e192c14c4097812e041c26e4097804e1454083808b028a199c152830f0c9641dc04b80ef01e2151a04bc08b028a0c2c04b8667054a0c3c80581cb01e9041e013814508420c2c045830f173a1364261810722da048c1e380e3036e0f5425d87950e0625ec365898f1265048e4e583c6820f0514045830f0d6e199c342820f2015025e0e284dd038a022c1878145054a009c325851520ee0ddc0458145004e071428a9077061e2e7413081010baa49fc152812308422a2418586670c96402c0f49217036207dc95d905d079e190c17c81070ada3f049b082d70bda0f1c16485930f7a1ddc38080970902107204bc45100d2025c4bd86cb131e3f6216bd2150bf249d42a142c9832625d45598b5f24c62cf41fd8cf2838b009c045830f028a0a9426c8513173a040433384210c96083c0e2900a828b009c045808d0d6205141a28ff3146613720a2c08b011a1ac4013864b028a0a6651b8f9909b90516013808b011a2e74130927f0cc61ac4185864b028a190431f82c921b2019c217920b192213744918edd078e272c365860113a62e8c1fd89c6828b1a2c045808d0cc6009c325829909ba051407780f10982325c32142998d16022c0468663004e2e7432584d9028a071636e91a2828b0234045830f0202083c16b4137a58238f2045c08b067a04dc8c18421053104de046864b004e022c19e8a3709c5022e0e285c509c2009c046830108420c2c07780f1028a022c29681bf16ee04da2e2c1c5011a0c0480584210b89041e0838e532641172e1fd8cce838b07143258345004e28dc18584210b9507a628a81e88b9703543b245c5839a0a620e2c0d5038a073497641c5838a0a6606a92ec84530a6435641c58452009a07ac1f512a20152013c027054e07144d28e44809307d41794027838a03d4013842121c2071407a8049004d170e33382a51c720be40fb86850d6e137226fd2e9013e3232206c1e503ce4ba2163c4790d4d0aae31e857f07e6132a154c5fb0bea186482e40f5881a0aa415582c7007603d2154c2c7081a0aa477584dc8553071481f840d055218ec35790e1154a11f68d583bf1f090b1e20682ab055219040e2847d2052143483e8345058e0b242e185c521c111f6206864b08fa1ac426f82c91b1d137e0e2847d173a40fc870447d881a0a9415480d5061611f407184df0b96220a23ec0d5081a0aa431d81c5207e1abc4c48821235510360e2902d081a43840e68aa526960b5a206c47d038a40b406a840d136203bc07883370cc62622206c1c5039a1034552447d88fa26c494a81c5205a21b487049cb939625f223ec9b101e203bc325847d0cc6130432190a71eb111f606a81c5205a26244d881c5205a038c18580d5173a012423e49cb95662cac9a48b4c9363071416b89a5839a41b2224cbb11752002a0e2c449038a085c18780d51fc64be2491c55f1245112618780d5089226224cdc53b06f5248e30781670d55241e3458689010a043c0b28fb0919f1a2c344813302c605bc7d848958c6e1a642fa488381aa4be22e5c5cb154921b699f8aa490430f94552476595762ba453e8b4514ea2d6a357c22f1cd6026c04f861920ce1aba26fc821110621b444a8765119d11f622289b1134a266c483876513950b3e00e801b0c32185c11782ce85a717dc2fc857f086d0a2e04286aa848704cc0b6816f0d5505363458689232a141206ac0d5068a07140a682d3055218fc31d903f05162ebc325847d007631dc9858f93085a0f8412190ae88fb03541a281c52439053632580d5084202341a2828b146e19c426f80d5084202341a2828b175e071485b91f9029a3d6449181f91f6a11f2491c0d5051610845d791f9029a02340e28cc7044a11f61a28ff3216e47e47ac802912464d42145c0d5068a11f414582932599290603d804109fd28d633885ea88fb0844145c0d5068a071490140d581aa442406a81cd051619c4024822996ee1382024c64b054a0734180900b154a15cc765866b0092427c9a5822908fa3232145c0d5039a0a2c5bb91ae851703540e685731fc62a9484f828b054e391404082010eda172e9a583e50b9528b677584e49453129427186e90a6a4e742f8812f02da) (ReplayFast.packedGroup 6 0x20426f43e38d761a949069041031630b21d0c3670cd61d121c9c02706790dde7e68a06867b46744c6431981da42148e28672859303b4840935e844b270c9af8904836f0f3c98741719d5e445c14f8a2e807319c40db803909c9037e74282bf2382295201cc02702e2037c01c87d3052246b40db864706860b2435d8573222a089c0228fc91706408c1f88093075a400465086a1191906de01c8171235a037c3e981b7043601a401382a70c8e15cc88a82271f92024c18c83cf0cf21f943f187490efe089496b8c8d0f0a107c19e8377163a29346158a9c86ef111c86a8483053e3c044a6433d94da2abc0bd8b5c863324545008a1513fe19e4241817f227508962628e4e836f191c52441ab8dce254a0b8d1151fc6179433882250cde05c40d584db0ae6427c32383e507da12942868c37036e08d404d872f011108d656792808357089433881711fc6445426d86710bca19bc2b9909f0c8e0f941f681ab036f49ac11a41ab8ce206aa0b8c039222a427c3238171036e0b2419d8081807e02020dbd115079e05c47f185e514ba0a9c33987e50f1a06da13ed06f05de4c1c1d341719fc6179452e867100724454112827d0c8e144435282a702e219ca13ec6470a221a942b981ab83560cf2112d1af044a19c427180390d6a30d419d86710a6a09f428693710d5a2e54514427d807244541f6827d1c5a4caa112c0390d6a44543238225054a397c863851704a632742ac813123fd094e1b0833b0d6a15cc93491350759089688a864700721ad41129124845f047c509422580720cec88a83ed1fc6179423e8a5d079e01f401382a70ce61fac3ba822506322e241178023026a38ec12984c9133d094e47a897904a6120c4a9431986761a2c88a83ed07ca11f435a85730c8e0b141b4839f1c5a15ac25f869f0e5d0b1623e86b5133a400430b827d074e0a5c7988497267909f60c5818d03d108962f2833b07da0f9423e86b50ae60b1403e8393074226748008619045e008c07981350449094e4b48981082e2532112ca5d0ce61f9439984210c06254c5d18b19161a0fec5784159885e440428781dd0f0a11fc04e8584818b0cfc1138252807300e488a83e7235d020672f928507e241a45064039a22a020406a8671004e00e49428e5f056e03141be83cf0ae60a9c32391a9058a19bc33c864304fa1f9424e878d096609041bb8dba81bb14bc30583fb132100e61f1850d094a44542b980810ce2009c06280d506fa427c153864723520b143378679186e1f9414d874902b2034c06e91610a3200e49408c5d013605a47e48089194e086c18c87f70c4e24da01cd16101aa14cc189855d0a6e1f6461a8fcf0072093c4cf821b193d056628684a501aa0adc374822502b210cc5128e331c6d0f8e06291150ae646a4167cc8d04cb024c8a842498d16095206ac07b008a13fa062d1af010203549b384a50ae633dc7f19115213e191c7ad8eeb0a6a4e740b580c5086617c4124824f03fa3f3c0948544849346245c1932a81ab3f8c2f280d526cd090601382ce81ab02042b98cf700f644541f291ab004e383c11182310c8e19c42a6902b0626092412088cf120e454404780b906f613244cf8e4901aa056c74740d59982044c63740819fc617940139115079e15cc15380d50102099429684fa84cb020415392cb0fca1e340139115079e0354257408181aa020431d8641004e44541e78573213e0a9c323843107c60fac93590d9085e19e43f287490f1a09942a18acc84cb12ec8a48eb912e60994509454394aa281c4af8aa10fba444a218c0d5222a02041e782a70ce219e43f2878d145a06da070c0e1137906de0db91490861035604091150ae6427c153900907ca0fb493580d5035619e40b8c7e302e2048c0bd8331963a180c4eb41ab991a137c04f81ab0111035632380810c8215cc88a83ed213e0f949359009054e03542a1850d0cf21f943f686fd0e921ed40b8812306622c4c4a98acb0fba36422a1c6470c8218ec2b990d9235610dc04f872e8a5b143c26144fba5961f943c684fb229225cc9ac8a1289f74b2c3f2873324f62cc44e18a55140e2b341a8921104761b12261c42f22021e14512847313a112be0db83ff097510c6588860313910dde5968b2307f62bca040c081235d0b3e3388312854b44542b992851cbe0a9430c82cf045e10c2040c573222a02041bb42358c8630dc11a8c8d045a027c044444583361f4487342d7883e0b5a040c08126cd0cc630180e1920a27344d7894913690206323902b0ae602047f1911520120fb41f2909f097e132448380e123560cc4101876c88432634482909513310386116832701c200a2040c573222a02041bbc6710c8e0cf625f8a8681030a9c01391150ae6402432383470ae60f941e784bf098a190c34688950d321a6c20f93710436191c1a3902b14ba19cc3f587750fca1e8c3a4833d2356086c040433da2c20464180830f9fbe0c7c15189e086032a745578aa7156e382454c408182e2020409186031c2226a216bc60520010b2635d8f08854f17547f142a5a6e24004117809f21bd05c60b889a2853318449b841e9a13e06fa0e6c08f24d9072e2bc85ba838b257409841bf8c32185c05040f58cc203d20dbcb090c06270a0b8c6031539053635a83690c3905165578b7b1269048e4cc8603149902360468e4e820f))))) (q (q (q (ReplayFast.packedGroup 6 0x2dbc5b8820d22ae0d740b88a13255a281a305d1011ffe181497745fd9e1e1f943a490911856181475e45c3835640342a2cf0f084310843f241ab8b0606aa215c22726d6185416641ab804e06ac2e94097853e2efa046c2b30a8901f6013842b012e02340a985c315c20ab4061815321c2455c03e8fe08b87054c04b842b018617f44be85c30ca619d43f28733268e2aca2e1c09702a62cf2215c02702a6025c21585d30dce29ca26fc7e50fde1ccc3a4875f1c5510ae04b815312f9025e013842b012e054c26f44438cd618440f581ca812f17fc22185fd12a617fc04681531596025c7a28cb11f3a0ff204bc0970bfe10ac06181531e8a32c44508b0d030a194c70e8f1123661f9480190d30a32149429086fd069a45845bf920e8887110c21585ff02a6137c0a9809712a6174c061860b0cea1f9439985c28c17188c58e45c3a68e3d12221c42b02a6110c26fc07b21c1110e2ff842b0886025c0618f0f0fde1d7c3f287490e66023426f89f1150a039c8e844438c02025c061808d088601ec3e3442b804e025c06181530856174a2c6cfe11d56455a2bec0ed0586164475044439e1e1fbc3af87e50e6624ec497890f1e2e4bf473b8f0501563b6220bc4e71c6104968218124812f025c013808d0bfe18745898acb149a28044a9818524122c2414e8fd10b1a01ec39a834b15390bfe39f87330b1a484204bc0270bfe025c3138a00812f17fc20b802705fe0b6c32a86750fca1fbc39987490ebe025c0a990e10afa110a04bc153012e438217fc0270bfe0bfa2bec08d00f6049220bc1530ce217fc72c802714ba19d43f287330b860c0217fc2db0602472c4a98a451611025e04682db15963c5417f84de811b054c0e2864b038a15f4334860b0d6a009c0a985d321c2105c3db829122ae184410e8649011a4e2c79780968c9730ec870457d838a192c61d857c8c97054c30585bd9366009c33b87e50e6616f2305c60b038a15f461d81ab8bfe06ac16d461d8c1619e43f287330bfe170a0e2c61d038a054c5b141c58afa0a4430e802702a6174c8ab81c48c4f4e5c526461d8886193c30e81530bfe43844a9829122ae4ccc7a2461d804e0c02305c0270bfb054c2e9c301142d171e30c91728b8b0c140f5893d25c23c8a2e1ca4d212a254a210c7330c0210822dec97d142e425453945bb817a125a2bec15321c1157614b828f214e02822a8c05522a200ec80b45478d664cf22a2c5810ed905ce2be81728a8715fc95f453398962b12296c38721b50cbe197920c86530ca43cf44fba29a450a272c09f20c902d605a8ec689b7089c5cf917e895f184488544438bfe2c720e2c64f1e8a4ccc4be407b844e01ec06a8a410032007480b84310c7e0714802443183ba414c21b442b8bfe254c18c8b08882f25f49048b2a87d7192452443e5955a14740a243318692181457743018bfe2802167cf2f0799088603180670a0d054e8d4803881c30734818407d86920a048a24039807201f433582cf0c8e427c88a857307da0f94979909a80fb0cc488a8b43054e01f433a87ed0f6a1fac3ba83cf01c20fac58e8b0716ce38245ae40e1866244545a182a700fa19d43f7875f0fda1ed43f587750fca1d2437e83cf004e038411884310602105c8f5822116f20d3c78b829f02a60dfc055825f142a21342a88ec4882f2b4456e8ac708562b2a070cb430cea1fb43da84af01c2180c5898acb1642254a198cb43004e105c4c28331086228749998abc86630cc420bd11516860a9c03e86750fde1d7c3f287490e660f3c01384db0862105c22189ff153238ac4a6444393de2a0c9998938882f19d43f7875f0fca1d2439984170886137e54e8a011c56254a221ca851d1227e220bc4df0cea1fbc3af87eb0eea1f943a487330dfa139420b8ab7143238ac4c04417882e13ec221829f0441110e221893489f727ac3ea891489cb27e44a293331521137e55389692666283a26dd11516860a9c03e86750fd61dd43f286fd079e009c25790e309f6136c26f8a01137a1c4454e44db80fa009c15384db067a13947b944fb854e009c03e82cf222a00e42b9909f07ca0fb49798b4321c612bc288847d005219d43f18e730fd61dd43f286fd09be13ec5008b1907f6319c4a98b111e02480428c910489f70cf47b983cf09cb105c3018905088705f407384430295137e56584db8c0626ba257cb0d0c06271a23ec1e50ed90fae5878b3b15a62bdc4a4896c859f0fac01382cf08622c8c329895f140e4ccc55043eb859e009c153911508620f3c33c87e50e661e3473083ea8863035488a43eb941e2a9c9a1896884434bac1a7822087c7128c35f42cf804e44541e782a70cf21f943c684ae846b12942868235186d0b160b282f2854b1aec28892c70ad505ce1578a8a825f4b8479182f280fb19c403e84e2810305cc8b0407d8072020403e91a9222a0f942888573059e0c141b382c480fb00e48d4911501020fb484f83e525e6191c28886a50d761a345248573186e19ac2068f5d00fa4c241ca829723ce3f048b085330a6e028203ec2a70ae644541f6909f00720f949798c37235219ac182807d004e4e141d3834906c64ba4011812f22c214643fb80f3133e2612040c6bb222a00e40408291060a0d0c12a8b83076102063238573222a427c01c91a9060a397c1f1808106ce3edc1524081a50a) (q (ReplayFast.packedGroup 6 0xb142e1439588062e1a19cd02f0aca4792147c11f26b5078633382791eea42c4322842103c21aec289828f0d19078632286bb0a261a34858842104de15b4345833909b22a2427d81e10a960e5432693a68b1b2e3c014426f855a0d6c19d826e846b14342c6823488cb100c62540818102171c17942af855e11922e3d3130819170e97192788b1b18f49ab857fa60a4a02152c18d054913ee0498429091e27421cac10b0a9619342bf80a0851f0cec147839503fa041497441e189f607822bfc363244115b631e840d0a8b199c322842b8c7a19046384081a60a020421544fb8ab63ffa26fc2ad1fc1136e7208b8508a50bc633582f088571434215449b96b649f4582447d855a0dc47f04465837a2da217dc51505f642ba215c4a52501109e982936088430d9c80d8e9f20b2171c05043e583d6487a1c1c2ad08f90d7e5818c270076078a1aec4750d390ce60c59384861f144c991842701410bc61b8917a858f01947a9427980460abc0f292fe845f07540d18f6683c310bc3e641ab85e20b1a0c0d1590bee08b40144045804e01120b8cbe50b66306207ecdf10b663622022c1810356011407e817103c24e5419841e182e203f490d86e7120905c60b88181008a4b5482181d081fb05c40c08583008a473c3009043133101160b88583008a06042eb88df035619c496b81e1045e0c3c14e80fd067e089c05a854303624844398873d273e0ce413c8f2b056a10aa19cc231053a0d4470387f308ca4ac439a81510c0a097c23580ab26d6239476240fd81fa46f4365430f808a05c40c088df03564b5430081b3131908be0b88583008a060446f81ab239e18040d9899883c305c40c085d711be01140d58ae50c0226bc0d9c33f044e02d4215854306bd06060b885dd0b0607820b8c1ab02e206cc1178181197206c41988655084219d20d9c18103660ce411741b3845e060432a80450cea180465c87e503661d2432a8945126a38441a58caf0d8a02ac3f0422f8302195402286750fde05c40d5822f122a0c3c300885113f2263411383310a860d7450a838f06bf0ad4795435d8c02263419f8a13223e3afc503430f8c0205ec4c6422f808a06040d589150caa19d43f2874913f227ac38c822f1df506064f08171061e0602198c33f044e13fc03b80750a860184935922f059641540df84290bf10c3e0228601124e28fc4cc904314ee430c3f287ef0e661d7c187418182e227844938a2f008a28fc0d5818114d20cc48e58f9d14d90cc6493809701ce3aba0c0c9270e0e10bc5368bf92412061452a86e3093505c602281ab02e20cc41ae8181197206c405a80fc830301140b8833106ba195402286750fc61cf414e939f0c021fbc3af8e1f035632e40d880b50d9626bc41b8180816b0cfc113915709fe150c030807724d648bc55880b486bb245450e86550cea1fbc3af87e31c3e074411889f9109e21340c0d18b1e2a47640c090b4866329fc022817113c2249c51f8f0f0fca1fbc399875f0c2a0c3e07382bf05860a6c0d8858c82e305c418783310673195433a87e50e664252198c0450caa19d43f7875f0fca1d2465c891b128a0e341c580ab126a3eec708430f82e20c3c4938a2f14fe137c787430f808a28fa0b8c0450356278c33a87e50e9227840b8830f13d63bec117891482e327ec4f289d902e217f408c8716861f1c644f542cd89fe163403b926a844b47641c1918a82e327cc4fd4145844e0b32022c0450bba160c1ae4045804e05143248225035614547278045143a05c41af8a7e82e3011411281450c9206ac28a8e4f143a261496b80971e010516112814506860c3c35a833102e21954675417187fe05c2187c339008a0c3c1afcb0119710ce60228b3125ae26140768170861f24ac18c8a58828b08941a1830f0d6a0514198c36109b5051618786b5028a0d0c0d58a0713c228544f586550cea1f943f6878d15861ed45098e83141e18cc7b08e60861f011450e41458356144c84c90c10c6a18c40a281ab008a28743838a0713c2472c4f591111425089611281d1008a03f430081ab0d6a192428a90c70d96025c7818998849b1aec19d85130d1a18bc31a83611cba3fac93292610d5205bc7e185f12582063409b844f22aa0eb2112c1d10c02270c18c890483a318044c6417b885e0774733863d09f505161138fe120a61c7c1af4045804e011206fc227269e3df48a1404581be01142e18f0f0fc6387c3f287490a8a0d0c0a28cb903620a448ab824d043630ac1f28aae828b24545098a150dd630cc994833113d5037e02285c314d2249c536851d16f501162e181ab1e1e1f8c70f87e50e92193c217804501be12940b593610a32046434b86930692181457785f904360c3c0a240df808a05ec0d5842f1e1e1f943c6873303a218f40ee85fd13d63ae406f41d19e1e1f8c70f87e50e92193c9b08fff0232146477f86970d260d243028aef126a27ac9048aa082f7249c4f0831914a901160d580450af2182c2528224808b06ac2878f0f0fc6387c327868f098618f42b6857f0b024d847ff85190d2e0d2411286151e1e1f8c0bd850f0fca1ccc2c1860113a625ec4c69225067604b419c81d1008a3a8a112c6151e1e1f943998601044a263230ac6011331170e0d585c30a26430431886bb0686389c30583eb201a3c3c3f2878d0c9e160c14880f707fe) (ReplayFast.packedGroup 6 0x2bec2e2caf50ee225322bfc0eb23863db2035c57d15f615fc4da894d02fe039c99d8e5515f21ce42528701248e052c08c806b26c22bc22e1c4fb04c115fe2be8afb129a05fc073933b1caa2be439c87010f6a1294286894d23ca3644563457d95ea15f426c8af28afb009c84189fe8acb009c4ff454b8f1a1ccc2be452d81ce05fc99d44fb8d624182272c6e50b9d130e37b8e9f1e760282234d20122e1115e2d9846921dd10de34591b8885725dc296817f15b5109e56c817f237e2b72210c1a3004e07520acc50f02b2130a1e6d0050c7e07721c0cf8509ca41721bfce4117ba4b442274379867e191c0bd85731fce089c8d28543245e49ac13f900512ba051470d92da86cb2a5420243418122023c1bd432b8b7e417a178c66b0a950ba6195904682d3059c0b491de85b3477c73e853b037d0ac630881ca84e31adc519425580320d020f3c3cd086d07961388e7c839b102c20480930bc105961ca8408825f096c7a8402f82ca15fa003c1e5005e001c33581e6800f079401784e3025e0de42a284dd0cd6001c80b850d05b200fc09082b10f5d001e2718101041e08547a78039005e1514335827905d2001c345825521c104be335812f23bd001e24982f103263d3c33584e30d62090c4cf81010baa13742658235007e048404781cd0216461c56c899f189232a45e18ab51a6233b469680c7000d0ba67a784e30a8a191426e866b0a2a1194225823525e638b40e68c71242a17b422842d988ca112c979842705f107962718667005e00e40f281e79cb600ec2018c8e83cb3d3c271866703ce0794343868b0d0a0854107825483cb3d3c271866703ca083c1038f410d0a023c34485c3208a1a820f3c4e309ba079c2fe81e483cf137428a90e083cb138c26e854503263d3c3338645099600fc58180550cfe085404780a30b864bdc15682f9260a1a344cf832315b20ba20d0d03d20be1a9a017c02f09c6199c10186850d1207ec0fa921c805f068401790e08343138c1018100805f080c7a784e30cce1a14343802f15560b6422a402f9e9e138c26e86670d0a1a1c0f2802f211e115402985c6805f07ac27184dd08ca00e40c98f4f03ea07ec33386850d0e19140f3803f1d8612fc02a92f308a2432c0478c5d0c8610bc2f9802f062a068456c817d1ebe40e20d0c39b1a6100be0c981a10702267c174897512ee00bc2ec894c805f358c6048d991a0e00bc6e142e99a3e342c68d8bc304b23bc2152c4730c3d06868ed82e8807300143b584e1060a0a940028511227a068419c835f2506179401c8f410122289482e937080730b1401c8aab07ce3d3c0cb42a5854a00120d0c305000a0a943b581a109c10d7e3358367025e41ea0d0c511227a17940d04339800a080c0fa8fe2858b3c2c01c42a58ed6138a13ec51309f5086631c842a83c71a1c61c4005860a0014335836720f604bc0fd8305000a0d9c83d8421074e03260b48c5a810317fc4e74005860a078c1b2821903d6001414b821500aa006400e810b26ae4c6a002c1e3060a0864336827906b609f435d8339205e39ac0f5836501020ec43458005243e2df4270823500a602f41528cb325e5001635d830507621a2c7a7902f0cda09e40f5838705ba4c140858f81133e006402a81d5017a15ac96384e7120a4a646aa8cf918ae3b2438986f301922f0c0028d1e8433078c1b2827d01020c1419c8219052e085406080551a66006401d810b1906044c66a4219858a0c1435d83b11e9e17ac06092cf1b0608640498a25048a102c6f18d9921564de43e542c5860a1aec817835b06c60e1c79681a91e9e07ec10181f5018230246998d99058a369c66a8d6304b201340a887de8673078c1cb827d0d76159417accc30d19078e13e86bb060a0204270851103c60e9c19c866d03d6171449e92e105ea15ac0858199013a119420292b286730c141d384e120b217ac7a081fb17ea0d7a162c4570816187c6ea84691bc5078e04084e104fa41641828ee700aa3d7400c81e284fb020427141e184b61f7a082c0c306fd022663f8c7b081e31f2040c671060a02040f086b9067102060828089010108d602a91510b99022618283650d72022462d902e811309bc1b283050cce0d8c13c90b11eea39ac13e821504de0c1426e8667046a04cc2a090b1070e3d3c62d80890c7e4d5c97f8e5b0032267c02a8e2d12f2028c89391b70d7e3b6c6aa863484fb199c13c81d50032022431f92fe820b080c7ba408184de0c1463290b10cce191404085450b860b14082809b04fa0222040c1e721620c147ba81fd074e392c30f8f4703ee09bc63281a909ba0e1c04085f726263d0c051839b0d7f36946cb8edb1ac11a867fa8f1b04a11a6e2248ba3081e314467a8c5120e63102349cc9919cd15de2bb923a8c9b143c8f2464ba03e3a3484543179e56093a0f1d18d062e078a31ac8fd11f6149c48446338cce1adc3424631841e168a313c6b720c1068635d906101160f9c93b91a1084215cc88a92e90c4e073c04d8f810341078697681e121c1189e206916f25d1010e02190d68c3b0f3c7cf45e58cda17940f591911f3d0ef633385e32252443c2b8864503d643cc5c783bd22e118560be89648c170ab473283328bfb199c13c854503aa4e4c91b45dd8eaa11422ebce7102950e861a183a08b8f4e1c249456d8016315c11c8c68858b))) (q (q (ReplayFast.packedGroup 6 0x121c258854d09b900b60068054804b117c22e8d8518a63602009c01301d606ea007c00d001e32dc0898fad18c5003e982800d001e4e9c7918d8118c600348a88d79006a33f409c8f411e9e354c5ef80a500de35f40128d83042a35d43f48fb91aed00966a98d790b1e39046bd8411222a252a007cfad001b01ac05e8d7f012600340078d83082a00b2007c00d017a35fc012800f0b7e35e41e280bb016235f46e48d7517be118c36687610211009600680931b0a0094016cfcb1af100960128d81017a35fc22f80a3017602c405c8d7517be344c22084630a9e122a012c0bd1afe117c00680a30126023c7bf8e411af235f4202805f0876009400e8e3b017602c40858d131aea2f7c65b846304be01340a88ee0801b02f46bf80a31af602ec05880b900a2116c20784131aea2f7c6898d791b06016401686cf001a361412f814f1e41003605d8d75017a35fc22d80b91a2602c45ef802d0d9a1d84779803f043e003489c8d7c801b02ec6ba85f11ae6003421f421f817a35fc21c843d1afa0efc2f883f31ae6166c10f8d52805b00fc2318439087a35f41df802d07e213246314463a17610fe1078d52805b10fc016859b1aa5053e0a7815119fa4c1465b443f87e61e0c21c913318c50f5e3588663242a3e6c35443b78392054a1d5c0c30fed0d8e2ba91711ef50ce633284e0854b07247f1857305490c0e824903120cd0a960e490090bd2138213dd3430e6239e47768fd31eee3f7a135c515211d09860bf864a844b039c84a817f0bad086e10d8f8d09e507f632f8657150101be1db843f08c64ae403741df83be07f466f8ce683fb10442098cdc83bf338c670841519b5075625f83f4838b15b44fe41ad80362e4a0acc0c30089026653e804514e50196273854080c7009c84f8038803f009c00f803880c31aec34583970ad5007e0ac8027022a005c00f80f300c241fc08a815906c60d9c032406180c2018c1b38305178e267c40e40658132019c0328f91035904ee09d8c0882b30c14013803900ca007c033809502164c4c2fd4115855a33a406fc027007100be19d82ad19d22db401783051faa009c4ad822d196a48341ad8115074e0ebc0ac81df038a07f480085f503aa4c4c06f80191e4507f618283a702c628940c841df86b60c1408a83a7196a0ebc0ac826f01150566017830506760ab46748b6d1faa256c1158cb502b217d431b80df17163f1c89680b313a105661528a2513a104561378cb5241a0d6c08a81df011605648e491e703fa07c47f192ec83bf32d4137811506760ab46748b6d005e3f5481a900125d9045608a8297005e0cec1568ce916da256c1158cb5241a077c61e8f3f0a8213e44e882070389077e0618305241a0d6c6f0820903fa01f41798159239104561828115241a328c0ef4159805e0c1419d82ad19d22db47ea850f01be05620efc519052e00bc182833b055a33a45b68fd512b608ac65a835b04de0eac34380df0bea0a944e881c50115037e31e86370a062e2a017c02f03f60c14941402f855a33a4182802706b60e9c017833923cd00be06f86bb0d0e0cec1568ce916da48348e48501005d04560f8928281bf0d6c19d8305075648341d482ad19d2058c3b78433239209ea06ac26b08d63c94348860c80d725342b2806b160a035403e8af10bfe180c57f81c9136903560358b0501aa2bcc18c806b160a035406180df148d035606a8aff07ce441c0358b0501aa2bfc1f391150362039c75640df95e603b40359113160903560358b050b06011413080c3160e3c3c3f18e1f01be2bec06a90cf1d62181428c90fd15f2149c57a40d580d6160c1308b05008a2c1c0618f0f0fca152c5798601136a0d241f584df01a9037e035858304c22c140228b0701863c3c3f18e1f0c0226d432780df0692137c9998a9881bf01ac58290cf1d62181428c851d21fa2be2035c3d715f6037c563806b0b86182c58340df8afa037c28a91e5022a45b206fc57d0b862c1c1eb8afb022a2bcc4a6817f01d2192c57c80df0c9a45b206fc94d15e60f5c57d806b022a2bfc56380df13fe3a442a5875881bf2b1c1eb8afb129a05fc57985c3160e03a43258af90afa04541128a4722da0c0c0ef80df0f5908961eb8afb030a045457f85c3160e2a3485a851d0eae17fc57c8e1f044a2bc21ebc53f158e0c2c4ff83d7148e0a7426c8af324322bd229fc94d0d6e01ac08a86450b8a45b47f68257153214fc4ff45c5822a2bfc28987d68afb045485943d78afa09bc54c406b822a45b42e18b0700d6291c1a885cc80d70d240358a99022a2bfc26f8f3280d7045457f85c3160e0d3c563830b13fe0a7c0358af301d6421c300922b15f226d432683d681ab2b1c1a78a98818b15cc1139115018a060c06a41158aca170c58386351532045457d85c504de2b1c2f283490c173a443ab8e1f1e0e2bd22f2c635153217142f2866720c21a2430545c5822a2bec2e28a468733196c17092e51d25045631a8a990d6e136457985e515ea170c583811520c2291a08ac0eb053a040c9cd86ed0e7e0454844900f02f20d241cc8ac68c6b15f403584dc8bfb061c74c45e586122bd42e18b07148e009c4ff81030bd20c4456387f30bc306c47f145cd8692319456345c38aca173457985c3148e0a7433186b1256a03ac398873d15ea422424f92870f3117362e18a4709b2) (ReplayFast.packedGroup 6 0xef62b9931c8777020c34e41aba13e06aa130c0e904c107561e081d4870716041c140bfa12602fa078ca5d01e10ede0388a1a85d305b417440838c26020a1d0c4fd1f490e7e6778982855715cc15543818c6e1a7a1bbc57724850db620f917d0e610d6e073924686b32a5c31592bc86af0ab405b85de843f17a491f83090cce191c2b9909f1d763f8c7cf821f077a10341c083bf0b190d562b982868683030c33c43258362038c8d482c486030724152815284db030c7874229a08a082427f41c5860e0e820a2c33f028902ee14d864281531a0c3328475017500d63088669006a02a2059c291068648341ad830507520e9c8d686bb016609b20d5c0b7018906663418c7e817f1454678409f87fe0712008c0110a6a02fc99582290a1642348c991df013e0d520b5c9810bb225f204fc16d0b160662008c0bf265606ac29a809f011e13840b58011202d027e05f932b045242341aa8619013d05c60b88c22845314d4285846d08e6161a0d5c0bf15564caa04fc535013e44bc359926f1d2a1ab431c939d207617da0c7d123096d02fe05f926f1d3e423405c81be819b142c82540bf817e02e429a86b30d5a45a431c939d02c642340df40bf835602fc04f818f01660d04383904521c102fe04f80bf0fea03320c7c167013e063a066c0bf0a6a1acc28591690d5a18e4139850308f203320d5c09f0a6a1acc28581ab017e08a47f7833f20b61ab41398faf019908a67d182288357191c04f85350d66142c0d585070a06058c31c86ab0c1e0c9478441ab8a6a06ac04f86b30d5a3a5431c939d20764dc20d5c4790be218643838573086a033405981ab09b23b32123c247121906ae28586470d661a3438381ab02a6072404f8027211a14d42858469068d06ae3839097011503368468535219a03347fc939c813f423429a86b3013e06ac0c59335031a288c05041aba65602f40d542d78bb601aa0d5c707013e125c995409f8a6a13a4285809d013e4cac2368584813f1acc04e8093013e14d4274850b0b0a11e40d586ad0c5e0e7a169d25102950a669498e6c851704641e64287a012054a13dc6b521e9045608a8044847b198c270421fa606167a0fecbd1190504ee683813b1a6506ee0dd834683db047c13d41bb86da48ca0c8c18d0316053437b80a082c33d8c145414f804e278209ec7a126d5046e07480e713b502a635a86470c22053410e8669015103960e480c4816f15cc0ee81c303a633fc21a802880e3283c0178a071c3a1f943c683ff1d5100be017833d00e2285c01783b6815f0b4c5588aee80e30c04017c02f08ca0392017c02f142a02dc50b8045206e283c0578a1301860fa4038867314321f943d1811b00ee074208dc851215e065c20f84911c16130c2938a1c80e302dc50b856f008a02bc509802f142a283c2519037018601c2072c0b7142e01140578a13005e285450784a3206e030c0728a190ade01c64ff83fb0ce61f943f187db1ce644146338519143a41ec03889f881cb214405b8a17008a4bcc0178a15206e02bc509857906de07b43368a0f01860ac43398a1d09a61f8a017c0b7142e01140578a13018619e43f287ed0f461ed4507854d122a4a8478e818513d600bc4fc40b787ce441c0728a150cf2283c3f687b507ce02dc509891502fe4a82072c3e7016e284c88a9107122a145432480e5141e40dc35d90c7094619d434689eb0fca0fdc08f87a3258903964fc8071143a40dc50783e70cea1f8c70f87e50f4602dc50985270946497416b84ec815f129448a85150c920744022817b1ffe27ac28c80af0a6a43044d340af81862dec50a4071922a05f40388a0f0c7218dc33589e1008a285c1f3931d229617542124071815e28545078623122a01c421c884d109e19dc78f87e50fde1e8c3af838d0692097435585190a6a284c2518e0b09de1e5c23083bb023e046c7f989eb067e263414186da815f24540c28a0f0e363c44509851921f101c621c884d109e1a3c35986b5142a27e40a7813d05ba030c33c87e50fda1fbc37e87b50ebe24540c28e9d21a615541c8851902c2097422e80af0dc21b7c79087510f561b3c1ac80710a3643e45094071830a14c475a811f01ca3f6411e8070829f1acc50386b513f22854343868f122a053c5078e1d0d8e1fb41e787b521fe44820a7c9f9122a0614426884f1426053c16e80c30cf2434c3f287ed0fde1bf43c687b50ebe0ddc8908e9d07220f3c240845d015e147c12e84550dc201a43a89245028d053e5098915140e278432a8ebe827b1ad40228a1713f21acc50a83e7122a02dc0c28a130e36283a09cc18521a619e41a48f870fd9042602091e2817715c42ce8fcb15f902a614c8c430352290c397406f8ca21efc2db403d997a286a01bc16718b500d635a9174805b19440fe40258a921502009c019056a401403c400f890601aa006c00f1a2600340098d7f0ad23b940c840139e9e004c6bc800f1eba344a009cbdf015200342208013081e10546bd8d83041e015410a8d53003a35d411c90bb07b61b546c286c304be0a1a009cbdf005a005c00e803d0076354c63180351b06163c2208031001e344c00692cf004a01bc3878767006e004c1ef406f888202a40078d130da21e1c7bc8487027a15341ab8cfc806b110401880a9042a35d485d86d10dae1d9c3c48c611b0a0f6c6bd845b07b2)) (q (ReplayFast.packedGroup 6 0x1bec73c8ff7019a232206dc0cd01be016c02f883f111a3fdc3d4870306b5033606d80cd0916033447480df004e0044402883f08ba2852066c31d11d2037c02d8059069e0d7c06686b1029221bc19f8c3511123fa40768eb682930d3c0a488e9019a11767ed81850e061c043dc875d071a0d2422e4149819a0d7c1a7805b00b2117c39c8701096a052222fc4b51d0903361af834f01b6118c06688d886bf036c1af88ec819b0c7406d8885067e0334474435f863a23a432280110d62117c5578865067e0d7c7f6445f91d21ac4331834f063a191406f845f0a1a3fb44378fdb0dfa3db222fc8e90d62198c18e80df08be21bc2bf887488bf23a43588645067e3fb41af8868869f0c7406d88e910462024358833f186a0d3a1afd25509f247f21a7c0df1016036c4118011102e23a435886630afe204218ec0db069e0c744118027100a46143a48011102e23a435886631ed90c7606d88e9063a117c1af84d911b10d7e0138011142a0d7c25ac011004e039c50a445f863a016c02c845f004e004450a91f11651117e06d805b00b222cc22f874d0e023fa4245445f81b64614245431d81b60d3c474805b00ba3f6c37d8eed230a0c741a4845f0917009c42b445f9fb61c0c3dc845d9772477a1a7c4e701be016c22e880b004e117c41f40db81be036c44942578bfe224206dc0db00b6017412b8fdb0df63bb480a834f114617fc43e81ab11b9120e2ff8866869f016c02e80db04ae3f6c37d8eed202a05ec43e425784ae05ec0d5848a84af036c40484870e921d641a78e9081b723a432280df00b6016406d880b111e1adc2858fed04ae21bc41f91850e9a1c047f484d91111036e47480db067e05ec0d580cd113a17fc46940db91d2016c02c80db10122abc35b850b04ae21dc41e817d01ce050437f878f214a136443a40db80b6017480a874d0e0223a424184b5109e036c46a44b591d2016c02c881b11aa3fa426c88ae891720642ff880e890f037c02d805d10124054405427191d2037c4378887111e4614138883e89071adc46a414782fa051a23cc35100b6017c7fb8f0d265111d6413860310b911a66de8d2d07123682230c0eb1651111e2d98bb28163015c05080b1010d0cbe47185ff11510c862ff889a853317fc45141439df620ea06fc0df028623a2137c05b00b2200c813882e82870c2c26c805b00b2050c422881101ce0d7c43a826f2302217a0a1c30b02862014185814301d60d7c14c87950e764ad4404826f100d0a660758ea91025050e0a186ff1cde1e3c14c80ed22550a6685288468287016c02c80e90291037e0a180df05320c840bf881e8643037c0a18299119a009c42981c51162009c0a180df0532233442980590c920c84477881f044a14b4435832f11010c8602d805f1fee1e8c3d8901e8533009c190884f00be016c14c84f10a3238347fb8059118241ec23088128533016c3d287a90f361c0c3a7835b230a42c4472881300be128c28d82991d4e216c137887086430c8445a435fa00e4612190c84900b60c8443c91850e9a1c041ad88148643212413788630ee220520a1c0df11ae230c45b84a300b6017c01384f3142a1ea43a79185155e09bc0a188650cc6498428c9248828723641378865028622da0e2c0eb1d2d050e02d85272491037e0e288e901be009c137805b00b20c847b7850f06be111c0bf80e902861bfc737878f271a12d431582bf10820f44421444780be0164402880d101e03ac24183d109761e042234461844a21821afc05b00b228544329181102d0c8606f833b0d720c8461a8b288643037c013826f06761ae461a8059108a217c112881081bf015c47688d510fa0c8406f88688643016c02e82a306a60c843a788011e0e22f2160c8e500b20174160835f17b62f842f885a917cd0b0647282c100b201745f885f102e10d7e02c85ab0b5a306c2f886f48583017c02c8c1517c5071602d8059004e0b040e2885306be22048c2874d0e02207c7f481491162038c80b84610c921434727883888c31804470860307ce229a1afc6b5004e0cec45f881f10a6016c02c8c35204e22c20e2c027038a213a183c027109d0716331802700b6017c0e2823108c211a423a847901ee0c1c13792611ede046c27c84f7187d0c1e013805d10b2279c183835f035231aa23cc6450d6a009c02b850d218e00e442c4475838a118402d845e88d31184231c059044911863318601251a20620e2c81b00b6071428691e51ede20a422fd1ef06b5071602d805908be05240e286fe88bf03b445741c58f1e39bc02b8e85057e18ac25a885f038a20b2160c02700ae016c02c88d7142a205c1608833038a460443242c1804e285440b866308be118402d8059165203b47f482c10dfd11860138a1500b601742868f6f1d0e2aba22fc1b5251a234a22ec88d112e004444743cd844e399c1e687f90bf1005e00b8f4c87bf0f7c50a443f9dce132a024c20b009110f61b383051f4d0ebe1d7803703c510ee2ff8a728237046c48f80eb12150e561ca8404884b15a40cb41cb8cda072a206c5d900d50386335833f24aa0dc492991fd02de038435443f7804e0eda1efce55155d0f6e0138a1484e708347cf40f5a4960a6427580f483cb09cc0f2425982d24eaa0cec259033a3c62125c24b1da10c4e013831287b318941e0c0c30ce90efe1848027000d) (ReplayFast.packedGroup 6 0x23142f8832d09ea2f6406a8bd2810f145402b806f045a423c70b805b00be035c2268c3f057633ea03cc06f1dba015c116802901a219240a38387015e19c402d8059176a2eb42f885f306262eec1b780d311ca0bac1e28447174d01be14e8629015e015c09880b100f2021c0688f5900520a1c037815c8163015c02d805f00ba34042fd80d11eb101e602b8429089a44540ae806f0052034403c8ec1012202c20aec163015d04c614e86290a2a02bc02b8f0b02620574226908f00de058e022886682bb017c02e8d57057631b2098c05900ba2f3c15d800a80df02bc0618057004602342c081730302075c472860500dd049e0a0873300ae0afc0718f0b024e385c1c180af008a2372093c1410e66051c05782bf01c63c2c02b82810a2a04b432483870ce2016c02f84cb0262049c226815d01ae0c4c0618ff10bd6342206bc057045a00a4226815d045619240a380af00be0c9c86b832d01ae3fcc8a9915502e2030c7f881630c6e0bf41008db51bea0e246a441638126190c2fa88950c3d05760a3805b00be340c86b832d22aa11a2093c057045a00a411585150e6602bc15f80e30996067c140864900b6017c02c816318062eb42f885f308523f2c193832d024e035c6058643014230047f98bfd173605746038691099e06bc02288b8835f2814460416380ae08b40148733028e02bc15f80e3050219241c3867102c614cc5da85f305da0c4a0b1c057045a00a41158733015e0a04324805f00b20cb406b81710186058c32182fd0be6080460e4171828e0e1c12080ae82c702bc33880c30cd619b48b382eb09c62394057867100b209f430f85eb02e104c60a0812d1dba016402e8733028e0afc07185150996015c1408f0b033e021c5f582991eb200a409881af02da058c0fc8bed17820e245f4429980ba016404391c9172e051c1c3812705323bdc5e042998e663a6a140c64105360afc0718c4b089649aa096c14702821fbc3af873300ae089c0968543059a0cfc0bd8515028e089c02f805d03620b0c15e80e3053640147f082cb06920e341c58281208a43a48e484cb089a044c65f412d8e6605040578271067e1f8c70f8057053230d403e81b124720af414d90051fc204b41a4833711321a6430290cf065d0a660578299036201f214cc733028209c43d182bd0c560a64144c05b00be13cc4624271818a06c416182bd01c60a6c05f826f8356177a131c8431fd2203a0e9c17b004e038403880ae828322bc013805b0dfa01640a0884e838701f405740bb8f461d240a3805700b6017442580df0c8e15cc0e981c306ae41a441e901510ae0c7c33580ba84af009c41d4147815e095c4348655028e19da12bc0af028e0d020a4c05f00b2017460e85f117e1051e44987e50e92051c0a440e18e921bf402d8059230a0382112c8672422212a0e2c87b109504263d1874900b6017c06f81c5230a04220e2c7a30e9221d48c280de829302bc33888dd022a21f48c283f6828f009c3f287330dfa018c057805b00b2213c4348e8501c648440d891a9058a22bc0a0cfe9103504267e9887881bf016c02f80de81db1d2402d805d01da20ec8ee883c81db1d248c287330dfa02bc02d805910b220249088fe903620a1c43a40e19fd2202206fc8451fa6212206dc0f70c921fc2057c0df112602bc06d80e1004e2092070c0db103602bc47480df00b20ae40708833030a064c0738225104e0c2402d8059178633b40848c4881c3036c05788e909b209bc41640db804e213c40d817d01b6016c02c80e702821bfc3808e6f0eba0b0c46a823b0f21036e183881b11d2016c02c817d01ce18040a086ff1cde4254434862711b903363a38f16815f23a402f80cd015e009c358814701da036c40a8817100a204c70687a50f5239bc3a7918510120cfc0708ff3100e48440d8807a81b7033446480df028e016c02c80db111e222c28d84a302fe432206dc0af028e23a402d805f00b2052406d88b68293016c02f8fdb030a1bec3808e790eba4a3c278414791d21364076c05b00be051c37f86fb1cde39e4776814911d202bc01380cd102a2124455918501da21e4742833f10c60c245024147804e033402d8059038a051c40a88491fd222aa0e2c0df00b60164405883f1fd222220a3c05b00b2051c0138805038a2042057c0af1046037c44b80cd11a2016c02f80591182036e2518288815f036c066805b00be095c46180af0df639e413188b6815f036c12b80af01be223c02d8059028d095e4748ebb015e033406f8257111a23141388345067e2124789887884e303344748a710641095e05780db04e2095c2ff88b884af037c12b805b00be128c02c828982fa0a22138c8e901be016c02f831d110e29c419f827111161d343d38262863b016c02c831d0f521c0c0a3431d80b6017c13188bc82933f4c45740af81b6205c18e87a7029202ba18ec0cd063a2052057c80701b6205c06f880b019a23a43a687ff090e476419f82270c0a29c40574149819a205418e87a702910c7602d805f04c6204a0a4c8e90d6e033440a864500b6017c3a68487067e0ab47f68a710a22203c2ef88111cf6206206dc0cd01be016c02f80db1016208c40a8ff708f21ea4403875f0e9e121c1568fe106923a4206dc0df019a016c02f805901b6234444b81850512128c46040db804e016c02f80db1fb6)))) (q (q (q (ReplayFast.packedGroup 6 0x467c8d74087829a012c02186470ae6009c32182b701a6404c8d7404b8086053432381430d6a009c0a9804b003e15cc1548477059e069c35791aa809705340a9808700861ad41b086a924c21c947b886470676050c01383a11cba069415a90c70a2e012c139408780861ad41b0816d24c23dc40a6833b028614ec5c880a1031a094a021c14d26ce009c0878087029a010c0a98143026646ac0a6804302a6050c35a905d03464aa41b4816282671ad419d83610409021e9b3814d004e021c087c40301de08f2043c14d26ce062c0c686b5021e447c1cb855f010d043e0a6804302a6073c0e093670cd6062c08786370286009c1f880f70b3a04cc10682090e4104ce8538133263e00a2021c14d26ce18dc0a381770b46010c2124147a6ce0534853863702e606042ce85a3041a051a0c0c14d02ef0f9c11e41738a261ad41b4836b0d4642b20b8c6311f3d05be92f8f9e82db1aac23f86a882c70e04356414d803e01140a685bc81330114338807101321b9c4be414d8c22058c334814d0d6a1aa41b08c8882c7058c37b8669029a1ad41a18611218a15ec7c7819102da0ec40f983bb00f905b6146829502d9058e0b88361029a322401386b502de01141a193631fe6058a0b8c6690d6a280a0b7c14d028641ec1b3893d1ca210f20a6d367029a083c03e414da14e19c451a85130dee06440a6854709c21574324827b1c9e1f3a0a6c6f7029a19a424892c102db14ec5eb416380fa06c42e991f302bb10ec52541498cd20ac20a3c209074d050e338801109c503f607e8d8a828308846fc4131869a03ca07ec30d01f901060208456825b010491e412780821b0207fc04101fd04260208f28802b010400a40f380823b12076c539060503867768e79023e086c7ef40dfa0f22baa06bc51d0a4e296a06ac16d02de477a067c6831b6502ee06780bb14d2009c50984d9166a37cc59340bb819e29a45a9802714261ac43318b4901762b5c7b68733212a25ca05dc0bb169a45dc5a940cf96a602ec27d8b4c81772d4c05bc027142601ac05b8b2707aa02ec94f929d036a0a7c4e4847d155902ee0138a1314d20a7403580b7164e0f5494e40b78b06232c26c83bf166a29a426c802714262d243b889728163482459340af939218045a6408783d21ab203cc61d0bc2465a02fc0eb238501766aa8189046e3562002c0270009016e3158c3080b347cc09140579fc2089c1a4838f0e19011e289855b0ace136402c848f0ad2191c248856307ce092c85782a5077a07dc2cb9199008e424c32387f101e60344067805b0be2015c01c81ba80af015c337405b8bee0914356927280b3191c5bb82d10d19015e0df92a302ed010605780410fca0d0443480410fca38640574041804e035402080af00b2015c23e826d0782194c460405780ae06c406a8059015e01f40a38387066202d202cc749028e016c02c805d028620f202ec05900821d2405791851c32216202cc0410e9202bc1e08653108e461443b4057808202bc02e805700b20354399808700be01e441d885d04e2120a03cc73300b2021c02f805701aa01040578655242219d42ea8045109615cc0d593190861017e422921110bd015e02f808701aa1ccc0a38387015e015c1bc8078810f03540208733015e11f413683c11c26215a02fc041015e017602e87490e66051c02d80b080b3035402c81d3010d016602c805f00b61e8c7e984b101aa1ccc08480df08fa48444314087816e02ec05b80410e6602bc043805d80ba0f0205bc05901ae0354399805708fa02dc043405981ae035437e805700b60164093812d01c202dc07685ff10963fa440c40ed80b6016413140e1825a1d2407081c50bfe210c8c2887281c3035c0e480d4817715cc2c180d70962035407080bb01d904b60e980d4824f017c02d87a31fa612c40208733015e037c468921104da218a06bc05f00b61e8c7e984b101aa01040a38387015e070c0e980d70212234413680b481af12c406a833103a6042206ac141004e035c06a8837109e06d446e40d581ae035430088dc81af010439980af0ae60a1c0d880271c2a213a06ac0410e6602bc4129211057a0f6441340b181623bec8c28256816320f4908885880bb1d24399805b00ba189418f82bd1079021e0578079808a0892020c041060d01be1f39114808301043a4918510f901060a087a30e66016c02f812d008201bc04381b105860af4071862b202e01e430184f3113501e602d805f00f1021e02081c280df010409680af0282021c0a9806f0c0217fc4154087879e1ccc0d882bd24220a6c043806f08ea484c05780c30b36017c02c8149183a3024720905705820bac2cc4087815e1ccc15e862924221eec30085930186209a037c8350c06227a020c12d015e0ae40a0873300b2017402081b1242201bc1f483e7045e10840ae8b8101862fc41068bea80df0504399804103620b0c0718c4b057a18ac02b8515025a132c80b84a922e2021a020c1410a2a04b4399806f07d244547518041085e021e3d1805b00be021a020c5150e660fa475187a300b6017c8578041202e021e144860100f313cc418406f828204b4037842d07c20bea037c0570e66050405782810a2a04b43a491850f461eec02d805f00b2049c314862b053a01bc1168e1700f23c2c847815d079e030c0cf808700160aec2c98bd5174a) (ReplayFast.packedGroup 6 0x854099804311f104ce0d48545030503e6331832b24b20404173813281a7034c07c4197804e2714595898b1be6420c4cb91fd134105ae2ad921508e6464c331916901da009c85385bb017a4b040d38f9706ea0d1a0adc5e724fd041e6b38239181d03b6076820b041e0402076c10701d904a60b5806a820f084410a810081db198c7a7824f020e03b48b282c71e9e0924331824f020e03b490a916903ae42fc2a385f1092e454422940ed802214ec07641079e9e0b1c05e81e7032e0b1c7a7824903ce466c05e86b7017215ac28c84d900d6024c11880110cc6009c2a681730252090c0e980f70d36041c341802702af03dc1ff8088820f041c33182430146023c0488c47185e0dec0ef815705aa01344af80570fce12cc3c58e791f56056c22c81e904ba03ca0f4cdaf082636aa0adcdad02b634e20f3c05309b2079c1f785e92629079e0478091054a04dc21683f483af028482492aa83a7198c013927f0db206d20e2c01100ad050e66181428387330c0f341c199861df20ddccc31c9906d666183648367330c10c41af99863fc20d5ccc30b29069e6618a36834b330c63b41a399861b920cfccc30d4906466618bfa830b330c650418399860bba069ccc301a505ce6618fec82c7330c2b14149998645720a0ccc3218104e666190c68267330c1e4413199863892094ccc31c9d045e661864281df19843bd40bb883e42ba058cf81021612a42654059a35e00f6058803d0392083c2b9931d00b102de20180ee80b3016405840b588de0e52058c03d0ae604ca04cc50f00ad00f60228099007a29ca04cc30b013102be29b8129028101e60758078812f06cc8298fe502e6187a02fc3d500d5015e035805700be2d4202bc973016e039c05780570a9a101c058809702fa19dc3f686ef022d025e02b854d080e025c56a91b503620d52058c973016e039c04b804506821fb4377811702fa2b5a057c4e100bf017c0a4817d12e5017e05b805709b202c40578b1f00be1bb408b40af812e009c02b84d901ee02dc05880af0d061adc08b86ed188e02c43998e850f1a43c452840af98923ebc7a58f5d1c76453c0444071815603ca02bc097004e015c5a48ad7142625cc4638aad030a01c45a89209164e02d40d8807d017602bc5a68231008a0d043f687ef166a1ed43af806b1e22155474583910a4a1484242813081770a9c63a8f0a816b0a7c78287350e760d2c3f7834114d101c60138a13155a025c56b89731e2602ea02bcb49004e284c03880bb027225cc038809700ae17a456b829d030a0d442f0873480af04e44b9809700ae46f456a405782921a3c09c829d12e6015c04b818506a21cd430083fd036202d44e44149812e2b5a09cc05714d101c6013897300ae29a45a886e700e1015e02b89c9012e2b5c5a48973030a04e45a8814916a60e6c59a86590aa640cc3d9860106921e6c5a68573246a0c24564405782722d44156830900ae0f948e4900480af05245a98b4f0cae025c56b8b4912e60ab41cd8056829304e434780bb16a104e60a4847d029201ac33591af06821fb43da809701862b5c5a48973015e06144a485530aaa04e4588851909021a248e98e690be2494a0a4cb53012e25cc5a483410fda1ed456b818520222cd20a3ccc31225025e00f80968163039c0758958812f025c0588b51008a2d32058c09716a202dc534897301624e5415340b1828e02c205bc0271425025e0138a13166a025c6f98a68812f025c26c8b26812f2cd404b8b53185e2d4c05b866302924a34533414996a602dc331806b0d72040c8588311251a2d2c0d085ca812f1a3c2a086b9004e0524291809713ba040c547816313d1025e0a485230d1e150435c809701ce248459b81031262058e19d831123da334a04bc5230cb201ac0b1892102063a143988e7309ae0fec04b41638a4619640bf8771249a40cc3d883490dfa1ccc923814b057e395408c823f0536289c875899482931ae40138a1512de299414e909502061cc42e0873d02f2058c8448aaf06920cec9574097a16225c201ec02705ba00f402289410dce27d2011c581004608b41598097030647d201ec1490ce2169c2f582dd029200f416b91af004e067c0228a0b0a2a169c338806b06fe06420cfc2dd008a2cf401e814905ae46bc88c80e31896169c16e867100d610240c8c3fb0626375201ec07d0362009c0a4803d1972174a01ec1b10b4e19c401e414985ba01140c88b63029217547eb87b71c8217220a4c2dd008a01745af8cb9036201f40cf866906ba080c0a4419f85ba01145b18191804e0b74022867112fa46f41db418b815605540794189817a3da20c0c0bd0f9105de0618341221a106a01ed1f3007905ce111930904a1058e32c83531d01054e0be90a521a242d20a6d2dd1429051e65c83252231050e0f5866d0af21392099c287235d043e10582170b3d025e15990f680b306c401380590679021e19184ae80c739cc39e829d2482040c17285b109a9017601380708097264c4c389b7059223da021cd5500ba08cc5f94035829a0c040a68063029a427c02580430c8e050c35a803506760d84392824d24c23fcc35483a11cba0ad471f8362806b009c0a68035010e0a9c2b98287021e01c404b802700e219cc3f2873307fe0afa087c6550ca2294c4ef83191249021e0a681c100962a240a6909f010e)) (q (ReplayFast.packedGroup 6 0x28c2037c005154501760028a1e80b3001453e4047800a245a01cc00512d500d60028928805f2cbc002d1af004e001402c83410fca1ccc01a83e724ee00e40d881cf0102038c161802e807b011c0764039a35e00d40378004806b00d43018953007a00e41c9403d80fa06c402c83410fca1ccc07382c2806b46bc01e83410fca1ccc01c8027006a01f419e81b10586039c4824035800a46bc1f3857302e1001601c8035235e001403a8439007a0d043f286fd0e6601741e380af1202039c0be82c30542052c3848f8a815f00e48d7803d006a0f1c02e83410fca1bf400280cd12f901d68708039815e01d401c40af818600e68d7803d06821f94399803900fa072401380af0ba5030e8d7803d055a030c1a48fe0818746bc01c807d039200f406193670a220cfc1a087e31c3e071c08390cf1d62181428c8227254e3f941559201135900e601c820b00724d9c0e380d309220152069c0d3007207248d7803d018601ac28a8005020a0dfc9168dd5099209d46628f4f03f904168d7803d0072071c01384650a2a364c0de8e17035d034e8d78039038e00f40e481f70366009c23286710bd63e3c0d74039a35e14540698173020a00f41a087eb0eea1f943d180c300d610e401a84b1000a19c401c8115021e006401583e900ee138c22a8453090212447a5841f0bd610747d6855102ee112c02b813504ea0ed424e8bbd02760f7427981ff0ec6047400a8ba0822b4c9445d8d93036e236a087cf950ce204148d7803d004e119497984e30a2a034c71d80551e9e023c049849108aa093c228856b03aa10bc17885f3022d00e68d7803d004e3e3c087803908ca4bca01cd1af007a043c32081050a2a034c0b980c30896038c01c410fa35e00f428a8f8f03d619b40878019003a0fa403b92ff08a6115423681cb028617c41098316821f46bc01e802708ca043c1578028821f46bc01e802708ca12a40d74107806a00144bf40d3820e1a2406991af07d20152083c689235e14549b381631c8d041666491ae81f3129402b4039800a46bc0138ab3213a00ba01ad1af007a00d40139063007102be03e8fbf015d03ce289819e815f001455940ab822e414c0ee83cb067e0774113819080eb46bc23e803c800b17fc0024045a02e015a002c0ab00ea160c4528acb000a0112055c0ab00ba01d4022807d14420d02055c0ab00ea2a72055c15900ea041c02284df0692108c4a940818a2a4c94847407580ea041c0e38045055e01ac06183410fca01740d88cbb07aa0f3c2e880e30e663c140408aa110fe09aa040c06b008a030c1a087e500ba01d40d88cbb07aa0f3c2e880e30fde1d7c0838231067e0ab423e811502f6089c80284df00ae0b2c1a48e1b22962b34598838d071604141d5852b015622b40794075820e020427f807700ea0152040d0a70282020433880f9008a04dc08382af0a2a138c0878057015e02442a8410f808a0d043f2873300ba395478287e301ce16240878968826f017415c80f908ca011408382af00d60d043f587750fca1ccc061802900ee04dc24081571e0a164420e41578282020602e804506821fbc3af87e50dfa030c21c8a91126a039c0be84230102174207cc05d05720ffc02e804506821f942e881b10e66395421c810702ae257c55080f901662b320abd1c700b904de28a89aa815f00642179069015e04dc03a830e820f041c0a0c01f008904ce28180568263458402b410f8ca60f8a079c52904be03ca083c0270b0601141a087e50e6617fc0e886cb078e039c16180f986821fbc3af87e50dfa030c211817d010302041c840ed9dba1152069d18f00f9033e1e8806a819b05f407382d28113033464d408187123b7a030c5130281004600885390a76429c03081e50ef1018603085e902b61a0c069816b00d61364076802701ee28ac044406180c20404008903d03fe3082030c0ed00d605ac0698f4f0202082c0678061137a445404040cf81f2041c20a840f183235bc11c80ce820f07a40838413182608e46b540f981f2043c2088dad1ad208e4608410f9b6e35c411c8c1e81f3305c6d882391ad9034e26c806101a60f0c1f785e9021e0402069c03f07e10186030809102d642a40768663004e1adc098872305b20da41a3406189b201840b590a9002214ec29c80a10aae027e7a780530c5a1152030c5e90202012e1058fe2802300442f4804b16ea0402025c0110bd2040426c804b0a2600fc1059314809705ac35b81328023004490a866322d20dac853816b00c20c4437c81be802305ac26c86b7030603b476e86630d6e004462781a0802303b401384d901ee03e408080d3185e4854331916902d601ac00880570d6e077c1088ef9041607fc2b5851302ae012c04f85ef2076173c34d812907fe322c246894e8097009c07b88f91382065c64583d30095055e0b586b70202198c8b48ef90ad6144c105821109b2009c07b80d3185e485403580ed002249d40e185f105d2027c34d88f911f6458c25c40f9a42a05ac03584d9004e1adc341832b01f215ac28983ef02ad03e690a80b9214e05a40df40d38612040435b90610406034c31f8e9f09b2198c17c87af1f02095407c40d38d6e05ac26c80d320c2060e1f7851302673d742b540d3804e198c26c80d3061203e60b5806b0cc645a490a80f91e9e03b435b91fd004e13640808089041e) (ReplayFast.packedGroup 6 0x9c0b840578cb21a5c28c85270261011e51e80890a32149c08c8130800b011c0c18059000a009c01783b7008e13842f580c10a2a0dfc034805700ce05ac0c98d4480af043c013805680d3019c09d4005800a01f2023c00500ce110c3e7812509c5001601780051926138c04381a6800b009c01784e10a2a00140c185eb018205942b7814b00ce06f432e8dd509c60c4c35981c506e243748fe84a30c0a14642da879d09a10096041851501f206cc012804680cf000c2714059837a052a023c1b301f204ca01ac1b308a100a601a81b7032e00a201cc5ed036d00be01781c509c500be02387390f2600e4017802725120eda023c039005e08f4045817b004e0edc087804703da01f201cc17b0116009c1db803900b201f408f810e80b315cc0ee833f04e2107c88f87311cf207a201cc14b094605ec2b9808b004e0edc01c81dd06da09c201cc07d0296128c0bd8027076e043c01c8027076e01f414f814b011605ec15f80e300b203b40be8ffa80c745040b6806480c32cfc2938b5880473d3c27f82072089004e1139063067e018431f82b50bf6018c19a80230026023c039831b035249aa011c2270c7e17dc8299063067e13fc82281f11c660a4c04b863f044e17ec06880230255018e11380610c7e17dc82985fb20c60cfc969902106523dac098801309fe41140f88097004708a420b91028027004c0114061844e0cfc0a28fe112ba0244964827f20ea41142fc8013885a004a02ec29d0cb61cb202cc0bf02b2144405b837707da0164935826e80b3144489e813b076e043c03e817100af07140b48f26808f15cc0559205018900d60cf81a9036d00b694b80568007009c04f83b7008e007c28986bb05ea0cec01a809f000607e403a80670e621cf402c8061005a060c0a59219211201bc8cc8176805b052c016873d00ce4864844806f00ba06cc0d74061813e000c00f804700b207e428986bb05ea0cec03a8731038a08740c180f1029601762518062808f00d40f0403981c21cc201ac035013e043a01ac027013e0edc06181f90d7600e401a8e551d0a0b0c0d88047028e02cc08e404780c202ba01ac027076e0d0c0fc86bb0e621ce477687010376018409e817b006a03940574039803e027c01383b703f200e43988e8500b100e604f80c3004e0edc0fc86bb008e00e409e81ba808f0b0c898807480733bb41a187390e0200d403e80e5032100d614791371d69000e04f8027076e027c01c8003006a0c1428c81f90d76016402381151d0a1cc473c83eb037604dc09e84a11f563cd4277841f051602ba023c09f018600e401a830500b20a741a181f90d760fac0dd8559075a0d2474287310e721cf43c9908903fa055a01cc09f0116000e04f8035060a01640ba809f0a32009c02e800302b6011c0a0866102064adc08f824d020d000e28986bb027207e401c800300d2050a01cc03900d3128c3cc400383f23a1439c87010e6239e479a811f02c64604278800300d202ea02ec027013e00d4182851903f203cc02e4175806a0c140e28519004e027c0fc80f300b201760ba805d020e0504151835303ed05d602c80750e62034c133807c806b030c04f86bb0402144c01a8fdd074e05e40c6856101e627441fb81b303f2043c99d807c80eb019c15f40358186027c01381f9069201d40e2872106ce0edc0338035057d01d6100806102ea080404f801f01e60e1413f827726e205da01ac7310e7a3bb401a908902860a3c01c4035806a0a3c03a4201813e022c35d902f0ab206ea0fec0cf0975078604f808a8187078414b91510185078604f829102ed027e26c90b10622009c0fc809f0bd203dc0ccc1fd1905027e26c90b10622009c0fc86bb070e03dc0fe8c83013e31ec10081990ab615a45ee8c81205e312463e846702aa014476e8215041e080c0058c6f18b2078400642018392073463e409f89b20fbc2898ec3013e45420fec1fd18f64b4463e81c71d8631fa0fec1c3037e31fc5ee8c7c83f3009c0f9c1f307fd07de0818e7480b7016c73a41f389b2009c0b441eb89b2109a08bc579022d07a60768e0d029504ce0b7813283cf18f471041e58a460d441ac41dfa5a62ac424c415d85b605720ebc4e10d6e075627083390d0907462389140835f03e409941a18c2e06bc0d0840080d7106403541cf883601aa0e5c3f900d50726207806a838f104c03541c3882a01aa0dfc41100d506f61fd806a826b139c09a40578a0a015a0dbc50900ad06ce2178056835f10cc02b412b8256015a0d4c43500ad068629e8056833f12ac02b4197895a015a0b7c50d00ad04f62858056814b02947d9410580220962068cf8f0279030e2b9816e81031454988403d87ce49dc84981cf041a072401e908e80df030c082835300dd01ee3418d2a80ef3eb426584dc80cf0a7c14e80748047481c03d4013867e008c0338077089a00a404080d1002506462ff8005800a2d820c1c00516c905f6002849a81170014045417b800a4be20bbc00525d905c6002839e82d700147174169800a0a120b1c0052585056e002885482b300144754157800a2c920a5c0051689050e0028aa882830014508413b800a2ba209bc005161504760028a4e822b00144aa410f800a260a083c00513d904160028a5681db00145ad40d3800a2daa061c005166502be0028a9e80fb001455d4075800a))) (q (q (ReplayFast.packedGroup 6 0x2bc50e9147168d029e0158027016a3d240a18d331a563b0c0df8d28808702940a18d33038e34ac7a784da806300c4064404180261372018c97d14e62cf45b98b628053009c24992dd00550096009802f02022d740148027142a32c45368b39032a0a7454d80248053004c0138029004e029407b81431891004e01881cd013e009c020811b0da6001448c80130086003407480a70b66332c0c98cd681d300140748cce80873d3c0138e0f03ea07ec021824f11f103a66dd812b02d6044c69540a78da606f42d981131d9e0392020c013004e027c07b800518f2066461281590256102c0b58c7d189205447a7820f042a080c0058c5918de00340538f6b033601046424013804e027c07b80050026066461280d99e9e002c10782150406316463780d90019004e48c811b06a2004c07480e08063027c0184169836605a20cac0b306a229b20c9c1591ed5064601f8f4f0bb906366e98dd70d2236ea0c1cdc5001900d604c803482fb25e4007895282f74b9c5ae41778a36149c5ae406981ca297c5538c951671000e0018068807b000c01e41758006077a009c003048d00460018012800b0044002417183a6001206ec00301b905b6001842a81ab035400240df8006037a0b5c0030fe905a600183cc820b000c0828004815302a40024167843e00120b1c00307ae00120afc6330009056e00183c682b3000c558415780061af20a6c0030a5d052e93f8004828b418400241438006109a0a0cebb000904ee001891a8273000c307413780062642099c003127d04ae00192d2824f49d400241258006409208fd215000904768ef80048203040400241158d620012088c6b70009043e33e8004820f199c00240ff8cca001207dc663000903d6001891c81e7000c56d40f18006250a076c003128d03960018ad081c3000c56640d380062b2a068c00306f903260018ae0818f000c4fb40c5800627ea061c003147503060018a3e817f1a0c00240bb8d0a001205cc003135d02de0018a388167000c56e40af80062baa055c00315cd028e0018ade812b1a04002408b800624b2043c3b3168d0126043895e805b00141848111010a00b2018c0050bce075a015c005004e00ac0248bef18fe00c426c80f680630014015804917de31fc01d8f951b463d3c6028fad0146334426e84c91b9600c404585e70406083c0e6800d1abe37440cd83a504b61f441da81cb01fe076a045c027005601245f78c7f09ba13246e584c71f5a024c6ee81bf072a3742024c049004e396c1ff8c7e80930014001802b03d634ba015c005000600ac333808b2756065404a816705e60bdc024820327220efa045c00500560b743198cc51e9e080c10a8d5f180a00340978da28057001405c80a50d6e3d546628fad1e9e01548a88cd11abe31fc00e802b1b96013406384d90abe376c0af80ab1ba2022c20440ab837e0ed42338ddd040608540068da32196066c12d8126814b000c0c9409f89b2001204bc00500063ef203dc00524fe06f403d4089800627e203dc07b1a89021e26e80891646021c0028011004e282452c80030de22b32043c0270112021a045c5e703a9021e0018acd010e281a044c00500062b3401384dd0d6e189c0448a0707fe2cac3008c450bfe270c55081471611022600284dd00222cc2043d1bd14a9020e184800480fb11245d181bf0e562e62039c1a100e501d62f48004803711ec8a040038036000c26e4037817a171a014c4611429007e293851d12c9006e0028311000a006c26291e50052007c002830b09b226644e389cd131a1dc44824029803e0014858801b09920c2c01485e907ce066419e80e7137d00a6002830b003642c496884d9005200dc48a814f1432283c0bf81bd020634ac7aa8cce806f1804539897d0ee22cf2014c60116a9006e002830b09b201d4341867b0bce429c7a78215041e07341d7807d06860cec04180070406006c07c8045046a100c0d68ee7155600ec047904f034a39ac22a80fb005217b40218037001a01bc1348086806f00dc00789cc810f34bc6828c051abe02946ca40379326261c4dd89b90ee223da00dc00500ea1a0c03e84d9214e0c2c041800706760d0c10a83af0bce083c33d86b9010e132c31e84a7095204d401b83a72516032471d86ab00364ba201bcf4f006e267c044804304ee39ac16f801b09260154049911d1bb2254a044c90111e623c447d890311fe0a742b780f4810f001403a807d01061a0c26c8343042a0ebc3b44083800a01d433d928c80fb001403a82150d06136435c83b1006e0ea203ac0051eea0c4485e81010c7201d403e83a703c63dbc2658e231f5901f60028075217a18e4188810121623dd418584d9052e3e549d482071f5a112c2d28045092601940cc8bef029a039c09489791bc2153c6994075800a01d485e86370c760c4485884d900fa0e8c1ce8ca3066600149458e4b0202187c7ca801b214501f600284d9217a18e418883af087d01d6002831109b21ae481780371fb901ce933849280df373c6ef81c91bad01a650789f9143a07944f04067800a19942f191912251016659f8a6b0a4629ea01ec60f00c63b5c8a0402f8bce0012011caaf142a25947898b3a800b009c03380050d1e00f40118170800b001401e80d3054a00ba01ec08b09c6001427083bd07ce445428a803c800b019c00281770046) (ReplayFast.packedGroup 6 0x1ec7a780950122024c5d5800301fa019a001c14d026e03746c68ce50206148c53f40018002027c0ab4001813e0004072802700450006000809f155e03440138b5d142a01cc0418ec30006038c022806502ee37a46fd81bf1bde11bc0da40038e4e395408c87311c3e015a000c09f07b6027c00192df155e03440398b5d0cb2001c02380010cb2128c0bb90711bf637dc34b81c70c421ff2000cb5d057201cc55781310232017c7b2935b0e961d3c3a088010d2a1a5c235800102aa04b49a98a6c800f02dc54d90890262406439f400380ca03e40b78c5d0a320ae45ae86590d2e1fec39983df01c64544265400180060004009814f0c0a05048008fe31f3e06c41e7812307ce06cc52a84a101d6063a001c001002600445394001804e000c000808880070004013868f06a20b742d386050006283c50a8103037a044402d82e30a32149c3ad813d071a05e42b58073000e2f7404a8ce4800300b4004868f0c0a00540168001053a1cfc0264001805a000402786c9100200cc070809f01ca3c1c0594033853a195c2b780330fb5013e016829d009b42240724033893e0392016c02d0b6616ac02780090002181c304865706a20144807805d0eb21d6c399877324221644035402d8012000414e86070c1200cc73182ff005900ce000840d001215bc14e86570d1e181407281bd0b721f0c36482e1002b0d2405c8aef01bd002630080018002032403a80010c0a0024398873d20020a7407282dd0b4e1814844810301de0f1434885ab0b66338c0428e02801348440d880751fc50006000807500120a743988e6f0e7a00cc73140098bc24842000c001053a195c00a85af0012403c01987c5009a43ec26691bd12cd01360008015006639bc92740338c12181c000804f0b6616ac1a8829d0eb61ff41c6838b23160554141860304760af439b87751d2204240e7400986a2002200ac351053a398c004c73f0e821ccc3ad92228003000406481410171000614e86090cae0d4400a804d0002002403f939f0fe61d040dc875b0e1e1ca41c5401586a20a7430386090cae0144731900f0b5e07642d585b300ba1d643ad87330fb61dcc15f9211019600cc0dc870b002a0ee4035405d871a0e2c0a8807080a31b243a088010eb61a5c1c6818b071500b62b7829d06a2195c02e82e1073205543a187410f821d6c2dc838b00a201c2003c02d000d012e0258006814702a40034099886e001a04ac1ff000d020e087800681030844003407b8416001a039c0bf000d01be04a800680d303fc7c1406780c2018e03181c3037e37b2031cde7038e3792030cd89181a35941d28da880bf28540ab8eef155d01260de816c8083186c23d811e8017001408a800a8027020c0034011800e18042c18027010626644f0803102ba004c53680c10d1e249c0738c45145e00440b4826114a900c60ae801314da0304347892701ce3114517801102e629541308098802703040888147145e3c4c493400b80c60472003d0a70016001408a8013004e05140034029800a1372006c473023d002e014802703e600a4018811100260104289800b013e051401380f7020e09e463d82551d860642005c0270026027c07b8111028a057c02f89111e9e0854107820300160032020c029002600c408881450082017c0678b14808300a40098111028a027c1f7802701ee0ffc63d40318052027c024402b81ca04cc30a400b80260b74637800b025e3162014c02909ba004c03a810702ce3f8c7cf82ad0b3100a60098027214e001a012c03d0061004e9d48012803f056c0c3810c8027007c009802503ea019a009c01309ba009400f8075020233140e68f411e9e02f4512812b18ba020401580a300de0632012c01f00ea46a491f85a5160607bc0489150803f004c26e8013014a00a4347801300822aac761804500ca007c698852701ae03941a881751a4d007e0208aab00521a3c0098ec3008a01947a7802517363094669813f003d0096014868f002601047618aab008a019401281cd0226066464082030302036403081750305010601281cd005601040378dd5038601a2037c1c7039233546998dcd022613240cc4041805600940e68f4f00521a3c1018215041e0034020806900e601bc68f8d291786342c8a88445144a34d2039cf4f199a2e6c6608cad22a211145128cd680df00ac22d81cd1e9e044c0398d9d17fe31ec6ad84451f5a2894037407382a20734264915118de316406c8a25025637140964069999e371c69584c9022631f2020c1c91802367c6ae844104b63b52014c041002601cc0138029001e01ec015400f941e045459c8b3d001e180458689c70a2a05cc4b480e700d101ee0c48181023d00d601e8034808748c47f9402980e600940a58043037a04042ea80290026333c081810500f6061c5364073808600a4012801316ba061c5a3807314fd028e5ae849325ce00aa039c1bd0206333c6528e4b0815010e0128043004e2862021c01316ae2cfc53b8771130100a601480e48063124c04c8115036601ca014c0c1004e009400981030052052c66781bd01e6031c3b880f08053009c05180c50ee203b2012c025005e004c0808031092600a4015800f02f6293414e80d306a22a5c5864031804a03fc01780bb0d0e040400980270086029c018804900be02bc7fe8a0f12d2473452f40af930a)) (q (ReplayFast.packedGroup 5 0x34840568239012a3454774825b033606745c68e571a3a34fc2f88d46801701ec7a780070816009c04b80731a9a35146928d11179a072469e9151002602540488d19088a0e946a881bd0c3e3f8c00740099a2e096c0cd87151e79001e04b800500e6024c04e8f4100aa45447d68f4f039a169400c844b008a042c18d807d0926001a002c09f014a002404e80730c7202540f3800d0c7a001407c84a7001644743c2400d8012027c77240099e9e12f404f84bf006e0022005c06f1e9e12fc021400980e618e47a784c121d212f425f80b10c7a01ec2d08005004e027c32080010026025409281e72462059403e800782520032002c06f00e618e425e84c1013e03e425f863d002605840028f4f00f602542d085cf0012001c874812700fa04a4005844f001b05f4349400b83a20032004c0730c7a18e40028013012a173c03784bf00f616847a781610982027c3208001013603541ba807d066604a416f817d1dca1a4a003c639012a01ec85380f90002002c1b980a1011a014c70b40058c7219040a58041034500060008075009600060008005005e1724000806f008205c2002c009000e0004009800501f601bc7a78ec322a2023c01a4007800e3d3c9c440098002004c002802701f601bc00484c90982131c00b8403035a069403b803b0122023c8f18163007a00e2004c0010026009c07d8009008a061401f83f28013000400280730012004c07d806f007a023c06a9151000a124c0528f4f089205f40948dfe80130004039814b0026001407d806f079e001c0828f4f2712002401e808f01aa3eb403e817d0252353470080490055002600083cf0026001401380fb00de05bc07c804500ee00ec048808f02c604e48af803901b5001e0008013000a03ec0378ee50049000600980008007352c6a781c31a75000600180010a9a0292001c0010006120400380e5029a01b2003c003017a015400e8e2900e63b0c5558045000e000428d8023030e05fc00440239a86353c0df8d3a8013022c0768b3701e9001e00180010a9a2afa001c0010a9a000c0328c5d02de03e40034003810601cc06880030c7a190425f84c1252e12a407c84a700123d3c04a925b026a04ec0d5807c8013025492d81ab00c634dc66c8113190d000e03980030a2a13140408f4f00f609242d290e08007000c0048073002b020c04a8f828013020c01381b5012600042a68007a2a201da001c083004e000c0e084088007001c265808300e6000406893a9010245447a7807b012a02440498bab000603f403080091bee071c6f74009967e15342918059157229d40554007810601cc000854d01a23d5c264808100ee) (ReplayFast.packedGroup 4 0x39802700020ffc00080050006009c50e8a07141e022400989e102a62452002c0010012038400380050026004403c80c2801300140058009002629b2004c1110012001c002801314be00340a08030801b266449390a51cfe0332004c0050011002e0028009000e00142fe801314bd0026000801314a9001e0028003002629fa002c001000a038414e921901c900160008003000a2c8c0008e850e621cf4081900f09122582002ce850e721e4c8788003168e46f44b4400380520006000809d011e01cc0038055003a025420280688003429c00380ff000a002400180010896009c232800a800700140048003099600341328fca801b00340518006801b0014004800309960484010800701fe001401f800d0291000e00380ff000a000c08b800d80e6001c04a91028007001c72087b700e6001c03d8f4f013205bc00784c52376003404f8097002a007c001401582de027c0bb8086801f027c00d400d8012001c07f809f004e001400084930a2a11942259077001749ac08b4009800e009c03984c700120e5400a400981263eb2003c09f000e002c04080088017001455580bd1d86452c24a4009828601ec7a780070816025c005800d1a1e348c6a08bcb012a0022006c07b1e9e001c205809700020c540e38bc91a1a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27889 : (runProg 6 (evenMask 217) (s27889,get4 s27889 0) p27889).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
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
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h56 h64 h68 h76 h78 h84 h100 h107 h108 h117 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27889 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1005 84),(R (R Z5370 u56 56) u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1790,(R Z6994 u28 28),Z1790,Z1790⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7825,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4415,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1182,Z5508,Z1182,Z1182⟩,⟨Z2030,(R Z7134 u28 28),Z2030,Z2030⟩,(R u108 Z3116 108)⟩,⟨⟨(R u12 Z499 12),(R Z4931 u78 78),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u84 Z1422 84),(R Z5696 u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2339,Z7337,Z2339,Z2339⟩,Z3456⟩,⟨⟨Z772,(R (R (R Z5048 u56 56) u78 78) u120 120),Z772,Z772⟩,⟨Z1603,(R Z6891 u28 28),Z1603,Z1603⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7594 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4116 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1049 u53 53),(R Z5419 u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1893,Z7030,Z1893,Z1893⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4541 u56 56) u120 120),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u57 Z1244 57),(R (R Z5548 u56 56) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2089 57),(R Z7178 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3255⟩,⟨⟨Z620,(R Z4958 u78 78),Z620,Z620⟩,⟨(R Z1473 u61 61),(R Z5756 u107 107),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2406,Z7437,Z2406,Z2406⟩,Z3521⟩,⟨⟨(R u65 Z840 65),Z5229,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1644,Z6915,Z1644,Z1644⟩,⟨Z2610,(R Z7691 u28 28),Z2610,Z2610⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4267 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1104,Z5441,Z1104,Z1104⟩,⟨Z1937,Z7063,Z1937,Z1937⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z369 71),(R Z4619 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5589 u100 100) u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2166 108),(R Z7238 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3319⟩,⟨⟨(R Z673 u30 30),(R Z4985 u78 78),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 Z1539 126),(R Z5809 u107 107),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2448 u107 107),Z7469,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3575⟩,⟨⟨(R u84 Z894 84),(R Z5268 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1694 65),Z6934,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2651,(R Z7738 u28 28),Z2651,Z2651⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4335 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5479 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1990 7),Z7096,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3034 57)⟩,⟨⟨Z436,Z4687,Z436,Z436⟩,⟨(R Z1363 u28 28),(R (R Z5640 u56 56) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),Z7273,(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108)⟩,Z3388⟩,⟨⟨(R u7 Z725 7),(R Z5020 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1583,(R (R Z5860 u56 56) u120 120),Z1583,Z1583⟩,⟨Z2489,(R Z7528 u28 28),Z2489,Z2489⟩,Z3620⟩,⟨⟨(R Z942 u20 20),(R (R Z5324 u56 56) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1743,Z6964,Z1743,Z1743⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z7766 u28 28),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4067 u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z1009 84),Z5381,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),(R Z6999 u28 28),(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,Z2843⟩,⟨⟨(R u7 Z316 7),Z4431,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5512 u107 107),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2053 u56 56),Z7145,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u126 Z3203 126)⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4936 u78 78),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u84 Z1429 84),(R (R Z5714 u56 56) u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2346 u125 125),Z7386,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3472⟩,⟨⟨Z782,Z5198,Z782,Z782⟩,⟨Z1614,Z6895,Z1614,Z1614⟩,⟨(R u54 Z2567 54),Z7603,(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3696⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4199,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u117 Z1062 117),Z5424,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1900 117),Z7046,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z338 7),Z4551,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1270 121),(R Z5557 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2119 121),Z7200,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z3259 u125 125)⟩,⟨⟨Z638,(R Z4964 u78 78),Z638,Z638⟩,⟨Z1484,(R (R Z5771 u56 56) u120 120),Z1484,Z1484⟩,⟨Z2415,(R Z7445 u28 28),Z2415,Z2415⟩,Z3547⟩,⟨⟨(R u65 Z849 65),(R Z5238 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1654,Z6920,Z1654,Z1654⟩,⟨Z2619,Z7703,Z2619,Z2619⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4283,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1110,(R Z5453 u100 100),Z1110,Z1110⟩,⟨Z1951,(R Z7072 u28 28),Z1951,Z1951⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u1 Z392 1),(R (R Z4639 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1320,(R Z5597 u100 100),Z1320,Z1320⟩,⟨(R u108 Z2177 108),Z7247,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3339⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4991 u78 78) u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1553,(R (R Z5820 u56 56) u120 120),Z1553,Z1553⟩,⟨(R Z2452 u107 107),Z7477,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3591⟩,⟨⟨(R u84 Z903 84),(R (R Z5289 u56 56) u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1701 65),Z6939,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2660,(R Z7742 u28 28),Z2660,Z2660⟩,Z3800⟩⟩,⟨⟨⟨Z247,(R (R Z4359 u56 56) u120 120),Z247,Z247⟩,⟨(R u7 Z1148 7),(R (R Z5485 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),Z7107,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u12 Z453 12),(R (R Z4723 u56 56) u120 120),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1375,(R (R Z5650 u56 56) u120 120),Z1375,Z1375⟩,⟨Z2310,Z7293,Z2310,Z2310⟩,Z3427⟩,⟨⟨(R u71 Z740 71),(R (R (R (R Z5026 u56 56) u78 78) u107 107) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1588,Z5868,Z1588,Z1588⟩,⟨(R u108 Z2498 108),Z7541,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3644⟩,⟨⟨(R u84 Z950 84),Z5332,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1756,Z6971,Z1756,Z1756⟩,⟨(R u84 Z2707 84),Z7773,(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4083 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 (R u68 Z1013 68) 84),(R Z5388 u107 107),(R u84 (R u68 Z1013 68) 84),(R u84 (R u68 Z1013 68) 84)⟩,⟨Z1821,Z7011,Z1821,Z1821⟩,(R u117 Z2862 117)⟩,⟨⟨(R u71 Z321 71),Z4447,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1219 84),(R (R Z5518 u56 56) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2071,Z7153,Z2071,Z2071⟩,Z3231⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z4946 u78 78),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R u84 Z1438 84),(R (R Z5729 u56 56) u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2386 126),Z7409,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3498⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z5209,(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6900,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2579 54),Z7631,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4223,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,Z5429,Z1076,Z1076⟩,⟨(R u117 Z1909 117),Z7055,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z4583,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u121 Z1277 121),Z5571,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2136,Z7210,Z2136,Z2136⟩,(R u126 Z3291 126)⟩,⟨⟨(R Z647 u78 78),(R Z4971 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1495 u125 125),(R (R Z5787 u56 56) u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2427,(R Z7450 u28 28),Z2427,Z2427⟩,Z3563⟩,⟨⟨Z864,Z5245,Z864,Z864⟩,⟨Z1658,Z6924,Z1658,Z1658⟩,⟨Z2629,Z7713,Z2629,Z2629⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4304 u56 56) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1126 u118 118),Z5465,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1974 u118 118),Z7077,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z418 65),Z4647,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1331,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1331,Z1331⟩,⟨(R Z2210 u44 44),(R Z7252 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3375⟩,⟨⟨(R u7 Z710 7),(R Z5006 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1560,(R (R Z5835 u56 56) u120 120),Z1560,Z1560⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7488,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3611⟩,⟨⟨Z907,Z5301,Z907,Z907⟩,⟨Z1723,(R Z6949 u28 28),Z1723,Z1723⟩,⟨Z2664,(R Z7749 u28 28),Z2664,Z2664⟩,Z3823⟩⟩,⟨⟨⟨Z270,(R Z4375 u100 100),Z270,Z270⟩,⟨(R u71 Z1163 71),Z5494,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2012 71),Z7121,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3071⟩,⟨⟨Z486,(R Z4921 u78 78),Z486,Z486⟩,⟨Z1386,(R (R (R Z5660 u56 56) u100 100) u120 120),Z1386,Z1386⟩,⟨(R (R Z2319 u46 46) u61 61),Z7299,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3439⟩,⟨⟨(R u71 Z748 71),(R Z5031 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1592,Z6162,Z1592,Z1592⟩,⟨(R u121 Z2535 121),Z7559,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3651⟩,⟨⟨(R u84 Z997 84),Z5341,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1760 u100 100),Z6980,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u117 Z2761 117),Z7780,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4099 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1018 84),(R (R Z5409 u56 56) u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1842 u4 4) u44 44),Z7020,(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,(R u117 Z2866 117)⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4504 u56 56) u100 100) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1232 u120 120),(R (R (R Z5529 u56 56) u100 100) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2081 u100 100) u120 120),Z7165,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,Z3242⟩,⟨⟨Z599,(R Z4951 u78 78),Z599,Z599⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5744 u56 56) u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2401,Z7421,Z2401,Z2401⟩,Z3505⟩,⟨⟨Z811,(R (R Z5219 u56 56) u120 120),Z811,Z811⟩,⟨Z1637,Z6906,Z1637,Z1637⟩,⟨Z2596,(R Z7650 u28 28),Z2596,Z2596⟩,Z3718⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4247,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,Z5436,Z1088,Z1088⟩,⟨Z1924,Z7059,Z1924,Z1924⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z4599 u107 107),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1288,Z5580,Z1288,Z1288⟩,⟨(R (R Z2161 u46 46) u58 58),Z7220,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u126 Z3303 126)⟩,⟨⟨Z653,(R (R Z4979 u78 78) u100 100),Z653,Z653⟩,⟨(R Z1499 u125 125),(R (R (R Z5799 u56 56) u107 107) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2435,Z7463,Z2435,Z2435⟩,Z3569⟩,⟨⟨(R Z887 u20 20),(R Z5259 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1668 1),Z6930,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2637,(R Z7733 u28 28),Z2637,Z2637⟩,Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4315,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),Z5472,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),(R Z7085 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u65 Z427 65),Z4671,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1339,Z5632,Z1339,Z1339⟩,⟨(R u108 Z2280 108),Z7263,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3382⟩,⟨⟨(R u7 Z719 7),(R Z5013 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1579,Z5846,Z1579,Z1579⟩,⟨Z2484,(R Z7512 u28 28),Z2484,Z2484⟩,Z3615⟩,⟨⟨Z932,Z5314,Z932,Z932⟩,⟨Z1734,Z6958,Z1734,Z1734⟩,⟨Z2669,(R Z7754 u28 28),Z2669,Z2669⟩,Z3833⟩⟩,⟨⟨⟨(R Z294 u78 78),Z4391,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1171 71),Z5501,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),(R Z7128 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R Z490 u76 76),(R Z4927 u78 78),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1391,(R (R (R Z5684 u56 56) u100 100) u120 120),Z1391,Z1391⟩,⟨Z2325,(R Z7310 u28 28),Z2325,Z2325⟩,Z3449⟩,⟨⟨Z758,(R (R (R Z5039 u56 56) u78 78) u120 120),Z758,Z758⟩,⟨Z1598,Z6887,Z1598,Z1598⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7589 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3661⟩,⟨⟨(R u84 Z1001 84),(R (R Z5349 u56 56) u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1771,Z6990,Z1771,Z1771⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7789,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4055 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 (R u68 Z1006 68) 84),Z5376,(R u84 (R u68 Z1006 68) 84),(R u84 (R u68 Z1006 68) 84)⟩,⟨Z1791,(R Z6995 u28 28),Z1791,Z1791⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7830,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4416,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1196,(R Z5509 u100 100),Z1196,Z1196⟩,⟨Z2041,(R Z7135 u28 28),Z2041,Z2041⟩,(R u108 Z3117 108)⟩,⟨⟨(R u12 Z503 12),(R Z4932 u78 78),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1424,(R (R (R Z5699 u56 56) u100 100) u120 120),Z1424,Z1424⟩,⟨(R Z2342 u125 125),(R Z7356 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3458⟩,⟨⟨Z773,(R (R (R Z5054 u56 56) u78 78) u120 120),Z773,Z773⟩,⟨Z1604,Z6892,Z1604,Z1604⟩,⟨Z2560,(R Z7595 u28 28),Z2560,Z2560⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4119 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1053 117),Z5421,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1894 u53 53),Z7036,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u57 Z2940 57)⟩,⟨⟨Z334,(R (R Z4543 u56 56) u120 120),Z334,Z334⟩,⟨(R u57 Z1248 57),Z5549,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),Z7179,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3256⟩,⟨⟨Z621,(R Z4960 u78 78),Z621,Z621⟩,⟨Z1475,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1475,Z1475⟩,⟨Z2407,Z7439,Z2407,Z2407⟩,Z3524⟩,⟨⟨(R u65 Z843 65),(R (R Z5232 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1646,Z6916,Z1646,Z1646⟩,⟨(R Z2611 u118 118),(R Z7692 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4271,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1105,(R (R Z5445 u100 100) u107 107),Z1105,Z1105⟩,⟨(R u54 Z1940 54),Z7066,(R u54 Z1940 54),(R u54 Z1940 54)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z370 71),Z4623,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5591 u100 100),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2171,Z7241,Z2171,Z2171⟩,Z3326⟩,⟨⟨(R Z674 u46 46),(R Z4986 u78 78),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u126 Z1541 126),(R Z5810 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2449 u107 107),Z7471,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3577⟩,⟨⟨Z897,(R (R Z5274 u56 56) u120 120),Z897,Z897⟩,⟨(R u65 Z1695 65),(R Z6936 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2652,(R Z7739 u28 28),Z2652,Z2652⟩,Z3792⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4339,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5480 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1992 7),(R Z7097 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3045 121)⟩,⟨⟨Z440,Z4691,Z440,Z440⟩,⟨(R Z1364 u28 28),Z5642,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),Z7276,(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108)⟩,Z3390⟩,⟨⟨(R u71 Z733 71),(R (R Z5021 u78 78) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1584,(R (R Z5861 u56 56) u120 120),Z1584,Z1584⟩,⟨(R u108 Z2491 108),(R Z7529 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3632⟩,⟨⟨Z943,Z5326,Z943,Z943⟩,⟨Z1744,Z6965,Z1744,Z1744⟩,⟨Z2694,(R Z7768 u28 28),Z2694,Z2694⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4071 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 (R u68 Z1010 68) 84),(R Z5384 u107 107),(R u84 (R u68 Z1010 68) 84),(R u84 (R u68 Z1010 68) 84)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u107 107),(R Z7000 u28 28),(R (R (R Z1816 u67 67) u100 100) u107 107),(R (R (R Z1816 u67 67) u100 100) u107 107)⟩,(R (R Z2848 u53 53) u56 56)⟩,⟨⟨(R u7 Z317 7),(R Z4435 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1209 84),Z5514,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2054 u56 56),Z7146,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u126 Z3209 126)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z4937 u78 78),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R u84 Z1431 84),Z5715,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2377 126),(R Z7401 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3488⟩,⟨⟨Z794,Z5202,Z794,Z794⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6896,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2572 54),Z7604,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3707⟩⟩,⟨⟨⟨Z35,Z4211,Z35,Z35⟩,⟨(R u117 Z1064 117),Z5425,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1902,Z7048,Z1902,Z1902⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z342 7),Z4559,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1271 121),(R Z5558 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),Z7204,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3260 u125 125)⟩,⟨⟨Z641,(R Z4965 u78 78),Z641,Z641⟩,⟨Z1485,(R (R Z5776 u56 56) u120 120),Z1485,Z1485⟩,⟨Z2417,(R Z7446 u28 28),Z2417,Z2417⟩,Z3548⟩,⟨⟨(R u65 Z854 65),Z5239,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1655,Z6921,Z1655,Z1655⟩,⟨Z2620,Z7705,Z2620,Z2620⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4291,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1119,Z5458,Z1119,Z1119⟩,⟨Z1952,Z7073,Z1952,Z1952⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u1 Z396 1),(R (R Z4640 u56 56) u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1322,(R (R Z5605 u56 56) u120 120),Z1322,Z1322⟩,⟨Z2187,(R Z7248 u28 28),Z2187,Z2187⟩,Z3341⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4996 u78 78) u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1554,Z5823,Z1554,Z1554⟩,⟨(R Z2453 u107 107),Z7480,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3593⟩,⟨⟨(R u84 Z904 84),Z5290,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1703 65),Z6941,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2661,(R Z7743 u28 28),Z2661,Z2661⟩,Z3818⟩⟩,⟨⟨⟨Z267,Z4363,Z267,Z267⟩,⟨(R u7 Z1149 7),Z5489,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1997 7),(R Z7108 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u12 Z456 12),(R (R Z4724 u56 56) u120 120),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1376,(R (R Z5651 u56 56) u120 120),Z1376,Z1376⟩,⟨Z2313,Z7294,Z2313,Z2313⟩,Z3428⟩,⟨⟨(R u71 Z742 71),(R (R Z5027 u78 78) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1589,(R (R Z5872 u56 56) u120 120),Z1589,Z1589⟩,⟨Z2504,Z7544,Z2504,Z2504⟩,Z3645⟩,⟨⟨(R u84 Z952 84),(R (R Z5337 u56 56) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1757,(R Z6972 u28 28),Z1757,Z1757⟩,⟨(R (R Z2713 u100 100) u120 120),Z7774,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4087 u78 78) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1014 84),(R (R Z5394 u56 56) u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1824,Z7014,Z1824,Z1824⟩,(R u117 Z2863 117)⟩,⟨⟨(R u71 Z322 71),(R (R Z4459 u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1220 84),Z5519,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2077 u100 100) u120 120),Z7156,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u12 Z547 12),(R Z4947 u78 78),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1443 u76 76),(R (R Z5735 u56 56) u120 120),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u126 Z2388 126),(R Z7413 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3500⟩,⟨⟨(R (R Z807 u76 76) u78 78),Z5211,(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1633,Z6901,Z1633,Z1633⟩,⟨(R Z2584 u58 58),(R Z7633 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4227,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1077,(R Z5431 u100 100),Z1077,Z1077⟩,⟨(R u117 Z1911 117),Z7056,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z362 71),Z4587,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1279 121),(R (R Z5574 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7214,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,(R u126 Z3293 126)⟩,⟨⟨(R Z649 u78 78),(R Z4973 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1496 u125 125),Z5788,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2429,(R Z7451 u28 28),Z2429,Z2429⟩,Z3564⟩,⟨⟨Z873,Z5246,Z873,Z873⟩,⟨Z1659,Z6925,Z1659,Z1659⟩,⟨Z2632,Z7716,Z2632,Z2632⟩,Z3760⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z4307,(R u84 (R u68 Z179 68) 84),(R u84 (R u68 Z179 68) 84)⟩,⟨(R Z1127 u118 118),Z5468,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1975 u118 118),Z7080,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z421 65),Z4651,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1336,(R Z5624 u107 107),Z1336,Z1336⟩,⟨(R Z2212 u44 44),(R Z7254 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3376⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5009 u56 56) u78 78) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1566,(R (R Z5836 u56 56) u120 120),Z1566,Z1566⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7491 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3612⟩,⟨⟨Z909,(R (R Z5304 u56 56) u120 120),Z909,Z909⟩,⟨Z1724,Z6950,Z1724,Z1724⟩,⟨Z2665,(R Z7751 u28 28),Z2665,Z2665⟩,Z3824⟩⟩,⟨⟨⟨Z285,Z4379,Z285,Z285⟩,⟨(R u71 Z1165 71),(R (R Z5496 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2013 71),Z7123,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R Z4922 u78 78),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1388,(R (R (R Z5669 u56 56) u100 100) u120 120),Z1388,Z1388⟩,⟨(R (R Z2320 u46 46) u61 61),Z7300,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3443⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5033 u56 56) u78 78) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1594,Z6884,Z1594,Z1594⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7568 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3654⟩,⟨⟨(R u84 Z998 84),Z5344,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1761 u100 100),(R Z6982 u28 28),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u117 Z2764 117),Z7781,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4111 u56 56) u78 78) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R (R Z5415 u56 56) u120 120),Z1023,Z1023⟩,⟨(R (R Z1843 u4 4) u44 44),Z7021,(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,Z2868⟩,⟨⟨(R u71 Z330 71),Z4523,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1235,(R Z5531 u100 100),Z1235,Z1235⟩,⟨(R (R Z2082 u100 100) u120 120),Z7166,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,Z3243⟩,⟨⟨Z603,(R Z4952 u78 78),Z603,Z603⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5750 u56 56) u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2402,(R Z7424 u28 28),Z2402,Z2402⟩,Z3506⟩,⟨⟨(R u1 Z814 1),Z5220,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1638,(R Z6907 u28 28),Z1638,Z1638⟩,⟨Z2602,Z7658,Z2602,Z2602⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4255,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u54 Z1089 54),Z5437,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1925,Z7060,Z1925,Z1925⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4600 u107 107),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1296,(R (R Z5584 u56 56) u120 120),Z1296,Z1296⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7225,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,(R u126 Z3306 126)⟩,⟨⟨Z654,(R Z4980 u78 78),Z654,Z654⟩,⟨(R u126 Z1530 126),(R Z5801 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2437,Z7465,Z2437,Z2437⟩,Z3570⟩,⟨⟨(R Z888 u20 20),Z5261,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u1 Z1672 1),Z6931,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2640,(R Z7734 u28 28),Z2640,Z2640⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4323 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5474 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1984 7),Z7086,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u65 Z428 65),Z4676,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1340,Z5633,Z1340,Z1340⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),Z7265,(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,Z3384⟩,⟨⟨(R u7 Z720 7),(R Z5015 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1580,(R (R Z5850 u56 56) u120 120),Z1580,Z1580⟩,⟨(R u108 Z2485 108),(R Z7523 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3616⟩,⟨⟨(R Z938 u20 20),Z5317,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1735,Z6959,Z1735,Z1735⟩,⟨Z2674,(R Z7760 u28 28),Z2674,Z2674⟩,Z3835⟩⟩,⟨⟨⟨(R Z295 u78 78),Z4399,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1172 71),Z5502,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),(R Z7129 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u108 Z3105 108)⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R (R Z4928 u78 78) u107 107),(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨Z1392,(R (R (R Z5690 u56 56) u100 100) u120 120),Z1392,Z1392⟩,⟨Z2332,Z7314,Z2332,Z2332⟩,Z3451⟩,⟨⟨(R u12 Z759 12),(R Z5042 u78 78),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1600,Z6888,Z1600,Z1600⟩,⟨(R u121 Z2547 121),(R Z7590 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3663⟩,⟨⟨(R u84 (R u68 Z1002 68) 84),Z5351,(R u84 (R u68 Z1002 68) 84),(R u84 (R u68 Z1002 68) 84)⟩,⟨Z1773,Z6991,Z1773,Z1773⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7794,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4059 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1007 84),Z5377,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u107 107),(R Z6996 u28 28),(R (R (R Z1813 u67 67) u100 100) u107 107),(R (R (R Z1813 u67 67) u100 100) u107 107)⟩,⟨Z2825,Z7831,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z314 7),Z4419,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1203 u20 20),Z5510,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2048,(R Z7136 u28 28),Z2048,Z2048⟩,Z3119⟩,⟨⟨Z519,(R (R (R Z4934 u56 56) u78 78) u120 120),Z519,Z519⟩,⟨(R u84 Z1425 84),(R (R (R Z5705 u56 56) u100 100) u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2344 u125 125),(R Z7357 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3470⟩,⟨⟨Z774,(R (R (R Z5055 u56 56) u78 78) u120 120),Z774,Z774⟩,⟨Z1605,Z6893,Z1605,Z1605⟩,⟨(R u54 Z2561 54),(R Z7596 u28 28),(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4191,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),(R Z5422 u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1897 u53 53),(R Z7043 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z336 7),(R (R Z4544 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1265 121),Z5550,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2115 121),(R Z7192 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3257⟩,⟨⟨Z625,(R Z4961 u78 78),Z625,Z625⟩,⟨Z1476,(R Z5759 u107 107),Z1476,Z1476⟩,⟨Z2408,Z7442,Z2408,Z2408⟩,Z3545⟩,⟨⟨(R u65 Z845 65),Z5233,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1652,Z6918,Z1652,Z1652⟩,⟨(R Z2612 u118 118),(R Z7694 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4275,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1107,(R Z5448 u100 100),Z1107,Z1107⟩,⟨(R u54 Z1943 54),Z7068,(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z387,Z4627,Z387,Z387⟩,⟨Z1317,(R Z5592 u100 100),Z1317,Z1317⟩,⟨(R u108 Z2173 108),Z7243,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3333⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4988 u56 56) u78 78) u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2450 u107 107),Z7472,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3579⟩,⟨⟨(R u84 Z901 84),(R Z5279 u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1698 65),Z6937,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2656,(R Z7740 u28 28),Z2656,Z2656⟩,Z3795⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4343,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),Z5481,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1993 7),Z7100,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u12 Z451 12),(R (R Z4699 u56 56) u120 120),(R u12 Z451 12),(R u12 Z451 12)⟩,⟨(R Z1365 u28 28),(R (R Z5644 u56 56) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z7277,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,Z3424⟩,⟨⟨(R u71 Z736 71),(R (R Z5022 u78 78) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1585,(R (R Z5866 u56 56) u120 120),Z1585,Z1585⟩,⟨(R u108 Z2493 108),Z7537,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3633⟩,⟨⟨(R u84 Z945 84),Z5327,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1746,Z6969,Z1746,Z1746⟩,⟨(R u84 Z2696 84),Z7769,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4075 u78 78) u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1011 84),(R Z5385 u107 107),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R Z1817 u67 67) u107 107),Z7007,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R (R Z2849 u53 53) u56 56)⟩,⟨⟨(R u71 Z318 71),Z4439,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1210,Z5515,Z1210,Z1210⟩,⟨(R Z2055 u56 56),Z7147,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z4939 u78 78),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1433,(R (R (R Z5722 u56 56) u107 107) u120 120),Z1433,Z1433⟩,⟨(R u126 Z2380 126),Z7404,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3489⟩,⟨⟨Z804,(R (R Z5205 u56 56) u120 120),Z804,Z804⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6898,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2573 54),Z7615,(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4215,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u117 Z1067 117),Z5426,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1903 117),Z7052,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z343 7),(R (R Z4577 u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1274 121),(R (R Z5563 u56 56) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),(R Z7205 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3261 u125 125)⟩,⟨⟨Z644,(R Z4966 u78 78),Z644,Z644⟩,⟨Z1487,(R (R Z5780 u56 56) u120 120),Z1487,Z1487⟩,⟨Z2425,(R Z7447 u28 28),Z2425,Z2425⟩,Z3550⟩,⟨⟨(R u65 Z856 65),Z5240,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1656,(R Z6922 u28 28),Z1656,Z1656⟩,⟨Z2623,Z7707,Z2623,Z2623⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4301 u56 56) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1124 u118 118),(R (R Z5461 u56 56) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1957,Z7074,Z1957,Z1957⟩,Z3018⟩,⟨⟨(R u1 Z398 1),Z4643,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1326,(R (R Z5614 u56 56) u120 120),Z1326,Z1326⟩,⟨Z2202,(R Z7249 u28 28),Z2202,Z2202⟩,Z3372⟩,⟨⟨Z705,(R (R (R (R Z4999 u56 56) u78 78) u100 100) u120 120),Z705,Z705⟩,⟨Z1555,(R (R Z5825 u56 56) u120 120),Z1555,Z1555⟩,⟨Z2454,Z7481,Z2454,Z2454⟩,Z3595⟩,⟨⟨(R u84 Z905 84),(R (R Z5295 u56 56) u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1704 65),Z6944,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2662,(R Z7746 u28 28),Z2662,Z2662⟩,Z3821⟩⟩,⟨⟨⟨Z268,Z4364,Z268,Z268⟩,⟨(R u71 Z1158 71),(R (R Z5491 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2007 71),Z7112,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3059 121)⟩,⟨⟨Z459,(R (R Z4727 u56 56) u120 120),Z459,Z459⟩,⟨Z1377,Z5652,Z1377,Z1377⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7297 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3433⟩,⟨⟨(R u71 Z745 71),(R (R Z5028 u78 78) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1590,Z6030,Z1590,Z1590⟩,⟨Z2507,Z7547,Z2507,Z2507⟩,Z3647⟩,⟨⟨Z958,Z5338,Z958,Z958⟩,⟨Z1758,Z6973,Z1758,Z1758⟩,⟨(R u117 Z2757 117),Z7777,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4091 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 (R u68 Z1015 68) 84),(R (R Z5400 u56 56) u120 120),(R u84 (R u68 Z1015 68) 84),(R u84 (R u68 Z1015 68) 84)⟩,⟨Z1830,Z7016,Z1830,Z1830⟩,(R u117 Z2864 117)⟩,⟨⟨(R u71 Z324 71),Z4464,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1222,(R (R Z5523 u100 100) u107 107),Z1222,Z1222⟩,⟨(R Z2078 u100 100),Z7157,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R Z4949 u56 56) u78 78) u120 120),(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨Z1447,(R (R Z5740 u56 56) u120 120),Z1447,Z1447⟩,⟨(R u126 Z2391 126),Z7416,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3501⟩,⟨⟨(R Z809 u76 76),Z5214,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1634,Z6904,Z1634,Z1634⟩,⟨Z2589,(R Z7647 u28 28),Z2589,Z2589⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4231,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1079,Z5433,Z1079,Z1079⟩,⟨(R u117 Z1914 117),Z7057,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z363 71),(R Z4591 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),Z5576,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7216,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,(R u126 Z3294 126)⟩,⟨⟨(R Z650 u78 78),(R (R (R Z4976 u56 56) u78 78) u120 120),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1497 u125 125),(R (R (R Z5793 u56 56) u107 107) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2430,(R Z7452 u28 28),Z2430,Z2430⟩,Z3566⟩,⟨⟨Z882,(R (R (R Z5255 u56 56) u100 100) u120 120),Z882,Z882⟩,⟨(R u1 Z1663 1),Z6926,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,Z7721,Z2634,Z2634⟩,Z3762⟩⟩,⟨⟨⟨(R (R (R u68 (R Z189 u67 67) 68) u76 76) u100 100),Z4308,(R (R (R u68 (R Z189 u67 67) 68) u76 76) u100 100),(R (R (R u68 (R Z189 u67 67) 68) u76 76) u100 100)⟩,⟨(R Z1128 u118 118),(R (R Z5470 u56 56) u120 120),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1976 u118 118),Z7083,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z422 65),(R (R Z4663 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1337,Z5626,Z1337,Z1337⟩,⟨(R Z2213 u44 44),(R Z7255 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3378⟩,⟨⟨(R u7 Z714 7),(R Z5010 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1574,(R (R Z5840 u56 56) u120 120),Z1574,Z1574⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7502 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3613⟩,⟨⟨Z915,(R (R Z5310 u56 56) u120 120),Z915,Z915⟩,⟨Z1726,Z6953,Z1726,Z1726⟩,⟨Z2666,(R Z7752 u28 28),Z2666,Z2666⟩,Z3825⟩⟩,⟨⟨⟨Z289,Z4383,Z289,Z289⟩,⟨(R u71 Z1167 71),Z5498,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),Z7126,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R Z4925 u78 78) u100 100),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1389,(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),Z1389,Z1389⟩,⟨(R Z2321 u61 61),Z7302,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3445⟩,⟨⟨(R u71 Z751 71),(R Z5036 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1595,Z6885,Z1595,Z1595⟩,⟨(R u121 Z2541 121),(R Z7578 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3656⟩,⟨⟨(R u84 (R u68 Z999 68) 84),Z5346,(R u84 (R u68 Z999 68) 84),(R u84 (R u68 Z999 68) 84)⟩,⟨(R Z1762 u100 100),Z6985,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7785,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4112 u56 56) u78 78) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1044,(R (R Z5416 u56 56) u120 120),Z1044,Z1044⟩,⟨(R (R Z1844 u4 4) u44 44),Z7025,(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,Z2869⟩,⟨⟨(R u71 Z331 71),Z4527,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1239 57),(R (R Z5539 u56 56) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,Z7170,Z2083,Z2083⟩,Z3246⟩,⟨⟨Z606,(R Z4953 u78 78),Z606,Z606⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5751 u56 56) u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2404,Z7427,Z2404,Z2404⟩,Z3517⟩,⟨⟨(R u1 Z817 1),Z5221,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1640,Z6910,Z1640,Z1640⟩,⟨(R Z2607 u118 118),(R Z7689 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4259,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u54 Z1092 54),Z5438,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1928,Z7061,Z1928,Z1928⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5585 u56 56) u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2163 108),Z7226,(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R Z3315 u120 120)⟩,⟨⟨Z657,(R Z4981 u78 78),Z657,Z657⟩,⟨(R u126 Z1533 126),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2441,Z7466,Z2441,Z2441⟩,Z3572⟩,⟨⟨(R u84 Z891 84),(R (R Z5265 u56 56) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1689 65),Z6932,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2644,(R Z7735 u28 28),Z2644,Z2644⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4327,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5476 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1986 7),Z7088,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z4683 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,(R (R Z5635 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),Z7267,(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108)⟩,Z3385⟩,⟨⟨(R u7 Z722 7),(R Z5016 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1581,(R (R Z5851 u56 56) u120 120),Z1581,Z1581⟩,⟨(R u108 Z2486 108),(R Z7524 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3618⟩,⟨⟨(R Z940 u20 20),Z5319,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1737,Z6960,Z1737,Z1737⟩,⟨Z2680,(R Z7761 u28 28),Z2680,Z2680⟩,Z3837⟩⟩,⟨⟨⟨(R Z298 u78 78),(R (R Z4411 u56 56) u120 120),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u71 Z1174 71),(R (R Z5506 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),(R Z7130 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u108 Z3107 108)⟩,⟨⟨Z493,(R Z4929 u78 78),Z493,Z493⟩,⟨Z1393,(R Z5693 u100 100),Z1393,Z1393⟩,⟨Z2334,(R Z7322 u28 28),Z2334,Z2334⟩,Z3452⟩,⟨⟨(R u12 Z770 12),(R (R (R Z5044 u56 56) u78 78) u120 120),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1601,Z6889,Z1601,Z1601⟩,⟨(R u121 Z2548 121),(R Z7591 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3670⟩,⟨⟨(R u84 Z1003 84),(R Z5357 u100 100),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1787,(R Z6992 u28 28),Z1787,Z1787⟩,⟨(R (R u117 Z2771 117) u125 125),Z7796,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4063 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 (R u68 Z1008 68) 84),(R (R Z5379 u56 56) u120 120),(R u84 (R u68 Z1008 68) 84),(R u84 (R u68 Z1008 68) 84)⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z6998 u28 28),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2842,Z7852,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z315 7),Z4427,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5511,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2052,Z7143,Z2052,Z2052⟩,(R u126 Z3202 126)⟩,⟨⟨Z531,(R Z4935 u78 78),Z531,Z531⟩,⟨Z1427,(R (R (R Z5706 u56 56) u100 100) u120 120),Z1427,Z1427⟩,⟨(R Z2345 u125 125),(R Z7360 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3471⟩,⟨⟨(R u12 Z777 12),Z5197,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1606,Z6894,Z1606,Z1606⟩,⟨(R u54 Z2566 54),Z7598,(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4195,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1058 117),Z5423,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1899,Z7045,Z1899,Z1899⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z337 7),Z4547,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1268 121),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2117 121),Z7193,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3258 u125 125)⟩,⟨⟨Z637,(R (R (R Z4963 u56 56) u78 78) u120 120),Z637,Z637⟩,⟨Z1481,(R (R Z5765 u56 56) u120 120),Z1481,Z1481⟩,⟨Z2413,(R Z7444 u28 28),Z2413,Z2413⟩,Z3546⟩,⟨⟨(R u65 Z847 65),Z5234,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1653,Z6919,Z1653,Z1653⟩,⟨Z2613,(R Z7695 u28 28),Z2613,Z2613⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4279 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,(R (R (R Z5451 u56 56) u100 100) u120 120),Z1108,Z1108⟩,⟨(R Z1946 u46 46),Z7069,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u1 Z389 1),(R (R Z4637 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1319,(R (R (R Z5595 u56 56) u100 100) u120 120),Z1319,Z1319⟩,⟨(R u108 Z2175 108),Z7246,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3337⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4990 u78 78),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1547 u78 78),(R (R (R Z5815 u56 56) u107 107) u120 120),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2451,Z7473,Z2451,Z2451⟩,Z3589⟩,⟨⟨(R u84 Z902 84),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1700 65),Z6938,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2657,(R Z7741 u28 28),Z2657,Z2657⟩,Z3799⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4347,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),Z5482,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1995 7),Z7106,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u12 Z452 12),(R (R Z4700 u56 56) u120 120),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1368,Z5646,Z1368,Z1368⟩,⟨Z2295,Z7285,Z2295,Z2295⟩,Z3425⟩,⟨⟨(R u71 Z739 71),(R (R Z5023 u78 78) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1586,(R (R Z5867 u56 56) u120 120),Z1586,Z1586⟩,⟨(R u108 Z2497 108),Z7539,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3635⟩,⟨⟨(R u84 Z948 84),Z5330,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1755,Z6970,Z1755,Z1755⟩,⟨(R u84 Z2701 84),Z7771,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4079 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 (R u68 Z1012 68) 84),(R (R (R Z5387 u56 56) u107 107) u120 120),(R u84 (R u68 Z1012 68) 84),(R u84 (R u68 Z1012 68) 84)⟩,⟨Z1819,Z7009,Z1819,Z1819⟩,(R Z2851 u53 53)⟩,⟨⟨(R u71 Z320 71),Z4443,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1213 84),Z5516,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2058,Z7149,Z2058,Z2058⟩,Z3211⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R Z4941 u78 78),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨(R u84 Z1435 84),(R Z5724 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2382 126),Z7406,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3491⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z5208,(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6899,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2576,Z7630,Z2576,Z2576⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4219 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1070,(R (R Z5428 u56 56) u120 120),Z1070,Z1070⟩,⟨(R u117 Z1905 117),Z7054,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z344 7),(R (R Z4579 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),(R (R Z5569 u56 56) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2131 u107 107),Z7208,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R Z3263 u125 125)⟩,⟨⟨(R Z646 u78 78),(R Z4968 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1490,(R (R Z5786 u56 56) u120 120),Z1490,Z1490⟩,⟨Z2426,(R Z7448 u28 28),Z2426,Z2426⟩,Z3551⟩,⟨⟨Z859,(R (R Z5244 u56 56) u120 120),Z859,Z859⟩,⟨Z1657,Z6923,Z1657,Z1657⟩,⟨Z2626,Z7710,Z2626,Z2626⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4303 u56 56) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1125 u118 118),Z5462,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1971 u118 118),Z7075,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u65 Z415 65),Z4644,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1328,Z5616,Z1328,Z1328⟩,⟨Z2207,(R Z7250 u28 28),Z2207,Z2207⟩,Z3373⟩,⟨⟨(R u7 Z707 7),(R (R Z5003 u78 78) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1557,(R (R Z5829 u56 56) u120 120),Z1557,Z1557⟩,⟨Z2463,Z7486,Z2463,Z2463⟩,Z3596⟩,⟨⟨(R u84 Z906 84),(R (R Z5300 u56 56) u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1712,Z6947,Z1712,Z1712⟩,⟨Z2663,(R Z7747 u28 28),Z2663,Z2663⟩,Z3822⟩⟩,⟨⟨⟨Z269,Z4371,Z269,Z269⟩,⟨(R u71 Z1161 71),Z5493,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2010 71),(R Z7118 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z3069 u107 107)⟩,⟨⟨Z476,Z4731,Z476,Z476⟩,⟨Z1384,(R Z5657 u100 100),Z1384,Z1384⟩,⟨(R (R Z2318 u46 46) u61 61),Z7298,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3437⟩,⟨⟨(R u71 Z746 71),(R Z5029 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1591,(R Z6130 u28 28),Z1591,Z1591⟩,⟨(R u57 Z2509 57),Z7550,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3649⟩,⟨⟨(R Z969 u67 67),(R Z5340 u100 100),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1759 u100 100),Z6975,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u117 Z2758 117),Z7779,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4095 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 (R u68 Z1016 68) 84),(R (R Z5405 u56 56) u120 120),(R u84 (R u68 Z1016 68) 84),(R u84 (R u68 Z1016 68) 84)⟩,⟨(R Z1839 u44 44),Z7017,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u117 Z2865 117)⟩,⟨⟨(R u71 Z325 71),Z4467,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1225 84),(R Z5526 u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2079 u100 100) u120 120),Z7158,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R (R (R u12 (R Z572 u4 4) 12) u28 28) u44 44),(R Z4950 u78 78),(R (R (R u12 (R Z572 u4 4) 12) u28 28) u44 44),(R (R (R u12 (R Z572 u4 4) 12) u28 28) u44 44)⟩,⟨Z1461,Z5741,Z1461,Z1461⟩,⟨(R Z2396 u78 78),Z7418,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3503⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z5216,(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1635,Z6905,Z1635,Z1635⟩,⟨Z2590,(R Z7649 u28 28),Z2590,Z2590⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4243 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1082,(R Z5434 u107 107),Z1082,Z1082⟩,⟨Z1919,(R Z7058 u28 28),Z1919,Z1919⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z364 71),(R Z4595 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1282,(R (R Z5578 u56 56) u120 120),Z1282,Z1282⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z7217 u28 28),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,(R u126 Z3302 126)⟩,⟨⟨Z651,(R Z4978 u78 78),Z651,Z651⟩,⟨(R Z1498 u125 125),(R Z5795 u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2431,Z7459,Z2431,Z2431⟩,Z3568⟩,⟨⟨(R Z885 u20 20),Z5258,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1666 1),Z6927,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2635,Z7725,Z2635,Z2635⟩,Z3763⟩⟩,⟨⟨⟨Z194,Z4311,Z194,Z194⟩,⟨Z1129,Z5471,Z1129,Z1129⟩,⟨Z1977,Z7084,Z1977,Z1977⟩,(R u57 Z3029 57)⟩,⟨⟨(R u65 Z424 65),Z4667,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1338,(R (R Z5629 u56 56) u120 120),Z1338,Z1338⟩,⟨(R Z2214 u44 44),(R Z7256 u28 28),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3380⟩,⟨⟨(R u7 Z716 7),(R (R Z5012 u78 78) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1578,(R (R Z5844 u56 56) u120 120),Z1578,Z1578⟩,⟨(R u108 Z2481 108),Z7506,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3614⟩,⟨⟨Z917,(R (R Z5311 u56 56) u120 120),Z917,Z917⟩,⟨Z1729,Z6954,Z1729,Z1729⟩,⟨Z2668,(R Z7753 u28 28),Z2668,Z2668⟩,Z3830⟩⟩,⟨⟨⟨Z292,(R Z4387 u107 107),Z292,Z292⟩,⟨(R u71 Z1169 71),(R (R Z5500 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),Z7127,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R (R Z489 u76 76) u78 78),(R Z4926 u78 78),(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨Z1390,(R (R Z5679 u100 100) u107 107),Z1390,Z1390⟩,⟨Z2323,Z7305,Z2323,Z2323⟩,Z3446⟩,⟨⟨Z754,(R Z5037 u78 78),Z754,Z754⟩,⟨Z1597,Z6886,Z1597,Z1597⟩,⟨(R u121 Z2542 121),(R Z7588 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3658⟩,⟨⟨(R u84 Z1000 84),Z5347,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1764 u100 100),Z6987,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7788,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4115 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1046 u53 53),Z5417,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1871,Z7029,Z1871,Z1871⟩,(R Z2876 u120 120)⟩,⟨⟨(R u71 Z332 71),Z4531,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1242 57),Z5540,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),Z7173,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3254⟩,⟨⟨Z609,(R Z4956 u78 78),Z609,Z609⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5753 u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2405,(R Z7434 u28 28),Z2405,Z2405⟩,Z3519⟩,⟨⟨(R u1 Z823 1),Z5222,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1642,Z6912,Z1642,Z1642⟩,⟨(R Z2608 u118 118),(R Z7690 u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4263,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u54 Z1095 54),(R (R Z5440 u56 56) u120 120),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1931,Z7062,Z1931,Z1931⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z368 71),(R Z4615 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5586,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2164 108),Z7232,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3317⟩,⟨⟨Z663,(R (R Z4982 u78 78) u107 107),Z663,Z663⟩,⟨(R u126 Z1535 126),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2443,Z7468,Z2443,Z2443⟩,Z3574⟩,⟨⟨(R u84 Z892 84),Z5266,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1692 65),Z6933,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2645,(R Z7736 u28 28),Z2645,Z2645⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4331,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5478 u56 56) u107 107) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1987 7),Z7094,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z4684 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,Z5637,Z1358,Z1358⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z7270,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,Z3386⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5018 u56 56) u78 78) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1582,(R (R Z5854 u56 56) u120 120),Z1582,Z1582⟩,⟨(R u108 Z2487 108),(R Z7526 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3619⟩,⟨⟨(R Z941 u20 20),Z5322,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1738,(R Z6961 u28 28),Z1738,Z1738⟩,⟨(R (R Z2688 u20 20) u56 56),(R Z7762 u28 28),(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩,Z3840⟩⟩,⟨⟨⟨(R u7 Z303 7),(R (R Z4412 u56 56) u120 120),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1175 71),(R (R Z5507 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),(R Z7132 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u108 Z3114 108)⟩,⟨⟨(R u12 Z496 12),(R Z4930 u78 78),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1421,(R (R (R Z5695 u56 56) u100 100) u120 120),Z1421,Z1421⟩,⟨Z2336,Z7325,Z2336,Z2336⟩,Z3454⟩,⟨⟨(R u12 Z771 12),(R Z5046 u78 78),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1602,Z6890,Z1602,Z1602⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7592 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3672⟩,⟨⟨(R u84 (R u68 Z1004 68) 84),(R (R (R Z5360 u56 56) u100 100) u120 120),(R u84 (R u68 Z1004 68) 84),(R u84 (R u68 Z1004 68) 84)⟩,⟨Z1788,(R Z6993 u28 28),Z1788,Z1788⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7810,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27889 ok27889)
