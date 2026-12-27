import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s38570 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359083) (lf 6272586621870053474326) (lf 57349)) (node (lf 22542605918217) (lf 688168) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560226109437932765320) (lf 105558888316992) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500509225) (lf 1103490771363348516) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 81000834017453136196747268) (lf 102260353220619) (lf 882806692772347936) (lf 81000834017453136196747268)) (node (lf 3959857203) (lf 9150503889449974857772) (lf 3959857203) (lf 3959857203)) (node (lf 123159329734856) (lf 13690912844) (lf 123159329734856) (lf 123159329734856)) (node (lf 1728691) (lf 1130534361105285182) (lf 1728691) (lf 1728691))) (node (node (lf 14563942551) (lf 10469408796) (lf 8560199070791429079082) (lf 14563942551)) (node (lf 35738356211743) (lf 125351037141044) (lf 35738356211743) (lf 35738356211743)) (node (lf 1126020317460381850) (lf 9150639022727563657306) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211529) (lf 972874285662797832) (lf 3211529) (lf 3211529))) (node (node (lf 4228112411) (lf 837764092583575592) (lf 7969885257028256448574) (lf 4228112411)) (node (lf 1026932878649893058) (lf 9150566945342316298294) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15504007331) (lf 138000521658388) (lf 15504007331) (lf 15504007331)) (node (lf 3408183) (lf 6272640659568023879692) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335443) (lf 3252619) (lf 999895884366594070) (lf 1335443)) (node (lf 102815948431523) (lf 1117019159478976552) (lf 102815948431523) (lf 102815948431523)) (node (lf 128656552321218) (lf 123158187999296) (lf 128656552321218) (lf 128656552321218)) (node (lf 1630361895557480490) (lf 138001058709546) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1140957193) (lf 1053954470104891403) (lf 891809494249029668) (lf 1140957193)) (node (lf 30239992635415) (lf 8634058105779951190060) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704933445) (lf 128656551526476) (lf 5704933445) (lf 5704933445)) (node (lf 1693419988264484952) (lf 1130525565817438282) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 972878685320429716) (lf 7379562406379015110684) (lf 1071961176730878014) (lf 972878685320429716)) (node (lf 141300197744825) (lf 1117015860944044084) (lf 141300197744825) (lf 141300197744825)) (node (lf 105784551419033653416149022) (lf 128658296356966) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178773) (lf 7453367386077380771848) (lf 3178773) (lf 3178773))) (node (node (lf 123158188531868) (lf 136347495333928) (lf 8191327254005001420868) (lf 123158188531868)) (node (lf 13423403202) (lf 8486367067296275890234) (lf 13423403202) (lf 13423403202)) (node (lf 130307497435301) (lf 134701986791446) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195205) (lf 1071957875780075532) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 918820090991050763) (lf 792721505682456602) (lf 10000343173)) (node (lf 97318390292621) (lf 6863008545114027376684) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 1026930672914825288) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 134703463399494) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 16643981323) (lf 855780697364217894) (lf 10403111059)) (node (lf 7010591510958326464662) (lf 1008906378532012084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348821) (lf 1053965465221333076) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056379) (lf 7453115184498247565320) (lf 2056379) (lf 2056379))) (node (node (lf 119859250954395) (lf 8412634117704157593628) (lf 1044949474571255888) (lf 119859250954395)) (node (lf 5033730115) (lf 7379562420672666271798) (lf 5033730115) (lf 5033730115)) (node (lf 6510223393) (lf 1130512367248523272) (lf 6510223393) (lf 6510223393)) (node (lf 3178785) (lf 5534689831825006821388) (lf 3178785) (lf 3178785))) (node (node (lf 29139809902627) (lf 1053944574500093992) (lf 8781695128555888640080) (lf 29139809902627)) (node (lf 48933703852101) (lf 1026922976333430842) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407277777095) (lf 1130496975293464602) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178833) (lf 8191075026037589147668) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9740061023700435124228) (lf 1026915279751708683) (lf 1044936278955327514) (lf 9740061023700435124228)) (node (lf 8707709976289488437388) (lf 7379562415175108132908) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989323) (lf 9150611991234194735176) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 134703329247300) (lf 679987) (lf 679987))) (node (node (lf 85771907383428) (lf 7379472334386467536924) (lf 7674728331454972461094) (lf 85771907383428)) (node (lf 105015911211163) (lf 1035933474257109044) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711950553) (lf 1053965465221333078) (lf 16711950553) (lf 16711950553)) (node (lf 3187075) (lf 828753600028393480) (lf 3187075) (lf 3187075))) (node (node (lf 86322065875085) (lf 10469687324) (lf 972886383511928902) (lf 86322065875085)) (node (lf 46734412161093) (lf 100061330178102) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214162190496) (lf 138000521592844) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3162411) (lf 8781316788803793485836) (lf 3162411) (lf 3162411))) (node (node (lf 125355869642914) (lf 1117002666804314152) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912455614601) (lf 8634112156672061128762) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500755045) (lf 1130507970812559392) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178845) (lf 972878684514615316) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 548869) (lf 3285391) (lf 8560009908611962896406) (lf 548869)) (node (lf 1333088032240467976) (lf 704552) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1663051) (lf 1035933474257272896) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 1130534359360454692) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112711552966797) (lf 918839882200645643) (lf 8560145022098342395936) (lf 112711552966797)) (node (lf 12550856883) (lf 1008900880974118956) (lf 12550856883) (lf 12550856883)) (node (lf 1728595) (lf 8634058123372137234508) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 1130531062973005892) (lf 2023543) (lf 2023543))) (node (node (lf 10805747849) (lf 819740899725983772) (lf 107764488994884) (lf 10805747849)) (node (lf 1432179320012849182) (lf 688180) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 745501) (lf 9150612004428334268512) (lf 745501) (lf 745501)) (node (lf 3326217) (lf 882806691161735176) (lf 3326217) (lf 3326217))) (node (node (lf 6375858207) (lf 1008900880973791272) (lf 8191327250706466537534) (lf 6375858207)) (node (lf 1026932878448541828) (lf 8634085132875273601078) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731139018789) (lf 1130517865612050452) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473723) (lf 7305676342096147333132) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1089541) (lf 3449251) (lf 936849887629803542) (lf 1089541)) (node (lf 15771984035) (lf 16643981352) (lf 15771984035) (lf 15771984035)) (node (lf 1679437) (lf 126456722931776) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234498250) (lf 1130514568553513002) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 5435957257) (lf 128649974677515) (lf 1071953479344177188) (lf 5435957257)) (node (lf 11437512780695877238806) (lf 8634085127377715462188) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5973385237) (lf 125351037157460) (lf 5973385237) (lf 5973385237)) (node (lf 141303956299993) (lf 1103509466014089296) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1269787) (lf 8486367050803601473564) (lf 999906881227702340) (lf 1269787)) (node (lf 106115557105825) (lf 15301640244) (lf 106115557105825) (lf 106115557105825)) (node (lf 15034212570) (lf 1130485978969063432) (lf 15034212570) (lf 15034212570)) (node (lf 3326229) (lf 8781532959386884407304) (lf 3326229) (lf 3326229))) (node (node (lf 2886000675) (lf 918834384642424872) (lf 8560199086184591867974) (lf 2886000675)) (node (lf 15436669122) (lf 900822185693216826) (lf 15436669122) (lf 15436669122)) (node (lf 9003074083391570215076) (lf 1103489670912180246) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162439) (lf 8560172032700990390284) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074117765) (lf 10469212171) (lf 828753601236353050) (lf 11074117765)) (node (lf 130303739125925) (lf 819749695953223724) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323533) (lf 981894675970048072) (lf 130306155323533) (lf 130306155323533)) (node (lf 61030076833871) (lf 134704134488144) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14161240211) (lf 918820090991149084) (lf 972874287676063782) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 864793387331960884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769431) (lf 1117018059967332436) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105589) (lf 7231799291609604079624) (lf 2105589) (lf 2105589))) (node (node (lf 18143888236565) (lf 85767679016988) (lf 1071975470382039128) (lf 18143888236565)) (node (lf 13624713411) (lf 8412580088802280210486) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179297) (lf 1130522262853320712) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326241) (lf 6124985642184786214924) (lf 3326241) (lf 3326241))) (node (node (lf 29140078370853) (lf 105558753935400) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166948361) (lf 12482936890) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407143526599) (lf 1130507970409906202) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342673) (lf 828753600833699860) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9740205152083120300038) (lf 119852807651339) (lf 792724804620042272) (lf 9740205152083120300038)) (node (lf 1958065) (lf 8265006130714777223212) (lf 1958065) (lf 1958065)) (node (lf 7449862223) (lf 9150639012831959007304) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 138002669437008) (lf 2007267) (lf 2007267))) (node (node (lf 10256777031044682629126) (lf 8412490002516081475612) (lf 101166882308138) (lf 10256777031044682629126)) (node (lf 9224227824150619963546) (lf 109956800512052) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6376087579) (lf 15301640278) (lf 6376087579) (lf 6376087579)) (node (lf 3260675) (lf 8560036922513145774088) (lf 3260675) (lf 3260675))) (node (node (lf 103914654638221) (lf 119857237147676) (lf 1044946176573243466) (lf 103914654638221)) (node (lf 97926090784102505085681668) (lf 1035927976699134006) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778806339) (lf 1130512367516958732) (lf 6778806339) (lf 6778806339)) (node (lf 3326251) (lf 828747003226963980) (lf 3326251) (lf 3326251))) (node (node (lf 125355869642884) (lf 1008918473160097832) (lf 125355869642884) (lf 125355869642884)) (node (lf 119311039013061) (lf 7527172407557188288576) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047274537) (lf 1130517866417356832) (lf 7047274537) (lf 7047274537)) (node (lf 3318163) (lf 7305793440084505690132) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548875) (lf 3408241) (lf 828753600967917590) (lf 548875)) (node (lf 1333122667058069512) (lf 1026943867054456872) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 99740291179273090748661770) (lf 1008911876090413120) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1117020816129425608) (lf 134702523793446) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 112161730035853) (lf 109956800512011) (lf 8560172043696106668064) (lf 112161730035853)) (node (lf 12550824083) (lf 1116987273641623596) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 8486511192379956658252) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 1130517868967493702) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563844233) (lf 8412535038512355262492) (lf 122058140155998) (lf 14563844233)) (node (lf 12819325111) (lf 136347495612468) (lf 12819325111) (lf 12819325111)) (node (lf 696397) (lf 9150639026026098540640) (lf 696397) (lf 696397)) (node (lf 3260685) (lf 999900281473581064) (lf 3260685) (lf 3260685))) (node (node (lf 10625612834976808796176) (lf 100059182432296) (lf 8560181070686570725444) (lf 10625612834976808796176)) (node (lf 56630687899719) (lf 125356540198966) (lf 56630687899719) (lf 56630687899719)) (node (lf 1603336999258325028) (lf 1130531059751780372) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3350935) (lf 855780695619387404) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 7969849206241004863510) (lf 4630585349)) (node (lf 1417261) (lf 900814488306352172) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 918844280918343752) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444022773874507946) (lf 1130531061228175402) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1812111379) (lf 704523) (lf 1044936279626416164) (lf 1812111379)) (node (lf 105015777091735) (lf 125355869110316) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232775721031) (lf 1008926169741606996) (lf 52232775721031) (lf 52232775721031)) (node (lf 136904835801273) (lf 1130534362850115672) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85232590957989897477251082) (lf 900805693153017884) (lf 972886382975057990) (lf 85232590957989897477251082)) (node (lf 7121298999747529801888) (lf 7379535399074901999670) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1827034) (lf 134701986676744) (lf 1827034) (lf 1827034)) (node (lf 3277079) (lf 8781541966586139164680) (lf 3277079) (lf 3277079))) (node (node (lf 12013838499) (lf 1035927976698888232) (lf 8560226107782356140102) (lf 12013838499)) (node (lf 57729259987013) (lf 918836584202731578) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029942616103) (lf 1103503964563554326) (lf 61029942616103) (lf 61029942616103)) (node (lf 3293511) (lf 8560199054298754662412) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221798021) (lf 327687) (lf 8781415875692177211418) (lf 13221798021)) (node (lf 130304007577765) (lf 8486322023603420708908) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062963875027697804) (lf 1117002666804428872) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7449944145) (lf 134705074012254) (lf 7449944145) (lf 7449944145))) (node (node (lf 46732801122323) (lf 1008892084880736284) (lf 882806693175001126) (lf 46732801122323)) (node (lf 16711622839) (lf 1026922976333217844) (lf 16711622839) (lf 16711622839)) (node (lf 66526426865737) (lf 1117021358502264916) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007229) (lf 7231817306008113594376) (lf 2007229) (lf 2007229))) (node (node (lf 1946378261) (lf 1035913683047972892) (lf 972881985465417790) (lf 1946378261)) (node (lf 14161600707) (lf 8265042165009354391606) (lf 14161600707) (lf 14161600707)) (node (lf 141302345441489) (lf 1130534357481406472) (lf 141302345441489) (lf 141302345441489)) (node (lf 3227943) (lf 7010429357724455305228) (lf 3227943) (lf 3227943))) (node (node (lf 55528894308389) (lf 1053947873035026472) (lf 55528894308389) (lf 55528894308389)) (node (lf 57730333745161) (lf 8486484160886587736122) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870068535266394310) (lf 1130517866014703642) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359063) (lf 101166882127892) (lf 3359063) (lf 3359063)))) (node (node (node (lf 221195) (lf 425995) (lf 101166882226208) (lf 221195)) (node (lf 1564839) (lf 900814489111822380) (lf 1564839) (lf 1564839)) (node (lf 5436448841) (lf 981896874993287244) (lf 5436448841) (lf 5436448841)) (node (lf 2023651) (lf 138004682702958) (lf 2023651) (lf 2023651))) (node (node (lf 12282159251) (lf 900805692213329948) (lf 1071953479746830378) (lf 12282159251)) (node (lf 12685107373) (lf 112155823800372) (lf 12685107373) (lf 12685107373)) (node (lf 52232909840411) (lf 16643981398) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326211) (lf 7969759126551875895304) (lf 3326211) (lf 3326211))) (node (node (lf 846764701413228684) (lf 123155772080156) (lf 1071971072872398928) (lf 846764701413228684)) (node (lf 97926681115943860034904068) (lf 981884780365398070) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7181459523) (lf 1130525561656688652) (lf 7181459523) (lf 7181459523)) (node (lf 3457325) (lf 8559982881516640485388) (lf 3457325) (lf 3457325))) (node (node (lf 10846928731713944436742) (lf 13690830888) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 119310502109321) (lf 109964048269376) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047258185) (lf 1130534359092019232) (lf 7047258185) (lf 7047258185)) (node (lf 3391845) (lf 7674737328758622568468) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539313) (lf 882802294054748182) (lf 77978150488493595035746308)) (node (lf 10994736873683535806474) (lf 15033172008) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 129206375243971) (lf 8412724209487914467392) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030076801067) (lf 1130525563401519142) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 647185) (lf 112155823800331) (lf 828753601907441700) (lf 647185)) (node (lf 169328347856916) (lf 11543429164) (lf 169328347856916) (lf 169328347856916)) (node (lf 14698569923) (lf 9150611993433217990732) (lf 14698569923) (lf 14698569923)) (node (lf 16712130743) (lf 1103509465343000646) (lf 16712130743) (lf 16712130743))) (node (node (lf 14564139169) (lf 837755298235498524) (lf 891817191635730494) (lf 14564139169)) (node (lf 175926223028256) (lf 1117012562409111604) (lf 175926223028256) (lf 175926223028256)) (node (lf 1826911) (lf 9150621013826612281444) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 7305766411889671651336) (lf 3244303) (lf 3244303))) (node (node (lf 12953329821) (lf 5637570600) (lf 7969930296323065118788) (lf 12953329821)) (node (lf 98531217821732469624815622) (lf 7379562422871689527354) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108474425509) (lf 1103472078725873686) (lf 128108474425509) (lf 128108474425509)) (node (lf 3473729) (lf 882806691430170636) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483200005) (lf 85764591550475) (lf 8560181045397803286550) (lf 2483200005)) (node (lf 164929764409356) (lf 1026915279751774252) (lf 164929764409356) (lf 164929764409356)) (node (lf 5167947789) (lf 112163608428616) (lf 5167947789) (lf 5167947789)) (node (lf 15906676941) (lf 134702926528574) (lf 15906676941) (lf 15906676941))) (node (node (lf 10134659219) (lf 14630469643) (lf 8560199067492894195748) (lf 10134659219)) (node (lf 100617327796375) (lf 918834384642424884) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151174) (lf 1117012562409111636) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9187586568371679461560) (lf 1130534363923857512) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 120409073885339) (lf 109961632350236) (lf 936859784979284042) (lf 120409073885339)) (node (lf 9445602264933327044768) (lf 8264979114614571089974) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 53332690018337) (lf 1130507969201946632) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195163) (lf 8560226073697495678984) (lf 3195163) (lf 3195163))) (node (node (lf 12013887651) (lf 102260219002920) (lf 8191291228506517274698) (lf 12013887651)) (node (lf 44535120453641) (lf 112162668904506) (lf 44535120453641) (lf 44535120453641)) (node (lf 108203214782563847118798918) (lf 1130534358420930582) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195211) (lf 7674521155976508391444) (lf 3195211) (lf 3195211)))) (node (node (node (lf 581639) (lf 918828887084204043) (lf 882806692369694746) (lf 581639)) (node (lf 130303739076749) (lf 8264979109117012951084) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465223) (lf 8634085142770878251080) (lf 5436465223) (lf 5436465223)) (node (lf 24696914000) (lf 134706147754094) (lf 24696914000) (lf 24696914000))) (node (node (lf 10182981046450943836164) (lf 1116978477548240924) (lf 972878685722574886) (lf 10182981046450943836164)) (node (lf 34638576050203) (lf 105558753935412) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691900407449987498056) (lf 1053962166686400598) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 17249018049) (lf 8560009900915381501960) (lf 17249018049) (lf 17249018049))) (node (node (lf 1946329101) (lf 981870486714236956) (lf 972885284000301124) (lf 1946329101)) (node (lf 8338874188302428700867) (lf 8043699250522946633782) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1153045214564909264) (lf 1130491476795719692) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3408169) (lf 7674512144379207122956) (lf 3408169) (lf 3408169))) (node (node (lf 88255274378863047984037892) (lf 109956800512040) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595147973) (lf 8634085135074296856634) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 1130494776672829472) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227993) (lf 972874286468104212) (lf 3227993) (lf 3227993)))) (node (node (node (lf 42334217805837) (lf 12214255623) (lf 972874287273410592) (lf 42334217805837)) (node (lf 12953460909) (lf 918828887621337132) (lf 12953460909) (lf 12953460909)) (node (lf 5436416017) (lf 1053954470104957004) (lf 5436416017) (lf 5436416017)) (node (lf 2056403) (lf 1130517868430622782) (lf 2056403) (lf 2056403))) (node (node (lf 12416376981) (lf 1008892084880834588) (lf 7969876238833885413418) (lf 12416376981)) (node (lf 12684992669) (lf 13690830900) (lf 12684992669) (lf 12684992669)) (node (lf 120410684874907) (lf 123159932829786) (lf 120410684874907) (lf 120410684874907)) (node (lf 3514795) (lf 882802293115224072) (lf 3514795) (lf 3514795))) (node (node (lf 2214846487) (lf 126454307012636) (lf 1044957171689521246) (lf 2214846487)) (node (lf 125907840344261) (lf 12214517814) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369789635) (lf 1130491477332590612) (lf 15369789635) (lf 15369789635)) (node (lf 3424565) (lf 7453205258689818394636) (lf 3424565) (lf 3424565))) (node (node (lf 10847144912192639614982) (lf 125351037141032) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107132035209) (lf 8412634137495366893632) (lf 128107132035209) (lf 128107132035209)) (node (lf 57731139051561) (lf 138000521789476) (lf 57731139051561) (lf 57731139051561)) (node (lf 3539301) (lf 8560226080294565445652) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 90117) (lf 3391851) (lf 7010456384819777716246) (lf 90117)) (node (lf 57727112241189) (lf 123151745466408) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262138234951729288) (lf 981890277923520576) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835916005) (lf 1130514568150859812) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 95118293049477) (lf 981886979388424203) (lf 891813892027105312) (lf 95118293049477)) (node (lf 3557187619) (lf 112161729380396) (lf 3557187619) (lf 3557187619)) (node (lf 14027423944) (lf 8265123241897275113548) (lf 14027423944) (lf 14027423944)) (node (lf 9224480056518695862450) (lf 1103490773510832196) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416376969) (lf 7084369465202851627036) (lf 7969930282029413957674) (lf 12416376969)) (node (lf 34638576148511) (lf 126450682986548) (lf 34638576148511) (lf 34638576148511)) (node (lf 794715) (lf 128657491050586) (lf 794715) (lf 794715)) (node (lf 3227913) (lf 1044931879700856840) (lf 3227913) (lf 3227913))) (node (node (lf 6375596059) (lf 864785690750451752) (lf 8191246185913173721150) (lf 6375596059)) (node (lf 918844288368394372) (lf 119858981978166) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15772442819) (lf 134702523645972) (lf 15772442819) (lf 15772442819)) (node (lf 3522871) (lf 792724803277864972) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597587) (lf 3375481) (lf 1044931880640380950) (lf 1597587)) (node (lf 129204227498147) (lf 15435874344) (lf 129204227498147) (lf 129204227498147)) (node (lf 128657491853515) (lf 8486529200181396406336) (lf 128657491853515) (lf 128657491853515)) (node (lf 131407546245323) (lf 1130507971483648042) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 2214731789) (lf 5772050443) (lf 936845490522816548) (lf 2214731789)) (node (lf 34638307581975) (lf 9150566939844758159404) (lf 34638307581975) (lf 34638307581975)) (node (lf 5704933397) (lf 136353133035596) (lf 5704933397) (lf 5704933397)) (node (lf 206716307161192) (lf 1130531063375659082) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 972878684649324680) (lf 7527136358968959959068) (lf 891820490170613828) (lf 972878684649324680)) (node (lf 106115691323553) (lf 15033172020) (lf 106115691323553) (lf 106115691323553)) (node (lf 12913153249393756454942) (lf 136354877866086) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195157) (lf 7674728314962298044424) (lf 3195157) (lf 3195157))) (node (node (lf 1335331) (lf 426024) (lf 8560262135479863541828) (lf 1335331)) (node (lf 126457260597442) (lf 8633941019886220738618) (lf 126457260597442) (lf 126457260597442)) (node (lf 9003074085041039229124) (lf 138000521674774) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227973) (lf 7674701295563557027852) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074084997) (lf 85767544340491) (lf 828750302701420570) (lf 11074084997)) (node (lf 130304007577771) (lf 7379517379178834346028) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871693) (lf 1053952271081701448) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960551) (lf 138001998282822) (lf 7449960551) (lf 7449960551))) (node (node (lf 12013723795) (lf 774704900767809564) (lf 882802295128490022) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 1026920777309929524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603593) (lf 1117015860944044116) (lf 48934106603593) (lf 48934106603593)) (node (lf 2105595) (lf 792714907404632072) (lf 2105595) (lf 2105595))) (node (node (lf 981886983818403986) (lf 8486421093999130017820) (lf 1071971072335528016) (lf 981886983818403986)) (node (lf 5570601027) (lf 7527136373262611120182) (lf 5570601027) (lf 5570601027)) (node (lf 53332287299617) (lf 1130514566271811592) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211553) (lf 5682263784414951669772) (lf 3211553) (lf 3211553))) (node (node (lf 55528088969251) (lf 1116994970222805032) (lf 55528088969251) (lf 55528088969251)) (node (lf 57729796874309) (lf 1035930175722389562) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407277777063) (lf 138000521707546) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211601) (lf 792723704303091732) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9740205138888510980100) (lf 11543085067) (lf 7969885237237047148570) (lf 9740205138888510980100)) (node (lf 1450155) (lf 7527136367765052981292) (lf 1450155) (lf 1450155)) (node (lf 7449731147) (lf 125357748158536) (lf 7449731147) (lf 7449731147)) (node (lf 1666396739890462770) (lf 134703463465030) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1237015) (lf 7527046286976412385308) (lf 7969876236634862157862) (lf 1237015)) (node (lf 102816351084699) (lf 1116998268757737524) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711885001) (lf 1117015860944044118) (lf 16711885001) (lf 16711885001)) (node (lf 3195139) (lf 7231871349203642138632) (lf 3195139) (lf 3195139))) (node (node (lf 103914386186389) (lf 8265123215508996046876) (lf 999907981276201030) (lf 103914386186389)) (node (lf 55530505183301) (lf 981884780365381686) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 134702523580428) (lf 1859683) (lf 1859683)) (node (lf 3195179) (lf 6125012663782550487052) (lf 3195179) (lf 3195179))) (node (node (lf 1026915284114751620) (lf 13422362664) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906183) (lf 126456320278586) (lf 128107668906183) (lf 128107668906183)) (node (lf 57731273498665) (lf 1130511269347491872) (lf 57731273498665) (lf 57731273498665)) (node (lf 3162463) (lf 1044936278552674324) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 155655) (lf 3309935) (lf 792723704437309462) (lf 155655)) (node (lf 1333122667058085924) (lf 1026940568519524392) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 58829979623499) (lf 1053947873035190336) (lf 58829979623499) (lf 58829979623499)) (node (lf 1117020816129425608) (lf 1130496976098770982) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 94568470126724) (lf 12885426187) (lf 7674728328156437577760) (lf 94568470126724)) (node (lf 12282388643) (lf 1026915279752036396) (lf 12282388643) (lf 12282388643)) (node (lf 5839167571) (lf 9150566957436944203852) (lf 5839167571) (lf 5839167571)) (node (lf 8121147495) (lf 1130534361507938372) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416458901) (lf 819740899860201500) (lf 108864000622662) (lf 12416458901)) (node (lf 106115691405495) (lf 119852807929908) (lf 106115691405495) (lf 106115691405495)) (node (lf 794709) (lf 125359358771296) (lf 794709) (lf 794709)) (node (lf 3178765) (lf 891813890416492552) (lf 3178765) (lf 3178765))) (node (node (lf 1318945) (lf 1026915279751708712) (lf 8560262132181328658494) (lf 1318945)) (node (lf 1026932878649892996) (lf 9150593966940080570422) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1603338648727339076) (lf 1103500665894404116) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3244351) (lf 7453250294686092181516) (lf 3244351) (lf 3244351)))) (node (node (node (lf 872488965) (lf 3473785) (lf 1044936278686892054) (lf 872488965)) (node (lf 15772115115) (lf 819749693805723692) (lf 15772115115) (lf 15772115115)) (node (lf 44535388921925) (lf 128655746220096) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224444023324234498218) (lf 1130517867088445482) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 5436088337) (lf 688139) (lf 855785095276511268) (lf 5436088337)) (node (lf 101717107957927) (lf 123156845821996) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972254741) (lf 128649974693972) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775456441) (lf 1130534362313244752) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 50031738724379) (lf 105563585773596) (lf 1044942877501489220) (lf 50031738724379)) (node (lf 106115288670369) (lf 15435874356) (lf 106115288670369) (lf 106115288670369)) (node (lf 15034212570) (lf 1130488177992351752) (lf 15034212570) (lf 15034212570)) (node (lf 3162391) (lf 7674737322161552801800) (lf 3162391) (lf 3162391))) (node (node (lf 3422871587) (lf 100061195714600) (lf 8781560015069509140550) (lf 3422871587)) (node (lf 1646665) (lf 900822185827434554) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 1103490770423824406) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211591) (lf 7453376395475658784780) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 3489988619) (lf 7305676349792728727578) (lf 13221601413)) (node (lf 130303739125901) (lf 8043600165833586163756) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886822541) (lf 1008916274136924232) (lf 130305886822541) (lf 130305886822541)) (node (lf 1648378493627318350) (lf 138002669371472) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 7748434236364146507923) (lf 85767544438812) (lf 1044931881714122790) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 918836583665713204) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882121) (lf 15301640276) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105581) (lf 7674521149379438624776) (lf 2105581) (lf 2105581))) (node (node (lf 18143888236557) (lf 981870486714220572) (lf 1071984266475061352) (lf 18143888236557)) (node (lf 14161584323) (lf 105565330604086) (lf 14161584323) (lf 14161584323)) (node (lf 141302345490641) (lf 1130525561388253192) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309861) (lf 6272559594774731063308) (lf 3309861) (lf 3309861))) (node (node (lf 24741763391493) (lf 1008911876090232872) (lf 24741763391493) (lf 24741763391493)) (node (lf 57729259970569) (lf 981886979388653626) (lf 57729259970569) (lf 57729259970569)) (node (lf 127008828350631) (lf 1130511268944838682) (lf 127008828350631) (lf 127008828350631)) (node (lf 3277139) (lf 7674593213570546450452) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13490004101) (lf 125351036878855) (lf 828753601639006240) (lf 13490004101)) (node (lf 1400999) (lf 8412580083304722071596) (lf 1400999) (lf 1400999)) (node (lf 1712209) (lf 128656283091016) (lf 1712209) (lf 1712209)) (node (lf 2007251) (lf 134704671424600) (lf 2007251) (lf 2007251))) (node (node (lf 10256777044238822162438) (lf 8633850931400998748188) (lf 855780697632653354) (lf 10256777044238822162438)) (node (lf 9224218816401005428890) (lf 981894675969933364) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6107586635) (lf 15435874390) (lf 6107586635) (lf 6107586635)) (node (lf 3285391) (lf 8781397851398063046664) (lf 3285391) (lf 3285391))) (node (node (lf 103914386137229) (lf 8412724189696705167388) (lf 972891881070067792) (lf 103914386137229)) (node (lf 97926681079912863791333380) (lf 1053942375477051446) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778806307) (lf 1130514566540247052) (lf 6778806307) (lf 6778806307)) (node (lf 3375405) (lf 7231817308207136849932) (lf 3375405) (lf 3375405))) (node (node (lf 1368103) (lf 1026932871938015272) (lf 1368103) (lf 1368103)) (node (lf 128107132035269) (lf 900825484228100160) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500754985) (lf 1130522264463933472) (lf 66527500754985) (lf 66527500754985)) (node (lf 3342687) (lf 7674728321559367811092) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 286739) (lf 3441009) (lf 792727002972241942) (lf 286739)) (node (lf 1400875) (lf 1035951066443415592) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385855918090) (lf 1026926274868330560) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136355080093896) (lf 138001058676774) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 918828892453707908) (lf 981894675969933323) (lf 8560181050895361425440) (lf 918828892453707908)) (node (lf 837769598262853778) (lf 11543412780) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5839151171) (lf 8634085144969901506636) (lf 5839151171) (lf 5839151171)) (node (lf 7986798647) (lf 1103500669249847366) (lf 7986798647) (lf 7986798647))) (node (node (lf 14564139157) (lf 100066027552796) (lf 127555698294888) (lf 14564139157)) (node (lf 105565935583414) (lf 704564) (lf 105565935583414) (lf 105565935583414)) (node (lf 696349) (lf 128657893703776) (lf 696349) (lf 696349)) (node (lf 3326221) (lf 1044936277747367944) (lf 3326221) (lf 3326221))) (node (node (lf 10625756950164884652048) (lf 105557411659816) (lf 7674755369545411149892) (lf 10625756950164884652048)) (node (lf 56630687883331) (lf 126456051843126) (lf 56630687883331) (lf 56630687883331)) (node (lf 1603338648727093284) (lf 1130534358286712852) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3375425) (lf 909823891147931660) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 8191210135125922136086) (lf 1409392645)) (node (lf 24741897609229) (lf 94563637559340) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167996941) (lf 8043699260418551283784) (lf 5167996941) (lf 5167996941)) (node (lf 15906726117) (lf 1130534359763107882) (lf 15906726117) (lf 15906726117))) (node (node (lf 3422724115) (lf 1026940568519524363) (lf 7305793448880598712356) (lf 3422724115)) (node (lf 101717107859607) (lf 126455380754476) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232775720983) (lf 1026940568519524436) (lf 52232775720983) (lf 52232775720983)) (node (lf 9445854497302812360920) (lf 1103509466953613406) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 85232590957989897410068490) (lf 8043681221830785957916) (lf 999907980739330118) (lf 85232590957989897410068490)) (node (lf 9445602264933595545776) (lf 837769591886659638) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1843297) (lf 138000521560072) (lf 1843297) (lf 1843297)) (node (lf 3293463) (lf 7969903241739952013320) (lf 3293463) (lf 3293463))) (node (node (lf 15235063971) (lf 1116992771199516712) (lf 8560262136579375169606) (lf 15235063971)) (node (lf 40136939708425) (lf 8265060181606887161914) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273252903) (lf 1130525562327777302) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342663) (lf 8560262104693537964044) (lf 3342663) (lf 3342663)))) (node (node (node (lf 73735) (lf 94561490010123) (lf 101166882177050) (lf 73735)) (node (lf 103915728511117) (lf 100067101294636) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062962225558880396) (lf 13422477384) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 202317522337872) (lf 138003608895582) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 46732801187861) (lf 1026906483658653724) (lf 891813892429758502) (lf 46732801187861)) (node (lf 16711688377) (lf 12482723892) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769417) (lf 15704342612) (lf 66526963769417) (lf 66526963769417)) (node (lf 1941693) (lf 792721504474497032) (lf 1941693) (lf 1941693))) (node (node (lf 1946378253) (lf 1053928081825890332) (lf 1044939579503476798) (lf 1946378253)) (node (lf 15235342531) (lf 9150485880549023481910) (lf 15235342531) (lf 15235342531)) (node (lf 123709622460577) (lf 1103463281961631756) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260711) (lf 7231790286609372577804) (lf 3260711) (lf 3260711))) (node (node (lf 55528088969221) (lf 1116998268757737512) (lf 55528088969221) (lf 55528088969221)) (node (lf 99135754527527676485877828) (lf 8634058113476532584506) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870068535266394278) (lf 1130525562596212762) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490135) (lf 882802293920530452) (lf 3490135) (lf 3490135)))) (node (node (node (lf 352267) (lf 100061195714571) (lf 882802294725836832) (lf 352267)) (node (lf 1958055) (lf 900814489246040108) (lf 1958055) (lf 1958055)) (node (lf 6510223437) (lf 1008918473160163404) (lf 6510223437) (lf 6510223437)) (node (lf 2023635) (lf 1130511271360757822) (lf 2023635) (lf 2023635))) (node (node (lf 12215050386) (lf 918820090991247388) (lf 936849888971980842) (lf 12215050386)) (node (lf 12685107357) (lf 1008918473160097844) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066955) (lf 8412724223781565628506) (lf 122610245066955) (lf 122610245066955)) (node (lf 3416479) (lf 8560054936911655288840) (lf 3416479) (lf 3416479))) (node (node (lf 846763051944411276) (lf 9150611967044938924060) (lf 999917876880851032) (lf 846763051944411276)) (node (lf 112713432342723) (lf 1008906378532274230) (lf 112713432342723) (lf 112713432342723)) (node (lf 7181459491) (lf 1103509461450686476) (lf 7181459491) (lf 7181459491)) (node (lf 3522861) (lf 8781343810401557757964) (lf 3522861) (lf 3522861))) (node (node (lf 10847144904496058220550) (lf 5772050472) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128106595131529) (lf 918839882737614912) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047258153) (lf 1130494776941264932) (lf 7047258153) (lf 7047258153)) (node (lf 3424613) (lf 7674755343157132083220) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 891809493309505558) (lf 1204357)) (node (lf 10994736881380117200906) (lf 1035953265466703912) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 129207314784459) (lf 8486511185782886891584) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076604459) (lf 1130534359494672422) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 253963) (lf 112155958018059) (lf 828755800930730020) (lf 253963)) (node (lf 1387137825643986964) (lf 8265123224305089069100) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698569875) (lf 125358016593996) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 1130531063107223622) (lf 16577781943) (lf 16577781943))) (node (node (lf 14564139145) (lf 837755298369716252) (lf 936853187909517374) (lf 14564139145)) (node (lf 21475368992) (lf 14630469684) (lf 21475368992) (lf 21475368992)) (node (lf 53332690034775) (lf 126459138850916) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260687) (lf 7674701293364533772296) (lf 3260687) (lf 3260687))) (node (node (lf 15100813469) (lf 5771788328) (lf 8191291225207982391364) (lf 15100813469)) (node (lf 98531217821735768226848774) (lf 7527136375461634375738) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 125909316706469) (lf 1130493676490096662) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522881) (lf 936849886958714892) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630683653) (lf 774704900767711243) (lf 8560199059796312801302) (lf 4630683653)) (node (lf 1351104630041640972) (lf 1035922479140732972) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912724082885) (lf 109956934828104) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676909) (lf 138001461411902) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403094675) (lf 15301640203) (lf 8781695104366632828964) (lf 10403094675)) (node (lf 105015642742935) (lf 100061195714612) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151126) (lf 14630469716) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854496202495295672) (lf 5460866824533992112136) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 120409073868947) (lf 918820091528314908) (lf 1044946176036372554) (lf 120409073868947)) (node (lf 9445602263833815416992) (lf 8486340043499488362550) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 53332689952801) (lf 1103489669972656136) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244315) (lf 8560262102494514708488) (lf 3244315) (lf 3244315))) (node (node (lf 15235113123) (lf 981886979388424232) (lf 8191327260602071187536) (lf 15235113123)) (node (lf 57730333745223) (lf 102260353433658) (lf 57730333745223) (lf 57730333745223)) (node (lf 108203214782563847118798886) (lf 1130491477735243802) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244363) (lf 828747003763834900) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122313) (lf 94563637493771) (lf 891813891624452122) (lf 1122313)) (node (lf 8707709976289488486564) (lf 8412553061706957799468) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6376005711) (lf 9150593976835685220424) (lf 6376005711) (lf 6376005711)) (node (lf 974947) (lf 138004682637422) (lf 974947) (lf 974947))) (node (node (lf 10182981059645083369476) (lf 10469310492) (lf 999900283486847014) (lf 10182981059645083369476)) (node (lf 1414164371814629418) (lf 105558888153140) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12691900407449987481672) (lf 1117012562409111638) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 17248821441) (lf 792723703497785352) (lf 17248821441) (lf 17248821441))) (node (node (lf 88521223397525) (lf 1008892084881113116) (lf 999906881764573252) (lf 88521223397525)) (node (lf 1613893) (lf 8265060179407863906358) (lf 1613893) (lf 1613893)) (node (lf 1013431976446263456) (lf 1103472078054785036) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3424553) (lf 7969660049559096819724) (lf 3424553) (lf 3424553))) (node (node (lf 125905692565667) (lf 109956934729768) (lf 125905692565667) (lf 125905692565667)) (node (lf 110514274869385) (lf 9150593969139103825978) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870067985174806694) (lf 1130496975696117792) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277145) (lf 1044931880506163220) (lf 3277145) (lf 3277145)))) (node (node (node (lf 80999653353768227677749252) (lf 900822184887795723) (lf 999895885037682720) (lf 80999653353768227677749252)) (node (lf 12886352044) (lf 8043699245025388494892) (lf 12886352044) (lf 12886352044)) (node (lf 101553310987325458780586000) (lf 1117004865827668044) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056371) (lf 1130522266477199422) (lf 2056371) (lf 2056371))) (node (node (lf 14563860629) (lf 1026906483658752028) (lf 8560172049193664806954) (lf 14563860629)) (node (lf 1564735) (lf 5772050484) (lf 1564735) (lf 1564735)) (node (lf 1126021967331868874) (lf 125358956118106) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3547567) (lf 891809492369981448) (lf 3547567) (lf 3547567))) (node (node (lf 4228128799) (lf 128653330300956) (lf 7305793463174249873470) (lf 4228128799)) (node (lf 112713432342661) (lf 8265123229802647207990) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369789603) (lf 1103472078591655956) (lf 15369789603) (lf 15369789603)) (node (lf 3473717) (lf 8560009903114404757516) (lf 3473717) (lf 3473717))) (node (node (lf 127005875298467) (lf 126450682986536) (lf 127005875298467) (lf 127005875298467)) (node (lf 128107668906121) (lf 8486421113790339317824) (lf 128107668906121) (lf 128107668906121)) (node (lf 8121032777) (lf 134702523777060) (lf 8121032777) (lf 8121032777)) (node (lf 3359079) (lf 8781587009179482718228) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 155653) (lf 3441003) (lf 792721505414021142) (lf 155653)) (node (lf 57727112241161) (lf 125351037157416) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769480) (lf 1008911876090396736) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108608659657) (lf 1103500666968145956) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 112710479093893) (lf 1026922976333217803) (lf 936849888300892192) (lf 112710479093893)) (node (lf 3557187603) (lf 94563772039212) (lf 3557187603) (lf 3557187603)) (node (lf 15034097868) (lf 8412697194487219961932) (lf 15034097868) (lf 15034097868)) (node (lf 2040053) (lf 1130525565414785092) (lf 2040053) (lf 2040053))) (node (node (lf 14563860617) (lf 7379517370382741323804) (lf 8560226092389193351210) (lf 14563860617)) (node (lf 1432179870104240158) (lf 128649974677556) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 745557) (lf 136354072559706) (lf 745557) (lf 745557)) (node (lf 3260681) (lf 1071953477465128968) (lf 3260681) (lf 3260681))) (node (node (lf 4228112407) (lf 94563637493800) (lf 7969930293024530235454) (lf 4228112407)) (node (lf 8412634141899923931268) (lf 8412724203990356328502) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772442787) (lf 138001058529300) (lf 15772442787) (lf 15772442787)) (node (lf 3359035) (lf 828753600296828940) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597603) (lf 3408249) (lf 1071953478404653078) (lf 1597603)) (node (lf 129205167038635) (lf 1117021358502264872) (lf 129205167038635) (lf 129205167038635)) (node (lf 1053962173263995074) (lf 125357211287616) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 130307900137643) (lf 1130511270018580522) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 5435957261) (lf 119852807913483) (lf 972874287541846052) (lf 5435957261)) (node (lf 11437512784544503578662) (lf 119858310889516) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 46734814781461) (lf 119852807929940) (lf 46734814781461) (lf 46734814781461)) (node (lf 206716307161176) (lf 1130534361910591562) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 972878685320429704) (lf 864776895999770652) (lf 936856486444400708) (lf 972878685320429704)) (node (lf 141300197744817) (lf 1035953265466703924) (lf 141300197744817) (lf 141300197744817)) (node (lf 12913153249393488019486) (lf 136355146301546) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3227925) (lf 7969876220142187741192) (lf 3227925) (lf 3227925))) (node (node (lf 2617548835) (lf 864791188308672552) (lf 8781623064364780814404) (lf 2617548835)) (node (lf 126457260597442) (lf 105565599039546) (lf 126457260597442) (lf 126457260597442)) (node (lf 9003074085041039229092) (lf 134702523662358) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260741) (lf 7305793435686459179020) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221568645) (lf 1008892084880637963) (lf 7010483408616565243930) (lf 13221568645)) (node (lf 103915460059301) (lf 7527091331768779194412) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306155323589) (lf 1117002666804412488) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960527) (lf 134703731834954) (lf 7449960527) (lf 7449960527))) (node (node (lf 14161207443) (lf 85765396955164) (lf 891809494383247398) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 1053942375476805684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882133) (lf 15033172052) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056429) (lf 7674512142180183867400) (lf 2056429) (lf 2056429))) (node (node (lf 119859250946194) (lf 8633995046589074866204) (lf 999917876343980120) (lf 119859250946194)) (node (lf 5033746499) (lf 864791189650931766) (lf 5033746499) (lf 5033746499)) (node (lf 123710025179345) (lf 1130517864806744072) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244321) (lf 5903624713299868942348) (lf 3244321) (lf 3244321))) (node (node (lf 29140078338083) (lf 12482723880) (lf 29140078338083) (lf 29140078338083)) (node (lf 44535120437257) (lf 1053944574500307002) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805324288199) (lf 134702523695130) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244369) (lf 7674584206371291693076) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79791760605864921497911300) (lf 112155286732811) (lf 8781541976481743814682) (lf 79791760605864921497911300)) (node (lf 1450151) (lf 864785692092792876) (lf 1450151) (lf 1450151)) (node (lf 6375989319) (lf 9150620998433449492552) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 138002266783818) (lf 2023669) (lf 2023669))) (node (node (lf 47832447049751) (lf 774704903452196892) (lf 7969930279830390702118) (lf 47832447049751)) (node (lf 9224227824150620029098) (lf 12885426228) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136354476007624) (lf 15033172054) (lf 136354476007624) (lf 136354476007624)) (node (lf 3227907) (lf 7305658325498614562824) (lf 3227907) (lf 3227907))) (node (node (lf 103914386186381) (lf 8412697168098940895260) (lf 1044943977549987910) (lf 103914386186381)) (node (lf 55531042054213) (lf 1008906378532257846) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 1130507969470382092) (lf 6913040483) (lf 6913040483)) (node (lf 3244331) (lf 6272586616372495335436) (lf 3244331) (lf 3244331))) (node (node (lf 125355399856260) (lf 112155823800360) (lf 125355399856260) (lf 125355399856260)) (node (lf 119310502125705) (lf 128655343566906) (lf 119310502125705) (lf 119310502125705)) (node (lf 8121032807) (lf 1130512368859136032) (lf 8121032807) (lf 8121032807)) (node (lf 3211615) (lf 7674701299961603538964) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 155659) (lf 3342703) (lf 828752501456273430) (lf 155659)) (node (lf 10920940888539839889416) (lf 1053962166686400552) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 58829979607107) (lf 1116998268757901376) (lf 58829979607107) (lf 58829979607107)) (node (lf 136355080093924) (lf 134701986922534) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 112160656171140) (lf 918844280247222283) (lf 7969876233336327274528) (lf 112160656171140)) (node (lf 12282388627) (lf 1035922479140995116) (lf 12282388627) (lf 12282388627)) (node (lf 6107603027) (lf 119860458373196) (lf 6107603027) (lf 6107603027)) (node (lf 8121147479) (lf 1130514570432561222) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563942549) (lf 8043600157037493141532) (lf 114361558761552) (lf 14563942549)) (node (lf 12953575611) (lf 123151745466420) (lf 12953575611) (lf 12953575611)) (node (lf 794701) (lf 8634112177562782056544) (lf 794701) (lf 794701)) (node (lf 3195149) (lf 936849886690279432) (lf 3195149) (lf 3195149))) (node (node (lf 53330676293661) (lf 1116987273641295912) (lf 7674737355146901635140) (lf 53330676293661)) (node (lf 1630279) (lf 123157516910646) (lf 1630279) (lf 1630279)) (node (lf 1603338648727339044) (lf 1103503964429336596) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3277119) (lf 8781415867995595816972) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1409359877) (lf 3506553) (lf 7305766419586253045782) (lf 1409359877)) (node (lf 129205167022243) (lf 837764092583641132) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436448843) (lf 136352327729216) (lf 5436448843) (lf 5436448843)) (node (lf 9224444023324234301610) (lf 1130522265135022122) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1204243) (lf 119852807929867) (lf 936849888569327652) (lf 1204243)) (node (lf 101717107957911) (lf 8486529189186280128556) (lf 101717107957911) (lf 101717107957911)) (node (lf 5704818709) (lf 136347495612500) (lf 5704818709) (lf 5704818709)) (node (lf 141303956185305) (lf 1103503968992739416) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 85231410240267290920763402) (lf 7527172387765978988572) (lf 1071964475265761348) (lf 85231410240267290920763402)) (node (lf 141300197695665) (lf 15704342580) (lf 141300197695665) (lf 141300197695665)) (node (lf 15034212570) (lf 1130494775062216712) (lf 15034212570) (lf 15034212570)) (node (lf 3211543) (lf 7969885227341442498568) (lf 3211543) (lf 3211543))) (node (node (lf 11208532131) (lf 1008906378532012072) (lf 7969930297422576746566) (lf 11208532131)) (node (lf 44535120453701) (lf 8043681238323460374586) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 1130514567211335702) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 7969885229540465754124) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074183301) (lf 5637472267) (lf 7453250302382673575962) (lf 11074183301)) (node (lf 103915728511141) (lf 8264961094718503436332) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062963875027697860) (lf 1026930672914841672) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040943847) (lf 134704671359064) (lf 16040943847) (lf 16040943847))) (node (node (lf 1220629) (lf 85767678656540) (lf 1071953479478394918) (lf 1220629)) (node (lf 12953526455) (lf 102260219002932) (lf 12953526455) (lf 12953526455)) (node (lf 53332287332425) (lf 1053968763756265556) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105533) (lf 792718205939564552) (lf 2105533) (lf 2105533))) (node (node (lf 2214830107) (lf 1008892084881096732) (lf 891817192172601406) (lf 2214830107)) (node (lf 15235326147) (lf 900819986669961270) (lf 15235326147) (lf 15235326147)) (node (lf 123710025113761) (lf 1103509461182251016) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162407) (lf 792714907673067532) (lf 3162407) (lf 3162407))) (node (node (lf 55528357437477) (lf 1026926274868150312) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852041) (lf 12482953274) (lf 48933703852041) (lf 48933703852041)) (node (lf 135805726941383) (lf 1130512368456482842) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391829) (lf 7453250299084138692628) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13422895236) (lf 125351036878859) (lf 7674593220167616217120) (lf 13422895236)) (node (lf 1564843) (lf 8633941012189639344172) (lf 1564843) (lf 1564843)) (node (lf 5436465225) (lf 136352864600136) (lf 5436465225) (lf 5436465225)) (node (lf 2007219) (lf 138003206307928) (lf 2007219) (lf 2007219))) (node (node (lf 10256777044239291965446) (lf 94568469331996) (lf 972874287944499242) (lf 10256777044239291965446)) (node (lf 9224227823600260169882) (lf 1008916274136809524) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6107586587) (lf 1117021358502264918) (lf 6107586587) (lf 6107586587)) (node (lf 3293443) (lf 7231889363602151653384) (lf 3293443) (lf 3293443))) (node (node (lf 720662262378037388) (lf 8486511165991677591580) (lf 999913478834339920) (lf 720662262378037388)) (node (lf 97926681115941660810297348) (lf 1116992771199762486) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7181492323) (lf 1130517865075179532) (lf 7181492323) (lf 7181492323)) (node (lf 3391789) (lf 7305604284502109274124) (lf 3391789) (lf 3391789))) (node (node (lf 56627600613411) (lf 1035940071326973992) (lf 56627600613411) (lf 56627600613411)) (node (lf 114912455598217) (lf 900825484362317888) (lf 114912455598217) (lf 114912455598217)) (node (lf 57731273269289) (lf 1130525562998865952) (lf 57731273269289) (lf 57731273269289)) (node (lf 3514795) (lf 8191237155624174780436) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548883) (lf 3457393) (lf 101166882144278) (lf 548883)) (node (lf 58827831877675) (lf 1053965465221333032) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 12885606464) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355080077512) (lf 1130507971215212582) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 139275) (lf 13422362631) (lf 8560262115688654241824) (lf 139275)) (node (lf 29140480991253) (lf 981879282807259180) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839151123) (lf 9150593979034708475980) (lf 5839151123) (lf 5839151123)) (node (lf 7986667575) (lf 1103503967784779846) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416458889) (lf 7379535384781250838556) (lf 130854233178222) (lf 12416458889)) (node (lf 1581121) (lf 1008926169741606964) (lf 1581121) (lf 1581121)) (node (lf 630813) (lf 136354475212896) (lf 630813) (lf 630813)) (node (lf 3162383) (lf 1071957875511640072) (lf 3162383) (lf 3162383))) (node (node (lf 10625756967207516225564) (lf 109955995041832) (lf 7969903274725300846660) (lf 10625756967207516225564)) (node (lf 98530627489893313900199942) (lf 128655075131446) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307766132963) (lf 1130488178931875862) (lf 130307766132963) (lf 130307766132963)) (node (lf 3408193) (lf 1044931879969292300) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 8560145016600784257046) (lf 2483134469)) (node (lf 1351104630041640972) (lf 94563771777068) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436448837) (lf 8265060189303468556360) (lf 5436448837) (lf 5436448837)) (node (lf 15906726093) (lf 16443179184) (lf 15906726093) (lf 15906726093))) (node (node (lf 5570207763) (lf 1053962166686400523) (lf 7453367401470543560740) (lf 5570207763)) (node (lf 135802102669479) (lf 128654404042796) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106488855) (lf 1035947767908483156) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445854497302812360888) (lf 1130534363252768862) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 102814874558611) (lf 8265042150715703230492) (lf 1044943977013116998) (lf 102814874558611)) (node (lf 9445602264933595545760) (lf 837769592020877366) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6510338081) (lf 134702523547656) (lf 6510338081) (lf 6510338081)) (node (lf 3326231) (lf 8560199052099731406856) (lf 3326231) (lf 3326231))) (node (node (lf 12013854883) (lf 12214255656) (lf 8781695123058330501190) (lf 12013854883)) (node (lf 48933703852103) (lf 8412634134196832010298) (lf 48933703852103) (lf 48933703852103)) (node (lf 61029808365639) (lf 1103509462121775126) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424585) (lf 792716007721582612) (lf 3424585) (lf 3424585)))) (node (node (node (lf 188423) (lf 819749693805658123) (lf 891809493577941018) (lf 188423)) (node (lf 130304007577741) (lf 7084387488397454164012) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062963875027648652) (lf 8634058121173113978952) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 24696963176) (lf 134705745100904) (lf 24696963176) (lf 24696963176))) (node (node (lf 46732801122309) (lf 1035913683047612444) (lf 909828290939273254) (lf 46732801122309)) (node (lf 136352328261814) (lf 900825483422728244) (lf 136352328261814) (lf 136352328261814)) (node (lf 12691792317210438565960) (lf 16643981396) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1153058959936815292) (lf 828750301493461000) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 18143888187405) (lf 1116978477548601372) (lf 891820490707484740) (lf 18143888187405)) (node (lf 14161633475) (lf 109963377180726) (lf 14161633475) (lf 14161633475)) (node (lf 141302345441441) (lf 1130484879725854732) (lf 141302345441441) (lf 141302345441441)) (node (lf 3309863) (lf 7305577262904345001996) (lf 3309863) (lf 3309863))) (node (node (lf 29140078338053) (lf 12885426216) (lf 29140078338053) (lf 29140078338053)) (node (lf 114912455614661) (lf 119859250413626) (lf 114912455614661) (lf 114912455614661)) (node (lf 8781695141208057757862) (lf 1130534358689366042) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3178841) (lf 891809493175287828) (lf 3178841) (lf 3178841)))) (node (node (node (lf 614411) (lf 1008906378532012039) (lf 891809493980594208) (lf 614411)) (node (lf 1958079) (lf 8043681230626878980140) (lf 1958079) (lf 1958079)) (node (lf 5436448785) (lf 1026932871938080844) (lf 5436448785) (lf 5436448785)) (node (lf 2023603) (lf 1130512370872401982) (lf 2023603) (lf 2023603))) (node (node (lf 10805764245) (lf 85767544537116) (lf 7453367404769078444074) (lf 10805764245)) (node (lf 12953559213) (lf 1035940071326974004) (lf 12953559213) (lf 12953559213)) (node (lf 122610245066907) (lf 8634085152666482901082) (lf 122610245066907) (lf 122610245066907)) (node (lf 3449251) (lf 101166882029576) (lf 3449251) (lf 3449251))) (node (node (lf 846764701413179532) (lf 125354795368476) (lf 1044953873154637912) (lf 846764701413179532)) (node (lf 125907571876035) (lf 1026920777310191670) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504023779) (lf 1130534357749841932) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 828750301761896460) (lf 3375413) (lf 3375413))) (node (node (lf 88859811120682653817520134) (lf 119852807913512) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107668971721) (lf 8043699256020504772672) (lf 128107668971721) (lf 128107668971721)) (node (lf 66527500738633) (lf 1130496975964553252) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457381) (lf 7969930269934786052116) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 936845489583292438) (lf 1335429)) (node (lf 12550774955) (lf 1117018059967332392) (lf 12550774955) (lf 12550774955)) (node (lf 129207314768067) (lf 8634085138372831739968) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630363545429098570) (lf 134701986955306) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 647199) (lf 981896874993221643) (lf 101166882258980) (lf 647199)) (node (lf 169328347742228) (lf 8412697176895033917484) (lf 169328347742228) (lf 169328347742228)) (node (lf 119860928987282) (lf 9150621000632472748108) (lf 119860928987282) (lf 119860928987282)) (node (lf 136356019617974) (lf 1130534361642156102) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 828750302433935496) (lf 9150422815860589019164) (lf 972881984928546878) (lf 828750302433935496)) (node (lf 106115691389105) (lf 1026943867054456884) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690034719) (lf 128658162139236) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293455) (lf 7969849198544423469064) (lf 3293455) (lf 3293455))) (node (node (lf 123708011454621) (lf 123151745187880) (lf 8560226106682844512324) (lf 123708011454621)) (node (lf 98531217821735768159698950) (lf 864793388674187322) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307766132901) (lf 1130494776001740822) (lf 130307766132901) (lf 130307766132901)) (node (lf 3547567) (lf 972878683977744396) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 819740897712504839) (lf 7969930271034297679894) (lf 4630814725)) (node (lf 164929764360204) (lf 1116987273641361452) (lf 164929764360204) (lf 164929764360204)) (node (lf 130306155323595) (lf 981894675970031688) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906480301) (lf 134703329181764) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013707411) (lf 15435874315) (lf 828755801064947750) (lf 12013707411)) (node (lf 135802505322647) (lf 100061329932340) (lf 135802505322647) (lf 135802505322647)) (node (lf 103367511405016791359471638) (lf 1026943867054456916) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056427) (lf 6272523563778688778248) (lf 2056427) (lf 2056427))) (node (node (lf 102265051635858) (lf 8043699236229295472668) (lf 1071967773800644682) (lf 102265051635858)) (node (lf 1597507) (lf 8633913996089433210934) (lf 1597507) (lf 1597507)) (node (lf 6510288977) (lf 1130511267736879112) (lf 6510288977) (lf 6510288977)) (node (lf 3277083) (lf 8781623031379431981064) (lf 3277083) (lf 3277083))) (node (node (lf 8338730055520019054755) (lf 1008908577555300392) (lf 8560262142076933308496) (lf 8338730055520019054755)) (node (lf 48933166964745) (lf 981886979388637242) (lf 48933166964745) (lf 48933166964745)) (node (lf 108203214755541699262988326) (lf 1130493676758532122) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3293515) (lf 828750302298767380) (lf 3293515) (lf 3293515)))) (node (node (node (lf 40134925950981) (lf 981879282806915083) (lf 936849887898239002) (lf 40134925950981)) (node (lf 8707709976289488486540) (lf 8633913990591875072044) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449747535) (lf 123158724870216) (lf 7449747535) (lf 7449747535)) (node (lf 974899) (lf 134702926594110) (lf 974899) (lf 974899))) (node (node (lf 10537312403) (lf 774704901304713244) (lf 1044936279760633894) (lf 10537312403)) (node (lf 1414164371814629402) (lf 1008911876090232884) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 136904298930377) (lf 14630469718) (lf 136904298930377) (lf 136904298930377)) (node (lf 141303889002688) (lf 828752500516749320) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 88521223397517) (lf 1026906483659030556) (lf 1044942878038360132) (lf 88521223397517)) (node (lf 46734143692867) (lf 8486421108292781178934) (lf 46734143692867) (lf 46734143692867)) (node (lf 1153045214564909216) (lf 1130496974353940492) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3457321) (lf 8191020978444014092300) (lf 3457321) (lf 3457321))) (node (node (lf 125905692565637) (lf 1026930672914726952) (lf 125905692565637) (lf 125905692565637)) (node (lf 119311039013063) (lf 123157785346106) (lf 119311039013063) (lf 119311039013063)) (node (lf 1908841) (lf 134701986873376) (lf 1908841) (lf 1908841)) (node (lf 3293529) (lf 1071953478270435348) (lf 3293529) (lf 3293529)))) (node (node (node (lf 81000833945388945089052676) (lf 918836583665713163) (lf 1044931881311469600) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 8265060173910305767468) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 13690896460) (lf 123709085556937) (lf 123709085556937)) (node (lf 1859795) (lf 1130525565012131902) (lf 1859795) (lf 1859795))) (node (node (lf 10805764233) (lf 1035913683047710748) (lf 8560181056392919564330) (lf 10805764233)) (node (lf 35738356244535) (lf 119852807913524) (lf 35738356244535) (lf 35738356244535)) (node (lf 1126021967331868826) (lf 8634112174264247173210) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3383707) (lf 909823890879496200) (lf 3383707) (lf 3383707))) (node (node (lf 6375612447) (lf 136349911810076) (lf 7969876249829001691198) (lf 6375612447)) (node (lf 125907571875973) (lf 8486484158687564480566) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772475619) (lf 1130496974890811412) (lf 15772475619) (lf 15772475619)) (node (lf 3522869) (lf 6272631652368769122316) (lf 3522869) (lf 3522869))) (node (node (lf 15503646887) (lf 128649974677544) (lf 15503646887) (lf 15503646887)) (node (lf 8560262142083443769540) (lf 8633995066380284166208) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8121032745) (lf 138001058660388) (lf 8121032745) (lf 8121032745)) (node (lf 3408231) (lf 8781695095570539806740) (lf 3408231) (lf 3408231)))))) (node (node (node (node (node (lf 286725) (lf 3162479) (lf 7010483406417541988374) (lf 286725)) (node (lf 57727112224777) (lf 136347495612456) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443753096) (lf 1026926274868314176) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835915977) (lf 1103509463061299236) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112711552835717) (lf 12482723851) (lf 1044936279357980704) (lf 112711552835717)) (node (lf 3959873587) (lf 981879282807242796) (lf 3959873587) (lf 3959873587)) (node (lf 15034097864) (lf 8486484170782192386124) (lf 15034097864) (lf 15034097864)) (node (lf 2007269) (lf 1103509465208782916) (lf 2007269) (lf 2007269))) (node (node (lf 14564139159) (lf 7527091322972686172188) (lf 104465954111550) (lf 14564139159)) (node (lf 1432179870104207390) (lf 136347495596084) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 745549) (lf 8634103170363527299168) (lf 745549) (lf 745549)) (node (lf 3293449) (lf 855785093397463048) (lf 3293449) (lf 3293449))) (node (node (lf 6375596055) (lf 981879282806915112) (lf 8560226103384309628990) (lf 6375596055)) (node (lf 1026930679425286276) (lf 8486511180285328752694) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876069) (lf 1103490770289606676) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 7453232280287582666764) (lf 3391803) (lf 3391803)))) (node (node (node (lf 106663500726404) (lf 3424633) (lf 882806692101259286) (lf 106663500726404)) (node (lf 12550758563) (lf 15704342568) (lf 12550758563) (lf 12550758563)) (node (lf 128657491845314) (lf 8634112159970596012096) (lf 128657491845314) (lf 128657491845314)) (node (lf 131407411765419) (lf 1130512369530224682) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 2214731785) (lf 125351037141003) (lf 1044931881579905060) (lf 2214731785)) (node (lf 11437512784544503578646) (lf 8412724198492798189612) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973385285) (lf 123151745466452) (lf 5973385285) (lf 5973385285)) (node (lf 206716307046488) (lf 1130525566220091472) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 972878685320413320) (lf 8043645193033766928412) (lf 972885283463430212) (lf 972878685320413320)) (node (lf 106115557171377) (lf 1117018059967332404) (lf 106115557171377) (lf 106115557171377)) (node (lf 12913148743045081579550) (lf 1103458883646619656) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3277077) (lf 8560172030501967134728) (lf 3277077) (lf 3277077))) (node (node (lf 2885984291) (lf 900819985864507432) (lf 8781695121958818873412) (lf 2885984291)) (node (lf 15436677319) (lf 7527172404258653405242) (lf 15436677319) (lf 15436677319)) (node (lf 9003056068993060733092) (lf 138001058545686) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342661) (lf 7453367388276404027404) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000375941) (lf 10469212167) (lf 7231862351899992031258) (lf 10000375941)) (node (lf 95119232770189) (lf 819749695819005996) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 13422461000) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927759) (lf 138002266718282) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013756563) (lf 837755296490520604) (lf 936845490657034278) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 12214255668) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348809) (lf 1053967664244621396) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056381) (lf 792716006916276232) (lf 2056381) (lf 2056381))) (node (node (lf 1286173) (lf 112160655638556) (lf 1044953872617767000) (lf 1286173)) (node (lf 13356277955) (lf 8265006136212335362102) (lf 13356277955) (lf 13356277955)) (node (lf 141302345490649) (lf 1103500665089097736) (lf 141302345490649) (lf 141302345490649)) (node (lf 3277089) (lf 6051198665889813790732) (lf 3277089) (lf 3277089))) (node (node (lf 55528894275619) (lf 918839882200645672) (lf 55528894275619) (lf 55528894275619)) (node (lf 57730333745221) (lf 1116994970223018042) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108608413863) (lf 138001058578458) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260753) (lf 792724803814735892) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9740205152082650513412) (lf 5637570571) (lf 792723705108398112) (lf 9740205152082650513412)) (node (lf 1564849) (lf 864785692227010604) (lf 1564849) (lf 1564849)) (node (lf 7449731143) (lf 126457259802696) (lf 7449731143) (lf 7449731143)) (node (lf 2056437) (lf 134704134553680) (lf 2056437) (lf 2056437))) (node (node (lf 10256632915856606773254) (lf 8043555121041219354652) (lf 8560262118987189125158) (lf 10256632915856606773254)) (node (lf 9224227824150620029082) (lf 918844280247222324) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1794139) (lf 1117018059967332438) (lf 1794139) (lf 1794139)) (node (lf 3252619) (lf 7969741112153366380552) (lf 3252619) (lf 3252619))) (node (node (lf 88521223348365) (lf 8634058096983858167836) (lf 1071965575314260038) (lf 88521223348365)) (node (lf 55531042086981) (lf 1026920777310175286) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 1103490769752735756) (lf 7181475939) (lf 7181475939)) (node (lf 3309867) (lf 792718206208000012) (lf 3309867) (lf 3309867))) (node (node (lf 1026915284114751620) (lf 112155958018088) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595147913) (lf 136351925076026) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274569) (lf 1130514567882424352) (lf 7047274569) (lf 7047274569)) (node (lf 3277151) (lf 8781505944386189901844) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 286731) (lf 3375473) (lf 792724803948953622) (lf 286731)) (node (lf 1333122667058085896) (lf 14630469672) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 99739700883462732043010058) (lf 12885590080) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 128108541542600) (lf 138000521805862) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112161729912964) (lf 109956800512007) (lf 8191237162221244547104) (lf 112161729912964)) (node (lf 12550824099) (lf 1053936877918912556) (lf 12550824099) (lf 12550824099)) (node (lf 5704933443) (lf 8412724216084984234060) (lf 5704933443) (lf 5704933443)) (node (lf 8121147447) (lf 1103496271203270726) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416360585) (lf 8264961085922410414108) (lf 118759605272664) (lf 12416360585)) (node (lf 12953575607) (lf 125351037157428) (lf 12953575607) (lf 12953575607)) (node (lf 794653) (lf 126458870415456) (lf 794653) (lf 794653)) (node (lf 3244301) (lf 972878683709308936) (lf 3244301) (lf 3244301))) (node (node (lf 53330676293649) (lf 11543085096) (lf 7969885260326791331908) (lf 53330676293649)) (node (lf 47833655337027) (lf 8486529194683838267446) (lf 47833655337027) (lf 47833655337027)) (node (lf 13134550210374361710628) (lf 1103509461987557396) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3309887) (lf 101166882062348) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483101701) (lf 3539321) (lf 7674701301061115166742) (lf 2483101701)) (node (lf 1053944578930204834) (lf 864785690750517292) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 44535388921869) (lf 918844280784126024) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224435015574619766954) (lf 1130525563669954602) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1543675923) (lf 126450683002891) (lf 972878685588357156) (lf 1543675923)) (node (lf 105015777091751) (lf 9150611975841031946284) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544182333624451366932) (lf 704596) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 141303956185273) (lf 1103509466550960216) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85232590831888008332066826) (lf 900805693018800156) (lf 936857585956028486) (lf 85232590831888008332066826)) (node (lf 141300197630113) (lf 16643981364) (lf 141300197630113) (lf 141300197630113)) (node (lf 1835231) (lf 1130496974085505032) (lf 1835231) (lf 1835231)) (node (lf 3227927) (lf 8560181037701221892104) (lf 3227927) (lf 3227927))) (node (node (lf 11476967587) (lf 1026920777309929512) (lf 8191291226307494019142) (lf 11476967587)) (node (lf 48933166964805) (lf 109963645616186) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029942616135) (lf 1103500666028621846) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260743) (lf 7969903243938975268876) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221666949) (lf 125351036780551) (lf 7969759136447480545306) (lf 13221666949)) (node (lf 97318390243469) (lf 8412535047308448284716) (lf 97318390243469) (lf 97318390243469)) (node (lf 936861435992506508) (lf 1053952271081717832) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16040935654) (lf 138003206242392) (lf 16040935654) (lf 16040935654))) (node (node (lf 29139004465171) (lf 981870486713860124) (lf 855785095410728998) (lf 29139004465171)) (node (lf 136902151184567) (lf 1008908577555300404) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769429) (lf 15435874388) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007277) (lf 828747002958528520) (lf 2007277) (lf 2007277))) (node (node (lf 15944730714125) (lf 1026906483659014172) (lf 936853188446388286) (lf 15944730714125)) (node (lf 13624729795) (lf 900819986804178998) (lf 13624729795) (lf 13624729795)) (node (lf 141302345490593) (lf 1130531058946473992) (lf 141302345490593) (lf 141302345490593)) (node (lf 3211559) (lf 828743704692031500) (lf 3211559) (lf 3211559))) (node (node (lf 29139809902597) (lf 1035933474257109032) (lf 29139809902597) (lf 29139809902597)) (node (lf 57729796874249) (lf 8265123232001670463546) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407143297191) (lf 1130514567479771162) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490133) (lf 7674611227969055965204) (lf 3490133) (lf 3490133)))) (node (node (node (lf 106507) (lf 425991) (lf 7453250305681208459296) (lf 106507)) (node (lf 1958059) (lf 105564659515436) (lf 1958059) (lf 1958059)) (node (lf 53331750395977) (lf 112155958083660) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056439) (lf 134705745166440) (lf 2056439) (lf 2056439))) (node (node (lf 84023517546408279781031942) (lf 819740897712701468) (lf 1044931881982558250) (lf 84023517546408279781031942)) (node (lf 12953559227) (lf 13422362676) (lf 12953559227) (lf 12953559227)) (node (lf 6107521051) (lf 15704342614) (lf 6107521051) (lf 6107521051)) (node (lf 3318163) (lf 7453250292487068925960) (lf 3318163) (lf 3318163))) (node (node (lf 846764701413228692) (lf 9150593952646429409308) (lf 1044949475108126800) (lf 846764701413228692)) (node (lf 97926681115943859833552900) (lf 12214501430) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6913024067) (lf 1103500665357533196) (lf 6913024067) (lf 6913024067)) (node (lf 3440941) (lf 7453178237092054122508) (lf 3440941) (lf 3440941))) (node (node (lf 56628540153895) (lf 1117004865827602472) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107668906181) (lf 8265042170506912530496) (lf 128107668906181) (lf 128107668906181)) (node (lf 8121032805) (lf 1103509462792863776) (lf 8121032805) (lf 8121032805)) (node (lf 3375461) (lf 8560172037099036901396) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548899) (lf 3482023) (lf 855780696290476054) (lf 548899)) (node (lf 10994520700901422022666) (lf 1117015860944044072) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 120410282221763) (lf 119859653066816) (lf 120410282221763) (lf 120410282221763)) (node (lf 1925227) (lf 1130514568285077542) (lf 1925227) (lf 1925227))) (node (node (lf 253969) (lf 13422362635) (lf 792724804888477732) (lf 253969)) (node (lf 169328347856932) (lf 1026915279752052780) (lf 169328347856932) (lf 169328347856932)) (node (lf 102157552558725185994768402) (lf 123158993305676) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130791) (lf 1130525565549002822) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563942537) (lf 7527109337371195686940) (lf 882809992380973118) (lf 14563942537)) (node (lf 21475369022) (lf 1053962166686400564) (lf 21475369022) (lf 21475369022)) (node (lf 12839366270349736509468) (lf 8634112179761805312100) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3211535) (lf 7231979435594699227144) (lf 3211535) (lf 3211535))) (node (node (lf 10625756967207516209168) (lf 112155286732840) (lf 8560199085085080240196) (lf 10625756967207516209168)) (node (lf 98531217785703672605851654) (lf 136351656640566) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108474425541) (lf 1130491477466808342) (lf 128108474425541) (lf 128108474425541)) (node (lf 3440961) (lf 1071953477733564428) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630618117) (lf 3383707) (lf 8560172038198548529174) (lf 4630618117)) (node (lf 164929764409380) (lf 1008900880973856812) (lf 164929764409380) (lf 164929764409380)) (node (lf 44535388872717) (lf 9150503904843137646664) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726061) (lf 16845832368) (lf 15906726061) (lf 15906726061))) (node (node (lf 1812127763) (lf 14630469639) (lf 8560172045895129923620) (lf 1812127763)) (node (lf 105015642841239) (lf 136350985551916) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232641372183) (lf 1053962166686400596) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445854497302812229816) (lf 1103512766159634536) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 120407060603027) (lf 9150485866255372320796) (lf 1071965574777389126) (lf 120407060603027)) (node (lf 9445602264933595480224) (lf 8043618185729653817398) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 53332690018385) (lf 138001058430984) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162395) (lf 7969930263337716285448) (lf 3162395) (lf 3162395))) (node (node (lf 15235080355) (lf 918836583665713192) (lf 7969930299621600002122) (lf 15235080355)) (node (lf 57729796874311) (lf 8633995063081749282874) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029808136231) (lf 1130531059885998102) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162443) (lf 7231799298206673846292) (lf 3162443) (lf 3162443)))) (node (node (node (lf 319495) (lf 837764092583575563) (lf 972874286870757402) (lf 319495)) (node (lf 103915460010125) (lf 837764094328520748) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465227) (lf 119860189937736) (lf 5436465227) (lf 5436465227)) (node (lf 202317522337872) (lf 138004279984232) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 10182836931262867980292) (lf 1053928081825529884) (lf 936849888703545382) (lf 10182836931262867980292)) (node (lf 1531963) (lf 918839882200645684) (lf 1531963) (lf 1531963)) (node (lf 12691900403601495457864) (lf 1026940568519524438) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 17249018081) (lf 7231844327605877866504) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214830101) (lf 10469670940) (lf 936856486981271620) (lf 2214830101)) (node (lf 15235375299) (lf 918834385179476022) (lf 15235375299) (lf 15235375299)) (node (lf 141302345375905) (lf 1130488178260787212) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326247) (lf 7453151215494289850380) (lf 3326247) (lf 3326247))) (node (node (lf 55528894341157) (lf 918844280247222312) (lf 55528894341157) (lf 55528894341157)) (node (lf 119310502125765) (lf 8412724206189379584058) (lf 119310502125765) (lf 119310502125765)) (node (lf 9076843046387410583718) (lf 1103472079396962336) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211609) (lf 936845489449074708) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1155085) (lf 1008906378532012043) (lf 936845490254381088) (lf 1155085)) (node (lf 1071961176731369638) (lf 109962706092076) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 6510223433) (lf 1035940071327039564) (lf 6510223433) (lf 6510223433)) (node (lf 2056419) (lf 1130514569895690302) (lf 2056419) (lf 2056419))) (node (node (lf 10134659209) (lf 981870486713958428) (lf 7674728333653995716650) (lf 10134659209)) (node (lf 12953559197) (lf 1117004865827602484) (lf 12953559197) (lf 12953559197)) (node (lf 122610245001371) (lf 9150593986731289870426) (lf 122610245001371) (lf 122610245001371)) (node (lf 3482023) (lf 855780695350951944) (lf 3482023) (lf 3482023))) (node (node (lf 2214846491) (lf 8634112140179386712092) (lf 1071975470918910040) (lf 2214846491)) (node (lf 125907840311491) (lf 1116992771199778870) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772459235) (lf 1130488178797658132) (lf 15772459235) (lf 15772459235)) (node (lf 3391797) (lf 7231844329804901122060) (lf 3391797) (lf 3391797))) (node (node (lf 10847144912192706764806) (lf 123151745450024) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 119311039013001) (lf 8265060184905422045248) (lf 119311039013001) (lf 119311039013001)) (node (lf 66527500738601) (lf 134701986906148) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506533) (lf 8191291198819703324692) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1597573) (lf 3506547) (lf 972874286602321942) (lf 1597573)) (node (lf 15772000427) (lf 15301640232) (lf 15772000427) (lf 15772000427)) (node (lf 119860459299010) (lf 9150593972437638709312) (lf 119860459299010) (lf 119860459299010)) (node (lf 1630363545429098538) (lf 138000521838634) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 9961593097067841011718) (lf 1026932871938015243) (lf 882802294994272292) (lf 9961593097067841011718)) (node (lf 1499191) (lf 8486484153190006341676) (lf 1499191) (lf 1499191)) (node (lf 48933972369429) (lf 126457528238156) (lf 48933972369429) (lf 48933972369429)) (node (lf 2039929) (lf 1130517869235929162) (lf 2039929) (lf 2039929))) (node (node (lf 972865490509791368) (lf 102265050841116) (lf 1044939578966605886) (lf 972865490509791368)) (node (lf 106115691389089) (lf 1035951066443415604) (lf 106115691389089) (lf 106115691389089)) (node (lf 12913153249393756520526) (lf 136354743648356) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3326223) (lf 7305793433487435923464) (lf 3326223) (lf 3326223))) (node (node (lf 15101075617) (lf 125351036878888) (lf 8781587035567761784900) (lf 15101075617)) (node (lf 127007083520195) (lf 8265006138411358617658) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108474179749) (lf 1130496975025029142) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178821) (lf 1044936278015803404) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 837755296490422283) (lf 8560226081394077073430) (lf 9463472261)) (node (lf 97318390292645) (lf 11543150636) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 1008916274136907848) (lf 114912724082829) (lf 114912724082829)) (node (lf 1067481769849749676) (lf 138001864065092) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14161191059) (lf 15704342539) (lf 101166882275366) (lf 14161191059)) (node (lf 135801968320663) (lf 981884780365135924) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777753) (lf 1035951066443415636) (lf 1777753) (lf 1777753)) (node (lf 2056411) (lf 792710509358055432) (lf 2056411) (lf 2056411))) (node (node (lf 119857237680274) (lf 8265060165114212745244) (lf 972891880533196880) (lf 119857237680274)) (node (lf 4765294659) (lf 102266795671606) (lf 4765294659) (lf 4765294659)) (node (lf 6510288929) (lf 1103490769484300296) (lf 6510288929) (lf 6510288929)) (node (lf 3326235) (lf 8781695088973470040072) (lf 3326235) (lf 3326235))) (node (node (lf 1351717) (lf 1026922976333217832) (lf 8781623070961850581072) (lf 1351717)) (node (lf 57729259986953) (lf 1008908577555513402) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608643271) (lf 1130494776270176282) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342667) (lf 7674566191972782178324) (lf 3342667) (lf 3342667)))) (node (node (node (lf 40134926016521) (lf 1026915279751708679) (lf 972878684917268506) (lf 40134926016521)) (node (lf 8707709974640019669132) (lf 102266124582956) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302214727) (lf 8486529204579442917448) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 138001461477438) (lf 811059) (lf 811059))) (node (node (lf 10537312389) (lf 7084324429206577840156) (lf 1071957877524906022) (lf 10537312389)) (node (lf 1414162721943142426) (lf 1026926274868150324) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101272265) (lf 1026943867054456918) (lf 15101272265) (lf 15101272265)) (node (lf 3162371) (lf 792724803009429512) (lf 3162371) (lf 3162371))) (node (node (lf 103914654638235) (lf 1116978477548617756) (lf 936857586492899398) (lf 103914654638235)) (node (lf 55531042021443) (lf 112162400469046) (lf 55531042021443) (lf 55531042021443)) (node (lf 1153045214564843680) (lf 134701986709516) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3522857) (lf 8559955859918876213260) (lf 3522857) (lf 3522857))) (node (node (lf 94569074278532) (lf 1035937872303685672) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107132035271) (lf 125356808634426) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274597) (lf 138000521756704) (lf 7047274597) (lf 7047274597)) (node (lf 3342681) (lf 936849887495585812) (lf 3342681) (lf 3342681)))) (node (node (node (lf 81000834017446539126980612) (lf 102260219002891) (lf 1071953479075741728) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 8412634126500250615852) (lf 3691421747) (lf 3691421747)) (node (lf 123159329734856) (lf 1008918473160179788) (lf 123159329734856) (lf 123159329734856)) (node (lf 1859763) (lf 1130531062570352702) (lf 1859763) (lf 1859763))) (node (node (lf 12416458903) (lf 1116978477548339228) (lf 7969903260431649685546) (lf 12416458903)) (node (lf 35738356244511) (lf 123151745450036) (lf 35738356244511) (lf 35738356244511)) (node (lf 1126021967331803290) (lf 126458467762266) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3178761) (lf 936845488643768328) (lf 3178761) (lf 3178761))) (node (node (lf 2080595991) (lf 819749693805658152) (lf 7674737351848366751806) (lf 2080595991)) (node (lf 125907840311429) (lf 8634058111277509328950) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007363) (lf 134701986775060) (lf 15504007363) (lf 15504007363)) (node (lf 3359031) (lf 8560027917512914272268) (lf 3359031) (lf 3359031))) (node (node (lf 126456052375714) (lf 136347495596072) (lf 126456052375714) (lf 126456052375714)) (node (lf 7969930299079227113608) (lf 112163071557696) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047028777) (lf 1130507971080994852) (lf 7047028777) (lf 7047028777)) (node (lf 3457383) (lf 5903651740395191353366) (lf 3457383) (lf 3457383)))))))
set_option maxRecDepth 524288 in
private def p38570 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x80c6948d1d1b6e18140364dd98d861b1c9798ba305f6062c19b82a304ca062c36386bf0d8205040ba86bd1a062cb45628df303922ad40448507194136ee3bd875d902e1d726cbc6f325e62e8c17d86c70d864bc498283371b76493c6cb82a304ca3762982cd950de64bcc5d193051b0a0cac6c053058de64bcc5d186bd033225ec981cb2d2603034c66952df803600fc0a1c1750285365696f86f325e62e8c17d86c70d863654199810b066d365637982fb25e62e8c6708d950d7a2e5437982a304ca36fa670c6c70d8603e407a83348df31be43e746f38de647d218ec6c1063a0c4a379c6bd0de62e52562c6bf0d8205140a086c70042006c05d8ac503bd30ae29c84b30a3215746704ac5849e05d23c9c3df09051bce14392fd0d7a1e4c692868f0de62cb23c9c6bd0f2630ac1698e5f04ce38da3c9cac5050e1e4a562c6bd158a0a043c952ff859a0b12413c829104d1c7638e809ea5fb1af451352fb859a0cd23e6c8350f994be61408298a5e70c5497991f497471af436092f317454bde6df8dc90cf619bc35e86c11b2a0b2c15192f316794bd618e8dc6a5e71af497882fd18554bc635e8b948f270b743c2c3170f261e12977c281052d4bb673b84631d014bae35e86c1045e4ba601086fca5cf02ec0a252e58bc24752971c6bf0d8202ec0b081428e471c8c4198700a5c3370430d8dcea3db47b469552df81761bf26bcc1ad03bd35666ac8d791aaa05246ab4d7982aa052c6bb4d599af236ec0a78d58a5bb1b0416982d106254b6e6f381791b5949b610c809f24da1d8a3b0c8310ec135a6233846308ba35a43778d6b1d3e0f8496cc03f00d94b5e35f86bd1c52484c71352d5835216dc0fc52d390421d42968c7450e07208438152cf8d7e1af46a192131a814b3602a809f251603ba74dc6bf096e14c470c4e918b6216dc74d4d698d7e1af490984231ad210fc74852cb852e4b2691d86a28eef1ddc14b4e8d9c2e16dc746470d90661c32963c6bf0d7a36fc6e785b724263732962c58d24b3198c92c87eea587190c68152c18092022a954c07300ae06a49548219257f1d3c95ec8330ec54a269448750a577015c95452b982ee052c04f807d0e2a20c438552b7807e022a95ac6c117c54ace36380fd250b03dc0b7474d8d8e00fc02081728ddf118c2338e8c8dc31d343aa86e10dde1bfc3d892848dcf1b9c958c719013d4a169428064a55f027c1cb8719255b20843d652ab8eaa1fa43d852a9835207ca953c6bf0d7a4952952c6bf0a614a8e1368e1ea54349e46ef529f82ee05e46e1929da49e368a94dc6bf0d7a118c23392999c8e484c7215297a4263a5a94ac0b70dd54a4e030800501cd4a4602191fca51f4a2c04f46eb8dd6027a946c8210e5d4a2e397928990421c62375c6eb0e354a1e1f085d0a50b00241cb528380e201cc6e0528182ce490a0e9c8310e55073e0e581d3039e28e293fc055005e029c0309247813e491c37f473d90121cf293ec2af06251bae375873101cd497e92f874ca4f705fc073527982ba49a293bc60503c949d6418874ca4e3099c938527390661ce2938c6c70d8a09b412e47a990621ea2937c45900b2060c04f87150e321b8437387c10f5a11ec28d8394a4db20cc38b526b8e82064a934c6c10d7e0502933c2670675499639888090ea5498e073806124c31cac92fc8310dfd49763a1925b90661c8a92cc8371035495e0558eaaa4ab10fc21152538dde1d52401c835100549463aa809f0dde1c72927c6c10d7e49220f0c1e1003a07a2926c1a903e1492e2988eb4a49303040a2524790621c52922c1470292052c6c98d752487011c04552418d7e1af42328461247f3a749098ea4902b099c72d46f78dee2052915c6c50cee199c02180450b511bd641386f5102619523c1c01f004a077a3c0c04523cd1bf636086bf02891bee37d87828de70b743c287870dfa1bcc3ba88230f020a5c3518203054920b69158784836f06d40db86828df31be44165223a4461e1291ec2992477209491cc8350eed48de41386f50f2e0c5a3e8c7d10dfa208c35252358d220e4425c5233a40e009a3c9c6fd0f2548c602481e2a45f0c64153922d8f261dfe41b877ea45720dc3ba5229954e142c545522784fe07bc1525225809a078a911c837104548860ce8560a43f20dc3e8477990521de290ec6770cd2475a90dc01b00460e0a90cc1b1035e484290bc2e704da484290ac34f083d484e1a78426993b177c2f78c9c8d771b5c35d42eb8d820bc417552118d820baa2e5c6830b960ea2907c2f50da900060048005000211641da84b5072a03a4906c7af241720243985209874616fe2df85c50d05481e0d881b30d05481635e8426a4071b6435d52018d2e1ae28ffc02301c11f8e41887e2a3fb0fe403651fb89ba1aea8fcc6850d7547de2a68486a3eb1af43608be4a3e70fcc03651f190621f028f7c5570da9152e2a586d4a3db350c2788d4aa3c30d248f051eb87aa47a61a383a2a3cf0fb403651e58a9a14b28f1c3e10745478621d841ea3bf0f841d051dd87c2121a8edc63d0cf219ac8ecc2f90da9475e17b86d4a3ab1a8c2c691d3904a1fc641a87f0a3a318f436a51cf817e03240b751cd84e617428e5c68f0d49472635291c78cba0a5a8e2c28705fa0b6a5a7d1c5169e134c5b951c58992132c5a851c383de082a1e9c39107a5) (ReplayFast.packedGroup 6 0x1afc35e845b08ae4a5a20ac39309d209a473986bf00e20604029809f09d21b0420a8e2508de3a2e16c8bd488df1c6c40487e70e2e20cc3dc818109d201c42374e2587560cf41d044158e2e20cc39c871510621bfc0c084e900e2014c20a8e2505b238b69a681329c4b1afc38d88090fce1c5c41987b9030213a403885270a46315c29b826325ae38b420783d708563892739c6bf0cee19bc35e8e9d0bb64b0c67f4dffa66e4d721c2c6bd0d7e484c73b84e900e2014c362833d001200541a08065025e39cc1028201028e39fc6ff83d90b3e01446cd8451070911be293852308de103c5e7c26325ad149e1318e2e882b1c5441886ff26890e4e27486bf0cee19bc1c682690bb60e4c70a935f1d010e4e13483b908b213a403880530d7e19ec33786bd0302027c38c871b104220243d687e726c610541c984270046098c29380f301fe0b0a1c9c71910421eb438b88330f7219bc1c686770bb61164274807107264d445e78e8d0b6e4cdc98e4bcf8e3220843d6845909d219bc1c686770bb60e4c9a8871710661ee41dc80710d7e1b0475a8ea51c361c1c258840f0b660b64758842b1d722eb41f78e8a87271afc1c98cfe882b1164134871910421eb438b88330f721c5441886ff09d21afc35e8bcf082a109c19e92c326a110561dc8459071a13a4038934526a23a343218414979f11ac361855f09d21afc3608eb51be21c1c29d8bcea68b014c9a25363871a0e541cd833d068a48147468ea4a6c3176c9afc5b719fd4d761318e22a657014c995535b84ea3a02945c09f251603a2995c06300120e52902c6bf24093a9e35f8ddf23ca392a74bc2631c5535861318e32922b1afc35e8427069214b421182d904d2392c95391e508fa1b1c09481710d8238fc6b08ddf07662452742c3c508f5382602985ad24a2081499544e9a54a13a26b8c5450a591c1e38a88310dfe38cc1358e1b24c63822373c2a30e0d13a637384e926b635c473e82671ca535c66b8807103023a126b8c0a1015235c2742ce530d7a1afc9098e851d6a3a5c2338053013e1c5441886ff0e3220843d682651d6a3a5c23380531c3216dc9a283969d0b1af435f92131d2e0ecc1dc8e8523c23a9a9adc4e909de3a82740c8151d014d66015807ea6af3a9433b866f0d82176c7468be2a6a71c0c3b246e78dce09a4729526f88ae014c1a2926ea6a3014c937c3b9072d1b9e937826909e2060c03886bf0d7a4d449098423254e10ec213833d26aa1af432785ad1c86014c23286e726a54d560508d60a6a7014c3d68397076638fa9a8c2691c8d49be13484f10d7e1af472392130846109c214833d24dd4d2e9a5809ea4df392c9378e42a69f099c723534d800a018a937c07101520ee4937534b8e321c0c03253498aa6121a9a3ceb5096e36e26b8cd71254e3a9a9a2c00900c54d0e2069336a48b1c6c40487e70e2e20cc3dc8e2725ae376c717840f0852148c299853b0a7238ac71683dd090135f66f88e81248a0b6411881330026085a670c6bf1bb635f47178523031a338460b471f8e3e027a9a0cdb309e236b291fceb509e248fa99fc3ab074148fe35f86bd247d4cf635f86bd1cea39f490984f11ced4cee96b84f11c5d149e35f86c117aa0b646cf8e2f096e149a6becddb029235f299cc05301d14b866f992e11ba94cde30d8414a66b0bf40c853338e061f1248ac14b12294cbe30d932e881b0b6400a80170266103410d5331a4263a82997c4ef17a51bbe3778e9d08be3a92996c715013d4cae72b85c11c852f3e16c8bcea653484c73a5297a52e3a82993c6bf1c5213c467f53258d7e1b0416c84e917a9494692881f2903b20d440e8662a6470f74243530f8d7e1b0499182fd17a94a4e35f8c16a5130d1c1c1526380a6080401780609c1338cc9878e088eab014c01883cb00c51c1e02987070fd21d540f88013000e498a383c0530e0e1ccc949524188d249020fbd28903ed4c8e35f8b828f1b20243c6472b9c760a8c6d1464982f249a435f86c1028a02b40a381a900e6039c3958731106220243a0871b0ea6064c04f81f90a661afc324852d04d2490475a5321a51a1cea3b3c7e90ecd4c3e0d7930e8f4720843d1531f835e097298ec2631c151ece3c887b2a63748ec97753198092091c98bc1af03bd4c5638b809ea3e3027c23d91f10e294c4e70f82d91c7549f6360927ca6232e8c18d530f8d7a1b0411f822ea61b014c050807b00c64c2e381870ea6130b6410b53078a36342a982c26505954c0e0398216a5fb082c97bc75d10554bd6136826704b51dde41a8776a5e71bf405d8174a5e31b1c36292c184c2098c12f4df38d7a1afc6eccd030a0a334a6e3c26504b51e1e41a87869b6f4a343a24d97850248f26bbcd771b8530ae36186bd185535de6db92f51b6e1bcc33d866f25fe36dc6cb8ce11aed36de1338db69b7b0d1c1d04db79b2e35dc379867b0cde099416180f925ed365e3798dc7059a36dc07f8d9725ee09946e14db79b861b1c066816f1b6e35646cd8dbd1b2e09943798dc7059a4bf46df92f70402040c6954db78d7a25ea6cdc24f2581365e1338dc29b2b067c2b04ba3904e1e5a379c6c71b2e062c6ca86f302de1af44bd93031aed1bce97e86f31b2a365c978924f1bb21b0c36392f317460bec0c583370d7a1bf400d82651b3a07bc6908ac50d7a366c596820103a2)) (q (ReplayFast.packedGroup 6 0x1c5c38c883310421b8c3978e1f18aa355e6ce8e9b01d1315635f86c1028a02ec0568053035200640168d808f5b11bc3b1c1531b8511be0a98df30d7e1af4360826908de3724740814500461d8c30d84271ced1d8e9ae846f84ca054c35f86bd0d8211bc3b19213084e373401181448ec711bc13486bf1aea14c413186bf0d820514056924f02a637cc029840d0ec61eb496b8e171b5a06a415180e70e6220243a9864303f11eb635f86c1028a02b49278df300a601d4231861b1c16367c15180e70e62202438d809f014e02846ed92791ab91d8e0a9840d0d7e1b040a280ad249e014c7198eb518aa01cc920873110121c6c3b1809e88df1afc298846e8c930a8c324446f8cde09a433b838d0bb6054c02986bf0d7a10346b08409084e008c19e83490dfa372c6ea92c70766119c1cb88bd0f5a208438c809f014211bc9538d569ac319bc1348677071a176c6f9867b0dde35d492782cb04c613a40398d7d0c363a347508d611b5935f635f86c1028a02b49278153081a36e49a38e1b05464b343b1c0a701421d8a6bac26302a64b826b6c0732599358625b8cea89d319bc33b838d0bb61c1c2744c5580a636e44dd8e1a941b186c6cf49bb8546039a3b1cdf124f235d2383ce330b6e382a274ce0b1b3e0a8c5c9446f82a6029c05080a91bd235b493c8dd088271ea437f440d830a06246d9924f1ba5054e35f86bd09d2054c054840d08264d5472592a7269e09d440a82710ec6383c721826d1c3e186c506805f040a11bc62a441384ce103627489bb1d3a09944dd84e902a60284054840d08261afc35e87071aca3a0470a92a71cee186c67e8a0d1376103474084e902a6028405484131aca4a9c73b861b0d7e1af402f820518aa0f7c73f4cfd9c2a3a0435f86770cde1af42ed8e750b6e33f25e5c8190f3a1e6c18d470793760b6435f84e90e0d2eb607f82ca937713a40a980a9081a104c35f89bb1c3e09ac70793291c86283c0a984e90d7e017c102846f18ad26ee1328153263a02a42068d6109d2104c35f82171ce6098c507815309d21afc02f820518ae0f7c71844138d7e1b047258e791d163a5a206c4e90d7e1b042068269250238ec16c82731c1e104c72189bb02a613a435f86c100be08145d6846f87be395a209c269250238ec16c8153014e377c0548ea709d21afc3608e3701fe3ac45e5440d82a602a41348e4a82a7054c20687b908de104a5e8ce4708c2394a209c40d02a61ee40a98e3b17a21034209871508c24cfa48ad30f2525104e206841302a6117c2328e47122a394a5e8c40d02a64bb43dc4a9f8d7e1af494b47b9a536396a291c42909051036209815309d21afc35e8e4b081a148c72d87630e2a09b470f861b1a051d8e1388e0f1cb61b1c35f86770cde1b1435e86c1071a16dc2ed8cfd17a24a8c109861b042a391c54f92a704b9148e206846f85f619049ad440d8826054c72584e900e2014c71d8181081a396c04f87170e3620cc40487390ec61ee43f3846f1c861c54291826b2686387a291ce3b1cb6060427492a51ca6148c29986bf0d7a340c33b866f090e190c1ef85d319fd11be0a9840d09d24ca41358eb8881b054c71d818109d201c4029809f0e2e20cc39c87630f7211bc38a826f1c3e4c4c206446f82a638ec0c084e900e209bc70f93131c5a04cc1de80b1016e3892209c46f08251c5635f86bd2531104e6be815326621c5413888151c8601c40298e0f0826027c0c1933fa54a394a209c71710661ee495186bd0d7e484c72384e900e2186c99b8413141a0d0410284711c7e395c1ec8c548e2b054c6be86bf0d7a38ec72192131c8e4a94729818100e2014c04f871b10121f9c38b88330f721c5441886ff09d2148c23b8473268a103a998c2751afa054c03886bd1c76060413782731c3e383c0d48e090c9d35f60a984e90d7e19dc337838d1afa4cc413888150bb64d7c7075331a66209ac27481531d714cc60a98d7d09d24ca61c6866f0cee176c35f8e0f26be396a6bec2750d7e35f41dc92ed1c5b01c40298153013e1c5c41987390e2a20c437f821309d24c4c71652ed82a64a061378e1e9d731afc360931317a93ac672984b71b453a766ff8e3a9c4b368c72780fb1b01054e13281529bff1afc3608e8a9afb14c42934bcf868a4cda383c6c117a9149e0c081831cf911be22c92a508dd054e133815283ef07dc04f415389d21afc35e81530a4e09a497683852651149e0a986bf0a4e14c473e452782a613a403880530d7e1af40c182691d02027c38b88330e721ee41c28e75242639dc1318e230c364cdc20980150a2a04ba1c2ce811c2a085e35f86770cde0e349b0415389d21afc0a985310d7e1af413492411d6a119c23193311ce5054e95284e90d7e1b040a98bd505b24c720a9c18100e2014c1c28269013e1c6c40487e70e2e20cc3dc871510621bfc27486bf0d82054c745838d0a4e2f3c0c084e90a4614cc1318e2b042e0eac24342178a6613a40389345081e10a4242415389d21afc33b866f0bb639cc9af871710661d8c39c818109d201c438382d9035204c409982171afa02c41188d9302a64a046ba440d881a04c428a840e882b1eac1c9c8330f710e16952846b09d201c402986bf0d7a0e4c23784151cfa385473a8183242639dc1348e81013e1c5438b883110661bfc39c87b91bfe0cf499f838488df) (q (ReplayFast.packedGroup 6 0x49e409486f3249e199c33b866f0d8a13a4293806d03321924134872723ce0fe41f085a308a6174c18381e503d24bc47018ea51ad63a341198a508e4f3154362845103d238a47528dad1d3e35ac039818501ce1174052928e8e2b355c48a46499a66369a293c1531a6d13a608a81531a8634bc30d82691aa1027e10b809f1cee098c094924f0cf619bc16586f31c46186c1348e8083ef356448a41439c42186c738409f84c6085c927867b0cde0b2c393840d00da09a409486f30d8e19dc3618679013e0cd40a181bd03ee479c1f083f702420d6405d8026881b010420641f7a49e1b1c362827b04be4b8c01f812100da138c0fb41438d7e1b049738d64813f1c9c333866f0d86043c08d809f081a01b41fc86b302860b52206c6c70d7e1b0496f430789d2389a0a1c727062a19dc33d809f028606f4087924f18aa04a437986790a4e00fc03691e707c20d6401380ad081a385c6d682a3060d103662a8a0d1aba0c1e0c280e70e5e20843c5830682871c9c08786670cee1b14021929123ce168c0a141e9922a28342058d5d16bd050e36386bf0d8207940f48021049e050a04fc7270236043c9278c5502521bcc33386bf0cf619dc33786c30d8a19e42b08ac5037a149c01f806d1ac20b54359838507e60d64226852b004e1034056809f1c2e379c71487150c9236b204fc915141a027c2058bd116be186c1518e0a9ac3043c92782d303ed149e3638d6083ef315403b803f1aea07dc70b92db1c521c547528e031d4606a40398d690b62149a0fbcc5500ea28345f0818503ee186c6c98bd1015e027a0fbc1851c16376c7198e2b1bea38c415180ab0b62080c0fb4d7580da199c33b866f0d8a0e141f985db0b5218326b2c6c704f6093c6b0c17524d1027e62a8075141a2f8404f871910421cbc0738d5d8546382c30d8e1a9ab3102c6d38d3316bd355e2058b5e9a670a8c7094cfd83a2475262ac05500ae3672393c1290de6054c6a182691aa2186c1318d2e842f1c9c10b826b04e64b8238bc7171a712f4e1f285d092cf00941c4472792ce38ec4b38e47042e259c5e9872718a933860d681e48e4f0b643938e5a98ab09ac70f4be188ae118c7554bd384e6085a5e8d2571be12df61db92ae92cf099410bc967042e370a4b3c967042e38ea59ec04300d9259e10b89671c6e2cee0a981151a65259e10b89671c8d2cde1f0806c92cf1afc2988966953f1c6c04f49678d861b1c10b83370e7219ec3378e5309e2259c48a897782060b2a4b3c6c70cf619bc36182c3066624523b1ce4b08ae027c0558dde8e73054c6994717822a397a383c4df0ac1149e1019250842f098c10b438587ce01b210bc21704d24b849528526842f054c35f821704d24b841c287070e2e34e473b8e810c36397c08a853102a634e41c686bf0d7a4cf44bb83e100da010401f874d1ab2259a38bc67b0cde0b2c36082d90e2e385c6d682a3167d1c5e16c867b0cde0b2c35f86bd0d821c5c39c8bd3141a186c1518e1a8e731c5c35f853109e24d041518e188e2f0b6435f86bd0d822cdc59e84f10c36492a383c38504d24b843838e771d02186c67e84f1254a39f2383c66f04d219dc2ed838525c219ec10b82cb0d820b643838e171b5a3a9474682a316751c1e1c282690e724b821c2c26925c219ec337821705961afc7118e291c16367c1518385071a14c435f933b17050e1635f86770cde389c2ed870709de2df210bc21704d24b8438b80fd042e09a49708385254a0e3438b86bf0d7a1d8c73b8de1267a3a0430d897707c24acc96c8967029635924bbce7d1bc21afc36186bd0abe39e429d8cf48ec74a941c692e10ec625dc9928a9e92ef0b6435f86bd0d824cba3b1d2a5071a48fc6ff43858e2e03f433786770bb61c5c36386bd0d821d8c73b8e151cea3a041c285b70c362f84095928512ed1d8e16c93570e731afc29882d90d7a1b0439c861b17c91ce675a84f11bfd1c9e30d91f48e2f054c35f86bd0d8234e46a18d5105b2186c5e992a523d91c5674f80ab1bcd085e0a98d2f01fa38a41348e3308c6382c02b81531a5e370494186c70d7e19dc3378ddb042e027c05180ab1aba38ac01f92d907f20f842e98e91264e38bc296847d250a023210bc6bf0a621c6c40487e70e2e20cc39c8e3308c6382c71784f119c204bc10b8015248911be404872682a7054c35f86bd0d821eb438a41539be611bc0a9826d04ea22ba38ac76308df099c0a9c46f1c7611bc0a987148f5b0514395c023084d054e0a9920500461bf46e147158f5a1c54135846f115e37ca38ac1530d7e35d4237872b0e2a1eb423787630f7201d435f86c1028a02b46b0924f00a6027c38c88210e5e014c6d189bb9376383a395c7ad08de37cc395826b115d28365068db8915f391c70f861b1cb51cae6be86bf0a621eb42378763249e358435f86c1028a02b41c686ef00a622bc04f871910421cbc6ab87ad08de1d8c92786bf0d8205140568d61071a1bbc39548af8cde0e3433b85db00ea3a946d68ea11d1a12dc457472b9c8e1cac6d18eb100ea4b323d6c2731afa1afc298846f1c1e11bc3d687631ac21afc360814504de008c2378e471c8601d41d48e1f17a206a470447ad84e61eb46be846f1ac209bc62a8e469afb054c35f8d758a6210326b0c0a725424d5262ac34508be01d435f86c1028a02b49278053013e) (ReplayFast.packedGroup 6 0xa8c0734e4f8176056c09e407f814a00dc21b807e9bc718cc6f14e4780860fec0364e378dfe0192694c3f51a5138ce01780648e37161438d4e3189ce14a22e6c023017a02fc1d485c98b921734341435386a60d44341474b8e961bb2717c55308fd38b61a683829c5738ac194c32f06521b52715c16923de09ec04484849a9309546a44e27834a498c92f81f09c4b072406b4e2387b20e8a710c45b0fd9387e2cf86149a8701346a188009c370c9c36a4e1980560f1421b8e1780c6382e985807c9c1318d43174e03a45a0c5a6ffc5770b4537d62a681a09be70b640a187611be6004c10d4df385b2060409642c984a60b226f8c54308f537b619f83949bd702e40794de980460e826f3c19300fa379638687429bc715dc3174de18e4a1c3a6edc143025d374e14082da9ba310dc03e4dcb9f5616cc7d84dc9805601826e1c2971b7348e43ca83169b67150c0c94dad87b20e826d3c59f1a89368e074926503f1367e074920b0dd13676280853084b3096412b86d49b2716b43094d818f4210a41b54d7d896e03ba6bbc7ed24d535d625580d89ad348640ef4d6581d24c840974d6181b2357623786e89ab30d1c1d44d578b5a0ea26a8d20703cd353e37887749a970cfc1cb4d498892023a6a2c34707b20e1a3e9c6350da9198e3e986629a8700840704d2b80f634ac3874d418b3e078269ec447011d34e61a383869a6f1d9c10c4d338c6e09721a6c34d06961a0a697c04904b2112c0474d2d83061fb2695c70300c134a635886128593121c379848285830b0433a82c898ab4aac1cb4c2b803e47fa5e7c05724a120de05192b8906b013c8ff46e180b21b82419c17924fd0ce602b8338906301cc984482981523a12410c075266d207e03a8bce9037016496a481780de4c32406c6c1242d07a60bc81e8901705e499c480988b24d42403c06f26b1200602681de8fff1a148fd406580a60192030c05300c1019e029806680c7014c031406980a601a2096c071025907c602b81f080ff01bc03f408180de020210cc073043104be038812e826701c4099439980b20e621cbc059072d01ee037807a882301d4208439580b20e521cec05907390e6e02c839a826301c409841f580ae07d20fcc05703f107ce02b81f281df015407740e980aa03a2075c05501d503b602a80ec81cf0154073440f80ea103a03ec06f00f9086e039821a8f6b20a43da475b90521d6a3f9c8290fe51db641a876c8dcb208437247d990421f62392c8210e491fb6418932c8dbf20c436f47b79062201a3cec8310f6d1e6e3ce879a8efb1e743be47738f3a1dca3afc79d0ebd1f4e3f687d28f9f1fb43e747fb902e1ffa3fac8170fe91bc641b86f08fd720dc40047e9906e1fea3c8c79110191f9e3c887ea8fbf1e443ef47c98f221f223d3c7910f4d1f863f4880a8e971fa43a544979012125a3edc8090fcd1f2e40487da8e8f20243a346e390661b8a3d0c8330f41198e40f86628de3206c33145178fc2145a24bc7cb092d006637880188ddb1bb400c46e98dd20062372c6e500311b8e37180188dbf1b7c00c4be1816e015493d472782ee1c9a5e9c5490a511aee34286ba97a31a149004b778d0a480a5a7c05123e5169634385a48c571af431542e78d820b9a359c6850d6513f635f84fc8c5f1af431744ff8d7e13fa280c6bf0a0113ee35f84fa8b471a1c2d145ab8d0e16aa2d3c6870b4d16a634385a88c5b1af431646318d7a18c2314c6bd0c511ad634286b48d731a1435c46b78d0a1ada176c6c105d90ba636082e885cb1b0417242178812085a59dc153259d2b161a783a094a3054c6a84a0d82a6352a4ddc1531a9124560a98d44915f054c6a147bf82a635023c7c1531a791e2e0a98d2e8ee3054c696476382a634a23a8c1531a551cde0a98d388e63054c6a7472f8c721b52393c07101620524096471b8b06009a38cc6dd0da91c5e3bd8715902e1dc2379c44923dd1bbe31e825a8ccf1b6c17a91d08c9318f422644e98a9214ba206c7e90f1d0ce60c082d9249a0c24198c75110421e2a183c3390d9a0cc210bc267013d04ae6bb86bf0d7a340c8fa86bd025625ea0fbc7910f7d050e4188736813f0c1c732809f060e397a04fc217249e0c1c094867b0cde0b14379809f04d609cc0a1409f842e04a433d866f249e0c1c16286f30d86027c363833303ee1ce435f926924f2199c36286490e2a114422991e5022e0fb435b819b1b4e394c72784b3169e2dda0fbc3071cbe085c04f83070a4e13a4094867b0cde493c16286f30d861b1c19981f70dfa103492786770cde008405d81ff024209cc03683fb17a513a610b840d060e493c35f86c50d82051405d812100da0fdc1f8844c860f027c59d809f1c76027c723809f060e1ce408d8217013e1ce438b818500aa103435f86c1028a02b403683ab0dde1c6439380e90e62202438d87af09d2479c1f08de31bca0d041ca47279bd612cc9528dec8ddf09cc5f083e10ddd1c6638b809f04d6393c13988af18564cfa38bc09f253a085a183c09f1c76027c7238217013e493c33d866f05961b0c36383370e72043c08d840d0cce01b418383f90d660b52183d24f18aa4a740c284e9060e02bc6c044e980ea1d8a183c1850e32208439789ba83d302bc073409f84ca098c10b809f249e19ec33782cb02a61c5c35f86c1028a02b400d802124d2)))) (q (q (ReplayFast.packedGroup 6 0x2872a15c36706ca275a632c5df0be217bc6324c5f98c2179462f48fb805623eaa14d3610b254e560649394a84f00fc8fe41e3835e078aa12c581004d4fee1a0842b081d34ae2e083a291f7028469548e9a7f6431246ec4f70a59231631a8583083218a2461c8c3118a23740e888e8918b07240e688fa9187230c46981d71189508e112825aa7af4f5c35154218b6e07caa0fc15d01194fd601993f4a83b055c0c9541ba46e1a9aa0cc4290705505e2a28e30a82b13dc09f541383be16a2a08c487281f154436a419181460642a06d20d0739502e343920ea81312743415407a6221a9aa02c6730d020b2aa01c43b090550060c384b701d14ffe21d83828dcf061437353fd82d21b523e8c3cb1d0512e634687d109714fee10090a0a7f30554051807ca7ef1c9439d53f582aa379a6f0c033014637829f9c5750b45386e41586a68fcf14843f38734865b0cb470d53f1842a471237cc6f90d4d4fbe9f78f0b079245529f7c3bd075e3c2291ed23d0d454fb61dd83c71e3d4fae9f5918f07a246429f5c3c9079646ca9f4c3b3077e0ef48d14bcf83522f3a9f3c1d7053a4f9699c85929c4f080471353e39e5e0ebc79353e1a5924cda9efc217115d4f7609c828905cd4cfe99f92f8a7b7080485653d9904a48e499b53d78de2208a9eac7af255a482c958800d01d14f4e2ba85a4a7a3185430985750b5120de0388836a79f0e4c3a745d9a4720a722eac5d90ce217529e6c3b322ad37860aa8de0a797106c31453c98c7a022422a53c7868a103a9e2c77710494f0e0e892ee9b2f365c35353c183ae164a6f0c07d1bc203629dfd3b91e153a3600b80071d194eb617993aca77b00c4031836b27771e8438053b987720f148aa4e979d2e01f29a7c699059e4d3a6e1c27f1b854ede91c8795063539e619f8e78a76b080478053b3a5024ec699c8296a75f1e841b451e78d82479a94bc2f9252d4eb609c816ea75748e414c5069840a41a29d4cfdb1d8608147e353a7840242729d2c63b0b554e8e2ba85d6a6571c143d783b926551b8637081f2a45f05fc0c0922ea7430cfc1d78394a73f06940f9539d88ae10ac207836927371e8c3dd539988824e5e1a4841ea72b13d40a2539385e61b529c8c17f016e03ba9c7c3570d054e3627b9214a7170314079529985de4a629c4c19f023d4e1e36082ef0da9483e36d920ea70b0ea4201538386ca4e062b3858aa6ff0d8c2fa858a853717bc9bf87f50b1a196c32f86a324760a6a9bfc77b10560a6c32e86a2a6fb09d440a537b902219629bcc6d302e24dde0b78047011d4dd62bb8de326e709bc31453718836114a9a6c57526994dbe2d285a300a2492a9b6c577043e18aa928c56724a218729b5c64326d315b430e536785f218f4044825ca6cb0dd41be8026a6c7073411e53618fe24d7e4088654a6bb3b8486883b321a54d6e3fc875f04154d6685e90d50c36437a9abc7f310254d560f790dca6a31a5c9a7c6d90d694d3630285a2a68f07342c9534589c21ada9a1c19f06753ef623e85609f773ef47dd814b1e9d4d0614c933f8efa20bc352533d85ea4cee343863b0da94ce63fa877aa66f09fc14c532d839209fc9968296a6631de49774f9184663e42997d2ef265b1df44179326a653159c2c653278bfa1a8a992c5f30b193a4622f8e908df71a3c15386a50df620ba985c02b00c64c2c403532183320cd282fc19b02e13f867f0905f029e3e7298ec04b011d4c4e4fc89e506c627620dcc1b903761a0a987c08f05f20232986c057034a1b7a711c3471c45468603a84610fd9423e05490a2a11b423429b8543211d42368d0853b21194c26120808ea5e30cac13d50f9a1f2098c8935103a206098c89f51c986321e543cb9239104e4722976c5ef0b264b9e8e986a28b23159c2c852e3885e10ac7a952e18dee20aa73bce7707294b7e015842f00f94b6e278840ea5af1cf4388807c9aeb00ec6ba52d5a4264854967c6350c551c8e1e484ab00c61c8c06c52c788921212962c0c702894a2e02a928aa573014401352b3834e08cc98152a38afe4a8634d8682812716a431c863b01254a7623385af072d4a6e06080f2a5330c2c14482e4a52f02240ba52938aba157c26f8482a51f4a3c4d085f3164d4a3e2fe85ef133d4a162f48654a507138435d52818aca163293fc565258949ee270855ca4d71b6436a526385a61ada92bc34f074549462c5838b8fe620121c0c381003e0e2a926c04b0882492e1a48382a48b1acc33885a4a48301bc03982388fd7022409c8172869719f42d285a300a20d2c1c1476b8fd61daa91fc22505d5485e2bb8628a407067419a5201883613ea8ffc13909f947ee2bd8026a3eb209435251f38d0e1cba8f6c57b0af2009a8f3c2f10da947465d183188f1308e438a87889f630bec18c4fab844a18aa75cc11302dd3ad611282e49d630a0416f4eab80ea01cc7524ea7904e2012752c5670c413a8e00d81de9d430d1c1eb83a0832306446f2807a9d3f012c0464e9d8846109c1a484549d3701340f24e978e1a1eaa748c345077e3a361cb841300c93a2e019805501463a140f481d30e153a160aa807a9cff1a1c0f24e7d8afa18a273cc03107660e5c73bc41300c5389601c8e249ceb00fc0464e73818204f2738c63d08a5399626f855a9cbf01ec6f2819296ef2ddc35d81a09cb701148f94e53830a) (q (ReplayFast.packedGroup 6 0x53c434d954d0c2606eaaa5cca71986132c61f5537874217528b9c6dd2a5d338e2958b232aa645ca62dcc5b0986338aa09d52f2aae1b7431c94132a8e5234a9b869d0c72551caa580852a7e5532263ccad098e3112aacc7830b51552e17986812a961272aabc6392aae504e012801f0af2504aaabc639084e121c22655558ada190c30f55539636146c589555185e620324cac5fb0bfa2652576c5fb15d954de1669536aa9f5524173554d85e65524013954b826a2032aa4c28f0522009aaa3c42708a55516346868f16e5550e06c925d032555061a48420aa7f1a1c360828f0af61a0a94ac055252954f630186b8a9e30c2ca78553b83920a5aa9cd4cb0b4554dea5c9299061605741318306aa6b0e842eb5533a8ba3314a98c5031975523631c948caa5f1a1c31c9392996332c42838c72aa5b481c0ef55118d320a241799510aa570bcc3b78797062e0c6c17d818b05ca05d4109952980ee08e2a93c2370e2a1e6418b5519819a062c0b7429b83ae5464256829aaa4b138c5e85523839252eaa88c2e504d65442a90c50b0a0632da67accf51981530e94c830b2985547e1a48424aa3b1a3c5ca551ba3aa209432f8776aa33075c2f792ed2782545e32e93b0a8eb51d4353551585f653a2a89d339250154461689450aa1f075c0e8898895472a8ca5e8b80aa1b1a6c2c08682aa17075c0e8898caa1309ac1724ba38cfa19cc5d1550784fe4d02a82c68d19b9540e345868d19d52e8e0fd85da831b06345d155018cfe0b92a7fd1d30d4153f60669336a9f7072450854f985120c441724cb5996a141c63b54f79976141c63e54f58d0a1b0414486990d0553ce5b1850316c953c61669450a9df2a1c2818a88a9db072411b54eba9d6140c284894ca9d732c4287894aa9d348dc35154e785120bb2973d2e7270153960e88dc29307075c0e8898292c7144c4b14c858a0a14446424cf58a0a142c67a49638a0a142c4b153938d824e4a646c5050a223232a71c7f30f2d47d613f881d23e9320e28285110a16320aa70c5050a1633e2a6fc4c519c9537633286690ba1536e0e489f8a9b30a2494c830b0d320b3c13582c2a9af07444c7490f8a16243a7d8c18b1f614b962b2868b25c9535613f86930de147ee2d585a506fe47eaa69c2fb062d53460e88984a92b525465e54cfa6720a72a66c5f714015176179813928ba13f4340826d05cd532e33f880c989713142688c4aa99313e434154c783ae52a6a5491caa98b075c9e2c27f278a1a92a61c26b28a153060c5831aa97f17d49c154b18d1652c2a5ec1d7297709fc14b545d85e651729c7c355271d337e26284cf19bd52e6177828906160b9a49fc93f297224ec286894ca973143c28a8c72927f14442858513127d52de024808ca96b2fcc28a8924a96713244a44c6f899231ba586c4c516192576262895ca963178435154af869e1082a56c4c512b552ae09f82eaa95309fc9e254a78be20e2aa52c355084d528ea3a86a4a9430bd4935549f900a1fcc9c0549d819a4be2a4dc1291d6152661bc93c8a92f1a1436b86d4a6234c443525495899232a2a49c357084d52462358652a7af15b434593d6837706ec0d785a49d4f1a2c753936a989f13142688c4ea91f133c2688c58a91b0de49a6548b858a5226060813ea90f4f1435354858bde1952a41c8250d4d51f6301857528f95206069829ca7e7180c9f9547f90062044329547d8d2e1742a3dc775052d51e627183fca8ef13242698c3aa8eb1764412438b8ace0e2c9c153b7a76e4cda67ec5f719f92e8e18d8ba30d4551ce00f81e4a8e3074414d4e8d9d1a0492935c68524d520b6758882d25dd0e2e1c58620a8df190c667546d872216e2a35c5db0ba6181c1d0546988fa13742ac546786f216a2a32c05108a951663be8298a7b34f648e5544b86fe07742d4544786fe11528cdc5f12705423623b8658a1170f7c2ed860c9f8302ec0704c51899a133c2608c509f7f12fc7df85370a8642342558fc09f7f3efc8cd853921153fde3478ac69623133c2608b109f7f12ac7fb85391f7d4ece2ef93b29cbf028c72f54238076512a9fac0a327e94cae054932aa73b0d049ce5069a0d241f29aac5eb26a94fee0538192897b1a3425e53eb8c6e508a9f4d3e927d54fe63699374a4f7066c93d4dd1814a3742742c0331d091fae17987ea9c33029470c481f88be207a40bc02b102d4db60da94469bab115c9fd4dcf80664fe26e6c63726d937062ef928083d301540f448078142201a3ffc6d70ffd36fe03886bd0d7e01d46e792131b9a01cc6e0826b1b7e09bc6ea86770cde516290bc633242d518ea31808ea46348649185463803e1082a30c5b70dc1517e09c84fea8bb04e427e86812421516e03880731d6151662db85db1179515e0eb823aa8ab033414e5453833a157aa28c28905854c960e89324a89f178c0e69280a89b1fc43ac544b8956036aa24c02100360792a23c2ab03fd51160d681fea887107c6f14ea79d4e1a92a20c5770c661692a1fc65925c21a9aa1ec681058d498693080629af3010c6bc4399867e0e62746cdeb024d1b8674686e0a87706a40fc5439809a038249ec505127912f6262848b097924f62898511127950b62f8942ca86f17c42f385fb1a3150d6633864318d550ce34d85750ba150c62f285fd13bd50bea168c610bfa2772a16c5ff0bf6) (ReplayFast.packedGroup 6 0x32e6584958916dd1fbe1b28590892312445bf8cd50a22328a248c4910fdd1fde66885051a011fbe66a9551095f14146824491891a124465c94c4892312bc2828cd30a0a1234aa88a93195e1244a348c470fde1fdc5b747ef8be21fba3fbc3112a211fbe34a87ef16111f3e1c987c2895f1234aa88cdd1a062a9465d8c17091651a462b836523361fdc3f987cf095e0334a9554698dae14c4a34545d8d2e5172a62c6d70a6249ea3f7c56703ae09fc3f7545d8dae13749e2c6070d653ef636b84dd1f79498e36b84e124c532e61798139061a0b9a645cc8b0a0a141c63d4c8b997214446454c37a4b237025c0c365186d2a8e5c095b3154533ce0cd856096ff0bcc24686c10c7e525a295c47d0e0d1236246852b16fe32f42888505191e33cc09c93c50d025096ac88500a78b12345bf852b197a1414aa88cf299cb142c6634b7f8a1612342958cca891b1234a1294e08b2f2dfca638aa0891b123467286810b2e4f1426795210a1a04e4280959118f14f1667282890b2e1234a8e945d0a162daca628a8e891b517467286812b1e165c2b38289278a4ec42468a92a78b140cadf951927895176a2e9425ab8633928e4d5170b1933f62bf942499cb56ec68991c919fa33942b385972b4656ec09c94b92a8a572267eccfd239356eca704cfd99ca563c24485972b7604e4a5c95450ace568c67e91f513593396add94e10b2e568cadd82f302720b9c17d91c919c9572667e89f7098a280a8e4d4df198933965558c2119ca075c34691c8ab8f04e417355a3ab762c8a70dce1b0b194f160eb93c52b45546626484cf19494ec626484cf150947268e49519294516469d88590ab8b19642a0831aab7f1a343478b70891b2a942468a3f23ea294aaddd5310b2e142c17981392422084c5498cd31612075cadd45978b2e345428595beab871a04ac755c18eda1e52adfc59719a956f6684850b199156ee2f79595046d56e63ce870a9c371fd470d4b7b8a0a2dea8fac68f23e956de231840eab3f370cacf8296ab6b1a348ea559f85f61dec174871523a7084c11b4cf58d42474c994459799ea567c2958cbd0b2e33d4acf852b0a0a33ca67ad59f2b6a165c67a5509953e1f6c290545185125424a2853618be64d8499455b58b2e56dca6c85672b3e33e4ada8aaaab6f567c2cb95b72a220bec6108b230ace0c5c3ca87f1264a2862adbcaab19f2159cadacb8d19ca2c8c6a7c1d704fe124434a8d4f29751fbe37887ef26512a6e2828a9aab671a5413f8d4eab6302140ba559182720bcc20b95912a91535e0eb94d6ab5f142c66555ad825205baad5c50b1611535ea6b8a3eab530d9463e55a78be61952ad2d31507263752ad1c50b29e55686281850b150d567e2cb9530ab3b159c30f558b83a2562aacad5952651566e3218b2aab33072450d55978d0255429e0c681101908ee0eb93c1047656563b987f8930b142c4c255938a162c02ac8c0df010a05caaa8c1392aa1563e29791feab1b110c0b8558ba9764ce4994558984fe561e0eb9585a7624ca25e5cbcb0cb1560e32c9579062d4d5e9ab8658ab0315b4349864303de16eaabfc1d104fe4ecaabec353075155ee2d1805103bd55e637b8798aaef17f44d355758bfa50faaa6d25b0f552c5658a945d8a16140c57e4b1595fe141458a5219a8ee203e02581728a5714ac179945d101e04e490c880d0cea5532ab9c1c9141d55c69b285a2aadb142c65d54cb84ea174aa2ec597190614ac30482f30c72203c09c945d299655b46b485a906ee55beaa4880caadb02148b991f702e1203e40795318a1654c2aabc2f3027255aaa9cc50b19a53ae61be85a6992f046475c480f8a5654e436c952f192d1fa63f4880eaa7354e464b553f804a54faaa6d54d0d964de435a81190d655536a65954d2aad55a63218d0eaa7314aca9795691a26486430186af04f6193c68786432229486631c82f32a720dfc90c556b85122032ab4c13929c35384662556785a21ae2ab2c50b0a1a2bc2ab1caff0a222bcaab0d5610a16143463d55619986144464a452b8a56557e64b850b2ab7143463e4c97998a144464b5557a6de0d2c280555390561fec2dd554d901a54e4147829126c954ce0d386e50eca4c0a658c5750b4d31fe2628c7e9907320c6585477811e05caa23c01d004a0e0a658ccb10a1a140c63852a18d0e15d49505413985e143461f521985e6532c31c85a30b4a0ddc90c954ca6830ddc2d451738c720214a234cf78c72007c042837f2a8d338ea3b8cc497172e2c2668b528df31be42574c5b8a16316a628c68b1655312e5b284d116a11f3696c811c8a5714ac2cbc52f28b914aea098379098e1394a9786390d0e165c59195530dba14ac3608ce3065a45122cbd41306f2131c1bf83772ac21a242cb44c798963144a3b84c68b2f165c295850b2a65165e2cb80cd28260d6c68a86a5104a1f3466284af0cc24d0262dc50519ed165e31c941306ee0dfc179859718b6555c8b9952f2ab60c84172867f051e077c2d2555b85e6556a62dc1bb2a99165e179917328260dfc1bb952f0b2e167cab183212abe558433a8c5b2a99558ea0982f32aae45ccaadc37909ca556aab0d54d2a7f008424e953eaabf09acaa5d54905c9316e11381bc9897552c6258c5aaabb140c65c555b833205bc94d8120aaaf18e48b9941306f20dfc1bb929904d6))) (q (ReplayFast.packedGroup 6 0x5052391c02d0e4535f60c38d7cac330cfc1d7961789560da2b0ac3f72c2715142405611887e023400f841eac1f15dc3155607ac0e1e5271bc2011c6d58360e893b2a4c3029c0f4802d24c112ee05784950975582e09c82e785e60b9ab04c467034a3152b03c7872c0558160699336ac070a0416e52e1a5c21a8ab00c4b721b557fe77085b71e1538de017930d1c6d57f614382fd05493ad61788eb4abf73eac11295009f5718dc7d554eb811239c2a29c6db28a5258e4b194eaa89718f4a2553eb85e24faa9b8c63526e149ee36b927a9d0b028c74255eb8c7657aa9a2c6990dae0b449a245cb86a6172a375c0550dd548be0bb922ea7ab01549ea542189560db262ac5b718aa5082995c1792b9d39de1e2803100c5202e99583b92416202c00a80051ced57e606992f8abef190432955f5809e0e0aa47c21d05d147468e886a289a7523c62184d3198156fe9f48f252b7e3ceaaf2c6730cea032a5fad5e517ea144460155f38b5616942bc8382abe319fc33882c4abdf49cc38055ed85ee06740ba5413a826142c2888c3497171a6c2eb4b5396a62e2a212c425013d57ae2bd81db0b4957a609b80dd02e530b61468144972f2e5c6164f07a19e080478355e7804e04d4aa754f79cb63c3c85794f70402436261ec215046d2fb661e84c509a22fb2af2c5050a0e2fca4cbc511132d578e3668174abc3142c50049b7936e14444dc55df8a1614345f955dd85fa2b1a628c13718a1576e97986d4a8eb0334a3a55d984c609a4315552b8aee1694a9595d780a2168a6e8c0371ba155ee33f81b12af520b610a882c9d47008475152f3a5e605c2aeac349004d574e2128579069216a2ae8c9f703de32faae7c0af01d1573630d8218ab97481404f4c4b86aa107a32bc5770cad2d4e62584d316a52e5e5f382fd172d572620b844cab873bfc89283b3225d56fe1d88f2cab770b5409155b5893604dc2108500ab6716dc73c4b53969a2d442678b52ab471a6ca8e868297cb0bf45f25597805a018aac8c9b5138a0bf44ea558d8392082aa98c1c925dd5386a9894e0aaa328042828a0eaa8b0edc1e78f0aaa5715dc31793170b495476145951c9a7b012c69e552181e2047a32bc6570c5554761468026aa33436485782011e1d53360a2817299c75334671551797924bbc584551181121142a7bcf0f11f63e72a68c68105852e2e5c58b6ca99b13442678c5ca98f066c2ad4bab89a22eaa9d3d0bf274e3bd2a62c2930699524605e80bf0d05509685f82051de9496616882c28caf18dc92c81dd03b6195c2bb86370c5e09a4a12841d004e04dc24d94698a5e13f2a12d36719054f9635891568caf15dc31b862f05f21a1c35e86d524b2076c0ee8e9d0cae168c1a493e5083d314624d84fc8caf18dc2bb862f0d7a1a1c17c86d524b2177466d8e9d03ba076c0df94970c8219343099425083e008c0a2819b02de03342988e6508d6314432b85d9102131466288c8aa5f7540c3514c5198a24b8497d5425883a4f960138137093613f42a7937f81ba05ba628cc510d454bee298819b2922399292cc2f904d2096a8ffc2fd1b85466e4cb8511133126a64d585111351336e17c85770c6e08943158cdb154615dc31b82250c563a76134936699b704e413a82e8991318dc35e920e95473234a7b47f788d6062c2b044af85362a8caab848d095e32243fb8cdb189d12be14d8aa32aae12bc74e8a999526131454c4e9d9d3a14147dec4c519b93a762b385ef161232bc0eb95b4895f2a8c6448cd52aae12ba65cce9d08a130ee57784cb16252a8e5518c3b24b22a4a551caa3053630ec6ec8fbd197217bc2688aef2b122d527decc3b1f7932e6a668cb89f7b123466dc19b08fa14c47324a73950a13442628a72950b2a142658a70989f313c62184cb195530f65f584cb18012dfe5bf84d1098a31225bfcca5099630f2551cc89187634942b38b7f1546335261dc2f3027230ec4064c89891a0bcc360949703365314acb8fbc96b34f9414b4b058ace4dfa55fcaf90a0e2c6a2cbc2130b2d292e09c85008b2f10243104491891a1b6c0ce82f306164bea14dc49105360a245258c890b2e2afc2828cda957f14145824aa18a0a14445ac4a4b95420a6c144827d0922466c5258505157d292e8ff85050ace292c2f7868f23ea128497351ff8bde561a55fc567157e17bc34791cb25ce2094250881ca3370a6c644c66d05e61b0461d863f23361b52550caa109212c5e28285111911165e2cb8b1699b72a3ca638b6a8537554424891ff0536336c92cc5051549336e2b385ef19b6141458d51ff99a62a8654985670bde336c584429b8a0a2c5c14d8aa099b7075c70d4b818d36174a3f7c3671701124624887ef0cda0bcc3608cdb0c7e1b54645919b891a1a04179813923fe14042a7842102e2007c0474fbd85e604e4ac6850099b70a245978cd518762a8c2b38d2498771a0461d4aa38a0a336c2458aa296ff2c642828b068fdf1fbc5bf4d0183ae53423f7c7ef19a654442828d02987704e4a1247ef891a0a2413e8c3b1a0214143f74b0b83363ef23f7cb0b28d22a940eb87ef18ad2c2ea34856716162afc575848b0d2a49648cd4c3b891a0a2433a9511152632ec58486d71972177435984dd0be230ea6a7c64328d930ee2b38c3b1a9e2d32a88c48d1a030bcc36094970d0204e4280844320bd) (q (ReplayFast.packedGroup 6 0xcac7a7575381520192ba8c1151e9d5d3e1a283411eaa3d4cba6c3db2e212f3e0398bceae97151429757499eb6046c7a7574788765502ba2c4f724255d0e5628f56ae8301a475d573f85e605d2b9ec1031e9d5cee1338f4cae7316dc19f846707393eee1278d3c9a570f646954f259f763c941dc91989f770eb41d98f3695872b0c7dd4be398522f8c17e8b92ae6f2e4461282fd17bd5cd65378a5305fa297ab99d1cb17214ec655b8e01a7622aaa6cccd991fe610c47ac4d99886e10ac7ab4d7b9c0a3664700972b1af54a7619f929c99c31a1c670573182f212d4076572f80e61baab96c1672e4d5cae25a8cacae5301441c4530b81424c2ab93c04701c15af602586872d795c9602780e0ad7b0d24b5e56d1995a34263428d092da213042648b06ada3342434297252da1342634386852e4e5b442628d0903a2285ab93c6870d0a130426496de9d2b27e450e8e93898a28126d8c4b5096236c26c3cdab1d26361c74a8cac989b13146265725898a2c82b91c43f295d5c8634282d51cdd5c7e94593d52e3b00541ca50699dba42c486e82011e253b76834820504063b72834d099040e3b827cac4e10d653e0e7ca8ebf040a3e0a769d0691da55c6e5608a4d03ae2e12b89c50b0a1e232ab4cd6992e265c2476d57198b123102b8bcb6f17920bf46074bcd979a2de417e8c14ae2b264c4c189ccae275a6410382031dbd4cd605b870f0e161c4494681430e8e2f8499a812cae230114036570f803a00941c3570d8a26145463b570b87aa168a911d1cb244647128ecc63d23b15c261028207212d5c1e34397058c76483a798c5b31e615c0e91c94baae03052c0c94b7d80b202945be56ffa55a0e5ab7ec7b32d0547ee31c91faadf700940118292adf318e42d15459a7024b9c3fc865d28b15bde01184992deb04f428056f3a9fe4e02b44c5f52d115bc62fb969eaddf143c285894e8277008c11282911bc60bac09d841eaddb0894178808d04bd033e14280cf05315b6e34396da9a8b1a1c71e8d451c815bae13a862aadd32c1c1b38af6adcf1fc43bbc7770cbe163ab72c0a91c915b8e13285d2adc302bc07541ab834a06ac14b41f5834a08040fa56df999207444ff56dd92ea074446d550f8d1e4b24a5d54fb933a2c740e68a36954f543ca7d8aa6995b12a465656db849e0782b6ac65f052d5ac603192d1032d32b6b5896d515f61a1c654868512ce32b2b6cc33705a95b5e34386850c295b5634389f31952074457d56d38f521f52b68c687197a27dc0e88afead9f04e4a5c44138826588ab66c43f09055b2e0ce855cad931e7c1b656c78e1a373ab62c17d27e95b0e2098066ad8314cc24256bf8f521e7ab5ec44107115aee2238e9e9d2f0294b11842f1d2d5ae60c295cead6f02a473b51d18d1e4742b5ac0451a715ac634386852d62281cb59c5ef14095ac634386850bfa17cc67356198076586274ac4b509663a52b57c69b05950b7e140821505bd5ab631b96ab8afa18aab54cdbb2b195a9e05d9414ad4b0bf418b5595ab2a30f2b51c1d712cd4f969f29198ad430884175569f83a2259ab4ec63b0b495a6e2388658a6af4d5c2c9545f8836517a6a7c5e71a9d5a667819697a1960804853569588b2117489b56938da605c2b48c025003a0bccaa5568f835a3a6aaa1c0af02f2550a9cdc34108224e6c1b54a5b807e023a516c049011d260652d8a2d03a22602b46d5cb0692027ab44d4bf09a253faa64c6c1299248427b4c68f264d2b0eb448ac31ed15a2e31c85aaad1305547b4514da29a16cc8675687882e0d62a68c67329a151862339460ad0b12d4995568382f602ac38f55fd8d2607bcafe5681a38a0bf43c2567fa226427410190be9ffb16cc2db8ffcacfb007c0364f699eea05247b4567b8842008c0795043875e0cfc0d4846718a934661d784ab125d2b0e0a7904294432b0c68c8a1d0bbe2882b3cca1d1342075c4c64b278392073459352e1a5c21962561c5fd0bde179450d4a4facf22b0c0e48a4eacf307440e68a2aaa5b010ca964d198be617a468c4de5814605546e78de5032d59de0178062aceb02dc0745673816e04ba114c64d045218aab38c2f702e159be27b9396a477132c34686010d4248eca9d566d89ce04fab25c59f2c95400e0bd9002acd70a8c0765669a4d21d42b33c34508be0e5ab32c02b00c50b7614382dcacc701cc0388f64acc349cc3a154c5804a008ca62565f8f021582b2ec14b006a01f2b2dc7a70e25596602181e503be595e31d85a2acab0be431b9496aca70fe424356518dae15826d9c0ab1b65593e2ba86030b4959361a783a89be30ed46f8560f8c66583aa8dc4690c950aa602a80570551472620d850092cf259c32d91c892cf546c35141e780a2259c0f3564b80a2079ab24c1fb03bd591e109862cac8b148409792730fc9590e35e863524d5590620e84faac7f0b340cc8306a8ff137ca63461da8fe1872b1ec0512ba958ee21f8484ac731b5c26e86b2a84b509488956378456087424656358c7a09eab19c7670f794d2e029934aac6306dc0ff562f8d76121aaf7c02d01620524053812f2bde018ab16d36d075255f401282b503fd58ae0c384b32b9d58a623293a0ac4f116425a93a0ac4b1cb492d80daac47117c1a28394ac430f546de561f816205dc0974e17879210c470b561d8a7205f49fd561b8182) (ReplayFast.packedGroup 6 0x494c6d18f491aae3d34b9e8f410546099c7a84d57a8763d2c410c2631e991d5e4ef976a86733d3419c89df1ebe5d447a2826304ca3d2c1338f4900e606a4b9e8f5100ae5e347a0817b07c20a8c7ac81f92efe4b4cba443399aae3d3419c8f5d2ea23d140be846904c63d2c95d8bcf0eae5dfc3c88f592a36186cbb18f5686735d447a2833902f65cea19ccf4d04c63d2c1338f5106720a8cbaf4339a5761d4c3c6874f0726003c19c83091e860b5c0a284e709ee3d5c231974f104135f622c8179076a12d46be80112e3d277e4ef8f4c9afb0ed46be4e5387ce171c1d349df84d23d847a78e531cb6277c7ac83e72555394e72d8f532e7a3d0408d8f5b1ca612d4b3e8f549ca7277c7ac8f5b07825d447a2845d2efe5cf47a081792cfa3d5419f93d49afb05e425a93d49a9711641d68d4a9adb15dc2d44d2b9e9605ecbb4481f868e34aa10dd7551e8904ce75d8f4d013209a413282631ec23d247a585b1040a4aec0998f55077e3ff2099cebb014e3d14bb38f411e9a09947a482671ea20a8c10282691ec216c41318f4b257649d437f87532416025c073800500ce03be1d583cb1b7a3d4a032c17d2341003e0328f55001e119c2df400f8266368c7a480651eaa086c7a080ef103e3d842db800f2e7503be0998da31e9201947aa821b1e8202b404b8f4d1ca609a413180ef1ec23d2c39985b72f15207e0998da31e92086c7a080ad04ea09bc7a88f4b030a0a8c6b641339b463d246be8f5d00ca3d5410d8f41096a3d6c099977f1eb23d342a28e5304d2098c2948f611e9616dca1d93cf103d04ce0328f5504363d0425a8f5b1afa3d74099817909d23d12099d73b04363d046d18f49054635f47ae81331e8639dc03a8f57208713dc2984e77843639dc7a0481f82663d0c0328f5509ce13dc40f8f569afb355c7a680651eaa5d947b085b700ca3d5410d8f41015a098c1338f4b1ea20a8c8218d7c82673d34099926584d23d82099cf4d00ca3d546d18f490b6e086c7a0817f015a098c1338f4b1ea206a4bb682d905464e4425a881b24ca3d747ad874f2efe49cc7ac9417026549960328f5508ce086c7a0807102fe39de05686ea80cb086c7a080651b463d24151973a9ca7086c7a082671ea209941518f4880cb008c03283a0800f018c00381f880cb01946abcda31e91019673b8ebb1ca6482c382873324a601947a680991aad39de1f08f591e9a355c0f8c2692ead01961d58065040a3d7c1ef83d91cee3d62032c065000e07c2729ce53013a355c7a64e5384363d0405680e69aaf086c7a08055015a008c134826504ce098c7b08f491ea23d2c0c280731aae4ac4bbf8f5907420f7c7af85b12876494c3998e52a0874994a1d4d57a5a6355ca1d421b843616febb28f6084375e4c0608f4300e203140618d551aa63d3413182651e963d2410d874f2c1216b495d973d1d7608147af90430b7e3d52821cf4900ae119c98a977f014e3d647a290432eb5582610d8f4d04ca3d2402b80c11e865e4c038966b262a5cf47a78ebb014e582210dc0c11e863d341338f5104c63d2c16c82651e9206a4bc980ad00464af4939821b0266185c30d84e7084e3d5abc9c0c11e860604b9dd73b1ea15e462738530acd7119c231966aaf1f03bc9069622aa1b0f7c1d04ba385162e8ca865391896e16dc9c8574988ba4ac2b9cc0571e9601cc37f87ed1e9e5bfe7a881851e8205ecb04c0ff1e8956ce23385b7072d4aae7a98f55067e116402c83ab2efe09a47b092ab1e8a099413182671e923d2c7a885b702f65bfcbb452e384ca3d22955cf5508b23d4cbbf97511d760994ad98f4893bf0fe44ef52a9814e018a821c5ad071a1904ba88ebb1aaa354c7a485d5208608047a78f4704ce4bc4128823f049a3d447a591ef0352121c07f83eb1e823d4c15184b503f24aacb9c50438c823d242d68f4f25e2098c11896ad1e964aa4821861b1ea65d1c7ab4ffd8eae49d43d986ff072e002403349dfae9259f47aa92e31ebe0eec7a68f5f1eaa09941348f491ffa1754bc689dea5c759f47aa97511e8a4a447a38f4d1cb63d4c1328267067e0ebc1348f491ea23d840bd96092e7a3d0425a92e2a7ab4f541ca567dacfa0e82bc6c203167a3d1abc5d253287539de73b8f52af130f9456257878f9211eabc2c7031ced5dfe05480ab2efd5e0e0318009072d5e061d68decaeff3d14ba88ebaa6970f3c054845b26951f6e39a87b30735149625896290a4a1f6c3d7577d87ba2b12bbdc3f526915b0e2d783bf2d860e6abbcc2b90d060d34062849caeef115cbbac34108215036a0680ecaee70d141cb51e387c259f48f157718ca23d62bb7c3ab07964b361d183471ea5368e1328f4c801f061402a82a3001e4ac496692d3002607e2007c00d001e368abb6c26504ce3d247a881a905464e460fc926527215dae3288f5e83e7069c10081f2a4bf497c032566b9eae59347aa52e38f023d4c03692e31eaa5ce47a687af04ce482cb358f50a5c7010c7a38f4f022a3d141018f5f003e4b8c8ef8f58a5c75d0c22b807501560f9c72d806d1ea64b8c00f976b1e92015c7a7811b02063d6c7a08543078205e48f8576b87ce171c1d1576980e64ac2bb3c0ff1e9d5d961348f4caec70d3c8ef52b9869a4ae2bb0c7ed0f815d7eb9e8f40aebb38c46ea575b82023d6abacc0f31e815d5e22e8f60aeab))))) (q (q (q (ReplayFast.packedGroup 6 0x109a8c7c3b125393c96339943c9c43388479283bd076a0ebc7914e219c42463c1e483c11e55463e8c683cd1e3d3886710918ea77f4efc8af576f8c7211f4bb6c37908995dae1fc83f327915d9e2358658aecb4e4c24646958bf21a541c8856503de16f29c9c63d27255d7e2c3860caeb71a5ca3e975984e64e8ababc715047935662038d5908094d463039350a6430bdc99051cd8aea47349d1575583f606f2ba8c19b09c25942ba7d34501e5499e36d82f724ce39daba1c4092e8311f4226573d8dea1a8aad6c0cd2b595cee31e91e69c4338848d655258c0e5492b9ccd230c863492b7fc639082e0ddc229566b981e034c495547785e604e4a3b565b81860a4ab1ad3730c5d49b6039926cac3b013c1c355818bd25602b04c22d0379533ea678dc0aaf30744a679324aabb42f416c90ce9e9f15947a755118c6a4e4a6b6c6331ad952ae143881ca86f196437b877aa85700dc1b4965b00f9505e0eb87f124725b542c6540d98b619f48e44a27944e174a9e7c12905bd4f2e09c85309017116440553bb82f2064a5acc28116b14e461bc968a8bc3178434592ca93bb4e444ee89eaa7370d4c1d0531380420094a2391fb070d2776989939106c227729c8d42b26254e1e36d9386a6430b34990533989aa1f543ec87a90e8a0e5404e809903254bf6232853909620e54b6984d4a5ef1eac38083950132018a971c2fd17e14b6e103858900ce4eec1b652d788c214e429052d38792587496892a8a4bb36cc92e8d74a59b02c439152b988c24b6a955c171008e05ba932c04d009205ca92fc2250276336ca5552038c6e52828f5c5a31bfe15e4aa351a1817604fa85cc04701193ff6317939904bd1f86a1b87e09ec318d49e54f5f804a08bc13788c49ebb07447a5829c9eb7161462d4f59806e028c0a592d7025d3d5e31b822505e2097a7aac4730ca53d4e2fe92fd264d3d4627186990d7108362fe932725ee08327a7c3670b153ae62ba86051d713d3617c816e9e974ce42c74f4988fa4f227a3c04d0086048a7a2d0bb0c3642e27a1d5790ca93d0623e8454985b0a246164f2d8ce61a041624ebb84e618aa73bc6db05ee480a710cf25078a3cb2305c57d0aee182a6d1c63d0905366638b82969acb18ec2d44d558c82583a6a9c0b71ac934ae32086549987037494b4b5b96b614445b24c658a5e480262fc637044a18ba62dc41b1c11315662d955d1985300631e9510944f19fc33882c293bf1104a8f482185ee0cda40dc0ab1c411f866328c5e8eaf012caea471d8c6a39f2370c54911b90ce60d692b8843713242678c0083e70eac56241f18a8a121a077c54d11b9003e7a692e301de3d647a681f11e9a1b844108f4b01de3d64bbf83391d76014c0f9807325624b4ca1d829f001e099c4ef8f5083e73d3c5138f4c81df3d340778f5f043609947a4871d04c63d2c0d483df090e5d947b087930dc209ecb1a823103e61d3c95e95cd2e8507ce13d83391d7635540f9943b1e8e0a7c1268f4f292e0b5238ec0ef1ebe086cbb28f6104c63d2c3c984290dc21d5c21e84451eae3d4c231861b068210443de87e10c95086e37080ef1ebe3d5440d97651ec21c7410d848318aa10a423383391d76098c7a58757087a11147ab8f530c360ecc2088415072d31561a2833f1eae355c7a9421b87d63d4c19f83391d760fac7a980310756119c1cb87b30e12086a333c4830cce121a38ed2e301de3d7c40d8f5506723aec38e8f571aae3d4c1d98f5501de3d7c40d871d1eae355c7a9833f2eca3d8423386e106723aec029839718aa4ab41338d531ea23d1413180a71a55355e1f594029aa73d54077881b2eca3d842338f5f0dc20ce475d8d551aa60804133827b1e8e3d3c7a88251049a47bc24383f507d603fc7ad8f531e8212d419f82a3030a503238ecf5510365d947b084670dc20ce475d83450e3a029c7a28d99072e1eac95e827b04c608c47a581a92b9931562338c550352355a6ccc3391d760eac1de84870aa63d6a38ec0752eca3d847aa846706723aec029826704f63d3c13182312dfe3d2c38e8d378c3606a469b4d5784c63d2a513c2672dfd206e7aa8f5908b20ce475d977f00a6003c1328f4904c63d2c1348f4f04ce3d847a896ff2ed24b4c40d829f13bf0a8cbac47579aaa354c1968f4e8dc309947a485ad01de3d7c37082691ec216dc7aa875724ae277c7ac879323d639c413d49df84c603bc7af82691ec209947a485b71eaa16b43ab92571eae0ce475d8f4b259a186c235846300620f146cc939b0b0e183a3abc0ef1ebe09a47b083df07b23d4c1318f4b0b5a59347ac845d2efe0ce475d8f571b320d0430d84112f0a1eea370c2651e9216b40778f5f06723aec1348f6104ce098c2db8f551c463d4c01886e10c1e495c6f187571eb21e4c31c84528eaf0ce475d83c528691b860778f5f06723aec1d583df1eb25dfc22e973904374aa410d45bf8c86289a077d2e301de16c4932413383ea00bc92f40ef8b7e09a42ee83391d761b841328f490baa098c7a58133257649d437f8069067203bc75d46e1a5c609a47b083391d76098c7a58133257649d437f87571eaa119c370475786723aecbb783392e811b861df86e08b7f0ce475d820525c50ce62df89df1ebe0ce42d685af1eaa478cbb843398eae3d6419c8f5508ce277c7af87811ea60ec419f83970f62) (ReplayFast.packedGroup 6 0x99472383f9058a010c67081bf03d603f407b8103057e0ae407881e523da182488d8531221e3efc5008f5319a9280e0d68fa3288a099472383f9008633840df81eb03ca18242cc900501fa040c15f82b9223614c4732910f2026280450184c5142d404e68a8f53aa063d4a802c043035a44840f2858704e609c413582651c8e394c1fc82c50756401480e902f2036405c80f8fb520264064b4a80ab02f600ec039833f09561fb4b64500584ca405408a9004a27712ac01d836ca27300ec19f9420a243099407b810f20293e8e0218fa2a2371afc341908989364222878c19b1e99422624c8026a0730b140d69009808607942ba96589f4706b493b4f97a04a406c8c790189af318f47a0471982f2039a162c3f320120f6c02181ad20721c64132944504d609c4139829f1ea22884849837506f24d94a8e80ad1f46045408482c51af2579488d941f0ca23e5c878902522420294b974fa3835a0fcc8048719288a3d443c0827304ca28849b280ad008609c41359093053e40e41f883db07563e8c7ff9089227e44bc89c97e3203942263c083f107b642227d1c0bb1f4524ee49e893aa07f13142678a028e3306b438c97e4a05f015402c901a8e330f6c81c83f1035a0fcc139827104ca09ac804804319c2166c9b285d1205e1c645bec65122911c661ed909322360fcc2cd85d12c1e51f41bc85a106ea1e04b4683f10b5a40fc38c8e750ca244f48908b7d1f2d41de88584b520291c6606e95b52bca14c4a63907702be066438c4b7da26e409403a8345030a2df281fc3db207d446e22c845d08ae46aa844d0770ca240fc8a4502fa07235e4087902e9af30fcc6bc95e4a07f1944812903b9afa44da81cc3f320121e04081826504e640e26cecd9d1cc940e68868651222940d625a915e9af31e046bc82651fad3a2e23387db01d935e68048d790f023a2c08a902f8f0209948864e8b84ca09cc83b4d799af2062c81a83f1008640e474582fb1f4733840d681e50242166c2d083792f2e4d9415a80c90d061af435f951f013d3a2e81c829f206a1e041388231205e446c745824f1f4540e681a83f107b61e041d58265288a09cc2d6901d227e44bc8a19685096a5fba81ac1ad008640e2804c7812112402481a903ea0730304bf350358f02040c8b7500984ca422402181ad201207949b280f120454026132913b07560f6c8449039222651142d6827108b2016408a8103201240ec81a80752dfa5dca89dc1ad008609cc13581e521270d241bc97eca07340e40819164a1135fa41f883db0f020eac8a0913b04ca09c4a2282732112424c08a9164a11316b48c391bd238212d47ed96b9211204548a951c1a12a04548ba51bd88b21cd43d99147096a0e6a8c3cff9237a461c8e084b52d725fbe23387daafdb583c210513b853e0fc41ed83ab035a010c132826b04e209cc0f2837506f2583c9b28421015a44ec89a572f830a5cba89dd13b01d6039c25a8185231544ee39a87b3228e12d4b11913aa2831e041ed83f104ca450489a57eb817e4a840f257e9afd20fc41ed878104ca03dc087902322ca45068a08d7d228d5fa6084810f210d5f9e9b281e4afcb010c0f257e3896a5e3abf0c01506d95f7e9be809ea0af01240f2504583520862803c6370b0a088c31550039afa415a7ffcfff02fe05e40c290449fff3ffc0bb8181200d3ffe8018ffeafbb0bc41128d32afb7126c0654d2d80e234b2becc4b32ce95e7ebcf891eafaf146c629531ba6361a828d3c2ef05c9465e8d390fb0c36465abeac17d030e4022be9d4d713465f460e681d1147d5f3e28a8511125d5f360228388af972c4c2628b08aadf55bc18957c9a41a59d24d9c9ad1366133c4d54cf38d9633ca7c4c07300de3e2220ad3c7082a588a6ddcdbb04215f1e112960ea05b12c4259902caf8b1bf40119204af87022431e9546aa2707449e185e32a255f060e885f316b11c7620d871caf7f4e6c2ed56078252581abded44106f2184aafec2fd1c0657f2bddc68f24794eae32e93aaaf731a2c2f586a2af6f18149e95607ac0e0c62bdac3791ad95ece16a8120af63280451484d113c55ebe4ab84d112715eb60df93d2af575e9c14e57a98c9a39f2ab8d5eb2ae15c2e1ef970aaf4b5e943a24f2d9e5a09c479257a795a6247c0698bc89b4f01446d357a5a51a59d2bcfd79f12555e8e90d97249b9302846e455ddabba2b4a806d02b201a162481342dd85fa0b72bd0c9570a1e3312bcfc2fd122523e628588f8a0ef41dc328907eaf3b0a040e89584af370a04ac257998a262352bcbc67f051a55c2bcac27305955e4e665851312e95e3606180f2af171a3c5bc570182ee5c02bb2d5112ec957be0bb95eea5a700c49694d7d815635f2b84c17901d95bde20b96f6ad2f5c24b4b565d81465972257c587095d0a6e2c3829aa78f117c9e3577788565ddaa1ec3cf28795b2e36d96ca9ea30b447a852038d7a480abc0c4592f0108a62c08228acab1af4b2a566581425992b14c4b12c51587e0a4961eaf0b056c8d04dff8c6637fab31c06f2cc55dfe35e866f0cee193c2eb86bf242609d404f57718dfa008c13395caa117422c30a55e785e6579aa35c69728d54bce36392f2a94b13e4a5247e78fce573a919c04d24655c060519700aceb05fcb3a46eb83fe0a7c37557538ac21b2c226543d805e081cba9529d89ee)) (q (ReplayFast.packedGroup 6 0x252e283894a91f3144c47c568d8bde5a327d8cfb12759522e144830b291652e2b4ac37308992596289850512c9289e34d826704d2289ab46c5fd143d59661668b98971707ec5c55643826e5f6ab20c50b13f158b6286850b18e925aeb77851312d557ee2fe89f891a7144c4694b5185e257ea5a6cb510a162d3261fcae90a0a2baa37dc6fb187e24ba49ac9352f9e30baac3c30d2a953136ac38c62987f1bec2878c3e988331346204629883a18a2af8c2f92bcb02240b8558795de55e6b7889e2aaa71b6c0ce8820a687034c91e52e38db64d0a498c5131261499e2898904a373311c28989389cfb311c2828c56973306749334931926224ba5a0ce7d168239f49718b989cfb2ebc17e8b54845f46e473e41b9837208baa8fc267066954061409586a9f71594abc54c1828a59c2a3dd767279150be99b9421819a530494b53dd85f20224a6651bd85f246f27f6d6fb27353fa633e86812f7d24c649b84c512613ede7f48fed096e3eda9eac8030ff94db620c961ca45f5ceca8884ae986714142888c32a3732b142ed4c378a222fa249ac51323711bee289850b1269145e2b28691186d053614382dd05fa1bec9178319016e053409781430a2d4abe17e92958d1e53a293bc1d10aca09fca6a947aa47f0bdcb2151c18c7a52828dec63d0112097a624c4f1189146e6288892c9f570bc47d551af844a540462f42e198c20b848e44c618c6a106c13a862c988b314c2628c468fdf31143f78c60a3574224b2080269e873d0c18d4d55842635528c4c6370da9461e31c8454a3071a6c1d44b8183f62e026a7c56d1a9d452613f80cd2479450e8b090d90b6e45da7c1c6370c55065e31c976c832b065c04b81949da73b4c0aa8f82a28304a416e513d8c861952899c2f327b944b622c8394a1db1794876512989ce04ba890c16f261e05b27aec0d31eb943b63459032a0ff1fc491c96d5264940ce321973c857f0afc819507b84fe5eea83cc2f9011218f4130507585f218eca4b501f896e407a82ac09700c541060be8192a0731594aa946538c86194a818c2bf2061162e2b285df0b15405e1169210901f013c4074fab844a48fc174867f04ea3eaa801d09d0d6242927ffc3792df13efeac087e90ca93e8e322846d0ca515ee2bd81ad0b493e5e2678a329edf01040364aa7954e53ea796ce751d17192495b4e5393c239ba6cecf9f02aa421a4f0c9e10bde50ba4f0d42d285e17cc4f04a0384e2027a375c45d08d2118c8dc4359870e0e0c31c93d28023010c008806c85730ae488d9778858b0eb450142b5886e00dc1d6833f1a965afc1b5420d896a3a2a008c26b1f46010c0d692771f46394c15a8359030e0fe4106810f1f2e042416283ab035a010c1329445053e3cb4886845b0dd612dc00880ed01561cd483c907f20e51bae375845b030e2f846ce4f2d9e5a058c0b081df03ca18ec12e4011ae3e00449ea4f2d817630ac0134c4b80de01d47b74be180e24a523edc4f318950d667d183f9041a043c1ac87db04e645c23edc35904ca3e8c729820d1f2e042415a82731f7e45221accfa3008606b493b83588dd702ac83a45cb8fb603a21accf97041a043ca2282b501c63e8c72981ad1e5a0a7c138826507f20424162804306b2172c2ad853109ee443413880e31ffe11746ce8071016e2f84375873501561ecc83c90752c4e41ca6ced055200641022e5c52f22da44cc8a28d7d20f50d6608780e32be2042414f83ab06b2009c05680bb1ffe3674073852f0e6a172c3d99017235e5e3c8dc5017a02e45127d1c20d021e0ad407182c5035a40e4a2282711f4541fe3d99628a0774834b984fd98bfa444a7cbc111041911d6233839a841b0ad407182c5035a3e5ca228271041a391c08d8fa2841b3e5c02181ad03ca0834304847504e609acb07805b1fb1083623a81ad1f2e09cc135944500860794b0781bf03d6016c1064fe7815e5cba7ecc1bf1fb13f7617882e4841b3d44106447588ea06b47cb8273288a010c0f28587053e09c413282b5058a0eac7ee83f91ca63f9c89b502f885210827f3c4b51fce40bc8964fe7adc203b40c28fe6a05f0cfc39687350f421ecc89d96271ff53f7623a81ad1f2e09cca22804304e2099415a80e3058a33847d196590cee58b47ee912d226e12ac25a8caea03b186cbbb4475835a3e5c139826b288a010c0f2960f04ca06fc02d84751ea245247ecc1eb041911d60d68f97288a010c0f28587053e099415a82c507560fe4729847504e6452223ac271226244740c2913f08ce09ac8768fd9224e01cc057803b067e1bac07384750e5a1e841b55017a252589c89950158d1a5e2a809c07300de01d47c5500993e240162888a0094070cfc5014fbfa07641fa7cbc1ad008649dc81c45cb8b963d4e25a84b32265172e89884b722890afe15f84b70966460215fd183096a462215ac2c5035a0afc15a9009035a010ca2280f103ca47b4b2c42b5857e0b140d68f53288a09c415a810f1f450ad615f826520463ed416282bf1ea606b41329445008607941388fa30236596433e827326da19dc15a858719c20eac80f9019095600ec2e5901b1f2e0cfc3d587a106d90836b9c95031f7e08342df4fbf841a288a7d1d5f12cb13d4e15f90389407016423392ae857f280c15f82651c8e0fe4299852f2042407429b901e857f280c0d68fa3288a) (q (ReplayFast.packedGroup 6 0x252e289851515e124ee49e894b1275541e0cf8126961b133c58654ef8bfa2322a6fc127017204925b9c4c516e5331666284cf29bd52d6178802300360874aa54c85979a1314b8b4c75990a31d42838cb2a92b2f042888bb4a74730642858c06928325049d14cdf99be52529e7cb67198e2a2c9f88c06991f58b4bb68c8ea7475dcc4a7533fae1a254290ccccf099e343a671c9790a26333a5c3cb87099e2da2648cc91172132f6ab2956298672d7c2888b6e96b7326c2888cca96af2d5c5ad4b899712142c5b54b578a1a142c5ab4c319842142c6074ba785e65524ae34aed95da255c288894695db144c28a8c7c95d752d428985111245243e4878b650a1e24224a0c5130a2225024edc2ef2b0d241e4838b570a2a2422483c5130a22241a4b5d6ef12d632f2478c8f113e52766bbc825a934f4cfc35280cd104a05bc3c393ce932b551478683bf22bd23c69d1857511e217744ca85fb2d3a06fc15685fd134e276ca5448f191e217ec2fe89d891e323c42fe8ae78d3e5ec2498c6d3033633cc69e817491e326549d18ae70bf623c42ee851115da1a3ca5495070d4a06fc066882f19624f4c3cd86d30c7248646198be902725a945d348f18d3e0ab42ee893115d6144c4784aeb8a2624d448286392f5a52a2573cae7274615d42ee8aeb09a2131425f851119c61b6c9108c31033a1a1c31c96f924cf111c97988cc95db0ab4abb4aeb95ce134434f893095cf53bc9d185750d0e17742fd92672b422b9c2d0850515d61afc466850b15d92b9eb7c8ae6ab4306fc15694a92aed499e15681bf132a52a49334ae78a222b9aa77d3a30bba4f4c31c85fb0a2230e2a19cb630a0e2d5aa18c999295226aa468c5130a1623424b8c5130a1625c2487c513121d4e8e34f89e0a447132c2688ca8a3af0c4cb9b91509923309468e8ab117be0cd610a9222821b0434089833498ef14442838a8695370be499d4a23ab422a6ca7749f786ee5be24f4c9e913ee14344f249fb859a0b0a4f6c049009a05d247cc8f911ea143c57f49d781e20374b2148cd8db6475a2bdd08909f512e663b8c910a2232fa156c5fd055912261bc847d2ede37fc90983fc855b0ab4511434b93f60ae628889ec855b50c4b46857b0c761e0c2d086d30d961b144eb948d0aea0ae434385dd09be0d2c2018a2d071a0ab4a8e95a303be12240fd8b812fda09d4b5780f901fe15740ba8519119a12e2156c9d705725a34a18857b0b4217741a584df080e18ec75187830c661b14a46804d27460b34a1982ad25421274bac819b01fe37d4b6a83112e5d5d66a18968d0af618ec4eb948d009a50cc51686d302ea2332156c2ad023e066c4665433a74650c4026968d0af616844eb85dd06960ae426f8403071a1b2c362948d28664a8424497ef0572157428c84b8a8670ab4bf7811ea74750c4026968d0af616844eb85dd06960ae426f8127033607f451388cd221d15ee4eb968d269a0dd4a1880512a3a177434d857505721a1cbcb857b2bd6446c9d1975928654e8e34d85dd07aa14c40fe97e30ba515eea1889d72f2e0ae4b46934d06ea0144a8e948d0aea1a6c34385dd1d46077c2bd8b8127465dfc1c683d50b92122424e97e30a3213d425c8275263a5abc07c80ff02da233650084c50a262332bf1c4df0ab603fc13a82ca897312e450457978572137cb46934d06ea0144a8e85750bba5f8caf597972ae15f8e9a6837500a254742ba85dd2fda077aa09c6bf2675275eb4694132d1a17742ba85a313ae5a342ee83772fd5473665891cd07d24f4c3658cb12fc61582a18d68d0bba4f4c31c869b057250c426f91cd2fdf066c46449e7898a14444f348c99192279428a88ca9193144c28888c8a39b4f4c3658cb10ac20f548e657ed8d3607ec5c0978f84ea0b0aa18d68d0bba4f4ca09c63913af17ec4ec851113ad0ae615c8a12a07f18ecab84e2d8bca27ea509c5fd0bca284c28589fa9447179451149f38bf650c24b1d03f13e50ae6b4682b9291a557a1a5c5dd0aea169c34d806b00224e8c2e9839f04ea54744bb42b98d3e139426394132d1a17742ba969d03ba18ec2d195eb0d361a1c4b18377068e0d2c9d182f9002226ec71682b9055604940cc86dd2675258e34f84e5098e5a342ee8575282618ec2d1969d03ba57ac34d86872a6a009c1c1951d0022446cbc789bb059a568c36e91db12c55f8e75091cca8275f8cb4686390bf6504abf5c5750d3607f4a9a57e3ad1a17749e985750b46014434d81df0f065f8abf4c23f1bc55f9e50097e58a26236abf1c57b2a6931fe2678c7e9d7709ac75d57db8bba168c203806b23d95f3e5dd84c9177d548606e9520af7f1a3465757bb87b600449d14cc5998a1324657421b843630442628c04af2f03c434d82c70022048c29397eaaf1f03c4163801113765e2ea488122a95b52b44a65779a96e0972abdc67f2af6169241acb3d02450d2e02885750d361a1c2ee944707060d2c27284c7068e4e8c00889bb254220d415c82ab0245335e654850519ad250e2888942aeef00442014c778a16143463b549da93a2f7a7d8cfb122655dce28a8c74aedb144465e576782423dbc09249e98a1614444f4572f83fa5abab8fd3df0e71256e4ad8513194d25de4bb82c293e727cc26489f6adfb0c4416156d58932126c210813d09fd5b2612d905704b9276e4ed84c513b1) (ReplayFast.packedGroup 6 0x25ac34786a3104a48e499b849502ae4c42143c287124e564c58e492785420a1c34782b90d4620bc3cd88252472323ca17848d124d0a1e0a382a10572125434782b90d4620944018823197a2dd425786ed050e0cd42508a328ddb2b342858ace892b1a3c67a96f3007a1a8c41288031d56159c411877f0f0e48e413f9337038e47d454682a90dda124c24a8d608c3301dc32a861904710a9e23b957481cb0c0407282a6924f249c51c833515a1249e34786a3104a48e4a8792af1302548c4df481d8a0a249a150c2a105721a3c3518825247224ac2898ad92cd64cda24bd64d07fd0a8615c82a1092e303c0cd881d17da272456b8adb159229bc572868f0d42209491c953b13a91f3616a87cc95b74eb42828c1695af066c94b89cd8a222ffa4e4c68f0d42209491c80cd266e2b9240ecc0f0d1e1a7c56e86a3019a209441592390ff64cdc2888ad7291a264cac08ae0892f272415c82a10336125c34f8add0d1e2fb435088250fe2207494b89cc903b2fcc9c18c36892f033434782b90d46209491c8adb266e125c56f84c50916159c14d8ac910392b6e347923910064cdc56f8adb296613145ba49c985720a844e4868f0d3e2b74582849717de132c6264bef8d1e272434f8add160a1a8441287f1139b48e44e64b0583364a5c5f694ff160a301a56ec19b09be5ecc94d816f02da1b34295930f14d3006c07949c98d1e03349f08ad889db18e49e8968a8543086c34782b90d3e1a84412923909da27242728c09180a0a845348add2a46272a150cc110d1e1a845f7851117ee208c90f882b0ff61a7c17c80890542306c2ba944b183205cc94d806d2b75306606693d915b930264e4850b04360ae434786a110561bdc5f582b921192e7e6ed8720939313b415c868f04361a8441189c9180a3044245851117ee523460d856d29aa2b724e4c4ed05721a3c10d86a110561fecaef850b291a3024ac089c889db13b45cf4bf3980e14445fc4b0597e62c145f54b9f85721a3c10d86a1104a200c3f88c0518223064288848b0ace4e049948bf729560d6c0df8b9f0b2e0a6a276c21b2bbe0ae49d1868f0d422094401923916ea142c2764d5da9fa2cb2533d149165926ae55d96f11355125e56d8a672b12304a00cc68f0d46209491c93372a1e00e4411877f04fe0aa440185671d564b9c0e38d5d0a26207406785150a120d0c3748019092e1e9c26583689abb00e435188251006159c75592e7038e207405a83431aba35d2564c27f1591297615c9563252a548c52e5563ad4a2702aa3c63906ee57224c8c1d1297525fe4d7897f2d462642aa2c9ad0a1626aaa9cd52311d954ae1808d76a9e7167c9e44895912a311cb4185112f0d272e4e5850b139153be83c8263237928be9e495d51801273651789cd14d6548c56f4a2fa652260e4c19715039a28baa59cad70a222b62a56c50b2e3550c663c850d1981472e2848507128d194e23b865295930a1c5644bc3850e1282546d1cb10461a3c13f84a08ecf2a349f88bc28ddb52f427544ed980e2994a5e8ad889d700f475585670d1e09fc99b81c723ea0aa41a180b50dda1ba43b3849709d613b475282dd260510b69b5842d0ca54f5e1d98f1296cf2aec5b393d3ad46291a150c48b0d1e0a825baccf50ace5bcc2dec1bf06b6165a150c56d27ae0e442de82a1097929265ba96a314914cd60ab831a9c2f028470b4a2784ca289a6a7c0ab1a9d202e053880aa3f727dc8fd52218db648825c0c581170146be17891aea627008cada49f78af227da625c07118950ade15b978c8e9b1d3400d92690d8e1b0435f803f0082533296dc02f25b53e5636b8f94a5af119cb61528f83024cd270bc0371c2d47ae0c19644a3af180cbad519b8c7247aa8c3c01d262538b60be92d6903705f440d452588ca1492099c201026537c631b96ec9a9f11646f84ca58c6654aa32bc6370cad31163488d4e8b2f46f42cb94ea94bb0bf452e4be5a95a133ca594b858c7216925bec01f010e013caa344a18ace4b9c25086f096f7311426584d1195d2daea9c8d1296c7332c2858d0a929325242848ca4921b2d8c289850512192d8e5b1850912112c7e5b3850b1709282e5f2831693d753cc2858b7a92232d9c289891091e32df489f48d3833a57b405d967085730ab42f285fd057226c415682b911e217f4b46948d13510b7e5b58abb148e0b7c59942b9857217bcafd88d3098a0ae42fe96b291a70ae42fe85ef1422234c15c85fd0bde23c40cd84df055a1a7cafd928f0a0a14449ec8a0b13d603349d68b7305aa475a508d6411421284e2bf839f06e61264b4349978a2231fa15cc5fd11e20ae44cb948d13d1279e58f850b1605265e15c8a129263334c5e48c0f27e22a4a15cc8f1057252342fe893113ce2802498c2ad11a623c426f85dd057252342ba85fd132e06fc65893d32d3a24c406693d92335265ea54899728610ae646985fd0bca23c471682b909be177423e8379272218e48c380891d465f6a99fc24f011d23562f285fd11a9365626f8d9491a7234c2fe8e2d0bfa1794bcc48d391e2234ca4694ee9b2b1b6c6ca48d38bfa17bc46989f896e71b6c0cf852a96cb4cfc5b98b64a67f133c2648b60997f24f449dc93b0a2a1424638496d9582133c55d494b9296142c289896c929732fc287895092874cfcb86894291e7252c47a851111e5)))) (q (q (ReplayFast.packedGroup 6 0x20bc3cd8a5d14da548c4e84619803212e4596868f05721a8c4129239091a1864a918767003212e4596868f05721a8c41292390c32548c46b4767ac0a27f22b9d4310a2215ca30cc8eb0a262a3a25cc4b900321a3c15c8b2d04fe48f4980897a8ae31a8c417879b2d49132696c82608973006434782b909721a8c412882f24721e6c264942f1659132600c8571099212e434782b90d46209491c8d5d21e21e1c09482dd176e04e458b8c788ae3132400c84b90d1e0ae4351882524723574878868f05721a8c412878702520b7400c85070a222f1409c8cb68993132400c85710ae7142c64945718a22132600c8cc118f232ac26484732aea27f225cc0190d1e0ae425c8c1d033615c453392968ae300645fe8511181512e600c850b1815128e96c8ee0893f06fca8744958a262072180c6a3104a200c3f88300892706fca77434386b635e2180c56725ce16f499442a984fe4d0a150caf1099e2bca0cbc02b0321063666584c519d1039675595331d49006600c97cb01c9006607280190d1e0a8415c86a3104a48e413f950f266e06fc0cb8301031a0aa45bd43359752132c5dd42a98d1e1a8c4118639291a0de4bb782a90b5210242b1867f0de2127c34786a3104a200c19a86210426055c8e882fb1fba321219ad36b12a1063634786a3104a48e499b882f0f362f94b02818d06850c060cb8aec83b331bc63941978d1e0a8415c86a3104a48e499b80cd01ca20bc3cd869f028e065ca1783010a662b7425482b903b10c06700952312c5065e0a3868f05420ae4351882524724cdc06680e500321a7c0cb853315ba0cd425481d98c322a120cbc68f05721a8c4128787032e12344cb8e0127e25f3a0cbc2b92a1e06fc34786a310561fec34f863b098e5edc25c958112c50396072814d01ca00640cb853305420ae40ec83010a261864476430185721a3c351882524720a9a154c63909be52341bc976f08fa3d04b2692b707fd076634786a3104a48e499b950f0072208c3bf827f055214cc2c3882f0f3608c4249851301a2128c8fa85710ae6076494a831b2aea0c04b9e80ab0c8a21246bb41d990720762249c68f0d46209491c9337105e1e6c99a8956854f2a4ca918a0081cb065c29980190d1e0a8415c86a3105e1e6c41586f70d3e051c07282a710de21c4577831b0cb23e8c18b80ab2a550a9e26f84950ecd03960cb819b028e124c299868f05420ae4351882f0f36208c3bf882b0dee209491c869f04fe543c99b942f055200e40668add054e0344251850523ea15c42b986190f9a261c54a885d14ea0c6caba80e50dca3e8c05592b08f9b1a3c351882524724cdc066882f0f3650bc9d6973525291bee34f8612854f1a7c0cb868f05420ae4351882524724cdc0668add092620bc3cd942f033625ac153449395da124c53f44958c76137c56e80dd01be47b4ab882d50c0a193c595864322ed124e0cb819b028e14cc15082b9092a186424985111505186634786a310461dfc13f82a9105e1e6c41586f7104a1db4920831b0caa196405586452a5653a2249c68f0d46209491c9337019a124c53c93ad18ed125634f868f0d46209491c9337019a0cd656e819b0f990a9e34786a3104a48e424992af2a4626e20cbc33511f20cd4aaf801905420ae4a87868f0d46209491c9337007206fc411877f04fe0aa4417879b10561bdc34f82d5032e1bec7d182a70686256c28988d101ca211418d89c92ae90d0e99a894c854f0a9cb8941978c7210a4a4683792722252c1a18ea707ea10240cb4335aabe0064150868f0572125430c848d066918660a386a310561bdc34f8231011243b44f3948d09ca0b548ba8f9d0c32167c9e4846b252255d447d8f0e8c3345d40448231028e41e4a3d826529ed125600c955f0d1e0a8415c86a3105e1e6c41292390d3e4cdca17848d092a1864272876785aa09ec887474b930a262230cc68f05721a8c41287870d3e52341bc876705aa09ec25691088a1f142c2888a7c892b1a3c81943439cda4cdc34385870b5212548ac867d0ac619c48fa9631016a0d0c86c836f035657443cf86df0a1e210a19ac6ed066a13ae519850b146d12562d491590ac612948fa4493a55e295a0ecc74b03b1033e2868bb080330a8415c80cf00325f2a143cb0d15f6132457f40198d1e1a8c41292390d3e006499b8cdf019a0a1c56e84932c0a2572249c68f0d46209491c9337105e1e6c99a894e850f488c62040cf85420a1c30c80cf029b2c242898900819f0ae429997930d1e1a8c4129239266e543c01c88230efe09fc154882f0f36200c3c385672de63aac24a9589038e2a348fa8515019e14242758493029a1b943b287bb26065674adb8ea48c33186459486190d1e0ae435188250f0e208c54e829b12622f0c5694a9d8d1e1a8c412880316ea29fe58489278a222be23e6c2f90f9a43c230cc69f050e1a3c15082b90d46209491c9337019a2b740a3849504fe066c299882f0f3620ac37b876d189a249ca178a7f0a0a128c8fa8c9105e64eb40ba8619153929fe34786a310461dfc154882f0f3620ac37b88a71952039418d86591f4627260558d76924f066c34782a105721a8c412878718ea249c9d690f1228252524b5c2f302de1f360ba929b0f99249e34782a105721a8c412878718ea4eb4a4a8335279e144453f4287850e23e414382a10572) (q (ReplayFast.packedGroup 6 0x1454464893b2a761afc99e8a7891cb238c518893f0db60ae434786a3104a48e434388cb11ca0bd431d8a491275238e49f82b90d1e1a8c412923911e609fc51896050d0e1444464893d2a761afcb8288e2907b20f42898b60982718146584c11aeae1dea604caef08e22be2603c2f1044a3ff2602cdf100963d5a5fbc6fb288124264f88507141d239647a88e52a462422521c1c92a1d28c600c86330aee2bb45f9884291c32384521960514612fce20d963497df0fbc2724bed8446195a314c0830c9a18a253aca7516812f5e36a817503361b725e1cc7d2d36311a5dfcc9f227a32825ddc577288218cc1f783f304f63aec4a84b9f8db629225c3cf0721551f9e0c387e69233145448c4afb8c722bea5bad1ed22352dc695f904496cf0454b2f422f8afa08ba5b0c8e50a22238a276c37709d92a26544850d14f12d4e1328820969b17cc4f74b4793fe17cc6644b4580924cfa4fac9e50a0e27d2205c40b1689256e302895a968b4dac9ea9580961b5ef46b647cd8f9a142428989f4940f258c50b8a07098227fa4c4c0f3023d25be08c811b1311257e4b789550982257a4c2c41b27f12416ae1898512092bee57d85a88fdf18643f74b058d9a157c1fa855c95fb18ac3168583083d2bee1a694088c531c6c3148026959332d42828511190d25c64b897a09087210c2898ac8950f299c32a48e791ce144c2848a86892f125c2264ad785ba2b5c8e24af38a2a2ec2473c8e50a0a239a56ec50b17ad2b6e2888bbe95af084c094940c94f7141453d4ad186ee009a567c08906e635e2566c57d259e09ac2e94ac98a0a25a2560c4c312a92af61f58560946f2b0455e8a3692b314142898958958345ec78b83bd22f92af61e483af1e312a8684484fc948f3b545239080953b0dcc31a84192e812a5609c8499083a1402546ca670a1655a45b54a858b063d7c4e44a7d97ba308417e8b8c94cf51bc6694a5d8456272230cca5d14ce332224ac4950c3129d65cb84d12e2d29b631a93731c11299e1b08365193129761b1836518f5293e23e863508a9293636b86b68fa71af43e94a498d7e1b52523c3b3210521de43b8ed4946f3c741d991809417170c31549d1a60e33ea4e4c4191c1126ce3218d1a935b0e7c1a697770bad26ae68a8d050a3633c24cad029229e0a8c86b407980f208f247bd5bf27d24fb447b49899da64ea24c3c0af2c4a573a4c2c3c50772448a4bfc023070d25b6100946092d709ac139960e92bb25747704875a7de21d22d7c5af0b6216cc8b345afa1a616bc86f494f929e3b942d78eea92cb007c1d2495da1a60ee486b495b958a170490b495384ca09c419b4951a1924ed4852494f8b623cc22e2c3a70b8a54324a5c0a1014e3dd243bc877210908ce84c8f85046642f2498c3c9077a4552495d10b22120ecc77a4925989e33b466884c318d117162e28352921f315cbeb8c5c921700b4015800e920b3be41d68efa91f73bb4794861b1e4123e679a8ef30c363cfa47bd3e927c523c68da91a90c3643f2477c9150f1e0eb43df4845908a23bc1e783c31e1123be78983c522b923464ca88d090f34efc43c93cd1e1923ae478914691a33c4c8b783b922c921d643a915890f34ee41d68f0890ef0f1484048759e1e0ecc8b04845a2de3c341e591568677547c19d484392ae142465d483d91ca145453c4839980e1314609481d903a23dc28288f4903b144c2848afc8f9b233c28288ca8c3324942848c028b7b24ac2898c0e897325946598509129d128695182df99fa568a072c137004d006600c80e517290b6e23e949881cb00641af80e505b6006415c82df0942405415c86a3105e1e6c41586f7104a1db416d81470a6600645a58a532482195432c831b062e1914055817b10f235da250c19b01124a5c17c8171019a037406f91ed202a1a8c412923916de14142508abd16e24be409c8b348943131424586f906b635940df94a3158d0d7e5b7851312250396072801917210c06550943281cb006415c80e5097220943f886192651039616f801905720c04072868d16c2144c48540e580320ae416d82df060218f411885670d464b9c8ea882510460d6c01e9239100626ac28984ad06ca0d7c25088ef107a4be448282852e860392180d01506010b7e00c8c3285b716f43e680190d3e0b6c5a9948d21da2e1a16dc5bd0f9a006415c86a7104a48e44878843091a0b6c16f850b10710b7e55d92ef16650b6e00c87cd0b7a243c15c8843091a27ac27381470d4e20943c3923905b6142c5608a4d039226b216dca47168a2aec59982df03aa0a0497c821505b602c440e4843921e051c353882f0f3620ac37b947b06f250fc5a6846d08f211dc5a3887710ea0c6c18b817b1aed20e656092ef167116f600c82b90b7a20e458f896d16ce52b44b348398b7a006415c8b1f16ce159ca568e1a903b036417f8b9e8b7b1f3400c82b90d3e16f458f896d2de226ca2dec6a7104a200c3f8890f163e159c70d85bd27011f3600c8b568c33293c4bf44b98d461a345248ff68033186400c868f05722cb4351827f247a209441792390f3612e43e6881d2c0a25ea40ed33512a51f3615c827f0d1e48f406686a3105e1e6c0cd8a0b275a376225cc019165a09fc15c868f0d46209491c84b914da54ec4e8476791d6034c54746198c32006425c8b2d0d1e0ae435188252472) (ReplayFast.packedGroup 6 0x5874ad8421b8322006431a82a90d7a1a7c2c3821b153a0be404489eb162a11f430a85ef2e4247bc94b817113da02ec38d95d9190d2c564f58c01083618d457a808905f2066ca2481e502e2401c0d8814504ea3ad257ac08528c92a760c8821b153a11f46324a9d8436064400c8b1515ea2a745bd4af58552064400c821b162a12fc0cd85610d9a35e42c381e1178617bc57a4bc3854208b4aa4802704e2321257ac69f03220b5413d8bc3098a2bd25e1c313179a441a5d5c0a31bcd2c560c882a919262eac34f858705aa2c54b46917497570aa4649808905f2086c0c880190c6a1af434f85870336137c5d58b15178617bc737940e99270644649827b0d3e0b548874c938322086c26f8c658b0e1a7c30a85ef04f60b548894c1d844646f25e1c63508a211549b6817496cb04d4908421b8bde086a4f5c21f2379086e1548bc3032227ac5b2821b0d4527ae1548bc301121a7c0c882d50032161c58a917513d6106c9b88c0107d2139258ac089046210a430a8c1d07565dac7ce930b1e1d27ae1548bc313d62c5424994a896cb1a3c5b2421b905e1e6c412923904360a1ca178b6497570464089929692c731448d5432d8bb60f8c2e941918bde0642150c13526fd0a6e222926683230aa40cc8190832f33d4919419185520a845d5819104da09e49b3419185520a845d59297019a0a6c34f85870322258ca38828683234a5c0448231062a051c0c886152ed60eac60e89bb032e319431e832d190f4d9c83c81af1d35319678788171f3930761f783f52791065e6a388171add06460cb9175210e454c7cf811102f606440158f12832f043c089909523163ecc79d817b032d2f0e643850b15e92eae14d8c6519261a7c5e18bab104a30749d84bab8b0e1fc49948aa71756133c5004bc38ace161c70d97d11785324e64c8b2c98cb0a6c1508c9318ca53826bcc0df2b61292e20d8a4a99e314bca2f4c658cfa3192649c29b0542538457fc63517e50a6e15482a1053609e49b3826d2aa50a6e15082a90b0e0a6c25f922108fa31342688af596125a8c549429b85522bfc35388252472505c57a829b14be535c9774aff8542161c7fb8af5165a2c24b448cf095eb0aa415086db0c6a487457a95d92aa52bd61368275259d0a8662781bf05422bd480a91d495eb196c32f92ca8543313c0df8ff70d4620943f8859323aa159c596882b0dee4b9464985871aba0aa417b8af51af20664150858706ce2bfc7aa8641200e27b40f24d798c6e0bdc0ce89ed04520792649cc4f037e259c6494cf5804a51ca649ccbd189e324c62785870552067417b89ed03ca06fc6ae8ff70d464b9467a8825165a1fc480385930c9a2bd26b0d2f92b5a580a643cc87164508b611695e69abb07846274cf196e631322c7c35b0b1d33b6178822527d63d5c4e4808704ce552a65ac2e1103908b6116954a855317bc1544ca988365ea2154c2a90299235e4fe851311ad3266b518ab485c3106c62f91af0cfa0b82649c1bf12cd26fe2fe89be99230a2464845bb8c8e16ea648d4d31d69321eb518aaa990b1614b044b618c664dd252ec58116c1160e2c18a5c9393160c4e4412ba4d204aa63ec3f32f752f860bf8be098ef0f2c96d4c7382ee3d6237dc6fb13d131be0e8950e928325044794c698a22334a627cc4f14fe31a4b78900498d35bc44f842a9ade226d446d82a91401250618e89412de2232262ec68f16dd2c0e13c93ea95eb2bd41b38b02989f0c745ad4c378cba204491c953a983b1a8cb518ff697ef0d9c1b18c4697db10d4054942a9787263c50f96a313452eae55381cd03a23e5a410c19910411bee64796f119790c7637d85751776359431d97b7063a2eac17c8aec97571a6c960804b183a0e0c12d834704d207f42ed4335866a13145d54bb19762144c48b4bbf85f2504a5ddc6fb17862eec18e8aed0d362efc6624bc396f62eee37d8bbb063a2bb434d955f177f18140cd91cc97770c7457682b9177524f663b893c97772a8caab86a7104a48e441586f71786144457c89f1177254c4541457babaa15ea37dd55f0df60ae4a8186a310561bdc5dd8a8681970bcc144813501ba03c48e780ca977714445df46fb95da066c2bb8d6d288218cc18e82b92a061bec35184bf104a20ac3b686f717ee0fac1f9890706ea0df4a3f95210d9a009c5f68aa315321954b1a8641212613dc109952902e11bee61b8aed1ada1a7c18e819b28822eec5f68c4f0df52eee6b694410c262eec8044c4f87de0fcca9093649243034c49042c1a53252e413582c0988303840934c37aabe0c74b2c8aec858352241604c1d8d360e0c1a38c1b84d609bc2ed4c1984ea176a5b0c28b2ea906e634d826b04de3fa40dc4abd88e2327a469c19d11a65302554c2cd25c52a26326921694f718cc35e940a920f0fbc55e431d863a30ca471c21f0cad0c7680488e30d0e29ec31d890715120064ae9831d119a320a18ec677013e3594b4e8e5b0a4e0c7439c4a89920e238c53d863b05f215dc6b6821f1ff9241e53d955f0d7e18ec343869f241e241c00c450f8a1e2a2253dca7f0d1e4cb4524ca830a222a4a518c505152524fe9bb9692927b29ec53c493b951e142c554490785aa15dca20896b1ada18cc72d95d9274d23960f78cce85531a3c15448e3920e28c415c88f30d1e09fc3518825247224fc36d88e311ca))) (q (ReplayFast.packedGroup 6 0x579405d84190b3202240a384290462161c33382e3237a4d9c0ee81db231647b4517833d13ee0ddcb7f826504d2051494894eb25aa176ca7c801905b6121c1d5860905aa348c78a95ff12964ef440b8f9885b71b0c1719367237a0be407295e503ba4a5c05d82650cce47b48c5837729d60224b7f826925aa176c4fb82db20ea184a171c6670d86039494b82f92bca02ec04486871a2a462c1bb96ff29d64e3c17192c48ccf199c68a80e5252e0be4af280bb0112462cb7f8145043a199e33a80e5252e0be4af280bb011246f49b3918b2dfe3dd40a24419883215dca25918b183a009a20cc37708310396471808905f218ec3549173279211441bb866702e653bc0ed918b026a0392333c6a927920ddc06e86668d532b446618ad11e522b446b2808905f218ec34380dd02e603040648137018e4b047aa97c323c2027c1bc859b0e5e1a0c7d086a910693596568819b01120be47d08d65021205cc04494ef2ca61e048c5813723353e860cd808905f2042c0b994ef231604dcbe18379090d35965688d650336022417c8f2901ba05cc09b80c12f86048c1bc84e49acb2b44661d4ef01120be42cf918b2bd25f0a568c19b0b32022417c8687004627dc1bb85792dfe35949488cc30e5e2b4436e4f159e2a205c7d04cc38d825334085852695a3182424394f329dd199e8c594ee8b3306642cc40e58f5a5bfc0724599a9de330c2cf93c9252218ec2cc94a104f21ce22ccd4ef252e0be4af280bb23162b44661859f29d652942cc86870cce523413c929705f2579405d93670dfa09b4b1f869d0d060b8cb7d466785f2579494b80bb27921bf43334ad1998615dca2582f9260e4a5caf280bb261e46f46b6822315a14c3e2cf841923154c1e35e863b0d0e0ca410f9366998706646615305abb22762980c79b284136e698080cd1b724be2980c08905f24a5c0b9818b2c0d3046a9181c918213b563438ed4a5b71afc8f952cb8846027a95fc43b07014abe0538d76a52b029cb5850318d0e16a43628682857f0afc8184a8193de2bdc0e48a809ca71854729520189ee107a81cc34108624ae4798d5b900f934a634590392961301e51e848c9677052c7cf4b3185de0a2479894f08ec71d8cb3c4b2793da077a557d201180d28f611592988ec71d8c593950b14791d8e50e8b27155d1d4600f806d0a4e007c036875104d21ce23a8c7630ea2007c03686bf0cee19bc35e8023004a34a49ef82172426575459d85db11de1e3c1d88b309a53007c036873896630ebc3988d2913751d8e00f806d25291d4600f806d252a149c36386c30d82008c3b892af04ea09bc39b878b0dfa2d043a88269066e0b6407f8b3105461d8a957c6770cde1af452894350bb60d3cb8f529584ca1ce2276c69f09da0c72933c2b90cb1487634b953ca4030dfc6b68cf6980f18e48f693412bcd1ad634b86b4980b18ec2bb8cdb044a35b46038c5b180947d62ba86030d2e54d413983a128f947462f481ef2d52548a8e6d41726bd30deb9e8c370ca9471634d857513ee5be41bf95352c920d628e0c5fd2e7946d615c950e8fe7074411b876f0ef21fcca9d865f26492e165c2831c8e2f072461e87172a6146ae1dc9188a3532bbc9778baea31707740ed8026a313242c0314be58ce219fc982495f97ca257a176d54905d945de0d8965a92c7014498e94b703b6258a8b3cf53226145260538068a28b016403a845f25612b7e21b83ad0e1e1e8c956833f1a960dac2d6975e94d7352c2ef836a9307260cb8a8adf039229aa8a0cc7d269943f6301969c95172a2ca6d8b0093a3064400c49ab935606444e88ce891ef0e8c47b4a4b8836292c33e8a6ca15717fcb4d50958c72519a849c2f10aee5f1c112944b1392421613a954aa1070c4c04f506d85ee40ce36d91f29fdb3fb41d0502d85721a8a3e7d0050f9e3752810c435094e0dc2802c457085620a27fec0730fd93fde0e987a9096e1194b8e94009fd300c403196b7014e41b27d9d1451ea73d4c81084b120350afe81682be9f47087c12f4f9d9b4609ea4bfc01b12fd3e5e9c7841e9eeb099c7ee4a4d8d3229327afc05300b23c2a7acd0d308ca436a7aac26d04ce097235ac6030d6908861108a5c9e770bec04f4cc393ee330c7944f3184d609c41724f29abd6009c0ee91fa9e270c3c1834f07a5b2113a775c6bf23813b9620d8ca497e718e42bb8bf29dab1af431988cc9da7106cb7a461fa7aa187a75ac35b1bfd3a9e3208ea71519194e2f386529d4f15dc7b04a0b8afa09ac5054ea58c72576a74dc9751be337c45944e0986ee0dfca8e4df181a6332a6ecca210c1a429a6b7c27b13c2185485348d98be62362160c30b05813446668850b1a21285e50b850b13fd34561319078983f11ac9ab4a858b0e2a9c2858c1f039a2a1260fc74b03a213aa542c1d713310dee68a850b19a902161bd808526e10e1e54282f70c6a106c0428a6d26e2114433e838723ee480220cc41929d52c86590850b160d3036606850b183d32660cd80891802531c27b81708a2f122c28b47e985ee06646bc46538fd2194a622cac51b7a114a3f4c7e918892c465908b11160d31fe651836719a92fde5fb95a883b331fc0ec4c93abc22862555caab0a162a4a643d5ab1645260e2c38982990b19349674c658d7a46225e1c2632c7d2c560cd8706953b1064b4a4387870e) (q (ReplayFast.packedGroup 6 0xc641188cbd0f721bb2042d4e10d7e25c417b83190462021434382cf070e1b64935872f0c6612340674387863208c44b895610f72238a167d4e1010a0b3cab0838717e634421c3c319010a0b3c38b8a16859f25c4a7086bf0d0e0bdc18c86d924d61cbc31985730e2e27a2042c0852b7a25c4647923f059e538418c82310f721aa438b8a10859f3394683408592e20bdca7086bf059e49ac18c82312ac21ee447180851a2225dca80408592e2538418c823105ee1afc167926b2ac21ee4042897129c20bdc35f926b2ac2205438d8afe810b02141c342cf859e143c2f989e88a1f0c64a70823112e21ee431a86670a1e17cc377ca150a1627f2333c5f30ad326f428589b88a1f0a0418c81d71b3230f2275cc3d26621dba167c31903ae53841188971059e55843dc863511c65e6c68842cf92e20b3c91f955e859f25c418c8231091a075c28782cf0ad24ca43fc877d09d652ecaa244eb8632075cac5959509d515a618c81d70cce2e242b4850b1a1a1a5c50a95230ef62d643fa875d0dee0d6c1b2858d0422082c32a865918b2158c02d81eb0c8211ac303832d080d15a6333831903ae25c40a38cc113fa548c608877b16b21fd43ae86f70b1a084432c856908ee2fb2167c31903ae0b3ca0b88110dde1dec3fa93290b261ce46668cc126a2423462147398a160d94686935118b1199e4b883190462123433346ef92e20c64118848d25de1662333cbc50a162f622ccd5170a162f72287c971063208c424681d725021fe43be86670632075c16792ef297a13ae599850b16710dee0e685f32b290c664b8831915560dec166819904f23c4a1bdc31912e2143c555859909d62d8c0c8837a8d532b745e046678db20bdc0cc833a89d71aa428783190db21a144b882f714461afc39792292eca199c91f893b0e9617cc2758281150a5612354c50f06323baca70450f8632143c39c8b5719061afc4b882f70d521b6499d8c8f240615cc4f485f30ddd1ce664186bf12e20bdc35486d92676323c901857329b24d3c06785dd197a0a04ac281d113d11aa6ab08739055a076441292390fd61aa406747eb990625c4b67873983222d5c647831d037e46d465e43198632557a0ecd5610d461a9c34681d9132e143465346fb82e6084ca4d46a9997a4bbc0df831d0df514f609c8faa86331aa4555897105f22944285853d18aa303418c8b6d1642252c5e38139151a1faa18cc6a90a7a29442858aab181a2964590831911c60a0462a8a59141a25c450b81d12b0a1ce4668453d94a21aa45558a0d14b2142c29e8ad92de2272a546d5e5019a062c9db4a518d520dec3548aab151a29446184a8d92e21b748ed958f29c129465558a5914a21bb4b7889bc94a31aa45558971141a33145288b2294b325c40728b6294a31a9c6cb9301105d14fe66f95bc8a7b14fc2a0853d280d14fea1f853f179528364b882b92ac20394ade82b912ef17cc50b4319aac231544b882f902721fac89995e5019a0bec0c583190f2a48e414e81d1142d252e17e8db891c72f1c2858bda8d531aa455548358d6244c240ac137093647223dcccf109191aa64b894e12abe0224a7780e5289233d441a802700a24dc4354863d05f227b457a84870756062c2358043037e1ee440a8a8d2a4a0b4458f95450be62f2c618481592e2051c40a82d11e2920d64b8955f01ca53bc67a81bf0f7206bc0d981ad03624d9c7ad82670d5251ac54687bd102b2c7caa2936117111ef634c92588f7325c4aaf80890c7a0be496089710f7a1ee40df8bdd186247fc64347bd81ca0be409c94ef101a33d493295488f73142c14f89712e2e321c6188db917911ce604489eb08364dc40df8c0106b6307a39bcb6f0a162e32249c4930b191bbeac58cbc819f033c56d8bb2819f142c06746c784de174a354c26f1d39199e52b850b14b111560f0827b214d10660e4881110320b8e3b692390f3608f4a9d829d062e0c6c142817b1bc2142c9fa42dba82e0b163ca88112b8904ae34b86b2812719dca25863b012627dc2d183790255097e96c8738825701b435f86bd084e5c7a049c63b012604ac11f859f048e0b6c22a412b81261b1c33d86770cde19e431d903106ee396c0958261240a4f7a095c2410e71024e33b944b0d8e1afc35e80e50c7604ac12f80930dde277c72d93de82571b1c35f86770cde1af4072863b0b3e04ac12e8e7108aa09a4909929114a21efc13296690f16099c3b885db0e6e16dc16c92b48257167c35f80e5085208c4162812b254e4a448f2809f0f1e59a43c588af141a09d41388341257220543b88d370f7904ae16280e51b361b1c09586670e7204549be83330d5104ae16280e51b3604ac00887388257190435f86bd0b3e18ec226921301ca366c33b86c70cf619bc36085db02560b8c39c811525b203f472382c70c12299c189973925c655a42678e6c85c719040728d9b04ed0b1636380e51b3618ec17182c5066e106433387390d5319ec33786bd0d824b644bb948d0c1200643278b971d01199e139801114a110666cd86bf0d7a167c226921324d236fc32087391c86392c6ef8e3f0f7238ec0088059067e0eb4b418e0f0f6656ca162c6bf0d7a167c22692131b3649a46df8275102a09c47218e4b1bbe4a7c71f8e0f0b6e02ac16242e39b360b6e948873881cb1a1c17c808901ca3a94072929705f2) (ReplayFast.packedGroup 6 0x11ea15bc05b068e056c7c2816720d605848248177010a14cc0a390d70156064c3a380470756199c1e783cd21ba43642a395f51b4e207c375802682b702140a38533056e43441ca8ee102b641ac4ce90d70d522e261d58dbd12b91aa605096650d521c1486d8747208126764ce904902c6056c83583951dc20adc86880851c22384c5c490d907d2503c2228482971302840a385332c42434c1de96650e0a1d1c0c9817b16db433c555c267217d26760ad906b072a3b8401580a1056e434403b8085028e14cc094970102e21d143a186cd0e061c34b32807d075610a424186678ac23a844ae415b872a0adc8688147010a056c824866702fe26742a6855321b64364bec872d24e659cc27384f123c243524cecee10142014c03790d7133a43745558a1508b2115c86990d507b22b12555d0d71dc2028438586ff25be599486a83ab158a257250ac17f0fd926760bf802b079e2c44b328429085e1bfc86a81432ce610e62739396872b267421c90d7010a0adc8688395022243640a385332e9a434c1da84590f271bbc0bc93bb096a03a43a04439856e434408883ed01ee0424555439581460b7e0cd906a856f0adc05080a3133a3b8215bc085056e436416f9011022200dc1ad81470a663b8470c90d70aa641ac9dd87450e861c0c38696650eaa01f49ae90dd08521e4a16fc2b701f6436215bc39520220adc16f8353a092021429983c92cca1c143a3970101ea41aa15bc395202202e40a3815b02c641ac15b90d3075e0d4c214843121aa03dc77092d321b613dc0a28423045653e46f54353806e2c4416fc0f71dc10ade0ad906b072a404405c8037028e02142998e111c2610e4214807d0e221d1c0c9817d02f6436c867929b056e0af418880df2afa0d4c9ca82de8873056c8358037028e0214299843900fa1c2c388879d0e8e064c04e817d02f6436c867938d04da09d486a93592ee910e621b843121ae285486a4395806e051c0428533072a12d425990d321b610e40ad906b27761d0c386807d085210c49c690d4887300dc0a3904902fe02dc21c842900fa1c2c0a19791025d10e682480b702fe00dc0a3843900fa1c2c0a1812f09ce485427790d4872b00dc0a38b6d0f5e1c441ca8dd100fa434c86b84290862435490a84e7142a41240bf8d52942b051c9c6815b21b641ac9698a1509052db60a380850a66482c3a39675277641240ad906a872b0cfc1d7839508ce2dae86f8b6384d242fa588d6650142382a143c28716212d5e05c972696733b840339665284a41a46cd8f84964710bc7c240e98f52074c1ca801501d12c7e05590b90852110486a845708f61f143819677163d1aa6055802b2cca1c04382870d0e8e01f496f970108521aa2590c0ab0f8a1c0cb3296771f0a2c7e84c8b1d9b3642fa580c8dd2eba435257ad0dd071a3b84956870300c601a40049425101209a42d74addaf925e0256dc429086e42e47c24ad99ede3b8256bcee1088e3e1421d90d513960efc86e845f068a2b5c6c9839c95af3b84050802b0852013c3d5870d00fa051c0a58fc120912b46a1a864f21bd207e05f80bd068e384470992088dd71c44053805300e210a484c91872cba207c7c290df088e49343758a9e95575c440924a8dad6e1c243e4900514a12a16745844e94b314dc29490da94a32b1486a4a2382223b8250bd6b708560d049d78700942b0f847704a0dada6135a4f4c3bd1395279e1de84b51397104cb3249bd896a314a4d3d62121a52676084906a933309bc85e4997865242fa4bbc65121bd24ee080901091c7117413490de902b10dca15480b808203823f5c17b02f2433c15b90108f0b12d4405474b88ae435239cc0b70ddd1cde25a86ef81ee4042376c14b09ce1b668d090488d534124b3790d48ccf03d480845998e0659922b9d31502f215a608290108a1f05f4ba590da89a73fdc07d9010898f1164054847b0f8a4ab4381978286f736446c786d486330bf43c28ad6810b0214a7042e38f063a8c24e4085810a131c5b5408599260214aaf841b0c6a0dec2ee842906320b8c6188c8703924bbc20c877b0caa1c543209647046d0b8eaaf8971063208c43dc82e286f7324c2638b6b0632557c04282311dca0dec22a85f316c5131e18c89712abe08c43dc861706322dac6498c870e2e0b8e5ee850b17910b3ea71944e83b3072441282e3105d033e1798289027244cc90882fb0426549a042c2cf010a0c6411889e90bfa033c0c88b57191e2eec0df950f1979033e167831913d202142fe869f046225c460381d9019e209491c953119790dee18c8231150a2a9c2858a8a859f324c167837b01090b3e04284d3055a53841678971063208c43dc869f291a321c26386a7104a48e4649953103921662269d4e1059e143c3658ca9010a0644167831916c652342b48b2d1712134ca5481c90ddd15a6167948d12e2538418c82310f72021434f8c87098e1cdca548573039215a22b9c0850d3e0b3ca4684c7190e25c417b83190d1e06644d3450f810a06444b894e10d7e0bdc8f98b62859f324c167808516c60c64b7881cd25ca279a1bdcb632de2321a167d4e11d4e02142fe86551026209c35397b9243102160428b21010a32f44b882f729c21afc9358639247e0b3c0428319165a143c285899d06f62c72287cb0106f626621c3d35b289d0b3e04294e112e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e4020806d07c2435c22b80ab2b490e3612b90d1010a14cc2a6810921ae1f3c770437380624aa21a9c13106a63e141b98b5720210dce324813106a63e14921863d010a03ec86c825721a20ebc1c684b518a611f486b844d07fe2b7482481090176505473243538c9203ec86c825721a20ebc04284c721ae11f41b98649010a131c86b847d04ae01dc07d90d921a20ebc07b83531dc2435422980a108be18d473c85ad15a1192607d90d904ae43441d7813121723e1432490d50862199c80880f71dc2385cb3286ff0f3a03d49e386ed20d5199e32490d508be04c485c8f8504ae434421880fb21b20ebc25a8ded082a1ebc273920b2cea1b62324c13121723e1426390d7071a03ec86c80850a660d4c80884b50c923d642a6906b0cce5a9c8244667af4a5c021a9c0fb21b2095c86883af026203dc77096650dfe1ea4b1490db2c360d4a324c13101f6436412b90d1075e021429984b51bda1ebc90587cb2cea13648248941017650e2263c0fb21b2095c86883af02620214299845915b602940ad847b1dc21f1407b92ad2c4e40421b9c9bd2021095e12b90d7098e434c07d90d90f023b841de80fb04ae435c3c08ee102625aec7c284c721a6013c86c96650dfe074c07080b90176404482484b52ce9095e26390d301f643640988459076a095c3e287c10e06192486a83731f0a599477080f70212404483584b502f203a21b9c4412171095e26390d306e603ec86c83b508b211ac0278131010a14cc3778ee10152095c333847b1f0a435421496652bea0e2438284050e8e1f2c2cf894109b212c425a90db2022480407a90492e0241aa377c4c721a603ec86c80f7021240446be906a86e703ec86c83b508b204c41a490d50c921f143338ee12e2204241b9906b1d3e2c8c6a74667810a14cc0548257164611ea324c0fb21b20ed409880850a664ab43819623096a1cdc8088ee101ea59948358b1f1f09134e20f939908523e14052847a898f131cb1090d6898f0d1c5b190df0ca236b486e444b81f643641e696650e121f2405080850a6611ec47190be86b35c44770425782625aec86b90b901f64364042853301520f341ca414b8882435422b83ab07b63b8405497610729044690490dc81f703ec12b81670222434402783471a7257d431c8c44822302140888ee104ae3e1401580a100de014c1ac90d70aa6151483590db02fa112c86a8461068210c40a59049098e07dc38f44c7a1aa04c420784e72341052e0a59038889703ec0b38ac486b3059c07d81111dc2056c22b8a5084af02140988e111c26490c85c863d04ae435ca078253217d095e2358085026242e492180fb04ae192415bc4df1589095e12b8131008e03ec1a383d72e4a47a440f835884af04c458e40fb810a04c40888ee10a66384c869816701f6435c4ae84590152056c86882b70852131c23d85ad0f8a1c0c57a96652cee3e1484c92430896167c12b94970c210ade0ad90d1015204c404285331d3e57d47c283492cca4354384842f2f0d03ee0b390d3010a04c408885530a8a41ac86d82b721a203ec2709011096e2b5cbd142b7810a154c835854521b6044477080a721a60ecc018806309a61bfa0b3c4df0109056e09880850a662b6cb5b9333105104c60428533028e056c7c2816702c241ac8248177056e434433390d70156064c3a287032d6e3b84098811121b104c6042815b1f0a04c415b90d10cce435c0b3906b02c241240bb8533028e02ac0c987450e065adc77087490f924ab43a083c10dde1ce486987372f011ce639c921508f610ac86a46ef856e434433390d702b63e140b3906b02c241240bb80850a66051c05581930e8a1c0cb5b8ee10e8649cc27396730ddd1ce622e845721be435413a826f295e433c85e86171be504c615b90d10cce435c0ad8f8502ce41ac0b0904902ee021429981470156064c3a487c90e8649cc3a084290e724364ba983c11a9e11ec869845d21be09d413790cf217a37cc16c86170262139c9094739856e434433390d702b63e140b3906b02c241240bb80850a66051c05581930e8a1c0cb5b8a228ccf0adc868815b1f0a059c8358161209205dc0b58085028e14cc7088e130cce3b8401880a703261d14381806307560f2486c84830892503a333c15b1f0a0584824816b028e021408890d90cce0f8407b9011090602dc2998e111c2610fc22490d50a96436c27884b308c247aa333c11121b20adc868815b1f0a0584824816b010a384470990d3075e199c21f847d089243542a590db09fe12c46244667856e434419f811121b201640ad8f8502c24124038816b008e02147088e13011e42fc6a4824f2612152c84c90bd21b600f40d396290f561ce437142b782b63e140b3906b02c241240bb816b008e051c04282b72c42199c375c7811dc1199e86985331c22384c05381930e8a1c0c33390992cee0ef485f90d91a92503a333cfbb217d0ade0ad8f8502ce41ac0b0904902ee051c042853321ae02ac0c987450e921c0c3e482b70cce3b844ae9677072a42645a290be8ccf435c15b90d308b2056c7c2816720d6021429981470156044486c83b50f250ade15b974d1dc10ade0ad8f8502ce41ac0b0904902ee0214299814721ae02ac0c987490f921d14381816b1c26016c15b91492cee42646979497072a2d14a1283d91c3d0e5621484410e96) (ReplayFast.packedGroup 6 0x16419f97811a960dac36f8691038e177c141927e8ad302e47e480af0ad120566e8870f0e4a02940198815002a03624decdd10e1e1c9405284ab1aea005440a499d81723f240199665162210a490a92011053139c0c09048903f0f5c562480b8876112c717906a8f9f02e47e481550a761aa23e0c06f01723f2405781872515060605c8fc9029e02c437f8143030204ba3c9c0b91f9241240a78ee10142434470c92cd21ae43643a5c553090906060c08b6c8ddf5cfc924443381723f248088179086610a46e793f50e1614cc3ce8503278e47748694433a0221bbc392843302f202e47e480af02aa062c38890d1086235d49fa90d90a660fdc2404711a02202e4b10812121a65854b0046ef81723f240aa80a30e1e1d146e793bb085210c429990d107da1202219c0b91f924cac396870d0866373a376c429087610fc37690d11f0a1c44386806f01461d1c3a590492ec61bba3a5c0b91f9202c4b80850318e51bbe37784f71ae11cde99590108ddf434c02c90db1eb205f498a444b88963b841fb84828897112c86980b91f92016c05386ef0dfe1c143a38737028e05547c2808d2c225aec048801f09ee4d7421090db1fee4044739929b0e93089439cc2f129f11cde24285330a8a064c0be90da8ddf029c05c8fc9005a018c1d584828897434c0c580b91f924124058814902ee112c770802d014e1bbc3a287430e0649cc031812f0a4a4d72377c18b21a6112c77080a701723f2482481770292064c29984810756140caf7444ba09202e41fb96150902436c2258f85007e448404645cd81723f240a480b121b217346ba8ee10c924342376c0b91f9210a421f86d99b9e3e12333c0b91f921cec39390bf04c6099caae4649869201141f693fe8b9b02e47e481771b66435c05392cd21a258848f090d309ce0ef4af7452589ce4782263d76321a51136299844d20d6154c263818916d9131e86c806f098e028477090bf04d2098c29290d106925d1c21d960f2f99131e258846500b24ac4a8492ad09ce58a48f090d0889b01bc232805901723f240be80a302aa35da225c0b91f9201bc23280590a66060c0a7839f21b2154c83580a31aed0e7e05c8fc90162119425891eb09ce4784868838dac5255346ba435389fa0ea4a8686730ba50ade25884b70ad2436205ec0bd068e0e8412bd0d702230f6407dd0dd0ca22daa05ec0bd21a214cc86b81110a92436c22d80fb0263045c77040fbad6e049438490d50f922b14b26882907c610a486e80fb295d044686880b91f9212b486b906b015602f405c8fc921a200ec299811121b605f40988ee107ca2b1486a842b27ea3e1408290112a86051c79641318a6604c20add4b71281044605e90d10a66435c0889011020a3b84098c125056e4352092d6b726664012088d0d720d602ac05c8fc921a200ec02a81792a86051c0aa81491f0a412482190d5017e0f147968ee0817f01d422b842b23e102f605c8fc921a200ec86b90d909560f0405e9011015e0444835855b02f249740a480bf2091044605c80bd0246066c08890d121ae43641e080b91f9212ac56290d508562a146174111a1a2435c86c83c101723f24255803b0a660f9c86e86bb0572136c3eb87a1168e161c81040fb8ca2193486f40bd817a03f407ad0d121ae02e42998ee12d6e2a3438484070f92401486a834f2c9a170486f845d2a0e20a485f842904c609ecb568420817b434486b90d9078202e47e484ab0076156c05e85610d9a05bc05fc53109ce13dc9ce90d4817b156c83590d121ae43641e080b91f9212ac09380bd125e0f9c86e86bb0572255205ec0b91f9205540a48f85209200fc046961b150902e6098825721a202f480880b9017e435c56d80f71dc2112c22640bf817e02f480880b904ae434407d90d901ee3b841e484c6817f0d4c86980bf074204c461540bf8e021e841a990d304ae434407d8131010a0eac1f0847d07be3b8485c90dd0d7600c47c280bf067a0d3c1cf90d5086232741b540bf86a6434c1ef90dd01f6021435d847d07c202f480880b904ae43440988e111c2602fc34086750cfe48cc84c90690b4e25042c48a1c817f0d4c8698131010a11f485c8f850e0a1d1c05e90110a6603d48359701209239cc94d83a90d365bf205ec35321a6095c86880fb21b204c404285331c22384c0928023017a02fc05d904902220e34770803102b6435c2e68b390dfe1c140e987472fb20e8486d847d0a9a42e483597011f0917361ef920882b70e34770812506a6434c12b90d11c22384c0ad845d0b9a437a1c6c12506a6434c7088e13071a435c32483e721ba17344bb464986a637a4869438d824a008c1a991df21a5044605f80bd00460d4c869825721a203ec86c8e111c260eac1e38110824b095c86880fb21b204941d583c915b104960718131071a04944058ee0824b03ec02d8124871b095c8688131010a0e3486d854d21ae2b6c0848ee108965cb47c2438d871a412407d90d92fb2482c38284c702123b82263c1312cca1136b938f84871b015407d90d9071a436c2598187089a04c4727978502123b8416b84e701c202142998047009a3e1484c806f2cca028437f95090ec211a4959899921bd11361c680fb01c60d4c86980850ab604940208b36871b038c02a835321a6095c86880fb026250548d090d509ce01d41c6906b024a)) (q (ReplayFast.packedGroup 6 0x2e47e4853708b602ac83580fd202212cc28487e682233b840548110830303bc7c284091c22384c21f818121b607cc0a38e75011a02447708111003e029c21090bf20d618dc194825323de06820f9c0b91c2603bc7c2843f21b23f240f9808d01225aeca5b801b003e43444a0813d084212ac4aa82f10c6e525c24241f383e6384c70880ef1f0a060486d843f21b210240ae8c5120d608cc21083531dc2029c0884353807e296c0138b63200d08ce29c80b91f920cf41a4834f21a2434c25583af09624ce20f9ce131c2203bc7c2818121b610fc86c80b91f9258449cc9215083e057486890d3067a41ac25583af25f9060621f84f724024954b08801f02ca023c31b854b0a5903be86c80b91f9201dc01980ef20d6028c0aa8233008a436c0c0904909ee478486884ab03ce4044aa1853311b9079e27b86ef2c350606077906b01723f240aa804521b202c40bb86670e4a35d42e690d10e864784939912881df436405c8fc907323b8405080ef21a60ef4b3281e72092053c9668181008a149486841e7873210240f390db09ee47941a940ef88120e640f390db1dc202e40f9904901de01140a3961b024507ce1a780b91f92053c0f9899c87330e641a791df07325d3403b90d901723f2486b8045029e412407e9011158a115c86d938d2e8a13dc527852888af029422d84b30f810e661cc90d10c920d4a1ccd0d321b20e6407e901101723f242038353089b47dc86d4399a1b20eac1a9864907f2434486e8399082703f48084399a1a60cfc05c8fc909560164019806f015e12d420993a1073202742d795cf130e367c137872d0e6a0a0c85e87a10fbe069c89d85e109ad104e25580330f561ebc3d087cb06d2143426a4407ac564834b14435381723f240ac8044846710240f380b91f924364051817d02aa14e402281930c921d1486892ad2c52131a0f3cee1014204420c4d0d901723f2421f9723158a0f541ef83e121a243746ff84ab217e2d1484c8edd0b1227e2088d0d921aa02e47e48ee1005a062486b83cd0a6e116c03186ff0e121ea43db87c908f610a408890d12c52434ca578a8d2c9a185c20385ad0b82546c86f4111a1b2062486b85371dc20f3422d80b91f9200b403187090f9211ec21486ff03a658ac80887050f96014c9cb84e71a5a412406081110702511c562963d21a60c7425884d882233b8486c90d7079a02e47e4802d00c61bfc3f1853708b6044486984b10a3d062686c8ee10312121405c8fc9005a38447098429087e10ec21e8f8521a20f24588814702aa41ac4cb81a0831311ac86c80b91f923b840168533031210a423e843f08763e1486883c90956018c58887010e0a0554a8387a10f962fac1b884db0bde2f2a0c4c5330a32436405c8fc91dc200b40f380610dfe1c143d481d30fc61f2cb159011031243441e484ab2c52136c86994af242a0d3ca86964d21ba15f4156929b0c9a0d4a0c4c53321b23b848f084e70a3202e47e4802d1aae500c86e83d521a63d6425892d70a42437c0c4859a83cf3b840f38d572806509483483d5168a434c2268f8483cf14cc86c80b91f9200b486883c90956018c37f87050f521f2cb1484db21a60d3ca8685fd21b902b62098062808b42fc1198569171208cc7708569008a014405c8fc903ce02c4824800b015a435c052803316225994214842f0e0643541a495d5240206bc86d90bd08b6099c86781892ed108ce2b4804521ae2d3c07d404580ee08cc86b80a501723f24019807b0e1e4ab426990dd0ad2115c02281e7015e404400a806d01fa0eac1f883db20d6436486985431cbe11641cb817b0b5e166e13a90ce89a7115c72d856888af1f3c77085691712205a0f3c56921ae02e47e4803309a6436422b83490d521c4c7708b11102e10a4118859b0f9e01440f383830b3e10122cdc0b91f9200cc86b856909a6436422b86a90e263b8440b8231162210a4a5787cf03ce166c85f88158c6657623e7c077046742fc13182328e2715a4ba690d708ae15a41a48713085201141c183f301f51c4e86b90d308b215a426990d908ae1aa405280b91f9200cc03e870f0e264ab439287c901b211ec260839b18a60fcc86e8b630b5d1aa61da81f321a5115e26990d90ad2435c05280b91f9200cc86a842f00fa1c3c39280d90d523b8422b83ab2e21115e2b480b91f9200cc86b90d921aa10bc3548ee1014a01f438987c908ae11ec2608e972e9a434a354c3cd1621134e2b490d701723f2401988151dc2134c86a842f17122c42269c8151dc215a486b80a501723f240198077103e434c4ae91ab16221bfc38081d30286496c06c86a920d611cc26990db280224ea269c0b9014a01dc40f90d323561c243e484590692152426988dd10511aa686b80b91f9215a43e786a921b614cc46e85052c3e412240ac56921ae02e47e4804507e2045c8358105202220548698459125a43541a4883702f250649fa4837a1ae14cc29d90db11ba4124239805501723f240198836925b05e4217854127e920567508569a1ae02e47e4803321a238646e88ee10e1e1c9440a83c121b215a425680d8902b435c8688dd10e161e7438787251c323b8421b80b91f9200cc03b89bd21b22054252856901ae287486983e5017a2b1462990d5089e045c6ea8c35125a146c0b68b0121b528766e8870f0f464ab4385843700de) (q (ReplayFast.packedGroup 6 0x3e14052906b01723f240aa804501de434401d8091089610a43768ee126ba2c42088c0a520d6060c86d817d022210fc86b81830302051c088843f21ae0294835818321b614ec22d814321a602ac214809102622b1423d83e516423b820c1c14321a60294835809101723f24562904307560f948248ee12f2257ba0c0c0a520d602ac86d81810a76064a0a1c0a520d6044421f90d701723f240a1904900e205dc0a4845900b202ac2a08d768287410c088843f21ae03bc86883ad08b2029483580ab0852436c0c0817d0a76064c23d81470f8a2c8495681431dc104460c1811121ae0294835809101723f24098818921a64854562938d09ce0f9482495ef1dc106260c180a5012202e470881891dc239d452d82f90432151c7a68c6509ee108a10cc1891dc2296c73a8183014a02e446e8f4c8313044486b80a520d6150408890d708b201640c180a520d602e47e48189208641220c4c07102ee05249574183814a41ac08890d7015602e47e490db02fa14eca0e818181de434404887450e065adc77081812f12434a0c0c0ef21a21d1438196b71dc24ab486d8143856e5e02098c0ef21a20eac1d68ac521a50446052906b01225df422540a5812202947c28111087e1d2a088c09121ae044409890d3158a0f8c080901101de434477096b70e06435c77080a900a6050c8678185217e238c13197692179050e86e90d704ea25da098c09112761164048813101de43440888ee12d6e1bfc0e987030152014ca0090db0a922374824807102fe4ac2098c0b91f9202bc49d4111822e0242052c0ef0122045c05283ab158a4d72052c0b9012203bc7e480a52092053c08b8ee121a200ec58884290f250296037809101723f240809011015e1b8486d8187014a04448698f59096e4a2c050813082235df404840a58122040480886e121b6061c05c8fc9015e015403780ef21a200ec86b8045014a051c088845b21a62b141d583e507c6491c59c4111875a116407ad401096e1cd43d98dec81df024405c8fc901de3e1440f90d301ea435c02280a502aa053c8359049022e3b844ae91890dfe04048088ff70dc2436a07ac091103e0fa440540ef869211040258389012249341f78441263a57ac3ab80b91f9203bc770802d07560fa486b80a900c61bfc025808d06924e642108c51026e0e62077c04b01220fc4036409181de3e1407a803f02220244868844107b6492a048c189028e04441a780f50302412404890db030602e47e480b101de3e1486c8d750e42074c0a1962b025e4044273841f087e435c92e8232831304440778f8501ea00fc04890db0302412486c80b91f92023421f844121ae43441e085370956062426a84db09661a7c05e901112be03f40a4906a831302e47e480b10fae1f5492d81d31aea58ac0a4833c822303bc7c280f5007e024486d90d901723f2486984b102220234214843f0882435c86897812d7e5862088c09121b6436486984b11eb203d405c8fc90302412405880ef1f0a051c1c690d10882192486b8537087247aa07ac09121b6060482480ef1f0a43642048ee10222435c85f843f03122d1486983bd01ea051cb60839e81eb12c405c8fc92d76250486884ab141a58a2048c0b91f9203bc7c290d9012210a421f844121ae434410c8ee12d6e1c043d0961921a603d42974219812203bc7c2844121a210fc86b842921b202e47e4821921a658643cf87a30f521f14b138d4f067b4044119c0fd20d5086604880ef1f0a0864043808901723f2486c844121a212ac01d843f21ae0f04221842903024124058823321320cf46ba892f0e520f9c3d390dd0b120dc219ec38501723f240a4906b2132436486884ab21ba16ac5bb858905723322119c09101de3e1410c80891639086605c80ef1f0a024422090d11f92060482480b1085210fc86b82190116051c22b906b08863844709833d27f9086605c8fc921b212ac01d83c1007e012477090992d6e1c043d0925b06e23404a11409181723f240c09049016203bc7c290d906a6434410c8091011e296c0a3801f1dc235d4966841f0e42025c2738dda843302e47e4835321a200ec0c09049016201c40778f85046208cc00f803f0092108477090990c2e014c10f90bd034e08643b287030dca5adc19f90d70312434a119c35321a202e47e48181209202c40778f8521b202340a38d750e42050c22b906b0732108c273812f012e05fc391823288af02e47e490d9030241240588d750e4a199a1ccc6370c2e0be40a387db209202e47088f4d18ca153c10f90bd1be6433c13a946915f90d4e0c080ef1f0a02e4708931d2a823a7c17c8f4d18ca0cf62a7852e865315342424233a02207ce07e8ee08303060482190da8303060486b80ef1f0a436420480b91f9214dc08881f306520574835817d046602ac0c98745251a58ac80880c1067a4344220835308410cf6055853702fa064c3a287250e8202e47e48d750016003440d432983e603bc7c284090302435c088803f21b214dc28c80b91f9239d422090d1095625342ad85590dae03f44aa88cb202217f420390dd070a434a0f9c0ef1f0a10240c090d7022200fc86c853708b602e47e481471cea10a422090d1007612ac1e081f308f61f14956928d0f461f64b14962b06d20dc426d90d320220cf41548e7323065474b7e41f38302435c86c84090222) (ReplayFast.packedGroup 6 0x121c29982191f0a02340538ee1217e00fc6a4940f04a604c2046c4870066023480881050301086621893f4830314cc05c8fc9014a434401d809121aa002c230817d0a3201d47708053255e4ac40a387032912018c27d935d09320e82046c033090e154429980b91f920294868803b01224354005846102fa01d470880af2a86060494581471f0a12dc86983a10046007c09e808d2e76022a0a1d35d020a0adc39b413182ca4ada019d0d9014a434404890d501723f240058219209208cc03a846102fa04c47708033057a050c27394892492314c1e390dd05e6062ca1381748467024486a8075014a4344005846102fa04c477080b91f9212ac1a083ab07c24bf486941438122435403a80a521a2002c230817d21b204c477080b91f9212ac29c82330faa0cf41d5814309a90cf686c80b91f92024486a800b014a434410c904908c20d0401982bd1c5a1f941c98523081d0af628c80911c22384c258929b21a60e841d38351254613ec61642338122435403a80a521a2002c230817d02623b841a0879d0fc6103c71684290286120a10cc0b1029213c46ba8189a7ee587a0c1c2b70015050e1f083f721a612c486c40a580160294808818301723f2405781430756024486a846102fa01d494580a706b1060e25b89a6814b050c1d580a501224354005846102fa01d470887811dc2014c05381832092062486e823321b2588410c90d309ce0d14a449249255e4514299851b255a0e742d686130d5a5d9423f423380a6024486a800b08c205f403a8539255d0866b1090d3012243540a187811dc2029c02983ab014a002c230817d00ea4abc98a853307264f1c214847e83130efc4d341839dc2029c05c8fc900a6024486a800b08c205f403a84f12c3e1cf454f4143828643640c1818903e3041477041898122435400580b91f92014c01680a700c6019437f4183801602e47e4901103063b8401680a700c61bfc7fb89a68307050c86c83e90316024486a84331f0a111c3888c5282870294005817d01723f2429c86eb024300b405ed2a925a24fea052c0b91f92051c0aa96bb1f09002e04890d50016118c5b540338172062c090400b96d62aac867817b0122435403a80b91f92002c86880bd1f0a00cc0518045014a1bac059c0530311029600590d1014a43641d581431dc20ef40594143817a3e1402280b91f92028c00590d11556433c0bd80a521b2024486a80752c42434c02c83bb262a437438692910f9e3a1205ec00b21a2029486d8e111c26050c1d580bd21ae34f4b5d84470305050e55590cf02f6024486a807501723f240a18ee100a600b40538189a48e4aa20a1c00b21a22aac86780a521b2436c7088e132e9a434c02c814321ae34f4b5d844707da060e17c8da30a9612020a1c17b0122435403a80ab0a865a0c6bb87c90027051c1ca8e9e80172aac867817b014a436404890d500ea02e47e484ab02623b8400980550016016480890d303023e140a181830856435c1f0888e8307024486a834101723f2401d83690f3e1e943ce846f081e0364273814702925224824418188623782009c09121aa01d405290d91556433c0bd81311dc202e47e4801302863e1405184312d8e4c520a1c3ab25b1004e04890d500ea029486c8aab219e05ec0988ee101723f24255835b002602ac05190d71f0a42fc01f94271a9243740a1879f0f52463c86983e1167a42642d597188287024486a834101723f24255803b22760da42c48429168a4262009c09121aa01d40bd81311dc20d0405c8fc9095600ec95893150e4a1e8c95e8369085210c47c2803f1cea296c0a382311aea42fc00993092b9a42f2098c0530792029c923837281f702c482440bda1b20eac1e083b521a202ce6de90d2814b436c05280bd016603ec02280b512b903ee86d80bd03e102d696c8f848167436c05e80b91f9203ec0988ee1005a029c03187010e1a02cc2a284810852111c36c40b381723f2486d81311dc200b405380630dfe024486a80a521a6117c02c8075016640440bc87ec8167436c07d80451f0a012c05e8c53014a434c04890d508be0d1405c8fc902623b8401680a700c61bfc3d483970d22016425f80751c22384c0a181770fd605ec82490cf01824a6c13a82bd21be0d342da802703461b7c05980b50cc612ea0a1c09121aa117c02c80750fd904c607d80bd2e21011605c8fc902aa0112088c0a3014e128c7c240fb81f602f4088848681f7024486a80a521a6117c1a280bd21a2044407d870100b2062c03a90d71fd202ac2b98ee08223434404890d5014a434c22f80b91f9214cc2a290d7015610ac092847b1dc21f0c3e3870d0e8e373c7c28f2d028e04149dd901081f70e4c04890d501de435c24084291c62103a077c3932eb902f607780bd01723f2407790d100760eac04890d5014a434c1a2845f0a66151486b80ab0856049423d8ee10f8a0fec95687a314d64372077c3ab0122435405290d3068a117c02c80b91f920fa41f883ef21ae3b8486e80ab005a018c57a86ff0f520e5c2d78275219e05ecbb48998817b024486a80a521a6117c02c807521a202f41fb83f51dc2437405387550dfe143c3f640bda1a2024486a90d7017a0fec77096b70dfe1e74bae40bd81f6435a052c0a5017a14ba052c5452645024605c8fc90122029483581111f0a0554022977d0222)))) (q (q (ReplayFast.packedGroup 6 0x24486a83410076002c835807500661b8c39680128067024486a8341086202e47e484ab007601141b780af001641ac0e380db00661c82022c0b91f92002c835879f0067074c009d62b08990006005906b000203f4005906b0002434c7708013077a040486c401381723f2401680450066051c009809121aa434c1a28059001641ac03a8e111c26272cb1192f71f0a1ecc92d815d0e12412403380b10dc6035c85f81c11c5642640248d48808b0114005906b000203f44ae4045801641ac86b8001008a02a40f940458122435400990d32c461ecc384800b20d6000405c8fc92b2e07ca019c0130002434c005906b0122435405c8fc90066435c07e8ee112ba00b405480ac8067004c005906b0002024486a90d3068a02e47e480fd1dc2040401690d913d20ef47c2962325ee5aec3d787a121a21f2cb0c84ab0852056c26b4013a1a600cc86c84b121b614bc869803321b212c486d8013001641ac000809121aa117c299854d21ae0ed40f9809121aa02e47e4802d0152049403190d10e121f2423d8429085e3a7c7c24033801641ac08080008027002c83580010202434c86c84b121b614bc00582de8003434c005906b2022004c00084b5022e4362000c0130002404404890d521a60194b11803321b6002c83580b91f92045c86c8407077601148684033a1a6024486a834508be40440008065073a00cc39683930822185c04085ad0c9d0206869809121aa0d1422f901100020194019872d072610449e38733081a588c1d5801326b22cf484c808109de4122040c0590122435403a80b91f9202bc1a280390dc6002c8358393278e139c13690cf030a023404081a11bea152486b83b521b1020605c8fc90072496c386800b20d6051c0ae80d71f0a0714040408d862a0c1416b8199028100ce04890d521a6404400080652c460eac1a2845f002602e47e480af00b201d4b5c90cf167a426401c803308221eec37281a704da42f2019c275012200ca032c0b91f92024486a834508be1eac3d7839324161044b5c90cf04ea00ce136935880274044869809121aa02e47e48ee1005a004c01980652c4500ce77090d3001641ac4ae83bd077e4364bbd90dc802700cc77080012022434c005906b096e12d486d90d900260eac8fb895c8027002c835854901723f24016809121aa434c00990d70152018c37f879d1c624f1a009d0d3001641ac04890d523ca004c2738447278e3e142cc87ba806702e47e48ee1202202bc04890d521a6117c005906b21a24d7407a808d21b612d427490d88027002c83585490909000605c8fc9202202bc04890d521a6117c005906b0852000486b801321a210c47c2803326ba03d419490da811b00ec6f680658f5e1ecc905870920aa573a019c0b91f9202bc04890d508be002c835803f1cea507c08b8147209243640bf83af096a35d407487208027404400090d70852434c005906b00263e140198ee107da023486d818700c902362a6848080cb002c83580331dc2045c86c84b501723f2404890d52b9e1cd43d996230776011672d90dc8067024486a803313ce4362019c00b006641aa009d0110002435c005906b1c22384c00990be80670fa47174013ad76012c6a48e2a800310a405c8fc9015e024486a90d3068a0164005906b00ea10bc2158f8521a2012c98e941f209205fc00980a91dc242fc08b8241049e436485e9099096a00040d38d9e802705fc869809121aa004c9469144802705fc23580b91f92024486a90d308be0164005906b00ea573c25a90d9022e3b844ae802d00c6285437f400b806601147c280130016014c251400b801600cc86b853b0156024486a846102fa01d405c8fc902ae35da009c00b0066435c29d80ab0122435423080b91f920eac00990d300ca434401d83410856049423d8ee10f8a0f943d1961721b1019600990d3075600cc0228f850016435c29d817d0122435403a80b91f920f6c77080530242052c0324013875600cc0228f850016435c29d80ab02fa024486a8345014a434404690d9096244b43d792ad0e8e1f140098db2814b024486a8345001600cc86b853b01561184215812508f63b843e28183255a44b2046c3ab006601147c2800b21ae14ec055817d07e20fbc57a87450f8a004c0c94065828e3a7a019c00b02fa024486a80b91f920294868803b006601941d583f707ba3b8486980a700c61c0c8a2406580660294868800b02fa024486a80b91f9202340888f85014610c46e782190e1e1c2c28d928d00ca4cac02981f12021044601980a5001605f404890d501723f2409890d3022245140a4928d028504c609881890065052605c8fc9014a434401d800b02fa024486a8111228a4ab43818232811b04c404680330122435405290d1068202e47e4803b001611840be81f71f0a06248698111228a052495687030726103c1b0823380c6588c0c18ee083133844709818883ef0d042188dcf2b72103a0c4c3a1003e008c0c094110d9a059409e91e7011506062248da3011d052604890d5001611840be807500b2044498a4131811a024486a80a521a20d0400580b91f924124278961f0e7e07dc95c842908620d847c295ef1dc239d452d90f10901023605c8fc9014a434401d800b01224354046904901620524278818901b1023601980a521a2002c0be809121aa02e47e48e111c26) (q (ReplayFast.packedGroup 6 0x2462d685c10b8e3c1409990cc80ab0eac05280f90b5a02447638179041a3bec1ec8ef902f201540c583ab07be3bfc2a1845d154e02fc5f08e651dfa410c766409181f20eac2d692a902661bfc380870303a61e8404880b3015a0f7c2e390c32042431a059c4672e6239e480c40ada5521c043d086ff03a6448c80d97090e321314bf0409183a60eac02980f907d60f64048912f203605e438c800d2e9102463d485ad012102962d681e1213a3bd401780a7255204cc37f80010f52170c2e391152216024605c8474811b062c25f81e1053e1a3c16a86a3213a049c77a882b105e260c0668053005e029c95486f70f3641ec381831710da05ecb9e97490cb100e60308615075618342d681e104f60fcc1fc83e7011a0b5414f8038811b4274884910d221600f415a8d4b067e3e3c3d58d8114b500e6030861507e601940f0827b021e040c01c900b1f6a40642558a8a807309ec030861507ce043c1fc83f30c1a16b403281e1012207a439a87b30072427c8518d4b214100e60f4872d24b602bc0328039011902467e98fd51fae40ec6a5406180ca013c02281e104f6429c889898305aa0a7c04880a500c202cc81180b5021e02b47ed40b583c2444c0599023214e073c78196990556029c14f81e1214e02d403186ff03a65c2405cc4c5151502d634d8e571caa0eac1de939b226902ce15981032d3102b60e780af03d21cb492d808d89520232030c29f2226078485384bf1316267c0ea80611e06043c0818fdb204602bc0f4872d24b62814262808d82ae0362030c18b053e444c02d80a7011a018408f90230dfe03340bc81d32e12039c34682852479029613d804f22260b5414f81e1214e260c022831b20fa1e5c3cc810b01fe045441386f71fb6408c78186a3007202bc34680eb24161c14052806101521962052c04f04f6444c83e80ff20460b54022806503c2429c4c180910b5a0a7c08a8f0306361e5c41386a30d1a042c7ed80af01d61ccc92981f521960abc88f8185251a01543cc86f7152e07247a1865910da02a4ba4409183c2429c048831b0f2e209c351868b155a56645924091853e444c0488f03021e040c7ed902303d205e49468745014a286c34592e102ae36ca052c1e1214e029455681c9164902968898f03021e3f6c081902303d21cb492d920b015e01540f090a700721a2cbdc882b10461d7410781ed014a28e443082950dd215bc378848f151502960ab8e248123062c88981e1214e12fc02d8053005e029c046811f204603340bc809103d609ac8778073014a02b4592868b2e7a4b8432383cd016502b60d381c9155a1a2cbdc90ed247a20ac936865f0ff616ea052ca1b10661a2c323973c8123016cb4c90cb14361b9c34594e8811b0a7c1598e2721950196027827b00ca444c88781670c290196022804f0d4e20bc3cd808d13060c6c13d82d5053e019430a91470226041c08d8fdb20463c0c0f480a7251a1d14a1f81570a824eea032c3ab0d4e20bc3cd831b283605ec41586f70eba20943b6943f0caa150422e80912482019402b886b2b1a213a032c0ab00c90246055885f10c20196032871e811b078413d8d6f02ce4292027c04513c20ab416a827b0bde17f450881e1213a137c8878e93151501160278044810323644b9404f9a3e17cc514404584f607843b18d6f1bb2021468f8ab704f6427416a829f075616b402289d315c6505c0278759102249d410886590dfe02a4b5b959727cd01160228a2880cb35dc3e4851508f5011626f90a50a660a7c1d585ad008a144c26d87dd24a62c1c027d4170fe61d64a1d820a808b14cc02794170fe61d64108807300a60112027c4df214a429c6fc8df711fe2c1c28285110952129c58c8af71f86427ca148a13009e03741ec86411746009a022d417239a1d643ca881104220c6c18b8659015205ec22e8d768077452c7828207215100ce6918b97229a454a009ca0111ca2dba005c2692dc500060198001001643441ea8256801700ec86c8033075602e47e480131dc200b4000800b20d6024486a8e111c260d042558a1721ae0f7c86e8c7721320114380966500ce2ce47c2942502d238ac5a286f3258d011605c8fc90076436425580131dc2024486a8341000200cc01683ab142e435c1ef90dd18ee4264005906b0f42496c1b4842908623e14a5b814702ba03ec6ba403b80660eac05c8fc900263b840168001001641ac04890d500ea0f741f183d721ae437486880a92d6e04942158341277a1bfc3ce8dd509ce17cc5e990db0a3a4d2a019c00b20d600ec86b8033008a1132019c03b21ae00cc86880131dc2002c83583c926924362022c03b21ae00041d0801f00263b84005906b1c22384c02296651f0a42fc0c08e2b0592022a022c09121aa118402280010742008c01990d10682002c83586ff0f3a103c95c84e7209204fc0cd890e808b00ec29190d68077024486a803321a2004c77083c52d6e049437f87010a661e740778dd52fae436a019cdbd0001004e000974d0066436400990d70002024486a80b91f92434401d8341078210ac2558369273a1e9427387cb008a0f9c86e82b909b614cc52c404581723f24868809121aa004c86b842b0066436425583c11e0e30ba019c00b022e41aa009c00b20d6045c3c0800b20d6104c86c90d100020f8459e9099016a02e47e480af00aa) (ReplayFast.packedGroup 6 0x13c25f80850652129c26884c518a611f41a0863906f25dbca4695472c9a125c0cd8b1528fe1b3494e816f01ee043c8139157210235f48aa4341831a131415c8cef0952129ca2c97ca838f071c0c680cb098a5f2c180d6f11401071e194804f05720c740df97cb2a1e30ccaab80cb098a1a349649516819732bc2888c80809f12fc04283290572013c1a2950516fe0d04351819b104a20ac91c88030dee0c04065847d19e632e404481c719ae131465941c786f25dbc21394932ab1032e5bf84bf18ea0c7455f8687037e4bbc14b829d04fa12a46388bbd085a1b0417980cb159227b4250869b0c0a071c24e4301857200645b98c75063a0c0424f8abe868b2a8c0278b7b0a0a0ae41a297bf0d450d161a28505010a2094401818d069b5dbca468409199e299c9b443458a0e1414194808505721a7c6638925195631e434680e516e627f459686a3151e0764605404f8652021415c869f009e249459696a3068214142838a8f18f218f4044847d19710d0666c84c5196d013e15c804f094e1414a8292e6809f013c55f96f113e9013e2b3832905720d04657868d0d46013c8ea882506b606fc401859686830ae454c96a32f950cf64ac894886532dec16f868d098a021415c8aed19a61a8c412832919962804b78814c8653200cbb7948d08124dac671430596e6006216fc9610a2632ba16bc5ef1a450b3e14c8b2c85934f6c78642bd8aee4c1215bcb2d05724ca215ac13513921c6c31a96eb2a950ac634b93c4855f14d45e542ab85f23192150c65d052b0ab435142858d1e209c81640158bd2005212bc5e3039a0e1a129c2cf062d09063bc8827052e19749934017802e593a119c7f103a21dda10ccbcd146e314a107c6cb258101565258054805b0be4016420d8d1e47020fbd1412f6d07d602b8ffc83e718dc7d141f185e60a820f6c3c906e507a62c08b8a83ab15d487e417f82fe59ca011d27924e21b0435f81450046572a0c4c8970311074e3438afa839f18dc31441c78afe26b20e2c11312dd07063438b74834b4a0c27093452ca23a341fc91fd14d25d9a0d0c2d31731063e35e86bf0ea2109200bc60323ea27dc00b878281271b0c0494189815622520c2c0e50639060ea4b808483034d14042417d842602620b4c6910bda51b20adc6f7029708dc6aa865482930dd49a6406580ca30120a1c57718b606bc772964b26324dc20a0c1c91b7654ea09dc5f718dd04ce7ef86b11fe904c677a86b11e0504ae0e8821120fe1d62093d23913210446acd865481f7353407ace9907663a1a077c2f518c903ae214894081d31b0417994970919039e301812a81b7137404240d9a8ba021206bd5d70b4902fe8308b3b210d02e626f8e8c816b239c3e6881d14862432059c56d0c3e16e2056c5790b5102963c193172885026618894e6812f5f4c50f8ab103922ca2048c69f161a0c72046d7b5063901962bb8c5f03b6077409d841d004d0186177821d061a0ba202ac6390d7e1a1c07287b9119a555c00c404f85724b9a022c2f901121bec8de40399726190c5ca402d8106097200bc63b27e6593c8eb8051251100563218fbe800f09ec0f0803900aa011402780152d46427416a829f1ade0eac8538dd925ca005c2c9909f25da50a49ab87f907b20fcc346845d0ebe428476d899b073602a410587b10f66494c3848006802f5a8c00b856b23aa163434687f90ebe1dcc4cd820b035208da00bd09d05aa0a7c853802d0cb61a342c687f90fe21d7c40894850cb2005c030402da13a0b5414f90a70d465cf4970882b005a005c3ae80618422266a02ac045009e005401c896700aa0784022803904f628cc85284c51469015601c8015009e01140f084bf1c36196c976827b12ce28cc256909d02263f0a023c533010900e6be98014805b1a8c41287f1213a429c2c991d505aa15ac14f80171db6046c1f38103214a428425a900a802f16b422e80a91cf25adc85086ff0b8e49d40fc9096802b011402781e104f60194030860d0c2a16b400a801705aa0a7c01c9067021603fc08a8fc320163b6c016868d0d4620bc3cd831b107100b6057802d07565b84905870500c6025c04c908f0b960f7c8504039808a013c032801513060c6c3ca8797104e1a8c32e868d007212a45454039a47200e200bc1e104f64274838898306361e543cb9239104e1a8c32e868d002e033401cc299161d005e0f0909d1fa2005c55384cf1515005e0cd88c31516034c587401580c218541d5860d0b5a0194027804503c209ec01c808d014a0b540238edb00aa4aa437f87010f5249d43d0801520160acc07c90971f8607e400b913b213e0fac1ec90a31012428200ac3ab25521c043d086ff03a61c64b989709002a428426283d906da427a02ac031005a427c7e183eb07b203e485190a10f0a402a023c983008e073c4c581d5133d011e1d580a5031616b425f8047023e0acc1588055014e4aa409987010e0a3f1c86087a10e8e05ec04890c707d60f7c8619139218901567618edf1dee06940bd81f90e9e1d4c3d0874700aa3bfc048cdf11b6501561d583eb07be3be489c8efa808f015405580a3014e063c77f8ebf154e011c23e808e80ab0eac05280f90b5a015404880ad1d8e3c1477d85c32e623b7c39981a524a607e2056c5ad255204cc37f81d3015a170c89b9731204902b680797312189))) (q (ReplayFast.packedGroup 6 0x1ce282806f0f0e01d400189410a22090a037c76d00de01cc059809b10b60f94433409b837e000c04d831d024205aa04dc511013502ce11c80712472000c42994bb052e0a8442a406580ca497a038c78700ea02f40b080711132058c43f82e10166424c45340b380e202f444c8161105e1e6c0594071817a0584417879b00ea000c2828071046a092c06088b3012a089417894f9043503060df887100ea0b8420d878724721fc4001829702be030410d865f29d60ab42c7424b8a0a1e1c03a889d10ca516c289887d0a7a210211ac5050f0e01d400182351282090e44e853d047721f4a2d8864846b14140c988b3016701d400180b3012a324410d419380ea0b8443889eb02bd01c628281610f0e06142c3807510ca2274a2d8070830b01d42bb909315fe02520b0c09b02c206fc0c981210309064e3b6806f00e608d442d409b8eda01bc04d819310b64d8c426419381361db40378073030a515c9b1884a830b21640b5c8530a0a21743c3807528b6144c42b8a4b107505863c38003063a04840b0409b8eda01bc039823910c101d603a8003057222fc04d8eaa80eb22fc00182b900ea026e4028827013501d600180b3062a006403a806f00e622ec310865b0cbe0a54412882f0eda48e43cd823910c621c414c831b052e055c0df8185109102ce00180b302cb40b4001868d1161058ea2d886682bf1e1ca2d815e818321b4a2d8884812b1e1c04a816328b603020b1c78710fe516c04a40c18a0a220a059c88b0166000c0c880c1117505761129093057903060ae80c12e0e02120afc513107d05760018191104a1e1c0ae886110aa057c18e816190a6216ca2d85130a0a215c41d805510b9057e4129239037e52ec42940b38166222a060c6bd01820e62059c0b31049057641281218eda4902059c78710e2516c443830b1156144c2828849226622e204dc04f0d4d0256434850510cd000e00188490a2622aa038c87d00ca227a001c8c100060212006c083026a4fac38d95d880071a140a38095001a026c038807500e614cc36b80032caa0be406091d9292e058c1258165209a05840ae8fcd20de057c05990ff0ac20eac09081931dde1d141f687251aea43d20b2d65501821a1436b91d90846595434286d701824764a5782f9292e092c03880732626059427b974f2002412c039807102d6517426e864f209e414425a8a670a22226a0b5d6cd2ea1059636b965501821a148ec816502ba05aa0b2c6d70aba157c26e96cc82c71a1436b9655018247640b296632026058c211901282cb059403a806f05f25954060949704863e4a0b2c2f92caa0304a4b824300e201bc0b28f6682d7108c210849909f9057e36b96550182057a0b2d65501821a1436b91d902ca04e42114165acaa1eb40b1c4f724f5057e26e839a818301d403786bf1b7e03041ce8d6a81831afc04480c104da4b2a060cdbf00ea01cc060400380ea01cc0018dbf25d60306be28e2880070e7c00140b382ba120cb284003aea20304059823b0006062c1ec80bd8a2222aa001c4dd28ba1b5c29981470aba4de40af816100060fe408791f880070eac00184f724020d5c01287db271a02ec04a806f00e6051421186330c4a188c91294f51d7a3df47c48f8d03fe25b47c040038006026c03a806f1ef202f4760415f89ba1b4c1f78174818308ec059945d117a137436b807500de01cca4b836302be15740b5816302ca030408f83f907c214c427b8f8b04d60e4a060c0c12e9d05ae26e945d07d205ac1f7ca5b011e006cba7811e87d322f4038806f00e63d94135826f1ec63dcc2db85b11eda0f7c7b8415fa92e1b5c342807100de01cc9fe815f1eca098c7b34363a92e22f436b868500e201bc039965127fa057c7b28c4b04de09ac7b98f630b6e59347b6423b961602ce43884e107de1b5c34283e901660d8c11d922f117508ee0378073113e226442c888d06ca17c411d436380e201bc21485110a0e0e0442d88a7112222940eb83630272411c9188f6a8167525c36b807123e618cc07388bd07e2144405988a3112222a409c83a70722190c327906487e301bc0398859114208e43b59554816701cc2838893115a22d41c886910c86179c05943e989c20fbca4b975110c60fa403a806f10fe21ec4408511098621f421e84491f5d0fbe36b806f00e60bcc43183e910fe21ec44084c307de1a5c07386b3110a17741b2823a87d301bc03983e887df0bcc43d888100e201bc45e83a707223eb40b2906287d31e24a2d43e5839221321ecc06f00e6222442c82392b820c6a1cfc1a511810e7639586fc87375954342907523b20e6c44888a9114e226475583630be2527a1cdc07500e61444446889f294e22821cac51107290e669348dbe872b144c420439380ea01bc6e58f86871b161c1c3c69f000d0dce360908286e30dc40f24261a63e09821b8c0250c6e1614111836886df009caa496a086db01b42934369883e18ba1b0d2611b690d66028804307fd0d4e6c18d850da901fe56f807e86a306b482b434d8c124912169c26b1b8d069616981a4868b16840f0434184e22d4a199c7710e9a01b2194c2f5066608fc8d341c78a2625e20d2c085033e06920c6c7512b95013e1a08cd3097e021419482b9009e0d040e3819b195e1a34351882510062dec23e852b0d9a32641a697cb15325a8c0c64341838e) (q (ReplayFast.packedGroup 6 0x1bdc412876d055a2c2428986550c821c7459681b9134605345699575119a085461e827b15ca08e40e590eb06360bfc57784791bcd03060608b0881970a543468b13052a1a3411d82ad0d4e2dec14a868b0d1a33aca4680ca847733a4b788a0883bb0774a25831c81831414060423594ee54ec4f1421786360c5c11e817b175507f604292ef053a0334288819b03fa4a5c5dc41fda5de271414b865d052a4bbc5d292ef03b2297a0fcc19d05ee23340b792e9164d07a60df81e90ede242405994ed0a0e084c65092990e2e2ee20f4c779104e0a8414b40bd855a30dc12086410ede02f2001c0031aed078e001968282cf000c71b413f80061b8a082c0030dc9026e04d8e6a81b707f4302857501b607e46ff81050b461b2c35a86c52cae04fc0df82ad0d0e1a6c2e9827529a2289ca969425144a26844c684eb138504162ba860501b6168c369869b28a2041415d94ca820b15d430280db027e1a6cb2b8289058e07ec0ef81671e8d036e302869b020a0dd40fc837d2a3a1a6c34385750c0a078c0f4911b055a036a0f1c69b027e31f4293837506fa547495086050aea1a1c1eb81e326ca0ce4bc78b80827f18142ba86870d36304cbdb8eb906ea1b14ad1813f07ae0f6c0f1936503f61b1c52e413f83f2304c1ba86870aea3ae4a8e8605027e0ab4a46869b03d2446c64541f98c0a289c88941e3818a5e2a0e1c317092902f605e960e8357583c30a4193a0a643a416c9106830b416c82c83b31d9d05ae8ae93d722c905a632794032c690596a2282d282c709fcacf4161839220b20a2c1a50c1901e60e48078827f1ad4365964e81d720d489a40dba91a322a05ec21329d902ce05e8d0501b603ac62b8cbb016633ec304808509122a8a06dc0bd1a0a03ac06d8c568183030405e8d050d3203ac62b8609020b58e404240bd9636210c05e8105055a2e0c65d8fbd295102f605e95731549041605e8aa5020a5414351882524721db414e92ef019a2f54179819b02ea01dc11e4105aada33e205ec0bd19f632ec0b08aa281d7283c0828d050c0203ac67d969f163503ae50781051a0a180407586a7104a48e409f8145037e52ec58d4145827e283c0828d050c0203ac353882524720c7458d952302c504fe0828d05028a04fc67f8a0f0c0203ac353882b0dee02449618654828b283c0828d050c0203ac353882524722c6c0df92ef17aa04fc67f8b8302be051460b415f859a4a641858bc3058105160018a0f020a341430080eb0d4e20ac3ae821100be209491c92ef0d16208c90f87fb116e521c98894e90cbe19840bd83090f1a337454f816908d248d209fcb830d3616b450781051a0a180407586a7104a48e40af82cd028a2c6c18e8cbb0a2625a40728aa5298604fa0afcc171636283c0828d050c0203ac353882f0f3620ac3ae882524720c6c18b817b02be06fc0e4831d02c72a9465d816181ca144c4b4415f84164bbc0d58309066207e20a2c1bf141e0414682860101d61a9c4129239059a2c6c9778bd529164a641858bc2820b0414098c4e10109041608281310dae039c060c0c119f504c667c8477141e17fc0d28c1701d60eac243852d055e46ea082c10503022e0a082ca0f020a33ec67f8b1b024e1ff4098413faa622f52098c69519b904860988f00822f0bcca4b4105941e33fc075810519f213849a28b8303de005468186330aee25acaec90c8820b041467f84770a660eac66e8391074e121c07591ad0d62457a082ccff08ee283c2f680eb0cb2204c3da8cdd0ca60f4c75a8d0281d732ec2618cdc818332ec059c0b31a0a2c6c05ed6f1141d02ce58d80b3141e074405e8085095a5174a678cfe8167315c1b285f1016606fc0eb8aa51086323431e85f105f246f483c82130a1633e4b2a94971a06085c1c540b38d0a2d6405940bd8d0a5f04059cbd5010a210c55186d7245d026e6568d8280b30d3c1ab85da8083000c96c8f9f00da5c44020915d1fc601648bc967d22ca119404d9175020a045c81597d5210e02bc25b80a32515026e19f84ab075e101c97e902b01fa421a03ec01f07410166036801f01362cf496c971100da006c00f8041016601f47f1915d216239bc02c916f017a45d408b96150a8a578c0b695b12eca1b4c0a284f708a502f625583af13c62ba40e481d114e24e9463140b39fc645747cf81471b3a053c08b80fd20c245d4815813f282a139c8b48431074245941d784b5082901f6036801f00fa026e1d0916480fb01b40208fe32e224574014801b25b23e7c19f809b210e028c03e9061027e5054273916908be10c4798840e80fb000c96c8f9f00da5c448ae80411fc601648b7809b210e028c19f8b3d216200a405880b322ea0414b0a902b085201f4385928f261a454c1388000816712fc25583af2c5e378407589368137045c68c917480b3000cb88915d067e016403680411fc62cf4858802925b23e7c21b8dd1075a1c3c4f189bd0f4645d41b58105201a070c05786e4812b3ba479785b71e7d01d612481e280e7425418e40718d32559a037c0892bd9011606680448007000c037882502c901be03781bf00e622aa037c06f247201c443394bb10e501c6038923900060a548e3887080df01cc0378075012a026c059853d072902ce039809b0f0e144411d409b80de061406040958a0a22e2039c06f00ea01cc0c98ced0129) (ReplayFast.packedGroup 6 0x55e463140bd817a313463640bd98da08340ee80cb10561bdc412876d055a02f411b81bf029508de2bb831d187e34ac7b040bd93c6072405e41dd94ee2bbc636820d0196209491c81dd037e0c7460280e5188e2ebcafc893883bb0a5c0ee91a8841b0834636808516aa14cc11b85fd13c508de34786a32e7a4b84417845d0f360c6c0c48316841b278c6368b550bfa3da4106823715aa2984a87907b037e0c74a778921181d08de412923918da2bbca8781bf189e08dc53888e104733b54042423781ca46e2106c20d1ed21904412960f242e1db491c82132a4608dc0df8c4f083630fa09ac2f302ea05bc9d68077026a08e411e8213037e5a445574243957a319a117c27b213908b63498317245a489a039c6330aee1a7c048861300e5089e136826b28090886147901683f7239c40e96a30971077613e909300c9076e2db915e83a7537c62041c38bba3ffc4f941c1849e313a0dcd449189d02564a7809482fb007c3c189f72be5049687d910522020494779415f96e250ea0a8c0cb10561bdc156865481e30bcc11640c988e24b82060c6030d2e3e5204cc0550031022e59e97110b5501ce06b931680ab1a6c065882524721a1c2ba80c101e21b04144868302a208c402a831d037e0a7406682e315da0bcc09c926528ed015634d80f1166201cc31c86c10d0e15d4144868300aa16a4276837f0116297488d8289019620bc3cd849d0192484417682f305f6070a045c0f10d36022c36086870aea0a24341807300aa13b424e80c5051209ac18896ae811701540e080f080ab01cc07881510462471431c86c10d0e15d434d82890d061e0c751859f093a0154045911b0092311422984f9183602620a8c15f00e603040dc91c50c721a6c07881510d821a1c2ba82890d06032c412880324720ab404281d311ce07040df859f0286521c14e865f0ece022c88d804908a6102427c817d0c41022e00e81af0116114c27c809883831b0434385750d360a24341849b0c7216a41bf81c1044e29720e9c69b01e21b04343857505121a0c17980552a7e066c8e78b2703a506e60af80c10d3603c459880cb105e1e6c4129239063a06fc0dc829d019a20f47d8893c8373298c2888a6482bf1a6c2ba81dd01e21a1c14481b92236057c07288428373076c110415f83721a6c2ba81dd01e21a1c144831d03b6446c0af80c1063a4c6434d857503ba03c4343828903b6446c0df863b0196209491c8cbf0d820bc434f945517ad06e639c80f082af21e4a07887482a303c414486c100e615d4343869b009e054453982f1044a317c84994c91f2d054603980c1009e032c41586f7104a1db4156814b03922b9a078c0730182032c412923901e20544027833525de06fc18e89eb15ce0724539415181e2051c03980c10aea032c417879b10561bdc4129239055a054431c815725de06fc2d4808503f606e40e489e313aa14cc18d8659062e02ac23682ff10a2000a0fec4e72aa106e6078815101ca28c40dc41fba4724be4066878705ee40ccaf6819d08823cec6b041b981e2054407281b90d7e2a920dcc1510c7215d406080cb104a48e40ab92ef037e16a470480f100e603941bf91c50d0e1a6c41586f7055a06e45058d2b045d06e634d81b914ba446c552415782a203c40728a5f02ae03040e489c482af0304078815101ca032c15681fb02ae295a0fdc0cb104a48e414e80cd010a039431c868703fa0bdc0fc9033059a37f20abc085085220ac3ae89b903b208445ce815320d905460a880c10196209491c831d037e4bbc5dc41518182032c4129239063a06fc97780730a222ea42389575136d03c606080cb104a48e4078831d037e4bbc5d881418a222462078c07316f603041218073037e050427680f08127024cb8340f18c7215d40df85a91c120dfc3438bc912ae142434d80cb104a1e1c91c92f902ae0544b018eb105f6084c52e80272236541498880f125fe300a0a0c0cb00e60ab428982490a0a05042858513105e1e6c2de884711b624e418b831b2aea0bfc37a847908ba000a0a0c6390aea090c0df85a906fe1a1c15680c10502050470480cb104a1e1c12581fb0679050635f81530126239c0a088ce849718e42ba8243037e16a4704808501820a041bf80730d0e032c41287872e0e07ec47389332476233a0fdc69b223607ec52e82131ba60bec4fd42498c7215d412181bf0b520d6c15685131236122cbd386f8848703040658215904a48e497797aa80e7090c10a857500e6036ca4680c104921b0414492a1059a1e0c751849d0496203409c8aea849703042ba807301b6523410a8249059a0bcc57542498196209491c81bf059a4bbc5ce85111735090e30282ad0d3618ec0fb87310aea052403981db03ba085406d948d0d0e568c84482cd17e908560608215010a032c41292390aea01cc0df829d019a0a5c13e8605055a1a6c31d81f70e624a842ba807303b60774a468687207e446c06490f1197d08562ba821500e618142ba86330483035c114c22903bd085602783150c0a0ab413d808509be451a0e5ca3f187a2b4a060c08514fe072c17d80c10c721a1c065882f0f360852060c6bf018108ee293922b06d908565848513062e24044668ae4839729fc0e580e50299072e06081cb0512582c0a641cb947e523461d80c10d7e18e421485330d0e032c417879b1056))))) (q (q (q (ReplayFast.packedGroup 6 0x177434386690cca1a1407d85d1144103ee1ee827301f3019c2ee86870cd219943428252814f185472a406780ce026c05383f51ca9029eb6b823680cf020404d8df7013634c407c809b1c8203ec04d806707d63952033c0a701f203ec084809b080638f401783ab0b5a026c19f8067040238d470685c31cb2119c1cb87b30e124aa46ee810b1afe5b44656854d09623942033c02f075616b404d80670dfe1ea493a8397273e119c70685c31cb1019e1d580668213026c72640fb81f21a1c34280fb0c2a3aba07dc09b1a62005c04d83bd1c8103e611b86870d0a0f7c30a40a78136395434386850c190206084820501f20bec053810d0bba03ec080809b0d0e19a433286c90d0a28842eb83dd02ce0b5441082b9168e144c04041678d0a1a1c51085ad0cca19b415682cb168e059c69d84ab1a8d081604d86870da21b3c0d6826103c103e604d80f904e238e20f6c09b040a34c207cc09b1c7204342ee86690cca532c0f640a7821a1a1c3428a21021a1774080809b0cd2199412485d3051e03e40858d311b42377470680a7040a1b9c13a8e38851f026c6bf424981361a1cb478d7e83db04340c4c6870311043607d809b021a0f7c72a410d821a07b411bc09b1ca907b607d86870d0a0fd430681ed01c61a1c0f0810101361b443678237049206b4130c26b2d910926071809b0cd2199433686d10d0a1b3c33585db04ea0b2c16a938904de14bc12e8d872c7613ec1248ead2e56363211bc687013619a4332866d0da21b24342968f0216176c13a82cb2db107b6080809b03da03e46d041ed813635fc3428687020218342d680fb07ea059c6d78dab023e32b46d8854d0109059e3439449013603cc71e809b1c9a0acc14f80ff0d0e0784118809b1bba38340f686ff0e0249d4386943b1d0a387498c8d5e821b026c69840fb802e5b5c07d868719ea0e82084c05101361a1c36886cf03c233d473f8389088e0982080c09b1c6903d64ff836713dd026e13480f50136005c3438685020218443f08d4d2e2201b4743801f074a3a641d78eaf023639ba080c10901ea026c343868529ba59f44f08d4c81eb026c07a96d7074e19a4332800a81eb026c00b86870d0a03d40808e8f079e185474c410181ea026c00b86870d0a0ee41df86151d5103d602d809b002e1a1c36886c90d0a1b3cb6b80f50702111c214810d02023a6473783bd1d5e13942a285530a66044c7598def2d8a0dea07ac05b02ce03d207dc0fb02cf059c3e88d3e82cf0ec41df8d3a821b35cc6b383bf1a4d042604d96d68203026c067c6870d0a278204dc26504d219943648669013608dc34386850c1a422c19680af8ac2021204dc09b04ce099433686d10d0a02bc16a8e5d04c60b940678b96815f19943368bad0585026e1958237013602bc69a409b81fa0f9c1fd81091b4a398c73584b5013502be0cc832306560eac343866d0da21b2436780af1bf65b6c0f09449065250e46b18231027a0d4c40b814f1b8902be0cf8323065608dc1d586d10d921a1436782571cd62fbc1f183f5021a04047308e631cce0d4c6d2833f015202bc0b3828784ca000212bc6870d0a0a1c5038d0903a2337c67342538bae288211bc253051e08da129c3ab0da21b243678257053e0ab4737828f04a6046c08c8113020e35346f7836106f50a3e33486cf2bb1095e33486cf010a095caec801884af1a1c5b982791ab902063438685010108de34386690cca1a140058a21046d094e02782b91d5d092634386851355033e33486650cda1b3c13380ce846f1a1432797391d6d06263428a2082c7190c68e40e99366345a067d5d90586006205ec21f2bb234ca00bc0e918ce033c05e8017017a1a5c62382490bba058c5aa8c6315de278c04280cf017a06240698939022e498c5a094e517e106266318aef13c6074404285330bb21e54408823717e20c5c18d81892b4d09260428f95017908d683f85f3058905761788cdb02b9056e178815c81d308dc0748e7d019e02f435f8085292e0be48dc40e984ae2fc40ad8baf051229dc57789e301d217a412492850c8207241298c630296583c3b782130eb608d4a9342498392204c40c875b0f360c5c11ac2fb049103a62f48a77019e02f40748c6b126a44f4214841882b729dc577828113c608d40e487172a261dec6358c630bd2056a08bc6c1022d095e12b8b5482b71c540ad425793c62bbc8e88a76849302f4124820a84a7513c3fc877d2a7609f405e825304ae0bec124c1eb0f79058e0c080bc819f2bbc1248c630c7208dc0678be90a22303a067c6d30d8a092463186cb267629dc06781c913c5033e06786d30d8a092463186cb267629dc31c8c390c6631ac2758515175e24e40b1850703bb04e405940cf8da61b141248c630d964cec53b8639187218cc5aa89e30392077428a8939019e092e28380b28493092453b823717e2092c16d9417239a1e54408831b062e062632c845d0311092e2f989e2849318f461c8511188d08de0d280bc83bb31ac5778baf0e2e29da05ecaef18da07748dc8c6d017a02145778533057231ac11b801917e2032c415882f0dee1e6c18d83170caa19643228188846f1b6c17b82372a1e311c0df8505063a4b6c059423796aa032c4f18825247208dc0df81c9063a039453b4237833a1b6c14e91a9019a54bc9d68aa2841b19543208acc83bb) (q (ReplayFast.packedGroup 6 0x470205dc5e5222502e62bb863301ae510498b960f1bfe3b943c183831d7600046918269222616cc514910b07b65092019c0b3017200cc31985770c5651040d780d71b9a077a019c2751bfe02ec1ba83a90066031e36d80848067031c6ff8bf302561b3436e826904de00cc32b931d20bd00cea2086330aee3aec09586cd1bfe02ec1ba86dd000258d406b954f17e652dc15e957b1a86036c27994d1271600cc88988d51586442c2aa85b31fc23d4c67540db80221b7435f84fd0d06153c34e911315860ab40c9891c818f510431985771d7637fc05d837517e604ac36680d72c6a189cb3782692a96258c05e80c70dba3a8c09e800128fe0fb42ab94252226442c7c7907121d2441c88885b308ca028c0bd8bce818f02ec5f986cd288218cc2bb8dff06ea035cb1a86272cde09a44ed8963017a0c1c7518199027902ee31980bb0376583ca2085771bfe47a400b8169167a234205dc633017615dc06b8dff2baa58d205dcbf3243637fa05cc0b301722fcc2bb863326de2a2205cc0db1bfe0dd42bb80b3025618cc06b9441003a059c1eb970b07b605d40d79089004e031c05d8aa104c650944758a070a9e02e205dd29b0176048a063c0110d7e189c2e480c70a0105d6326960e803b18cc139801c82cf19342ea412b8c661afc3668182821b42ac00b410988d6041e2f9809b26f504062f3801681fb17cc09540fb83a208d2018c1bf2a2a00c2070c01119120212067c41f16c1029629896ca803f15dc3198de306d20d2400f80a51ad902be1b28016814f0044b9d409b83a241fa040d15b1e220ecc8b1407f839a0842034d68d00d20a7c83d82a91d3501a614f82a9165100c600c82250c6e0bc41748ced1eae00344a0401d84d65aaa008c03100d2033c25f8081003a1a1c33486650d921a140808115021e01fc2b0809b07ce18342ed8257002235ea04dc01d0202045406784bf0d92043c03f85610d0e1a1411b8a070be614fa03fc03100d2033c040801d0d0e1b4436486850d9e0fe41f094dd14423a646da972b06f500c603480cf097e0074364803107f203f40574031810201a400e86870cd21994342810301fa39bc0428a21250e00c2034c01d00fe1e0434386852dae2784034801d021e005c06786870da21b2434286cf1d0e0dec1d780a71d32186496c8c4480ff005c06786870d0a026c03f96d713c23a1c1e08ea88137020400b80cf0d0e1a14b6b94dd0fc23a641da8ea8810300740808081021e040c08a80110cca19b413a82cb01c10206080801d0236041c07d8081003a1a1c342810902ce026c1f383db1c0e3a1c25596df160d026e0838081019a040400e809b0d0e1b4434286cf020604346bd41678102026c34386d10d0a1b3c702810d8ec609bc12d410981363934084810701f60204080801d02ce0fb40818cad019a35ec0868e83096a36a20b3c1070212177406680fb02020ff400e86c916ce095c0818d7a8213041c07d8081003a0f6c0848167013604346fb4167813638f2086c6870d0a12ac2c48cc8820f040400e809b021e35fa07dc01d01361b443678107099203ea083cb3d003903ee00e92d9003a0404087811b01f6005c04086d10d0a05d414781071bae356c7028155158232b2083c0810d0e1a143b140fb8202045400e40818202007408a8081019a0384080801d0206199433682752f29038600e81010206046c04d86d10d921a1407040cf8202007404d811b1c99029e2658cac8103040400e86870da21b2434286cf0102005c08785fb0c2a0dea040c1010102029c00e809b0da21b243428103019e0ab4070c275066e5eca067c0a7020202046c5801d0da21b24367837b07f2158466240a78202046c00e4081821e007203fc01d0d0e5ad2034c6870d0a394a033c3c1002d00c63648706803b01fc033809b0d0e1a1404085ad019e00746988e1d1c1a5b9495d92750dfe01a41d5942d014d007606786cf01361b44343807f020e0784b6481a3003a097467a9449010216b403386851c9234c470e8e0d1c6a5b940f68e550c2a0eac0188e3d1a8a5af4b948e45011249bc07087b31afe1c24acb40318b5a026c01880fb1c82116473c40fb87561a1c0f08231289216b404d86850b82396422e80630dfe1d8493a81f5260650ec181829f01e638e416a8da1063e05e46ee40cf80ce026c34380cf03c206bc98c82311cfe01447248d311abe38f421b83c52615033e067807f01f6041e04d8d311bee080470640fb810216b434386850c2a0eac03f8067013634c46fb8e0d2dca38cc37f9275273d033e040807f0cd21994363408181361a1c342808080ff026c343868500fe02063068a211ca901fe067806701361b443678e551c92171c720807f021a026c03380cf1caa171c7208e4900fe37dc343809680ff026c3438685010233841a881e11c7a00a46af823100fd033e04d8d3100ce39241e780170bba16b43288e590b9e39042008405020202a404d80811bee081ca1e87010e1a033c6af802f1d220622067c7050e8e026c0898119020e35fc6ee8da11b9e055423993ba810301446704067813634c407d8067019e020404d8e4d1bee38f410385890d0e1a1474a40f98bbe0b5a067c067019e0f540b380f883135af472241678bba19a433282730ba20622067c0cf00cd03ee03386870d0a03ec4f0410d84d6096a07dc3dd00ce) (ReplayFast.packedGroup 6 0x2ac438b8a1e80130214002c19d0db60bdc0d08005001201bc01487ef0062313c55481c104a206da014c009000a01bc1c081a1033a14cc1188147062a278430a90911d1206540bb87430e1a00a47d480a300f600d401590b7167a3c9a014c2552255002600280170db618ecb8380e5177e07b4469808325b200243a8838309060e844774009859a0db2002c4df2d9600240d08b73000a0ae45a38d1f0a222d32002c4df2d960014004d2a52e0d001600284df2d9636545b99659033a068406d82f7005200244e881b9189e33d44f68421004e06cc0d881ad005e572cbef866f04ea058c84585d31a3500be17b819d13da036c36d817702d601d44ed9693272a0474344804f17be4c6c5944029837e313c68f96e903a203d2004cc7f1a3d001636d8b7309be5b2c6ca819d0756036c299823105ee051c18a82bb032a1d143a192ad0e0649cc04a805b02a6205c94a914902ee5c1c0148009000a00bc04e8907071233d44a98f7f04aa5a5a04ec3ab062a0acc0a283df0b5a0274859816b1f490276b338397013a04bc85a816b1f4d04be211842109ce13dc67a812f208d02560a38533062a0aec0ca874324e61d1495684df2d962e64b2c8d9516e606741d586db01b6025415582af05665c1c0a283df0b5a3c7cb338f21084659ec27384f71d9205fc76840958756067436d87812e8e241c1ea8f2f1e6a599c2d683410c9e025215dc4df1732365436d819d0a66051c18a82bb05821e044838ed885830abc76b42bb8db60eac0ce8231028e054c40b817705763ddc12a90728577051c11883ab102e241c7bd825520f90ace11890911e4e205c94a8fa9005e05ac85b42af821e01ac08183e123fa3fbc81b91912122468cb428db703290aae3c78e8900d647f2153c4c3002d0a860cd86db0675055e0ab81e485374eb4059429582720bcc18d831703160bec9558ba6851f1b0404282838c7a05da130c46305463f9a12ece2107fe005a0fccdbd213d011697792f9037e0112008c01103f103be00880ee84b70044155425980223fb20cbc011032d095e0088b9e84a700445eb424980221f4a11dc011119908de0088d50846b0044917420780225442102c0112ec907d6008939283db00449c341d7802253120e6c0112a5906ee00891d8836f0044aed4193802252420c2c0112af905de008920e82eb00440db416b802209620abc011240d04b600886d4823b004434140e3a5f21dec38a81d718790206018823b01022cf409a4081826a06fc0409175010a51d406ac017006204d42cf88752a0e05a400c40d18022503c0ab859f11a1020609a81bf01020624412923929762dba040c03101c600640198169006204d407180190066167c0df86a7104a05d406880d5019a48e4289801710f205ac29985450aa604b4040811d06ba4a6c2829155030a11941c791ea82d71a7c272412d9ebe21e406692ef0aa60474523829725360a0c0c281050e761c9a019c0310aee060c00b812d01ae1414059803302ee23440b5921b288e584c2bd416b802205aa0bbc011251205ae4c2872e81c71a7c07184e4825b005c2d1816b0af215d41d140e380220c542898183026a06fc01880170a66067c46690150d424c6ca518823019a034490f811d01c64a6c096859f02ee291c43b85c5281e0bbc8bb4177806204d42cf81bf202a528c00b81950e8649cc39390591d9e0ecc25e82de825b421c8308177032a59840964183826a00c400b86390b421674241884482eb4eaca51416992b60e9a09ac135006205a4042801100320bdc18e8639119a06745cf86790cde19dc33d80b320624bcc14d850513be488404f97df1d4209d45338a030bb504d601882b9002e060c0598505031220bc3cd88250eda0c740b480e515262c245b7907b0d1e02140668ed5181e5a940ba831b17920bec0c58134831331743514183a02a0ae435180310aee0c747b0864105721bd20b4c03102d215dc18e8aff108505a61af8031002e05a4042831d05721344353882524720064049851311b605e6a9c890082d32dbc01882b9063a1a3c35188252472006458482a70126021205dcbf7002d00c605d8069002e05a401880cd00d2086c61980170bea1a3c351882524724cdc53f4031810a0aa40cd85f5003205e494b8f4d025230cc34786a3104a1e1c16e80310a221414059853d177100c634785f516122f24018896682f317d40c18189043613442fa851102f2520a0c4d3d31575060e04282a9033617d434786a3043620bc3cd81830a22141c05993ad2e2e0c5a0c1c5f50d1e1a8c417879b104a060c28280b3275a0624b528aca8313505c541418395e2505c53c41799572505c522416980d202ec607821b139901a605d801702d201a44884169984a05a41c341758bf653a20b4c1692e6e488c91b973282d3332c00c80c98a7a048a05dc0c901761a7c4f0819102cf2e4404b950e8247141405940c981920212037c011033a322436d82f50c7a01bc8ec80892be22e7c5be92e903ca4b02064c12305721b6c05d8191002e2e4434786a3104a48e40648c9b014e527403740c983222e4434782b9019104ae2828cca824702ec0c882b9172209fc3478e9b2479036e0088c888177064459440b9a88218cc2bb80d71bfe3b943c1838301721ffc04240b9817215dc31980d728824c5cb078ee50c8209a405d834b2a06))) (q (ReplayFast.packedGroup 6 0x26441280cb0d461a3c1af40998eda48e404c8513152603740a64099a4721db421482b911da25ec8768ce3291a5ebc0a681790d4e54c4a76891303b2247c10992990b79024e03c8029057203940498019019620ac37b809919c62a1c28990ed12f5026603c80290126026203cc02900f2015403c80df019620ac37b882510060ae4634842d0a22333a052cab521da2aca03cc029063a06fc15c807916be543c57c4079814a00a435f80192e0e0c740df82b9008e043c097804f202a1a84412876d247252ec489807914a504be05280290d7e0064b83831d037e0ae4037804f202a4c6ca878b3e821f029401486bf00325c1c18e81bf008e2b1c59685151ed22404412806f0eda072a052c0b3014a043c00c80052395043e01480550496037e65090ed193d029605980a501be141c54140a5997e00a418e80190db60bdc211810f014a1674b8f812c821f296caf6810f1731029665f8029063a006415c80a509be1cc411d8183022628b4af6412b91ee005a06fc04700520c7406580b30a0e2afc0ec81e917fd03760e4829d02b208f2014c0290193008cbc940a3804612e2014c0a3004600a400280c91a1500a60118b291a3a028c15c802902ce12445ef40c9804656ba051c69f000e01d401180a3025602ca051c019008b032c417879b104a1e1c91c8023184a2ca418b804505f644cc5ef407580462d6a037c1390129011e02397e70046287c042806f0196209491c807505ee001476a8491134607f405986bf2066313c0df92ef136d025617992651ad101d603780cb028e20bc3cd882b0dee0ab44ea88510cb20c6c32a831708ba02ac0bd800280df01bc04a80850db6067415c89a300ea14ac62781bf2a1e26a204ac06f010a268c03a8b73119101d600b81350bf606fca8789b480df5f9c03a806f132626946078095002e04d42fd849e812b006404681bf2952131460a406f936a01bc50040758046287a037c0750245008e2f780dd01be0aa405189d1019204bc01180df032201bc5a18095138d01be06e812f01be0aa405189d100462d7c34786a3105e1e6c037853d191904be06f82a901462744097853d049504be28880df03225c5c2f780df0322303c91b818881bf0374288812f0146037c06e80231772144c0648946825f037428280b3019620943f88023055a037c09781450b1a06fc4a085112aae2ee20a2c5110046032c417879b104a48e432f8567176e2ff42898945162e3ec406682ce825f03742888023189e008c15680cb104a1fc406e812f01be06fc9948bb70a0a02ccb678513128904be07080a281bf037406588252472008c2888af925de07444f840dd86022c22011c0a30046086c10e87388047037410d80cb104a04bc3f88023002e52fc18040dd825e086c156896701962094b7880dd0f0e48e405188d7008a051206ec21b01ba161c051812f01be086c15680cb104a06fcb73835b010e51242ec80cd27ba05aa043c19526e2021c0f2416b8166086c0658825025e037c0df923925de04bc10d80cb104a026c28488c681bf028c4f580a319da04bc01180170436032c41282ad01be0d94289823311b5037e097821b0196209406f809b1371037e097821b0196209491c93c3140103763a480a28047008c097821b055a161c06e89671402144c01740ddade204ba011c0a30c7a1a7c17c808901ba4a5c0b981990046094a06ec0a3025e086c0658825019a037406f85d9037e46f40a8808501120be40b8863d08fa39945678451145e4a74313900682a3066c042414583a2270209dc47d153904be0bb816b0436028c09782f1028a091409d8f5b10390516051812f05e205dc0b5821b055a04ec8038223051616140de81950c8229740f580b31a52142447e413b814618f409d828d103a126c20d91c9043e39cc63081512f2a18b2097c17702d6086c065882b0dee0ab40518587025e20740a28087032a07940bf419584463d6a0bfc0a3055a032c41586f70b0e04bc0a28087083618f484491c925ea087cb1a8e7317ca5b220a2c587014618f40a2944903e505de0b5821b019620943f882ad014618f417c80890926158c05e416b84360ab406588250fe22cb49c0835b056e06fc40180a30ace165c0a641518ce22bfa09dc0cb027620ac37b82ad0c7a009c043881d028b106c76984510cfa11acafb8f6082775bdc40e412f996a028a093c2f70491028e1c68191019620943f882ad01465f4c99440a3871a064416680a281eb08ec04240a3afa6161c1c681911aba078405180cb104a1fc4156869f0b1a42c42b1860d01ea000413585c3259e2ad207ac38d0322161c34f82ad03c242c4306869b0c2a032c41287f10b1a158c6e080a3053e07ac0af909b04de35740f0832d215e2dcc70040a3814619041c68191055a032c41294170eda1fc42c38d5d2fa60adc2c6856323a64b3a051c38d02a2064204ec2ad03f502562c38095053e064409d868f0bee1a8c417879b2d4a2b9204ac0950bde26fa04ac68f0d4620944e28ad3024e2f7a03dcccf03de280203ac29f003201d454a8295050a1e5a03ac29f00321a3c03a807b0bde15c203dc29f003201d418c8b5b053e006403a82fd0d1e0c740df83170f2e370c41397cb0d4901d65e485111772086c20d8b6117bd01beb528bb8806b02cc2838c75157e1414b7889e4805f5b7448040299652) (q (ReplayFast.packedGroup 6 0x214011801f00660394493802d0196209491c80330046007c072831d037e004476a8657048e0be431b86bd0d3e5154129402d803e00b40708010805b004400f8023003200cc072831d008e1a7c32b82d5047e00b43098fd8805b0eac023802d0bd60064008801f004600cc072831d0d3e0b5497d882b0eba195c123823f037e08c40a38211102e3e3a016c011003e008c00c803301ca0c7434f82d50cae08fc00e831317c6441a011c01d004600cc00f801116b60be404489eb005a51240f28051009a021ca66402d8c6e161405e401f8066004435e869f003e001c6ae863501e9007e01980110472004400f80190d3e0244018878305aa00b406785dd017100c600880190aee070c016c69f003e006497d882b0dee209491c876d002202440df896b003a011c16a80010296010451d81ef1455007e00f8d5d002218d400f80330d7a1a7c07a8006803f004400c8091003e032c41586f7055a4c5c695960e803f004431985770066576400f830f2c7d007e01980110c661a7c00c80910aee035c3098049008601345b08085003e137c0cd811f02da079c582401f80660044319869f00320244024804d0d7a094a00ec03300220074016808d010a336c03780310456007a018ccdb012a18cc179837908fa3d048b99319056900b6016803104f609a40f0803305e600446278207118a0c941978d7901e100c600c80330062015434f860d005a00740088047006a07846ae82072cfe5a64190806b0b0603c202ac26b03fe09c4b4840358d3e001c016c011044a18dc019853d006a2c0c13c9367005a0dc201ac69f0032008c30680110c6e00c401982f302ca011c16a8d1b26aa2e42018c0110e9200d200ec011003a00c43a4801d006200d60088a3d070d007601982f30032004434f86330aee336c00e80730c26583c06b9084806700440198637003203240ad8055128206fc01a805d11aa4bec412923925de050448b405d8032540c00880330c6e03240ad8055006a011c4a081bf264e209491c92ef053a034c57940558022032402a808d006615dc8498fff0bba06fc01a8019042a4bea02ac0190d3e184c02380170c0200440648577006618dc00c9441037e056c57f92fb01662094282804fa472545a01ac023165200442bb803511e50106a5d92ef148100d657f881c8067011c2fe801925f620ac37b882524721db40088035012206fc0a58032806b008c5948e9b012e0a72019c8ed147e0a740698a92803300cc0428019004600d403480410d3e2dcc00340458c6e15f410f95d90c9a09da01ac019008a357400c8045006a00640278011008a0a34145827d0196209491c805d052e06fc4a0825b039e015202ec0231651015617c8297037e083a022c085009e0a3414486810032004435e8055050601740228ed280bb004402780550d7a0a2414686810d36006402e808905f227ac0cb94cc80bb006405140558032004404286350afa1af434f8a6d000e106c11d809c809f00640208d5d009e004431a857d0d361af408e80cb10561bdc1568085027634ac2be92cf0e3a12740628226809f0044065882b0dee1a6c15680190d3e18541064041802200a4019c01900e900a62be821f1909006602a8018803b1e0c2764019810a0044319857d2bb2004402786db01de004431980190afa00740148017008e180402780331daa1e0c0209317008601740a180b480bb18cc00c859f002e120c1d0890480830044023960f0c8240548e04033833e1b6c0088ed5008e18cc6ff80d70066010402e931702fa077c65283831eb6493421d80b30ac214140e2895680bb036c00840418c661af4193903326de5fa46524033808e005c30080110d7a0104843942503a6366c25f80331f3e020447a80bf02aa3f047f1404f808e00a400b860100220074319857d0d3e0b5402780412bb25092027c029002e004431980470c02013c268818910561d7434f82d5003206fc2be859f102a0174b0785c11262084202ec017008e18042688189105e1e6c25f869f05aa06bc98c805d262e200402180d480bb005c2688c0f00221a7cbee8a75062d013e00886330032011c00e8029002e180434f82d5009e167c353882b0eba06fc2be81692bb224ac02d8210809f005c31986bd1bfe01048ba942504f609346de80d08053011c34f8605010a00a402782d50bfa137c8ba404f809e021453d8010809f00442be8633003218141204029802215f4319860501ae0524a46801900525524032822880535f2c0088633003206fc0149015008e4c9c4129239009e1314a5d8b34809f52ec5994029802218cc00c9015037e4cbc0234019af6e04d2008c08500f20044182802900f218e400883791e8201dca4680930572011c065882510561db437b80dd014a072411e401180f200a404c8639002245cc67b846b0d7e08ec00c80cb10561bdc93340118132024c03c80290c72013c0088019026a08ec17b8b3d03be0a844dd92e9192d00460088093005201e431c869f00aa184cabd864f01320ae47518b850cee08ec13d914b13ae048c53340118d3e011c15c802901260154065882b0dee037403c861313ee20bc3cd875d104a48e43b68639074e193c00b8099028e10a429991fb004e06fc0d6829d019a004413d9135219608448a585b700ba2acc10b8c2881bb044459640998052024c03c80470572) (ReplayFast.packedGroup 6 0x1060d28004806b04d409b8f2a802f005c0a4813902c63c7a00bc0351e4e005c797403fa362056c79c4035829605648c8403383ba0b9a006c2f30c6e08947ab800d05d100860ff802101e500c66778d210a2e3472014cc9f03de2d7a00fc005289e1fc440887f90f361b5c18d87f70cb1006e00d801f1e32050c8c0401f825e056c78e401ba2fa3c5c0aa917a80233bd40a1910880132b1c59589a308162be2003d38b007d0016018805d000a00240034005800a007c00d8041002200cc01a806e8023001c023804f00ca015406280e30c72004200dc0070036021200fc007015a031c093400780ba02b403b800700d214140708b60800f001c03b801f00620394140801113d606fc9d98029014501de00f804100ee00c417c863d01ca02241408011010a020c0df92c0810756142c88343017d01de00f8077006600d602087170061007e0378035003d0156023851100a9020635889bb0cee180c30386970f7e057448a92bf013e49f460c4079884203a203ac2251fba0a445a891af05e20ba431b966d04d203844ec40739d8a3fe40a28ff080c33e6c82e814f1fbd016685181231db5008e0918f0a800b007c01a806105e655ac00f8005012a008c13d803505aa01d484e402385e60014039801f0c66123401a819d00b224fa00fc01f004501ce0428005000e01cc01a808100f21b2c0ce8083010e5e44a2940878a8a06749494083af221572039c6c1047601ca03cc2f303ba203417981dd044201e40028291004e4aac0ce800681030014043863f004500d636580050c6a00d2016c7830059008e0ee86c105e604b4040808327820bcc03c82210046153c95581f1004d020e1798083278203a2041c0810d820bcc09680050106008c2a7817125560234908954901ba023a046c2f328c60374136954e81070bcc9e04081800a1234179963724220ba433f96ea80f3034406f80e880e700140034061810e0772002c00500b3077400fc50500d1001602c8091010e0164179905f05e6523c02c800501060bcc00f831100f255ba00fc409003e018400882f31f56108413a8041295e0d5c2b3880d04e219d403985db01f2023430e843524a1018604c80598126081414786dc803f007c0728086803f018466d82f30d82077400f933b0dba153c955821d29f202d490882e906de1a0433a827504ce09c40748059011a0b5488a4061810207740304081800a0394040401f83ba0bcc04e801f004619f41aa863b06de462c40785a8813b0774059409983ba02460cd95f0810f141c282808680f30344074403f8186047200dc01b034a017200dc0cd0db657b40ce82f7000a05bc01f855f00f24a9c37e809f0036023c23e826704bd01e601f80cd2bda5b2c26f86db033a157c11d8449090500fe066819d05ee05bc01f95ed00f2029426f8129000a4b6406d823b04da001404c82750202001436d8ed5024e06ac4f0809d263a0242080c041061a00c4019806f02c201da06dc6bd25d65f14bef878b115e186c02040a5807e1514ba8409983c2012431c808e80f3033401f85451cee046cba8819d05ee03340b795ed007e00140ce86db05ee0cdcbb8823b04d2099413185450a66365499093cb272a5e4405280db020219c434e8631024a185431c816b00eb0264288807900ea0724023416b808200c401984eb00dd049631880410baa54dc6de87831962278404e8f4502490406002826904ca098c12c816b023a176c31882930c26028c04681b1230e169c080809d217505ae002823b04d20bdc36d816b02da1fa40939033046e33f430a809d011a42ea0b6c16b000a09a41318b45263a05b476a860b013a024604890b682db18fc020859511e223e40ad9196807f067417b816f2bda1b6c910816d066e5dc411d8d49007e4e24b2c929a82db57b4910819d000a0c3c0b6847d14b6023c00d898882db57b4910819d05ee05bc96c848327121124927823a82d704044f08575014505a60b489b10be62e3a0b4c5e90bbe26ba040c5030a0e02020b3c3ab08f5018e1d58062802f0eb400b4163876e005a0aec3b5002d056e1d9801682b30ee400b4155877a005a0a5c3c5002d017e02f801682930f3c00b4145877e005a0a1c3c9002d05061dd8016827717e400b41398786005a09bc3b1002d04d61e58016825f0ebc00b412b878e005a091c3cd002d04461e88016821f0e4400b40f5899a005a078c5ff002d03be273849c816713fc05940e98a0202ca070c41b0165037e20e80b281bb105c05940db89ee02ca06ac4f50165034624c80b2819f1afc05940cb8c660572064c693244d02d617980b4818b0174042850505ee095c059405d80ba144c03440bf8be2005a05ec9cf15c2308c5d0979d184d02e69c2812a816b0a445b240ad80e6144403440a5826e02ca008c0111a3d028e0088d22813b00443b1409980222a02049c0112ac1024600887ee811b0044b9c4087802231ea040c011192901e60088b0680ef0044514407580222a42039c011194501be0088be680d3004466a40658022270a02ec01112f9015600889ee809f00444c64047802227fa020c0111a4900d600884af2a5e347a019c011156d00c60088b2e805b18e41bb80ac804713f4059401f98a202ca00ec16301d100660668505053500460088023003e00cc072831d037e007400c80470bfa4bec02788248023)))) (q (q (ReplayFast.packedGroup 6 0x47d4002412780821152092c0411f39046e0209590822329340024105808229f2081c0411799040602085bc81f35d4400240f7a0060012079d075000903b6020979e81d3475c00240e3a7ca0012070c0412e6d037e0208be281bb01044c140db80825c5a06cd65500090356b28800481a34fcc00240c9a92e0012063d2450009031696e800481871aec00240bf97a2001205bc2d1000902d6270800481631acc00240ad8d5e0012052c6d70009028e34c800481431a5c002409f8082240a04ec041125102660208b9a812b010460740938082248a048c04117f5023e0208bf8811b010446f408b80820c4a044c04115c901f6301800480f3181c002407380822d22038c04104f501ae304800480c71ac400240618d72001202bc6b7000901460208a6e809b01045a5404b80823092024c0411851010e0208c20807b010452a403780822e82017ccf50751003e06c800480173f5c0028041005e00dc005860704ca3f2c01e824d047e182400482691ff633d40078ec507ce010c7f882672a960b442db8be31fc9003e017803d049e003c01b890b0142018c0028037001618240178cf504d23fec1328fcb007a08fc7e781a9049e003c11886ff0e021d8438690452b9a201c30b902f1fe500be7e2806f000a3f5c01e80370016181c30485dd009207445848b2b0aca196440887f10a263d3c017849315f1012600280370016181c1348ffb0c12346c1328fcb040216dc76283e71fe100f6020827b1fad00e62f98d1a8017001401b80852c721374a2e86991fae3fe401b8009001609940b482671ab23f2c7f2810305463ee201bc005006e3fe4099803d1fe205547628e5b007100f66de8039800a3fac01b8ff90266050c762812f1fe201f41c24037801200e46de85dd00123fc40398141006d00e67f5813502563b1401bc11b1fe9002e00280370aea1a5c0054037800a010401b8ff91b120024132827b04d2099c7e595eb1ff63f942d8803926ca0b44a5a8be280730014b2b867f0ce20614a3c4037808200dc045863b04f500de7fc8ec500e604d48f48fea8057010460a402785e60774174401d800a002479c86b11e6d0026002804b003a18243038009215a01bc0139171006e07440158d1a806f0014013917100960074004806f0c0e2cac015d10d04ca000416485b707ce457a013c269221900768b7806f001200748564009800a012ca9280050096009c8b7860919ea51240048e6900564a6cba7869909c600dc8b683a91c620d6406a8156806f001402584e322d6009c8b7860919ea00dc25883a922bd00de675910d000a012c013916f0c1233d4134826522e200041d481da80570014025802722de18240159445000240a467a81e10012138c8b58f4703ca06bc0d9803922da0ea4821915f096a00dc32786372c6900e68798001205208c40c384b3006e193c30b90450eca09d4946899501d900de67591711f0600e40f785be805700140258e690d32138c7a3815703ca06b47924027800a012c2ee8f5100124a6ca228001221a09a48b882670b6226545c94009a21a0014020804b2a4a138c0048071004e511400086b90cea45bc13d8269047e45c417582670b622f8c8a74027801245bc856806f003b080c143910c80130104046800921e6098c88640098462009c856804b20ba069c03780090002015c164910d07e60f9c026915722be099c01e833f229e04143b288308013001402080270096138c8b5952500120b4c36682f10d6e1a6413881ff0042453c0129029179a0ea481a4009800a009c856804b0c12138ca9286cb0c6e18f435b864f0ce61a648b881ff003a00940e8807900122cb2013c0050096182467a944903c2012401381a3035e43cc0158041000a012c304944919ea012401381ad0002015c0d790f3034607841b7823109c645ac82e83f307ce455c8af833f009a00dc082813f0eca1eac4189629229e45b418993450a5d00de01b8f9b049e4432026c0b7016240a407b8fde805708c4025905d1e1a443412782671f36453c050802b10624d4c0314049800a012c271916b20ba01ac0288049009a3c348ab8f9b00c23f7c05092cc80970014098800501121a5c35b86cb0d9a012c96c8b3d25820104046c27b2219012e002808917a245ac786815522be171c000814322ae48742d68da71a7242b4164804b273e3e6c93a86ff1b9102268b5808d011e0224786408f811a2594036408da2be45ac0a081551e1a04bc8b78e5b22ad02260a191e922ad021e002808702aa05148a3859f0d5605d44a84087800a44c408891350b3e1aac0ba88e88107010411740598082078404b827b00b201da037ca0100de142c50c40778082078404b827b214901be804800509c22804bf28005008201bc4d19345136a1b5c4ea8083138a252c13d8076810708d4a978a1e80ef01041899591223a129c88b406f800a01049a289b513461b5c4ea97e72ea2111421d8447022e0dcc4e283132b2206ec4c7827b2d023e448ff4069810a0196500805d1612001402080652e2e2dbc36b80691996030466791d1002a2a4c669863b014e0bc411282bc80d3001413f85f31322074404d960d01fa1dec4088ccf0fea1964a2e814b0b250196002804116de303c03280c9199e0304a728cca80cb01047018c0e80bb06040024055815e5f02027c28104fe2cfa023c13b268d) (q (ReplayFast.packedGroup 6 0x8c004827f00de04cc060866f01e2011401d81c92a761dec3ae80490042016c104402180de0004060803b039204cc33880270b4e1e0c010403b8bd22aca013c00100de0304078837d001204cc3378045009e01c40138633068a193c01d851114cd009e01194bb0eea1dfc099868904fe0304004866f000201bc078804500920a9402780a5026e4c5c013404f8bd2327a013c2fb00ba14442838065004e036a024c06f00ba01ec2888028800301c4004806f1cae02140528133018219cc33880490c7227dc02296f9018e035c1d1801b03be00047814049804609fc0378aed149203e4a9d846b286d01164fb801127220de4a46867d0ce2073405c4023810a017403780b50266028433880231722041c1af846b01f1008e5c985e916f22dbc6198011074e0a9c011403f802a347201ac085018200d42888b5c806b02140608b688057025c0934025815e4d5a011c10f236500767a594ba8003021c000401b96ce000200bc0c50001004e05680008017018c00040058002006c002801700f2045403e80630b5a0e04009825d0b8e002c0118025005601c4133826304620114a57801d1e2e3bb447d815f054603fc764401d8246467c87b91930352573430d8463003900ae77c81232249009687081231dc5008e000800b002e018c03c807d00360e048938001002e01e408a801b00fa0e04009800b00c64694002825d0b8e438c8cc845d0b5a01c413390f9046201140d494af232a573430d801d8ed21e44325400b8002005c0318079022a001403e801b070209742e380130046002c0a58f011dce3cf4038826704c608c40228ef1295e06a4799901d2c665732005c0010046005c03e8079003627740318115000a0e0412e85c700261774005913f003a43948df807104ce017c0229103230a52bc07f91b704c202f2011c01700fa01e400d800500ce002c25580808037000400b801b004a01a4031800500f2045405080b70116008c0a2813e804b000400b8079000a045403e80ad00c6029c02c401b8272001600b80790906000400b8079015a0284002801b014e02dc011c08b031a096200dc001002e4bc403c846b022a01f403185dd0316008c0f0801b214a050c76d40238002005c03e81e100f24bc4002846b0bba062c0fc801b97960372002c001002e01e48fb80630bba062c07f800525e2006c8b38fb31ea6407a00dc46b179600aa002c0010036005c0568079022a0014222812d00fa5c3c031897f1aae0d6c07f80b723ee177405082f9014e075c09e82930166022c077811d0ac6008c15f8505195d008e08d80ed0282036c7ae80e08037000408580ff016e005c03c91f7022a01f4056806302a2008c053808b003604c405d80ed0282036c0698fb68047000400b8079022a018c2ee92f1007d0016000807900c626ec002878f025e1efa00bc0010232028400b401380f217042418012804302d405c401781d602c2009c00104ba018c00b8034802301ac7ff40018002002605a8084800300840048011017e01bc01180610186028c1328001004a07bc5bc8b8d0982004a012cd0f19d62e4c260807a80470214004806b0bba008400880bf04d201c4037811104ce0994000802303de2b1c5c881d1299e12a400940239656012468d8b932b1653946908b5101bd008604280210bba030a010c00922ea01ac00880bf04d201c403780850222099c8a880211a362e4c06f8b511a42562c59540218022002405f826504d2055c8a14009801239b40088085014a030c02b80a104ca01c4134860f074e2a6c8a18ce2801300440378021010a0294061811100ae099433786710002008c0048483024a01c430782670192512c053824d00da004c0898b8680470214061802100ce0574011971100da25948aa40118022008605080eb00ad00460108025009e443c03a910b24ae004496c91e31cb6113c121800880eb05740978155001244243c08ef4809f00940108b2b009201bc0358d1b0136041c3ca80fb08d60c6c687802f83160352010c021004b030c0424021804a01ac0378021000207bc017805b02c100be017802500d6020c0378021000207bc9d38159037e09d43278085022203645638b9100ea013c9d9402f804a01ac037802107ce00bc9d3402582b60086138827304d604840ff8025222a008430783a3029e442a010d107221e07fc0da802504d601ac0418fdd0752008483b810282c3048456380fd1721056e037800103de443c042811116f20a9c0094011a3d200420acc001222a16dc885408383c2025c04140bf80f202fa0a7d60f00d6043c0a74157874e0ea403583e719ea5464037402382b2055c711802322c105660ac806702463c220acd15902963c3a0abc15d02b23c3a0a7c64319dd05260608084827f052409f812302ba3c620a4cf1b22fe05548c241458a2603b20a0d5dd011104fe78e815923010486088808482270a9c08140eb814a021201fc03f022604840ad80ea822704bc0a18efa807f3be48918155224d00d60898035007d044e791919d028a4632005c08500160024089810b01a904e607c8084817b3b2c0a1903c8177036c05780e0810302ec6654041808202f2002c0410102001208bc1170009030606080048243048400240eb81d60012073c0e7000904de1a68004826b0ac400241339f2a0012098c041043104ae0ea80048253) (ReplayFast.packedGroup 5 0x5c0c74015801a0402008c05d013d003600e805d0022244c008801f002601bc00e805d001a08b400a80ed019625ea008c0eb002601bc02e800d0c7600c42d682f902ca00440f7833326750046009800d01ca0174619400d803a001c4ba805d003e01bc0098007172200441168015037e0bec070800d1a3900760a3801c802701bc009801f00720174013802b23a2027a015c0390026007c0e48071000200ac0344039802623b4013c013003b144c034401380ba03ac0378007003e004c00e8a5300a257f452f952f14910076037801f000201c40e491d116de00ac0264013956247445c84007803e001c037957f00ba2dba003c05d003e007406980071226000400985ad0b0e008c00380850a222c5423e8b5e803b007ca7d806e800f007c03785650bc6074400e927703de07442f184a50bb2001a00fc01f00dd008e3078000803f000400f807d1656021402e8023158e2b4c00a8b2d0c66009a00fcb29011200042ee800b007600e403c8a3f1656007c0424039961202bc01d8001001617742c38077012e28fc9ab8123007100ee01f8001007601e42ee8089161221bc595858b0ff21fc43cd88112b4e19643238317063602ac0f187c90a22142c0b3403f80760d6c584836715f202147a4814c807700ec0578b088077161c0a6805d161200ec1538b1280770004009800b007607d40dd8141011639ea01dc0010702302424180e2807304ec023944d00fd00c60358000805f11ac09c402b801600a414e84a9095a42946a091268053021400585dd0ef648e437b87950cb20c6c235802e80431444048400180ba01bc0008ac700422cb400a8b2b014204cc042402180020174010863300462b4c0428027822e0532011c089158e01bcafe8149165500860378001165217cc015808501b20532000c0010109004603781ef0bd25c0c003c75904150006000802300de04cc050800700e2078404b90a70076474401c400782660284011806f000e03640088ccf002a334a008c00701b204cc0508001004601bc008803f1a3500460378023000204cc050800701b209fc0e885f32b1600c2003c13301420004011827f00de019428989752c1a25e2000c02300de0024000863b000e029409980c1018e19bc33881bf01e60194a5d877b0eba00448e181c6802303c40088511009d001e000806f000e0084013850b0bd2333a013c001004257ac02e800703fe00244b880e52ab601bc02e80270982439c2868028804f14346404021800e008c037805d0086343c1168015020a032c68940078c76002409580e901a20d1c8c581290aea039c36180a10326001402e81f7000e047a000c0850002))) (q (ReplayFast.packedGroup 4 0x11ac01080cf0bba007c00895830052196417d92f905320a7420c827d0066260400a8bb480430004005808501aa11ac28285dd019a0a6cac1805d01c1006e009801f003601ba00ec0010016007c0378023000a021408480d48037332c0178106803303ac09a401781d6006a00ac0eb0375004ebc9802301d60214000800b003e0014037856108d601940e880010bba0092008c06f01d600042ee804b00260254003801f03a200440578079002a08d4020825b00e2078425380f6802b00040258095002202bc03c80070a260272008c0eb003e012c0e880010bba004c04a80072f82164c3fc877d002201e401b823529020272008c01f0096004c00085dd03a2164c3fc877d0046001400a81d1012a264414e80cd01a64a5c008401581d6008c002804b0002177400f81d10b261fe43be87732f82004c214809500e2078414e80d3002a00f411a808c802b000404a823d01ee419c07a8de48027012c04a8013015e007c00a806f03a20154002802b0132144c04980010bba164c3fc877d00320a7200ac0230027000404a800700f20082006c05d0039001e02e80270026005417c800d00de001c2d6807303de00e436086c5002e03840b28e14807303ac0068027000e004c00a81bb011e00ae2888094804f01740758013002a03940188a9b003b) (q (ReplayFast.packedGroup 3 0xe0068d1b001201bc006801f199e0044029809b020e1e5440880a9062e0c6cad3817b0a861174289800280130024002800d00de006400f800701fa346a006c031000b001c0098005000201f40068085002e03cc4a1401780360014000807d000e005c559401b8026017400280070069005e002801f00de004c000807d000e548c64f877b0dee0432009c00500ba0214000807d000e18e40098071005a0e8c00d811701be022c00b401b800a000403e800719c5005e04280010016447488c812f02aa445c00b8ef680270014000807d000e03946714005803a008c000806f0016006c002801300220214282851101aa) (ReplayFast.packedGroup 0 0x140078007199e071c0068003199e00240a98001001601dc00a8511193d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38570 : (runProg 6 (evenMask 217) (s38570,get4 s38570 0) p38570).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h46 h56 h63 h64 h76 h84 h87 h90 h106 h107 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s38570 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3801,Z7176,(R u1 Z3 1)⟩,⟨Z973,(R (R (R (R Z5156 u63 63) u84 84) u106 106) u127 127),Z973,Z973⟩,⟨Z1867,(R (R Z5608 u106 106) u107 107),Z1867,Z1867⟩,⟨Z2686,Z6374,Z2686,Z2686⟩⟩,⟨⟨Z272,(R Z4387 u107 107),(R Z7445 u28 28),Z272⟩,⟨(R u57 Z1242 57),Z5266,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R (R Z5724 u63 63) u107 107) u127 127),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u121 Z2963 121),Z6600,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z579 76),(R (R (R Z4951 u63 63) u90 90) u127 127),Z7676,(R u76 Z579 76)⟩,⟨Z1559,(R (R Z5376 u90 90) u106 106),Z1559,Z1559⟩,⟨(R Z2346 u110 110),Z5833,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3352,(R Z6835 u24 24),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z719 7),(R Z5059 u84 84),Z7778,(R u7 Z719 7)⟩,⟨(R Z1759 u106 106),Z5486,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u121 Z2548 121),(R Z6128 u24 24),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3574,Z6959,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R Z7245 u24 24),(R u65 Z31 65)⟩,⟨Z1054,(R Z5185 u84 84),Z1054,Z1054⟩,⟨(R (R Z1920 u69 69) u103 103),(R (R Z5637 u63 63) u127 127),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6456 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4539,(R Z7515 u24 24),(R u7 Z335 7)⟩,⟨Z1355,Z5288,Z1355,Z1355⟩,⟨(R u46 Z2141 46),(R (R Z5749 u63 63) u127 127),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6664,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z595 76),Z4979,(R Z7704 u24 24),(R u76 Z595 76)⟩,⟨Z1639,(R Z5401 u90 90),Z1639,Z1639⟩,⟨Z2423,(R (R Z5865 u63 63) u127 127),Z2423,Z2423⟩,⟨Z3412,Z6857,Z3412,Z3412⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R (R Z5086 u84 84) u90 90),Z7812,(R (R Z808 u72 72) u79 79)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),Z5516,(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨Z2605,(R Z6190 u24 24),Z2605,Z2605⟩,⟨Z3633,(R Z7000 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4079,(R Z7296 u24 24),(R u65 Z63 65)⟩,⟨Z1105,Z5208,Z1105,Z1105⟩,⟨Z1957,(R Z5666 u106 106),Z1957,Z1957⟩,⟨Z2825,(R Z6506 u24 24),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4731 u63 63) u127 127),(R Z7579 u24 24),(R u65 Z424 65)⟩,⟨Z1388,(R Z5320 u90 90),Z1388,Z1388⟩,⟨Z2243,(R Z5770 u106 106),Z2243,Z2243⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6725,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5006,(R Z7725 u24 24),(R (R Z649 u69 69) u79 79)⟩,⟨(R u1 Z1666 1),Z5431,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u46 Z2469 46),Z6004,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3469,Z6884,Z3469,Z3469⟩⟩,⟨⟨Z866,(R Z5111 u84 84),Z7848,Z866⟩,⟨Z1829,(R Z5545 u106 106),Z1829,Z1829⟩,⟨Z2645,Z6248,Z2645,Z2645⟩,⟨Z3689,Z7079,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4231,(R Z7360 u28 28),(R Z162 u12 12)⟩,⟨Z1128,Z5235,Z1128,Z1128⟩,⟨(R u7 Z1992 7),Z5696,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),(R Z6538 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4925,Z7607,(R (R Z491 u90 90) u106 106)⟩,⟨Z1487,(R Z5347 u90 90),Z1487,Z1487⟩,⟨(R u76 Z2287 76),(R Z5798 u107 107),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3318,(R Z6808 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z683,(R (R (R Z5028 u63 63) u107 107) u127 127),(R Z7750 u28 28),Z683⟩,⟨Z1723,(R (R Z5464 u106 106) u107 107),Z1723,Z1723⟩,⟨(R Z2506 u110 110),(R Z6060 u24 24),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3517,Z6900,Z3517,Z3517⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5136 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1851,Z5577,Z1851,Z1851⟩,⟨Z2668,Z6316,Z2668,Z2668⟩,⟨Z3742,(R Z7133 u28 28),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3823,Z7200,(R u1 Z7 1)⟩,⟨(R (R Z991 u24 24) u28 28),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R (R Z991 u24 24) u28 28),(R (R Z991 u24 24) u28 28)⟩,⟨Z1871,(R Z5612 u106 106),Z1871,Z1871⟩,⟨Z2706,Z6400,Z2706,Z2706⟩⟩,⟨⟨Z293,Z4427,Z7459,Z293⟩,⟨(R u121 Z1274 121),(R Z5270 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2083,Z5728,Z2083,Z2083⟩,⟨Z3018,Z6624,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z583 76),(R Z4956 u106 106),(R (R Z7689 u24 24) u28 28),(R u76 Z583 76)⟩,⟨(R (R Z1579 u23 23) u63 63),(R (R (R (R Z5381 u63 63) u90 90) u106 106) u127 127),(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5841,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3359,(R Z6840 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z725 7),(R Z5066 u84 84),Z7791,(R u7 Z725 7)⟩,⟨(R Z1763 u106 106),Z5490,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2576,Z6152,Z2576,Z2576⟩,⟨Z3594,Z6975,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z35,Z3861,(R Z7252 u28 28),Z35⟩,⟨(R u87 Z1062 87),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u87 Z1062 87),(R u87 Z1062 87)⟩,⟨Z1924,(R (R Z5646 u63 63) u127 127),Z1924,Z1924⟩,⟨Z2766,Z6472,Z2766,Z2766⟩⟩,⟨⟨(R u7 Z341 7),(R Z4575 u106 106),(R Z7521 u24 24),(R u7 Z341 7)⟩,⟨(R Z1365 u28 28),Z5294,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2149 46),(R (R Z5755 u106 106) u107 107),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3103,Z6682,Z3103,Z3103⟩⟩,⟨⟨Z599,Z4986,(R Z7709 u24 24),Z599⟩,⟨Z1646,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1646,Z1646⟩,⟨(R (R (R Z2449 u79 79) u103 103) u107 107),Z5964,(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R (R Z2449 u79 79) u103 103) u107 107)⟩,⟨Z3420,Z6862,Z3420,Z3420⟩⟩,⟨⟨(R u1 Z823 1),(R Z5091 u84 84),Z7821,(R u1 Z823 1)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R Z5522 u106 106),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨Z2611,Z6202,Z2611,Z2611⟩,⟨Z3642,Z7014,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4119 u63 63) u127 127),(R Z7322 u28 28),(R u65 Z67 65)⟩,⟨Z1109,(R Z5213 u107 107),Z1109,Z1109⟩,⟨Z1966,(R Z5672 u107 107),Z1966,Z1966⟩,⟨Z2837,(R Z6514 u24 24),Z2837,Z2837⟩⟩,⟨⟨(R u65 Z431 65),(R Z4910 u84 84),(R Z7584 u24 24),(R u65 Z431 65)⟩,⟨Z1392,(R Z5327 u90 90),Z1392,Z1392⟩,⟨Z2248,(R Z5777 u106 106),Z2248,Z2248⟩,⟨(R u126 Z3200 126),Z6756,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z653,(R (R Z5012 u106 106) u107 107),(R Z7729 u24 24),Z653⟩,⟨(R u65 Z1692 65),Z5437,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2487,Z6016,Z2487,Z2487⟩,⟨Z3475,Z6888,Z3475,Z3475⟩⟩,⟨⟨Z875,(R (R Z5117 u84 84) u106 106),Z875,Z875⟩,⟨Z1833,(R (R (R Z5550 u63 63) u106 106) u127 127),Z1833,Z1833⟩,⟨Z2651,Z6260,Z2651,Z2651⟩,⟨Z3696,(R Z7097 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4283 u90 90),(R Z7412 u24 24),(R Z166 u12 12)⟩,⟨(R u87 (R u71 Z1165 71) 87),Z5240,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u7 Z1997 7),Z5703,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2951 121),(R Z6552 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4931,(R (R Z7633 u24 24) u28 28),(R Z515 u12 12)⟩,⟨Z1497,(R (R Z5353 u90 90) u106 106),Z1497,Z1497⟩,⟨(R u46 Z2299 46),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3323,Z6816,Z3323,Z3323⟩⟩,⟨⟨Z692,(R (R Z5035 u63 63) u127 127),(R Z7757 u28 28),Z692⟩,⟨Z1734,(R Z5468 u106 106),Z1734,Z1734⟩,⟨(R u57 Z2515 57),Z6076,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3525,(R Z6922 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5141 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1855,Z5587,Z1855,Z1855⟩,⟨(R u56 Z2673 56),Z6332,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3756,Z7145,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3827,(R Z7217 u28 28),(R u1 Z14 1)⟩,⟨(R (R Z996 u24 24) u28 28),(R Z5172 u84 84),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨Z1894,(R Z5618 u107 107),Z1894,Z1894⟩,⟨(R Z2716 u84 84),(R Z6410 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z4475 u106 106),Z7466,(R (R Z297 u69 69) u72 72)⟩,⟨(R u121 Z1280 121),(R Z5275 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),Z5733,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3032 57),Z6636,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z587 76),Z4960,(R (R Z7694 u24 24) u28 28),(R u76 Z587 76)⟩,⟨(R u87 Z1590 87),(R (R Z5388 u90 90) u107 107),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5848,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3376,(R Z6845 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5073 u84 84) u90 90),Z7801,(R Z779 u12 12)⟩,⟨Z1773,(R (R Z5498 u63 63) u127 127),Z1773,Z1773⟩,⟨(R (R Z2585 u54 54) u58 58),Z6164,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3613,(R Z6983 u24 24),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,Z7261,(R u1 Z39 1)⟩,⟨Z1076,(R Z5196 u90 90),Z1076,Z1076⟩,⟨Z1931,(R Z5654 u107 107),Z1931,Z1931⟩,⟨Z2771,Z6488,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4619 u63 63) u107 107) u127 127),(R Z7529 u28 28),(R u1 Z392 1)⟩,⟨Z1373,(R (R Z5302 u63 63) u127 127),Z1373,Z1373⟩,⟨Z2194,(R Z5761 u106 106),Z2194,Z2194⟩,⟨Z3117,Z6700,Z3117,Z3117⟩⟩,⟨⟨Z623,(R Z4993 u107 107),(R Z7714 u24 24),Z623⟩,⟨Z1653,Z5419,Z1653,Z1653⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),(R Z5986 u24 24),(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127)⟩,⟨Z3427,Z6868,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z845 65),(R Z5097 u84 84),Z7825,(R u65 Z845 65)⟩,⟨Z1821,(R Z5532 u106 106),Z1821,Z1821⟩,⟨Z2620,Z6222,Z2620,Z2620⟩,⟨Z3649,Z7025,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4185 u63 63) u84 84) u127 127),Z7342,(R u65 Z71 65)⟩,⟨Z1115,Z5217,Z1115,Z1115⟩,⟨(R Z1974 u110 110),(R Z5678 u107 107),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u56 Z2884 56),(R Z6522 u24 24),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z450,(R Z4914 u84 84),(R Z7589 u28 28),Z450⟩,⟨(R u76 Z1430 76),(R Z5334 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2256,(R Z5784 u106 106),Z2256,Z2256⟩,⟨(R u126 Z3206 126),Z6771,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u46 Z659 46),(R Z5016 u106 106),(R Z7737 u28 28),(R u46 Z659 46)⟩,⟨(R u65 Z1700 65),Z5447,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2497,Z6028,Z2497,Z2497⟩,⟨Z3501,Z6892,Z3501,Z3501⟩⟩,⟨⟨Z879,(R Z5123 u84 84),Z879,Z879⟩,⟨Z1838,Z5561,Z1838,Z1838⟩,⟨Z2660,Z6276,Z2660,Z2660⟩,⟨Z3716,(R (R Z7118 u24 24) u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4311 u63 63) u90 90) u127 127),(R (R Z7434 u24 24) u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5248 u106 106),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u56 Z2042 56),(R Z5709 u106 106),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2955 121),(R Z6568 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4940 u90 90),(R Z7642 u24 24),(R u76 Z522 76)⟩,⟨(R u126 Z1535 126),(R (R Z5363 u90 90) u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2310,(R (R (R Z5816 u63 63) u107 107) u127 127),Z2310,Z2310⟩,⟨Z3327,Z6825,Z3327,Z3327⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z5041 u63 63) u127 127),(R Z7762 u28 28),(R Z702 u110 110)⟩,⟨Z1738,(R Z5473 u107 107),Z1738,Z1738⟩,⟨(R u57 Z2524 57),Z6092,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3531,Z6930,Z3531,Z3531⟩⟩,⟨⟨(R Z938 u23 23),(R (R (R Z5147 u63 63) u84 84) u127 127),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1859,(R (R Z5597 u63 63) u127 127),Z1859,Z1859⟩,⟨(R u56 Z2678 56),Z6348,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3776,Z7153,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3832,(R Z7240 u24 24),(R u1 Z18 1)⟩,⟨(R Z1046 u23 23),(R (R (R Z5177 u63 63) u84 84) u127 127),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1903,Z5632,Z1903,Z1903⟩,⟨Z2732,Z6440,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z306 7),(R Z4515 u106 106),(R Z7491 u28 28),(R u7 Z306 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5284 u63 63) u107 107) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z5741,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3048 121),Z6646,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4969 u106 106),(R Z7698 u24 24),(R u76 Z591 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5395 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2401,Z5855,Z2401,Z2401⟩,⟨Z3385,Z6849,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z796 76),(R (R (R Z5078 u84 84) u90 90) u106 106),Z7808,(R u76 Z796 76)⟩,⟨Z1789,Z5509,Z1789,Z1789⟩,⟨Z2590,Z6178,Z2590,Z2590⟩,⟨Z3617,(R Z6993 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4051 u84 84),Z7276,(R u1 Z43 1)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z5202 u90 90),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u46 Z1942 46),(R (R Z5662 u63 63) u127 127),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u126 Z2815 126),(R Z6498 u24 24),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4647 u63 63) u127 127),Z7555,(R u65 Z415 65)⟩,⟨Z1381,(R Z5316 u90 90),Z1381,Z1381⟩,⟨Z2210,(R Z5766 u106 106),Z2210,Z2210⟩,⟨Z3121,Z6712,Z3121,Z3121⟩⟩,⟨⟨Z635,(R (R Z5001 u63 63) u127 127),(R Z7718 u24 24),Z635⟩,⟨Z1657,Z5424,Z1657,Z1657⟩,⟨Z2461,Z5996,Z2461,Z2461⟩,⟨Z3443,Z6876,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5105 u84 84) u106 106),Z7834,(R u65 Z854 65)⟩,⟨Z1825,(R (R Z5541 u63 63) u127 127),Z1825,Z1825⟩,⟨Z2634,Z6232,Z2634,Z2634⟩,⟨Z3663,Z7048,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4211,(R Z7354 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,Z5228,Z1121,Z1121⟩,⟨(R u7 Z1984 7),Z5689,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R Z6530 u24 24),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4919 u84 84),(R Z7593 u28 28),(R Z462 u12 12)⟩,⟨Z1461,(R (R Z5342 u90 90) u106 106),Z1461,Z1461⟩,⟨(R Z2267 u12 12),(R Z5792 u107 107),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 Z3303 126),Z6791,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u46 Z670 46),(R Z5021 u107 107),(R Z7744 u28 28),(R u46 Z670 46)⟩,⟨Z1706,Z5456,Z1706,Z1706⟩,⟨(R Z2501 u110 110),Z6044,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3509,Z6896,Z3509,Z3509⟩⟩,⟨⟨Z887,(R (R Z5128 u84 84) u106 106),Z887,Z887⟩,⟨Z1847,Z5568,Z1847,Z1847⟩,⟨Z2664,Z6300,Z2664,Z2664⟩,⟨Z3727,(R Z7124 u24 24),Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4365 u63 63) u127 127),(R Z7440 u24 24),Z267⟩,⟨(R u87 Z1210 87),(R Z5258 u106 106),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u56 Z2049 56),(R Z5713 u106 106),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u121 Z2959 121),Z6584,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4945 u90 90),Z7663,(R u76 Z575 76)⟩,⟨(R u126 Z1546 126),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2339,(R (R Z5822 u63 63) u127 127),Z2339,Z2339⟩,⟨Z3337,(R Z6831 u24 24),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5050 u63 63) u127 127),(R Z7766 u28 28),(R u7 Z710 7)⟩,⟨Z1750,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1750,Z1750⟩,⟨(R u121 Z2541 121),Z6112,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3566,Z6940,Z3566,Z3566⟩⟩,⟨⟨(R Z943 u23 23),(R (R Z5151 u84 84) u106 106),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1863,Z5602,Z1863,Z1863⟩,⟨Z2682,(R Z6360 u24 24),Z2682,Z2682⟩,⟨Z3783,Z7165,Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3803,Z7179,(R u1 Z4 1)⟩,⟨Z974,(R (R Z5158 u84 84) u107 107),Z974,Z974⟩,⟨Z1868,(R Z5609 u106 106),Z1868,Z1868⟩,⟨Z2694,Z6380,Z2694,Z2694⟩⟩,⟨⟨Z290,Z4391,(R Z7446 u28 28),Z290⟩,⟨(R u57 Z1244 57),(R (R Z5267 u63 63) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5725,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u121 Z2964 121),Z6602,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z580 76),Z4953,Z7678,(R u76 Z580 76)⟩,⟨Z1565,(R (R Z5377 u90 90) u106 106),Z1565,Z1565⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z5834 u63 63) u127 127),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3353,(R Z6837 u24 24),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z720 7),(R Z5060 u84 84),Z7779,(R u7 Z720 7)⟩,⟨(R Z1760 u106 106),(R (R Z5487 u63 63) u127 127),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 Z2550 121),(R Z6130 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3579,(R Z6960 u24 24),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R Z7246 u24 24),(R u65 Z32 65)⟩,⟨Z1056,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1056,Z1056⟩,⟨(R (R Z1921 u69 69) u103 103),Z5638,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z2748,Z6460,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4555 u106 106) u107 107),(R Z7517 u24 24),(R u7 Z336 7)⟩,⟨Z1358,Z5290,Z1358,Z1358⟩,⟨(R u46 Z2143 46),(R (R Z5752 u63 63) u127 127),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6668,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z596 76),Z4980,(R Z7705 u24 24),(R u76 Z596 76)⟩,⟨Z1640,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1640,Z1640⟩,⟨(R Z2425 u63 63),(R (R Z5868 u63 63) u127 127),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3413,Z6858,Z3413,Z3413⟩⟩,⟨⟨Z811,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z7813,Z811⟩,⟨(R (R Z1814 u67 67) u103 103),Z5517,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2607,(R Z6192 u24 24),Z2607,Z2607⟩,⟨Z3635,Z7004,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4083 u106 106),(R Z7297 u28 28),(R u65 Z64 65)⟩,⟨Z1106,Z5210,Z1106,Z1106⟩,⟨Z1960,(R Z5668 u106 106),Z1960,Z1960⟩,⟨(R u56 Z2826 56),(R Z6508 u24 24),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4904 u84 84),(R Z7580 u24 24),(R u65 Z427 65)⟩,⟨Z1389,(R Z5321 u90 90),Z1389,Z1389⟩,⟨Z2244,(R Z5772 u106 106),Z2244,Z2244⟩,⟨(R u126 Z3195 126),(R Z6737 u24 24),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z650 u69 69),Z5007,(R Z7726 u24 24),(R Z650 u69 69)⟩,⟨(R u1 Z1668 1),Z5432,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2472,Z6008,Z2472,Z2472⟩,⟨Z3470,Z6885,Z3470,Z3470⟩⟩,⟨⟨Z868,(R Z5113 u84 84),Z868,Z868⟩,⟨Z1830,(R Z5546 u106 106),Z1830,Z1830⟩,⟨Z2646,(R Z6252 u24 24),Z2646,Z2646⟩,⟨Z3690,(R Z7084 u24 24),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4251 u63 63) u127 127),Z7379,(R Z163 u12 12)⟩,⟨(R u87 (R u71 Z1158 71) 87),Z5236,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u7 Z1993 7),(R (R Z5697 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6542 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z493,Z4926,Z7608,Z493⟩,⟨Z1490,(R Z5350 u90 90),Z1490,Z1490⟩,⟨(R u76 Z2288 76),(R Z5800 u107 107),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3319,Z6810,Z3319,Z3319⟩⟩,⟨⟨Z684,Z5029,(R Z7751 u28 28),Z684⟩,⟨Z1724,(R Z5465 u106 106),Z1724,Z1724⟩,⟨Z2507,(R Z6062 u28 28),Z2507,Z2507⟩,⟨Z3519,Z6919,Z3519,Z3519⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5137 u63 63) u84 84) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1852,(R (R Z5580 u63 63) u127 127),Z1852,Z1852⟩,⟨Z2670,Z6320,Z2670,Z2670⟩,⟨Z3750,(R Z7135 u28 28),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3824,(R Z7204 u24 24),(R u1 Z9 1)⟩,⟨(R (R Z992 u24 24) u28 28),(R Z5166 u84 84),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z1879,(R Z5613 u106 106),Z1879,Z1879⟩,⟨(R Z2713 u120 120),Z6404,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4467 u63 63) u127 127),Z7463,(R (R Z294 u69 69) u72 72)⟩,⟨(R u121 Z1276 121),(R Z5271 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2086 57),Z5730,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3020 57),Z6628,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4957 u107 107),(R (R Z7690 u24 24) u28 28),(R u76 Z584 76)⟩,⟨Z1580,(R (R Z5382 u90 90) u107 107),Z1580,Z1580⟩,⟨(R u62 (R u46 Z2360 46) 62),(R (R Z5842 u63 63) u127 127),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3372,(R Z6841 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z758,(R Z5067 u84 84),Z7792,Z758⟩,⟨(R Z1764 u106 106),Z5492,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6154,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3609,Z6976,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3862,(R Z7255 u28 28),(R u1 Z36 1)⟩,⟨(R u87 Z1064 87),(R Z5193 u90 90),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z1925,(R (R Z5649 u63 63) u127 127),Z1925,Z1925⟩,⟨Z2767,Z6476,Z2767,Z2767⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4587 u63 63) u106 106) u127 127),(R Z7522 u28 28),(R u7 Z343 7)⟩,⟨Z1369,(R (R Z5297 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2151,(R (R Z5757 u106 106) u107 107),Z2151,Z2151⟩,⟨Z3106,Z6688,Z3106,Z3106⟩⟩,⟨⟨Z609,(R (R Z4990 u63 63) u127 127),(R Z7710 u24 24),Z609⟩,⟨Z1649,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1649,Z1649⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),Z5968,(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨Z3422,Z6864,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5092 u84 84) u106 106),Z7822,(R u1 Z825 1)⟩,⟨Z1818,(R Z5523 u107 107),Z1818,Z1818⟩,⟨Z2612,Z6206,Z2612,Z2612⟩,⟨Z3644,Z7016,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4127 u84 84) u90 90),Z7336,(R u65 Z68 65)⟩,⟨Z1112,Z5214,Z1112,Z1112⟩,⟨Z1969,(R Z5673 u107 107),Z1969,Z1969⟩,⟨(R (R Z2851 u23 23) u63 63),(R Z6516 u24 24),(R (R Z2851 u23 23) u63 63),(R (R Z2851 u23 23) u63 63)⟩⟩,⟨⟨Z436,(R (R Z4911 u84 84) u106 106),(R Z7586 u24 24),Z436⟩,⟨Z1393,(R Z5329 u90 90),Z1393,Z1393⟩,⟨Z2250,(R (R (R Z5778 u63 63) u106 106) u127 127),Z2250,Z2250⟩,⟨(R u126 Z3201 126),Z6759,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z654,(R Z5013 u106 106),(R Z7732 u24 24),Z654⟩,⟨(R u65 Z1694 65),(R (R Z5442 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2488,Z6020,Z2488,Z2488⟩,⟨Z3495,Z6889,Z3495,Z3495⟩⟩,⟨⟨Z876,(R Z5120 u84 84),Z876,Z876⟩,⟨Z1834,(R Z5551 u107 107),Z1834,Z1834⟩,⟨Z2655,Z6264,Z2655,Z2655⟩,⟨Z3703,Z7102,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4289 u90 90),(R Z7413 u28 28),(R u76 Z182 76)⟩,⟨(R u87 (R u71 Z1167 71) 87),Z5241,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2030,(R (R Z5704 u63 63) u127 127),Z2030,Z2030⟩,⟨(R u121 Z2952 121),(R Z6554 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z517 u12 12),Z4933,(R Z7634 u24 24),(R Z517 u12 12)⟩,⟨Z1498,(R Z5355 u90 90),Z1498,Z1498⟩,⟨(R u46 Z2300 46),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3324,Z6817,Z3324,Z3324⟩⟩,⟨⟨Z695,Z5036,(R Z7759 u28 28),Z695⟩,⟨Z1735,(R Z5469 u106 106),Z1735,Z1735⟩,⟨(R u57 Z2516 57),Z6080,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3527,Z6924,Z3527,Z3527⟩⟩,⟨⟨Z917,(R Z5142 u84 84),Z917,Z917⟩,⟨Z1856,(R Z5588 u106 106),Z1856,Z1856⟩,⟨Z2675,Z6336,Z2675,Z2675⟩,⟨Z3757,Z7147,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3828,(R Z7227 u24 24),(R u1 Z15 1)⟩,⟨Z1023,(R Z5173 u84 84),Z1023,Z1023⟩,⟨Z1895,(R Z5619 u107 107),Z1895,Z1895⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6412 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R Z298 u69 69),Z4483,Z7472,(R Z298 u69 69)⟩,⟨(R Z1282 u90 90),(R (R (R Z5276 u63 63) u106 106) u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u57 Z2097 57),Z5734,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3033 57),Z6638,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4965 u63 63) u127 127),(R (R Z7695 u24 24) u28 28),(R u76 Z588 76)⟩,⟨(R (R Z1602 u79 79) u127 127),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z5849 u63 63) u127 127),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3380,(R Z6846 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5075 u84 84) u90 90),Z7803,(R Z780 u12 12)⟩,⟨Z1779,(R (R Z5502 u63 63) u127 127),Z1779,Z1779⟩,⟨(R (R Z2586 u54 54) u58 58),Z6168,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3614,(R Z6986 u24 24),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,Z7262,(R u1 Z40 1)⟩,⟨Z1082,(R (R Z5198 u90 90) u106 106),Z1082,Z1082⟩,⟨(R u46 Z1933 46),Z5655,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u126 Z2803 126),Z6492,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z395 1),Z4627,Z7539,(R u1 Z395 1)⟩,⟨Z1375,(R (R Z5306 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2196,(R Z5762 u106 106),Z2196,Z2196⟩,⟨Z3118,Z6702,Z3118,Z3118⟩⟩,⟨⟨Z625,Z4994,(R Z7715 u24 24),Z625⟩,⟨Z1654,(R Z5421 u106 106),Z1654,Z1654⟩,⟨Z2454,(R Z5988 u24 24),Z2454,Z2454⟩,⟨Z3428,Z6870,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z847 65),(R Z5100 u84 84),Z7828,(R u65 Z847 65)⟩,⟨Z1822,Z5535,Z1822,Z1822⟩,⟨Z2623,Z6224,Z2623,Z2623⟩,⟨Z3651,Z7032,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4191 u90 90),(R (R Z7343 u24 24) u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1116,(R (R Z5221 u63 63) u127 127),Z1116,Z1116⟩,⟨(R Z1975 u110 110),(R (R (R Z5679 u63 63) u107 107) u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R Z6524 u24 24),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨Z459,(R Z4915 u84 84),(R Z7590 u28 28),Z459⟩,⟨(R u76 Z1439 76),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2259,(R (R (R Z5785 u63 63) u106 106) u127 127),Z2259,Z2259⟩,⟨(R u126 Z3208 126),(R Z6782 u24 24),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u46 Z661 46),(R Z5017 u106 106),(R Z7739 u28 28),(R u46 Z661 46)⟩,⟨(R u65 Z1701 65),Z5452,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2498,Z6030,Z2498,Z2498⟩,⟨Z3503,Z6893,Z3503,Z3503⟩⟩,⟨⟨Z880,(R Z5125 u84 84),Z880,Z880⟩,⟨Z1839,Z5562,Z1839,Z1839⟩,⟨Z2661,Z6284,Z2661,Z2661⟩,⟨Z3722,(R Z7120 u24 24),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4331 u106 106),(R Z7436 u24 24),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R Z5249 u107 107),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u56 Z2044 56),(R Z5710 u106 106),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2956 121),Z6572,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R Z4941 u90 90),(R Z7647 u28 28),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨(R u126 Z1536 126),(R Z5366 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2332,Z5817,Z2332,Z2332⟩,⟨Z3331,Z6827,Z3331,Z3331⟩⟩,⟨⟨(R Z703 u110 110),Z5045,(R Z7763 u28 28),(R Z703 u110 110)⟩,⟨Z1739,(R Z5474 u107 107),Z1739,Z1739⟩,⟨(R u57 Z2525 57),Z6094,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3534,Z6931,Z3534,Z3534⟩⟩,⟨⟨(R Z940 u23 23),(R (R (R Z5148 u84 84) u106 106) u107 107),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1860,(R Z5598 u106 106),Z1860,Z1860⟩,⟨(R u56 Z2679 56),Z6352,(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3778,Z7158,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R Z7241 u24 24),(R u65 Z21 65)⟩,⟨(R Z1049 u23 23),(R Z5178 u84 84),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z1905,Z5633,Z1905,Z1905⟩,⟨Z2735,Z6448,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z308 7),(R Z4519 u107 107),(R Z7502 u28 28),(R u7 Z308 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5285,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2128 121),(R (R Z5742 u63 63) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),Z6648,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4970 u107 107),(R Z7700 u24 24),(R u76 Z592 76)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R Z5396 u63 63) u90 90) u127 127),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2402,(R (R Z5856 u63 63) u127 127),Z2402,Z2402⟩,⟨Z3386,Z6851,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z797 76),(R (R (R Z5079 u84 84) u90 90) u107 107),Z7809,(R u76 Z797 76)⟩,⟨Z1790,Z5510,Z1790,Z1790⟩,⟨Z2596,Z6180,Z2596,Z2596⟩,⟨Z3619,(R Z6996 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4055,Z7281,(R u1 Z44 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5203 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1951,(R (R Z5663 u106 106) u107 107),Z1951,Z1951⟩,⟨(R u126 Z2816 126),(R Z6500 u24 24),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4691 u63 63) u127 127),Z7566,(R u65 Z418 65)⟩,⟨Z1384,(R (R Z5317 u90 90) u106 106),Z1384,Z1384⟩,⟨Z2212,(R (R (R Z5767 u63 63) u106 106) u127 127),Z2212,Z2212⟩,⟨Z3123,Z6713,Z3123,Z3123⟩⟩,⟨⟨Z644,(R Z5002 u106 106),(R Z7721 u24 24),Z644⟩,⟨Z1658,Z5426,Z1658,Z1658⟩,⟨Z2463,Z5998,Z2463,Z2463⟩,⟨Z3445,Z6879,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z856 65),(R Z5107 u84 84),Z7843,(R u65 Z856 65)⟩,⟨Z1826,(R (R Z5542 u106 106) u107 107),Z1826,Z1826⟩,⟨Z2635,Z6236,Z2635,Z2635⟩,⟨Z3665,(R Z7058 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z141,(R Z4215 u106 106),(R Z7355 u28 28),Z141⟩,⟨Z1124,Z5229,Z1124,Z1124⟩,⟨(R u7 Z1986 7),Z5691,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2939 57),(R Z6532 u24 24),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R Z4920 u63 63) u84 84) u127 127),(R Z7594 u28 28),(R Z464 u12 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5343 u90 90) u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2268 u12 12),(R Z5794 u107 107),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u126 Z3306 126),(R Z6795 u24 24),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z679,(R Z5022 u107 107),(R Z7745 u28 28),Z679⟩,⟨Z1712,Z5457,Z1712,Z1712⟩,⟨(R Z2502 u110 110),Z6046,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3510,Z6897,Z3510,Z3510⟩⟩,⟨⟨Z897,(R (R Z5129 u84 84) u107 107),Z897,Z897⟩,⟨Z1848,Z5570,Z1848,Z1848⟩,⟨Z2665,Z6304,Z2665,Z2665⟩,⟨Z3729,(R Z7126 u24 24),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z268,Z4375,(R Z7441 u24 24),Z268⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z5260,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2052,(R Z5715 u106 106),Z2052,Z2052⟩,⟨(R u121 Z2960 121),Z6588,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4946 u90 90),Z7665,(R u76 Z576 76)⟩,⟨Z1553,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1553,Z1553⟩,⟨(R Z2342 u110 110),(R (R Z5827 u63 63) u127 127),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3339,(R Z6832 u24 24),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5053 u63 63) u127 127),Z7769,(R u7 Z713 7)⟩,⟨Z1751,Z5481,Z1751,Z1751⟩,⟨(R u121 Z2542 121),Z6114,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3568,Z6944,Z3568,Z3568⟩⟩,⟨⟨Z958,(R (R Z5152 u84 84) u106 106),Z958,Z958⟩,⟨Z1864,Z5603,Z1864,Z1864⟩,⟨(R u56 Z2683 56),(R Z6362 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3784,Z7166,Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3805,(R Z7191 u24 24),(R u1 Z5 1)⟩,⟨Z980,(R (R Z5159 u84 84) u107 107),Z980,Z980⟩,⟨Z1869,(R Z5610 u106 106),Z1869,Z1869⟩,⟨Z2695,Z6386,Z2695,Z2695⟩⟩,⟨⟨Z291,Z4399,(R Z7448 u28 28),Z291⟩,⟨(R u57 Z1245 57),(R (R Z5268 u106 106) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5726,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6620,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z581 76),Z4954,Z7680,(R u76 Z581 76)⟩,⟨(R (R Z1577 u23 23) u63 63),(R (R Z5378 u90 90) u106 106),(R (R Z1577 u23 23) u63 63),(R (R Z1577 u23 23) u63 63)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z5837 u63 63) u127 127),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3355,(R Z6838 u24 24),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5063 u84 84) u106 106),Z7787,(R u7 Z722 7)⟩,⟨Z1761,Z5488,Z1761,Z1761⟩,⟨(R u121 Z2551 121),(R Z6132 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3589,(R Z6961 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,(R Z7247 u24 24),(R u65 Z33 65)⟩,⟨Z1058,(R Z5188 u84 84),Z1058,Z1058⟩,⟨(R Z1922 u69 69),(R (R Z5642 u63 63) u127 127),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2755,Z6464,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z338 7),(R Z4559 u106 106),(R Z7518 u24 24),(R u7 Z338 7)⟩,⟨(R Z1363 u28 28),(R (R Z5291 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2145,(R (R Z5753 u106 106) u107 107),Z2145,Z2145⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6672,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4981 u106 106),(R Z7707 u24 24),(R u76 Z597 76)⟩,⟨Z1641,(R Z5403 u90 90),Z1641,Z1641⟩,⟨(R Z2426 u63 63),(R (R Z5871 u63 63) u127 127),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3415,Z6859,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z814 1),(R Z5089 u84 84),Z7814,(R u1 Z814 1)⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z5520 u63 63) u127 127),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2608,(R Z6194 u28 28),Z2608,Z2608⟩,⟨Z3637,Z7009,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4095,Z7298,(R u65 Z65 65)⟩,⟨Z1107,Z5211,Z1107,Z1107⟩,⟨Z1962,(R Z5670 u106 106),Z1962,Z1962⟩,⟨(R u56 Z2828 56),(R Z6510 u24 24),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4905 u84 84) u90 90),(R Z7581 u24 24),(R u65 Z428 65)⟩,⟨Z1390,(R Z5323 u90 90),Z1390,Z1390⟩,⟨Z2245,(R (R (R Z5773 u63 63) u106 106) u127 127),Z2245,Z2245⟩,⟨(R u126 Z3197 126),Z6743,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5008,(R Z7727 u24 24),(R (R Z651 u69 69) u79 79)⟩,⟨(R u1 Z1672 1),(R Z5433 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2485,Z6012,Z2485,Z2485⟩,⟨Z3471,Z6886,Z3471,Z3471⟩⟩,⟨⟨Z869,(R (R (R Z5114 u63 63) u84 84) u127 127),Z869,Z869⟩,⟨Z1831,(R Z5547 u106 106),Z1831,Z1831⟩,⟨Z2647,(R Z6254 u28 28),Z2647,Z2647⟩,⟨Z3691,Z7090,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z164,(R Z4271 u90 90),Z7382,Z164⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z5237 u106 106),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u7 Z1995 7),Z5700,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2949 121),(R Z6548 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z512,(R Z4927 u106 106),Z7623,Z512⟩,⟨Z1495,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1495,Z1495⟩,⟨(R (R Z2289 u106 106) u107 107),(R (R (R Z5801 u63 63) u107 107) u127 127),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3321,Z6811,Z3321,Z3321⟩⟩,⟨⟨Z686,Z5030,(R Z7752 u28 28),Z686⟩,⟨Z1726,(R Z5466 u106 106),Z1726,Z1726⟩,⟨(R u57 Z2509 57),Z6068,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3521,Z6920,Z3521,Z3521⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5138 u84 84) u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1853,(R (R Z5583 u63 63) u127 127),Z1853,Z1853⟩,⟨(R u56 Z2671 56),Z6324,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3752,Z7140,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3825,(R Z7205 u28 28),(R u1 Z12 1)⟩,⟨(R Z994 u28 28),(R Z5168 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1888,(R Z5615 u106 106),Z1888,Z1888⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6406 u24 24),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4471,Z7464,(R (R Z295 u69 69) u72 72)⟩,⟨(R u121 Z1277 121),(R Z5272 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2089 57),(R (R Z5731 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3021 57),Z6632,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z585 76),Z4958,(R (R Z7692 u24 24) u28 28),(R u76 Z585 76)⟩,⟨(R u87 Z1581 87),(R (R Z5383 u90 90) u107 107),(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5843,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3373,(R Z6843 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z774,(R Z5071 u84 84),Z7798,Z774⟩,⟨Z1765,(R (R Z5493 u63 63) u127 127),Z1765,Z1765⟩,⟨(R (R Z2582 u54 54) u58 58),Z6158,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3610,Z6981,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,Z7258,(R u1 Z37 1)⟩,⟨Z1067,(R Z5194 u90 90),Z1067,Z1067⟩,⟨(R u46 Z1926 46),(R (R Z5652 u63 63) u127 127),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2769,Z6480,Z2769,Z2769⟩⟩,⟨⟨Z387,(R Z4591 u107 107),(R Z7526 u28 28),Z387⟩,⟨Z1370,Z5298,Z1370,Z1370⟩,⟨(R u46 Z2154 46),(R (R Z5759 u106 106) u107 107),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3114,Z6690,Z3114,Z3114⟩⟩,⟨⟨Z620,Z4991,(R Z7711 u24 24),Z620⟩,⟨Z1650,(R (R (R Z5414 u63 63) u90 90) u127 127),Z1650,Z1650⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z5980,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3424,Z6865,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z840 65),(R Z5095 u84 84),Z7823,(R u65 Z840 65)⟩,⟨Z1819,Z5524,Z1819,Z1819⟩,⟨Z2613,Z6212,Z2613,Z2613⟩,⟨Z3645,Z7018,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4151 u84 84) u106 106),Z7337,(R u65 Z69 65)⟩,⟨Z1113,Z5215,Z1113,Z1113⟩,⟨(R Z1971 u110 110),(R Z5674 u107 107),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u87 Z2864 87),(R Z6518 u24 24),(R u87 Z2864 87),(R u87 Z2864 87)⟩⟩,⟨⟨Z440,(R (R Z4912 u84 84) u107 107),(R Z7587 u24 24),Z440⟩,⟨(R u76 Z1426 76),(R (R Z5330 u90 90) u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2253,(R Z5779 u106 106),Z2253,Z2253⟩,⟨(R u126 Z3203 126),(R Z6768 u24 24),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u46 Z656 46),(R Z5014 u106 106),(R Z7734 u28 28),(R u46 Z656 46)⟩,⟨(R u65 Z1695 65),(R Z5444 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2489,Z6022,Z2489,Z2489⟩,⟨Z3498,(R Z6890 u24 24),Z3498,Z3498⟩⟩,⟨⟨Z877,(R Z5121 u84 84),Z877,Z877⟩,⟨Z1836,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1836,Z1836⟩,⟨Z2656,Z6268,Z2656,Z2656⟩,⟨Z3708,Z7112,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z4291 u90 90),Z7418,(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5243,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u56 Z2036 56),(R (R Z5707 u63 63) u127 127),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z2953 121),(R Z6556 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4936 u63 63) u127 127),(R Z7639 u24 24),(R Z518 u12 12)⟩,⟨Z1499,(R Z5356 u90 90),Z1499,Z1499⟩,⟨(R u46 Z2302 46),(R Z5812 u107 107),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3325,Z6821,Z3325,Z3325⟩⟩,⟨⟨(R Z700 u110 110),Z5037,(R Z7760 u28 28),(R Z700 u110 110)⟩,⟨Z1736,(R Z5471 u106 106),Z1736,Z1736⟩,⟨(R u57 Z2518 57),Z6084,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3528,Z6925,Z3528,Z3528⟩⟩,⟨⟨Z921,(R Z5143 u84 84),Z921,Z921⟩,⟨Z1857,(R Z5589 u107 107),Z1857,Z1857⟩,⟨Z2676,Z6340,Z2676,Z2676⟩,⟨Z3763,Z7149,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3829,(R (R Z7238 u24 24) u28 28),(R u1 Z16 1)⟩,⟨Z1032,(R Z5174 u84 84),Z1032,Z1032⟩,⟨Z1897,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1897,Z1897⟩,⟨(R (R Z2718 u84 84) u120 120),Z6416,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4509 u63 63) u127 127),Z7484,(R u7 Z302 7)⟩,⟨Z1296,(R Z5277 u107 107),Z1296,Z1296⟩,⟨(R u57 Z2099 57),Z5736,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3034 57),Z6642,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z589 76),Z4967,(R (R Z7696 u24 24) u28 28),(R u76 Z589 76)⟩,⟨Z1606,(R Z5390 u90 90),Z1606,Z1606⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z5852 u63 63) u127 127),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3382,(R Z6847 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z781 u12 12),(R (R Z5076 u84 84) u90 90),Z7804,(R Z781 u12 12)⟩,⟨Z1787,(R (R Z5505 u63 63) u127 127),Z1787,Z1787⟩,⟨Z2587,Z6172,Z2587,Z2587⟩,⟨Z3615,(R Z6990 u24 24),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,Z7263,(R u1 Z41 1)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R Z5199 u90 90) u107 107),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u46 Z1935 46),Z5656,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u126 Z2806 126),(R (R Z6494 u24 24) u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4635,Z7540,(R u1 Z396 1)⟩,⟨Z1376,(R (R Z5309 u63 63) u127 127),Z1376,Z1376⟩,⟨Z2198,(R Z5763 u106 106),Z2198,Z2198⟩,⟨Z3119,Z6708,Z3119,Z3119⟩⟩,⟨⟨Z631,Z4995,(R Z7716 u24 24),Z631⟩,⟨Z1655,(R Z5422 u107 107),Z1655,Z1655⟩,⟨(R u46 Z2458 46),(R Z5990 u28 28),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3430,Z6872,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5101 u63 63) u84 84) u127 127),Z7832,(R u65 Z851 65)⟩,⟨Z1823,Z5536,Z1823,Z1823⟩,⟨Z2625,Z6226,Z2625,Z2625⟩,⟨Z3654,(R Z7042 u24 24),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4195,(R Z7346 u24 24),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1118,Z5222,Z1118,Z1118⟩,⟨(R Z1976 u110 110),Z5683,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R Z6526 u24 24),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨Z460,(R Z4916 u84 84),(R Z7591 u28 28),Z460⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5340 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2264 u12 12),(R (R (R Z5788 u63 63) u106 106) u127 127),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6783 u28 28),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z663,(R Z5019 u106 106),(R Z7741 u28 28),Z663⟩,⟨(R u65 Z1703 65),(R (R Z5453 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2499,Z6032,Z2499,Z2499⟩,⟨Z3505,Z6894,Z3505,Z3505⟩⟩,⟨⟨Z881,(R (R (R Z5126 u63 63) u84 84) u127 127),Z881,Z881⟩,⟨Z1845,(R (R Z5565 u63 63) u127 127),Z1845,Z1845⟩,⟨Z2662,Z6292,Z2662,Z2662⟩,⟨Z3725,(R Z7121 u24 24),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4341,(R Z7437 u24 24),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5250,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u56 Z2046 56),(R Z5711 u106 106),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u121 Z2957 121),Z6576,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4942 u90 90) u106 106),Z7661,(R u76 Z573 76)⟩,⟨(R u126 Z1541 126),(R Z5368 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2334,Z5819,Z2334,Z2334⟩,⟨Z3333,(R (R Z6829 u24 24) u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z5046 u63 63) u127 127),(R Z7764 u28 28),(R Z704 u110 110)⟩,⟨Z1741,(R Z5475 u107 107),Z1741,Z1741⟩,⟨(R u121 Z2535 121),Z6100,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,(R Z6936 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z941,(R (R Z5149 u84 84) u106 106),Z941,Z941⟩,⟨Z1861,Z5600,Z1861,Z1861⟩,⟨Z2680,Z6356,Z2680,Z2680⟩,⟨Z3780,Z7163,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R Z7243 u24 24),(R u65 Z22 65)⟩,⟨(R u87 Z1051 87),(R Z5181 u84 84),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1914,Z5634,Z1914,Z1914⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6450 u24 24),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),Z4523,(R (R Z7512 u24 24) u28 28),(R u7 Z315 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5286,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5745,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6652,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4977,(R Z7701 u24 24),(R u76 Z593 76)⟩,⟨Z1637,(R Z5397 u90 90),Z1637,Z1637⟩,⟨Z2405,(R (R Z5859 u63 63) u127 127),Z2405,Z2405⟩,⟨Z3388,Z6852,Z3388,Z3388⟩⟩,⟨⟨Z800,(R (R Z5081 u84 84) u90 90),Z7810,Z800⟩,⟨Z1791,(R Z5511 u106 106),Z1791,Z1791⟩,⟨Z2599,Z6184,Z2599,Z2599⟩,⟨Z3620,(R Z6997 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4061,Z7283,(R u1 Z45 1)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z5206 u90 90),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨Z1953,(R Z5664 u106 106),Z1953,Z1953⟩,⟨(R u126 Z2818 126),(R Z6502 u24 24),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4707 u63 63) u127 127),(R Z7568 u28 28),(R u65 Z421 65)⟩,⟨Z1386,(R (R Z5318 u90 90) u107 107),Z1386,Z1386⟩,⟨Z2213,(R Z5768 u106 106),Z2213,Z2213⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6719,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5004,(R Z7722 u24 24),(R (R Z646 u69 69) u79 79)⟩,⟨Z1659,Z5427,Z1659,Z1659⟩,⟨(R u46 Z2465 46),Z6000,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3446,Z6880,Z3446,Z3446⟩⟩,⟨⟨Z859,(R Z5108 u84 84),Z7844,Z859⟩,⟨Z1827,(R Z5543 u106 106),Z1827,Z1827⟩,⟨Z2637,Z6240,Z2637,Z2637⟩,⟨Z3668,(R Z7072 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z157,Z4223,(R Z7357 u28 28),Z157⟩,⟨Z1126,Z5231,Z1126,Z1126⟩,⟨(R u7 Z1987 7),(R (R Z5692 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2941 57),(R Z6534 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4921 u90 90),(R Z7595 u28 28),(R u76 Z467 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5345 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2285,(R (R (R Z5795 u63 63) u107 107) u127 127),Z2285,Z2285⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6796 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z680,(R Z5023 u107 107),(R Z7746 u28 28),Z680⟩,⟨Z1714,Z5459,Z1714,Z1714⟩,⟨(R Z2503 u110 110),Z6056,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3512,Z6898,Z3512,Z3512⟩⟩,⟨⟨Z909,(R Z5132 u84 84),Z909,Z909⟩,⟨Z1849,(R (R Z5571 u63 63) u127 127),Z1849,Z1849⟩,⟨Z2666,(R Z6306 u24 24),Z2666,Z2666⟩,⟨Z3730,(R Z7127 u24 24),Z3730,Z3730⟩⟩⟩,⟨⟨⟨Z269,Z4379,(R Z7442 u24 24),Z269⟩,⟨Z1235,Z5261,Z1235,Z1235⟩,⟨Z2067,(R (R (R Z5716 u63 63) u106 106) u127 127),Z2067,Z2067⟩,⟨(R u121 Z2961 121),Z6592,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4947 u90 90),Z7671,(R u76 Z577 76)⟩,⟨Z1554,(R (R Z5374 u90 90) u106 106),Z1554,Z1554⟩,⟨(R Z2344 u110 110),Z5828,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3341,(R Z6833 u24 24),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5056 u63 63) u127 127),Z7772,(R u7 Z714 7)⟩,⟨Z1754,Z5483,Z1754,Z1754⟩,⟨(R u121 Z2544 121),Z6124,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3570,Z6947,Z3570,Z3570⟩⟩,⟨⟨(R u87 Z961 87),(R (R Z5153 u84 84) u106 106),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1865,Z5604,Z1865,Z1865⟩,⟨(R u56 Z2684 56),(R Z6364 u28 28),(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3786,Z7172,Z3786,Z3786⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3818,Z7193,(R u1 Z6 1)⟩,⟨Z986,(R (R Z5163 u84 84) u107 107),Z986,Z986⟩,⟨Z1870,(R Z5611 u106 106),Z1870,Z1870⟩,⟨Z2700,Z6394,Z2700,Z2700⟩⟩,⟨⟨Z292,(R (R Z4419 u63 63) u127 127),(R Z7451 u28 28),Z292⟩,⟨(R u57 Z1248 57),(R Z5269 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5727,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6622,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z582 76),Z4955,(R (R Z7688 u24 24) u28 28),(R u76 Z582 76)⟩,⟨(R (R Z1578 u23 23) u63 63),(R (R Z5380 u90 90) u106 106),(R (R Z1578 u23 23) u63 63),(R (R Z1578 u23 23) u63 63)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5839,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3357,(R Z6839 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z723 7),(R Z5065 u84 84),Z7789,(R u7 Z723 7)⟩,⟨(R Z1762 u106 106),Z5489,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2560,Z6142,Z2560,Z2560⟩,⟨Z3591,Z6965,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3860,(R Z7249 u28 28),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u87 Z1060 87),(R (R (R Z5189 u63 63) u84 84) u127 127),(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨(R (R Z1923 u69 69) u103 103),Z5643,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z2761,Z6468,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z339 7),(R Z4567 u106 106),(R Z7520 u24 24),(R u7 Z339 7)⟩,⟨(R Z1364 u28 28),Z5292,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2147 46),(R (R Z5754 u106 106) u107 107),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6680,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z598 76),Z4983,(R Z7708 u24 24),(R u76 Z598 76)⟩,⟨Z1643,(R Z5406 u90 90),Z1643,Z1643⟩,⟨(R Z2427 u63 63),Z5954,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3417,Z6861,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z817 1),(R Z5090 u84 84),Z7817,(R u1 Z817 1)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),Z5521,(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨Z2610,(R Z6196 u28 28),Z2610,Z2610⟩,⟨Z3641,Z7010,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4117 u63 63) u127 127),Z7312,(R u65 Z66 65)⟩,⟨Z1108,(R Z5212 u106 106),Z1108,Z1108⟩,⟨Z1963,(R (R (R Z5671 u63 63) u106 106) u127 127),Z1963,Z1963⟩,⟨(R u56 Z2831 56),(R Z6512 u24 24),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4907 u84 84),(R Z7583 u24 24),(R u65 Z430 65)⟩,⟨Z1391,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1391,Z1391⟩,⟨Z2247,(R Z5775 u106 106),Z2247,Z2247⟩,⟨(R u126 Z3199 126),(R Z6753 u24 24),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z652,(R (R Z5011 u63 63) u127 127),(R Z7728 u24 24),Z652⟩,⟨(R u65 Z1689 65),Z5436,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2486,Z6014,Z2486,Z2486⟩,⟨Z3472,Z6887,Z3472,Z3472⟩⟩,⟨⟨Z873,(R Z5116 u84 84),Z873,Z873⟩,⟨Z1832,(R Z5549 u106 106),Z1832,Z1832⟩,⟨Z2649,(R Z6256 u28 28),Z2649,Z2649⟩,⟨Z3692,(R Z7096 u24 24),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4275 u90 90) u106 106),(R Z7400 u24 24),(R Z165 u12 12)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5238 u107 107),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u7 Z1996 7),(R (R Z5701 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2950 121),(R Z6550 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4929,Z7628,(R Z514 u12 12)⟩,⟨Z1496,(R Z5352 u90 90),Z1496,Z1496⟩,⟨Z2295,(R Z5805 u107 107),Z2295,Z2295⟩,⟨Z3322,Z6814,Z3322,Z3322⟩⟩,⟨⟨Z689,Z5032,(R Z7753 u28 28),Z689⟩,⟨Z1729,(R Z5467 u106 106),Z1729,Z1729⟩,⟨(R u57 Z2512 57),Z6074,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3524,(R Z6921 u24 24),Z3524,Z3524⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5139 u84 84) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1854,(R (R Z5586 u63 63) u127 127),Z1854,Z1854⟩,⟨(R u56 Z2672 56),Z6328,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3754,Z7144,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3826,(R Z7216 u24 24),(R u1 Z13 1)⟩,⟨(R (R Z995 u24 24) u28 28),(R (R (R Z5171 u63 63) u84 84) u127 127),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z1893,(R (R (R Z5616 u63 63) u106 106) u127 127),Z1893,Z1893⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6408 u24 24),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4473 u106 106),Z7465,(R (R Z296 u69 69) u72 72)⟩,⟨(R u121 Z1279 121),(R Z5273 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2091 57),Z5732,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3022 57),Z6634,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z586 76),Z4959,(R (R Z7693 u24 24) u28 28),(R u76 Z586 76)⟩,⟨(R u87 Z1584 87),(R (R Z5384 u90 90) u107 107),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5846 u63 63) u127 127),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3375,(R Z6844 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z778,(R (R (R Z5072 u63 63) u84 84) u127 127),Z7799,Z778⟩,⟨Z1767,Z5494,Z1767,Z1767⟩,⟨(R Z2584 u58 58),Z6162,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3611,(R (R Z6982 u24 24) u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,Z7260,(R u1 Z38 1)⟩,⟨(R Z1074 u69 69),(R Z5195 u90 90),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1928,(R Z5653 u106 106),Z1928,Z1928⟩,⟨Z2770,Z6484,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z389 1),(R Z4603 u107 107),(R Z7527 u28 28),(R u1 Z389 1)⟩,⟨Z1372,Z5301,Z1372,Z1372⟩,⟨(R Z2160 u58 58),(R (R (R (R Z5760 u63 63) u106 106) u107 107) u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3115,Z6694,Z3115,Z3115⟩⟩,⟨⟨Z621,(R Z4992 u106 106),(R Z7713 u24 24),Z621⟩,⟨Z1652,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1652,Z1652⟩,⟨(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),Z5984,(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127)⟩,⟨Z3425,Z6867,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z843 65),(R Z5096 u84 84),Z7824,(R u65 Z843 65)⟩,⟨Z1820,(R (R Z5531 u63 63) u127 127),Z1820,Z1820⟩,⟨Z2619,Z6218,Z2619,Z2619⟩,⟨Z3647,Z7023,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4165 u84 84),Z7339,(R u65 Z70 65)⟩,⟨Z1114,Z5216,Z1114,Z1114⟩,⟨(R Z1972 u110 110),(R Z5676 u107 107),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R (R Z2872 u103 103) u120 120) u127 127),(R Z6520 u24 24),(R (R (R Z2872 u103 103) u120 120) u127 127),(R (R (R Z2872 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z446,(R Z4913 u84 84),(R Z7588 u28 28),Z446⟩,⟨Z1427,(R Z5333 u90 90),Z1427,Z1427⟩,⟨Z2254,(R (R (R Z5782 u63 63) u106 106) u127 127),Z2254,Z2254⟩,⟨(R u126 Z3204 126),(R Z6769 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z657,(R Z5015 u106 106),(R Z7736 u28 28),Z657⟩,⟨(R u65 Z1698 65),(R Z5445 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2490,Z6024,Z2490,Z2490⟩,⟨Z3500,(R Z6891 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z878,(R Z5122 u84 84),Z878,Z878⟩,⟨Z1837,Z5559,Z1837,Z1837⟩,⟨Z2658,Z6272,Z2658,Z2658⟩,⟨Z3713,Z7113,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4309 u63 63) u90 90) u127 127),Z7428,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R Z5246 u63 63) u127 127),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2041,(R (R Z5708 u106 106) u107 107),Z2041,Z2041⟩,⟨(R u121 Z2954 121),(R Z6562 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z519,(R Z4937 u90 90),(R Z7641 u24 24),Z519⟩,⟨(R u126 Z1530 126),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u46 Z2304 46),(R (R (R Z5813 u63 63) u107 107) u127 127),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3326,Z6823,Z3326,Z3326⟩⟩,⟨⟨(R Z701 u110 110),Z5040,(R Z7761 u28 28),(R Z701 u110 110)⟩,⟨Z1737,(R (R (R Z5472 u63 63) u106 106) u127 127),Z1737,Z1737⟩,⟨(R u57 Z2521 57),Z6086,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3530,Z6926,Z3530,Z3530⟩⟩,⟨⟨Z926,(R Z5146 u84 84),Z926,Z926⟩,⟨Z1858,Z5591,Z1858,Z1858⟩,⟨(R u56 Z2677 56),Z6342,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3775,Z7150,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3830,(R Z7239 u24 24),(R u1 Z17 1)⟩,⟨(R Z1044 u23 23),(R Z5176 u84 84),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1902,(R (R Z5631 u63 63) u127 127),Z1902,Z1902⟩,⟨Z2719,Z6428,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4511 u63 63) u127 127),(R Z7490 u24 24),(R u7 Z304 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5279 u107 107),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2105,(R (R Z5737 u63 63) u127 127),Z2105,Z2105⟩,⟨(R u121 Z3046 121),Z6644,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z590 76),Z4968,(R Z7697 u24 24),(R u76 Z590 76)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5393 u90 90),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2370 46),Z5853,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3384,Z6848,Z3384,Z3384⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z5077 u84 84) u90 90),Z7806,(R Z784 u12 12)⟩,⟨Z1788,(R (R Z5508 u63 63) u127 127),Z1788,Z1788⟩,⟨Z2589,Z6176,Z2589,Z2589⟩,⟨Z3616,(R Z6991 u24 24),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,Z7270,(R u1 Z42 1)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5201 u90 90),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨Z1937,Z5661,Z1937,Z1937⟩,⟨(R u126 Z2807 126),(R (R Z6496 u24 24) u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4645 u63 63) u127 127),Z7544,(R u1 Z398 1)⟩,⟨Z1379,(R (R Z5312 u63 63) u127 127),Z1379,Z1379⟩,⟨Z2207,(R Z5764 u106 106),Z2207,Z2207⟩,⟨Z3120,Z6710,Z3120,Z3120⟩⟩,⟨⟨Z632,Z5000,(R Z7717 u24 24),Z632⟩,⟨Z1656,Z5423,Z1656,Z1656⟩,⟨Z2459,(R Z5992 u28 28),Z2459,Z2459⟩,⟨Z3441,Z6874,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z853 65),(R Z5104 u84 84),Z7833,(R u65 Z853 65)⟩,⟨Z1824,Z5538,Z1824,Z1824⟩,⟨Z2632,Z6228,Z2632,Z2632⟩,⟨Z3661,Z7045,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4199,(R Z7349 u24 24),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,(R Z5225 u106 106),Z1119,Z1119⟩,⟨(R u7 Z1981 7),(R (R Z5686 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u56 (R Z2903 u24 24) 56) u64 64),(R Z6528 u24 24),(R (R u56 (R Z2903 u24 24) 56) u64 64),(R (R u56 (R Z2903 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4917 u84 84),(R Z7592 u28 28),(R Z461 u12 12)⟩,⟨Z1447,(R Z5341 u90 90),Z1447,Z1447⟩,⟨(R Z2266 u12 12),(R Z5790 u107 107),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u126 Z3302 126),Z6785,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u46 Z665 46),(R (R (R Z5020 u63 63) u106 106) u127 127),(R Z7743 u28 28),(R u46 Z665 46)⟩,⟨(R u65 Z1704 65),(R Z5454 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2500,Z6040,Z2500,Z2500⟩,⟨Z3506,Z6895,Z3506,Z3506⟩⟩,⟨⟨Z882,(R Z5127 u84 84),Z882,Z882⟩,⟨Z1846,Z5566,Z1846,Z1846⟩,⟨Z2663,Z6294,Z2663,Z2663⟩,⟨Z3726,(R Z7123 u24 24),Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z247,Z4343,(R Z7439 u24 24),Z247⟩,⟨(R u87 Z1177 87),(R (R Z5257 u63 63) u127 127),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u56 Z2047 56),(R Z5712 u106 106),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2958 121),Z6580,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4944 u90 90),Z7662,(R u76 Z574 76)⟩,⟨(R u126 Z1542 126),(R Z5371 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2336,Z5821,Z2336,Z2336⟩,⟨Z3335,(R Z6830 u24 24),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z707 7),Z5047,(R Z7765 u28 28),(R u7 Z707 7)⟩,⟨Z1744,(R Z5479 u107 107),Z1744,Z1744⟩,⟨(R u121 Z2538 121),Z6108,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3564,Z6938,Z3564,Z3564⟩⟩,⟨⟨(R Z942 u23 23),(R (R Z5150 u84 84) u106 106),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1862,Z5601,Z1862,Z1862⟩,⟨Z2681,(R Z6358 u24 24),Z2681,Z2681⟩,⟨Z3782,Z7164,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3840,(R Z7244 u24 24),(R u65 Z23 65)⟩,⟨(R u87 Z1053 87),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5636,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6452 u24 24),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4531,(R Z7514 u24 24),(R (R u7 Z317 7) u23 23)⟩,⟨Z1341,Z5287,Z1341,Z1341⟩,⟨Z2140,(R (R Z5746 u63 63) u127 127),Z2140,Z2140⟩,⟨Z3071,Z6656,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4978 u63 63) u127 127),(R Z7703 u24 24),(R u76 Z594 76)⟩,⟨Z1638,(R Z5398 u90 90),Z1638,Z1638⟩,⟨(R Z2422 u63 63),(R (R Z5862 u63 63) u127 127),(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3390,Z6856,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5082 u84 84) u90 90),Z7811,(R u76 Z803 76)⟩,⟨Z1794,Z5514,Z1794,Z1794⟩,⟨Z2602,Z6188,Z2602,Z2602⟩,⟨Z3632,(R Z6999 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4067,Z7285,(R u65 Z62 65)⟩,⟨Z1103,(R (R (R Z5207 u63 63) u90 90) u127 127),Z1103,Z1103⟩,⟨Z1954,(R Z5665 u106 106),Z1954,Z1954⟩,⟨(R Z2821 u120 120),(R Z6504 u24 24),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4719 u63 63) u127 127),(R (R Z7578 u24 24) u28 28),(R u65 Z422 65)⟩,⟨Z1387,(R Z5319 u90 90),Z1387,Z1387⟩,⟨Z2242,(R Z5769 u106 106),Z2242,Z2242⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6720 u24 24),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5005,(R Z7723 u24 24),(R (R Z647 u69 69) u79 79)⟩,⟨(R u1 Z1663 1),(R (R Z5430 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u46 Z2467 46),Z6002,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3449,Z6883,Z3449,Z3449⟩⟩,⟨⟨Z864,(R Z5109 u84 84),Z7845,Z864⟩,⟨Z1828,(R Z5544 u106 106),Z1828,Z1828⟩,⟨Z2642,Z6244,Z2642,Z2642⟩,⟨Z3670,Z7077,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z160,Z4229,(R Z7358 u28 28),Z160⟩,⟨Z1127,(R (R Z5234 u63 63) u127 127),Z1127,Z1127⟩,⟨(R u7 Z1990 7),Z5693,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),(R Z6536 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z477 76),Z4924,(R Z7596 u28 28),(R u76 Z477 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5346 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u76 Z2286 76),(R Z5796 u107 107),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3317,(R Z6807 u24 24),Z3317,Z3317⟩⟩,⟨⟨Z681,(R Z5027 u107 107),(R Z7749 u28 28),Z681⟩,⟨Z1720,(R (R Z5463 u63 63) u127 127),Z1720,Z1720⟩,⟨(R Z2504 u110 110),(R Z6058 u24 24),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3515,Z6899,Z3515,Z3515⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5133 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1850,(R (R Z5576 u63 63) u127 127),Z1850,Z1850⟩,⟨(R u56 Z2667 56),(R Z6308 u24 24),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3732,(R Z7132 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z270,(R Z4383 u106 106),(R Z7443 u24 24),Z270⟩,⟨(R u57 Z1239 57),Z5262,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5718 u107 107),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u121 Z2962 121),Z6596,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4950 u90 90),Z7674,(R u76 Z578 76)⟩,⟨Z1556,(R (R Z5375 u90 90) u106 106),Z1556,Z1556⟩,⟨(R Z2345 u110 110),(R (R Z5831 u63 63) u127 127),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3351,(R Z6834 u24 24),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z716 7),(R Z5058 u84 84),Z7777,(R u7 Z716 7)⟩,⟨Z1757,Z5484,Z1757,Z1757⟩,⟨(R u121 Z2547 121),(R Z6126 u24 24),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3572,Z6957,Z3572,Z3572⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5155 u84 84) u106 106),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1866,(R (R Z5607 u63 63) u127 127),Z1866,Z1866⟩,⟨(R u56 Z2685 56),Z6368,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3789,Z7173,Z3789,Z3789⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38570 ok38570)
