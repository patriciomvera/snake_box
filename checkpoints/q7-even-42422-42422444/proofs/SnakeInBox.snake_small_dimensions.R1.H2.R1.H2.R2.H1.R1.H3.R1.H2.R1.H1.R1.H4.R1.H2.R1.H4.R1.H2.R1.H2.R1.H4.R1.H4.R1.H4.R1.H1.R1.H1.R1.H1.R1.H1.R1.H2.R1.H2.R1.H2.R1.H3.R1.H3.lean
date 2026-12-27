import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s31655 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1053944576715079738) (lf 57349) (lf 57349)) (node (lf 1035927981061849222) (lf 15302459444) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129206509478091) (lf 1144042956669141076) (lf 129206509478091) (lf 129206509478091)) (node (lf 17114783975) (lf 7305676339897124077576) (lf 17114783975) (lf 17114783975))) (node (node (lf 221195) (lf 139654620831870) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 981884780365381686) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322191048) (lf 1130534357481406472) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3482023) (lf 7453232284685629177876) (lf 3482023) (lf 3482023))) (node (node (lf 12013707411) (lf 125359358738456) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029082) (lf 1035951072080560186) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105785658228184424664121374) (lf 1103478676735262756) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3350935) (lf 7453232293481722200100) (lf 3350935) (lf 3350935))) (node (node (lf 86322065875085) (lf 8043600165833586163756) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 16644636758) (lf 14161584323) (lf 14161584323)) (node (lf 1630363545428901930) (lf 1130514570298343492) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 102263641554968))) (node (node (node (lf 1335431) (lf 16644636807) (lf 1335431) (lf 1335431)) (node (lf 58827831877675) (lf 1008926169741606964) (lf 58827831877675) (lf 58827831877675)) (node (lf 5167996941) (lf 1117015867520712794) (lf 5167996941) (lf 5167996941)) (node (lf 2056379) (lf 7453340364479616499720) (lf 2056379) (lf 2056379))) (node (node (lf 112710479126669) (lf 15435464728) (lf 112710479126669) (lf 112710479126669)) (node (lf 105564995944592) (lf 8634085132875273601078) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232775720983) (lf 1130485979774369812) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244303) (lf 8191246162823429537812) (lf 3244303) (lf 3244303))) (node (node (lf 10470203538) (lf 1008892084880834588) (lf 10470203538) (lf 10470203538)) (node (lf 69823350956087) (lf 126457260539968) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690018385) (lf 134702523793446) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342663) (lf 7453277330577507614758) (lf 3342663) (lf 3342663))) (node (node (lf 10671579287) (lf 981894681473007660) (lf 10671579287) (lf 10671579287)) (node (lf 125907840344261) (lf 139653413404798) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676909) (lf 5460866824533992112136) (lf 15906676909) (lf 15906676909)) (lf 819740903416971292))) (node (node (node (lf 2483200005) (lf 123154362794070) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 7527109351664846848054) (lf 1417261) (lf 1417261)) (node (lf 1062963875027648652) (lf 136354878718048) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1720444884026638398) (lf 7674521151578461880332) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1187975) (lf 1144016568389681176) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503578662) (lf 1116998273186922554) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 1130525562193559572) (lf 1794139) (lf 1794139)) (node (lf 3244315) (lf 909828289865531414) (lf 3244315) (lf 3244315))) (node (node (lf 819742003734659206) (lf 125357748617244) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200551866527) (lf 1026943873228472384) (lf 140200551866527) (lf 140200551866527)) (node (lf 15369789603) (lf 1130522265135022122) (lf 15369789603) (lf 15369789603)) (node (lf 3211615) (lf 828759099868315690) (lf 3211615) (lf 3211615))) (node (node (lf 123158188507280) (lf 136350985257004) (lf 123158188507280) (lf 123158188507280)) (node (lf 927851487757353094) (lf 9371927886321861476428) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 909361) (lf 6272568599774962565128) (lf 909361) (lf 909361)) (lf 136350985707564))) (node (node (node (lf 319495) (lf 126458870685792) (lf 319495) (lf 319495)) (node (lf 103915460010125) (lf 9371810780636921724982) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198023) (lf 1130494775062216712) (lf 13893198023) (lf 13893198023)) (node (lf 17249067233) (lf 5682272796012252938260) (lf 17249067233) (lf 17249067233))) (node (node (lf 9731940489) (lf 1008918473160097816) (lf 9731940489) (lf 9731940489)) (node (lf 136902151184567) (lf 981886979388637242) (lf 136902151184567) (lf 136902151184567)) (node (lf 745549) (lf 1130493676758532122) (lf 745549) (lf 745549)) (node (lf 3473717) (lf 7453223280784909303834) (lf 3473717) (lf 3473717))) (node (node (lf 120407060603027) (lf 1117012564825030684) (lf 120407060603027) (lf 120407060603027)) (node (lf 141300197744817) (lf 1053954476413370444) (lf 141300197744817) (lf 141300197744817)) (node (lf 127008828350631) (lf 1130534360165761072) (lf 127008828350631) (lf 127008828350631)) (node (lf 3449251) (lf 909831590682116158) (lf 3449251) (lf 3449251))) (node (node (lf 3557072931) (lf 1053942375476805684) (lf 3557072931) (lf 3557072931)) (node (lf 7969930299079227113608) (lf 1053962166686400596) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2023603) (lf 6493992579054663139336) (lf 2023603) (lf 2023603)) (lf 100064886947894)))) (node (node (node (node (lf 548871) (lf 126456723234880) (lf 548871) (lf 548871)) (node (lf 319525) (lf 139651399532596) (lf 319525) (lf 319525)) (node (lf 129207314800843) (lf 1144034160575987798) (lf 129207314800843) (lf 129207314800843)) (node (lf 141303956299993) (lf 7010555456314998652936) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1269899) (lf 981870486713761816) (lf 1269899) (lf 1269899)) (node (lf 4362477613) (lf 1053942375477051446) (lf 4362477613) (lf 4362477613)) (node (lf 1008921229322158224) (lf 1130493675819008012) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3211529) (lf 8781415872393642328084) (lf 3211529) (lf 3211529))) (node (node (lf 14161207443) (lf 136355146186776) (lf 14161207443) (lf 14161207443)) (node (lf 12953559227) (lf 136354744188986) (lf 12953559227) (lf 12953559227)) (node (lf 140202833862863) (lf 1130507971080994852) (lf 140202833862863) (lf 140202833862863)) (node (lf 3473729) (lf 828759099465662500) (lf 3473729) (lf 3473729))) (node (node (lf 846763051944411276) (lf 837764094328520748) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235342531) (lf 126458468565082) (lf 15235342531) (lf 15235342531)) (node (lf 131407411962059) (lf 1130517868967493702) (lf 131407411962059) (lf 131407411962059)) (lf 13422911512))) (node (node (node (lf 1597579) (lf 136353133191244) (lf 1597579) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 126458870366260) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082885) (lf 1144039664308437082) (lf 114912724082885) (lf 114912724082885)) (node (lf 2105589) (lf 8781541966586139164680) (lf 2105589) (lf 2105589))) (node (node (lf 112711552835717) (lf 864791188308672536) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959873587) (lf 1053968768856571958) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 1103473178103300116) (lf 1777753) (lf 1777753)) (node (lf 3178773) (lf 8191327227616722354196) (lf 3178773) (lf 3178773))) (node (node (lf 30238247673875) (lf 7084369465202851627036) (lf 30238247673875) (lf 30238247673875)) (node (lf 69823216672815) (lf 8265060184905422045248) (lf 69823216672815) (lf 69823216672815)) (node (lf 141302345490641) (lf 1130514568285077542) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260747) (lf 882806693175001126) (lf 3260747) (lf 3260747))) (node (node (lf 14966579351) (lf 136352865026092) (lf 14966579351) (lf 14966579351)) (node (lf 918844288368394372) (lf 981896874993287244) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8523735147) (lf 6493884492663606050824) (lf 8523735147) (lf 8523735147)) (lf 85771235803164))) (node (node (node (lf 10000343173) (lf 16644104278) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 8264979114614571089974) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 136355147186282) (lf 6376005711) (lf 6376005711)) (node (lf 141304358953151) (lf 828753600296828940) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1695883) (lf 1144019866924613656) (lf 1695883) (lf 1695883)) (node (lf 105015777091751) (lf 981894682412531770) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 1130494776001740822) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227943) (lf 7453340372176197894166) (lf 3227943) (lf 3227943))) (node (node (lf 48929945329673) (lf 918820091528314908) (lf 48929945329673) (lf 48929945329673)) (node (lf 1144019871287689374) (lf 9371954901322555981888) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15772442819) (lf 138001058758704) (lf 15772442819) (lf 15772442819)) (node (lf 3408225) (lf 8781505956480817807402) (lf 3408225) (lf 3408225))) (node (node (lf 2886000675) (lf 1026940573351362604) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177349128326) (lf 1117015866581188684) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 974947) (lf 7305586267904576503816) (lf 974947) (lf 974947)) (lf 9060384820))) (node (node (node (lf 1368199) (lf 15436906635) (lf 1368199) (lf 1368199)) (node (lf 8707655931444491223180) (lf 1008916279908368438) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040714439) (lf 134702523547656) (lf 16040714439) (lf 16040714439)) (node (lf 17248821441) (lf 828744804740546580) (lf 17248821441) (lf 17248821441))) (node (node (lf 1187977) (lf 128649974677528) (lf 1187977) (lf 1187977)) (node (lf 16644513974) (lf 1053944574500307002) (lf 16644513974) (lf 16644513974)) (node (lf 794653) (lf 138001058578458) (lf 794653) (lf 794653)) (node (lf 3408183) (lf 8781415875692177211418) (lf 3408183) (lf 3408183))) (node (node (lf 6862900449933387776138) (lf 1117015863359963164) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953559217) (lf 119860189937748) (lf 12953559217) (lf 12953559217)) (node (lf 135805189808295) (lf 138002669437008) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359103) (lf 8191246185913173721150) (lf 3359103) (lf 3359103))) (node (node (lf 125905692565667) (lf 1008908577555300404) (lf 125905692565667) (lf 125905692565667)) (node (lf 972891882211803272) (lf 126458870366292) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1859795) (lf 7453223270889304653832) (lf 1859795) (lf 1859795)) (lf 126456052146230)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13422477319) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288637449) (lf 5772050484) (lf 3288637449) (lf 3288637449)) (node (lf 8634058124478226456714) (lf 128658162139222) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1153058410315284696) (lf 8191147077034557440008) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 42333143965709) (lf 109962705862680) (lf 42333143965709) (lf 42333143965709)) (node (lf 4362477585) (lf 1053942375477067830) (lf 4362477585) (lf 4362477585)) (node (lf 6107619411) (lf 138001058463756) (lf 6107619411) (lf 6107619411)) (node (lf 3178765) (lf 891813891221798932) (lf 3178765) (lf 3178765))) (node (node (lf 29139004497941) (lf 6862963500321660567580) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953559197) (lf 1117021362931449914) (lf 12953559197) (lf 12953559197)) (node (lf 1144037465621479630) (lf 1103496268921569316) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3195205) (lf 8781442902787499622436) (lf 3195205) (lf 3195205))) (node (node (lf 6375596059) (lf 1116994973712465964) (lf 6375596059) (lf 6375596059)) (node (lf 11953868503918561476612) (lf 1053965471529648224) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9224444023324234498218) (lf 1130522267282505802) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 123154362794008))) (node (node (node (lf 7158066364012550996100) (lf 123154362794068) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129204227498147) (lf 16644866100) (lf 129204227498147) (lf 129204227498147)) (node (lf 130305886871693) (lf 1117021365078933594) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007229) (lf 8191327221019652587528) (lf 2007229) (lf 2007229))) (node (node (lf 7527046280383705464964) (lf 136351656099864) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824099) (lf 9371999931821271629878) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332377) (lf 1130500273425743892) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162391) (lf 6494001593950499291158) (lf 3162391) (lf 3162391))) (node (node (lf 84022336846697872777953286) (lf 9371765730346996776988) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 96114251522628260181950494) (lf 125357211156544) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 17248821465) (lf 1130500274902138922) (lf 17248821465) (lf 17248821465)) (node (lf 3211601) (lf 972878685722574886) (lf 3211601) (lf 3211601))) (node (node (lf 15101075615) (lf 8265060173910305767468) (lf 15101075615) (lf 15101075615)) (node (lf 1630279) (lf 1053954470104957004) (lf 1630279) (lf 1630279)) (node (lf 140203773485263) (lf 5534689829625983565832) (lf 140203773485263) (lf 140203773485263)) (lf 94567060111404))) (node (node (node (lf 11074117765) (lf 1053962168901124186) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292621) (lf 9371783759039157452854) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 1144050660498456682) (lf 7449731147) (lf 7449731147)) (node (lf 140204310388959) (lf 8781415867995595816972) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 927828394321723526) (lf 119860189937688) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 105015642841255) (lf 136352865140794) (lf 105015642841255) (lf 105015642841255)) (node (lf 120410684874907) (lf 1130507970141470742) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195179) (lf 7453367393773962166294) (lf 3195179) (lf 3195179))) (node (node (lf 50031738740763) (lf 981870486714220572) (lf 50031738740763) (lf 50031738740763)) (node (lf 175926223028272) (lf 9371999937318829768768) (lf 175926223028272) (lf 175926223028272)) (node (lf 130307497435301) (lf 1103492971191943216) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457387) (lf 1071957878195994672) (lf 3457387) (lf 3457387))) (node (node (lf 15235063971) (lf 1117015864433705004) (lf 15235063971) (lf 15235063971)) (node (lf 119311039013063) (lf 1117021364139409484) (lf 119311039013063) (lf 119311039013063)) (node (lf 2023669) (lf 6272586614173472079880) (lf 2023669) (lf 2023669)) (lf 15301926964))) (node (node (node (lf 9739988966106397196292) (lf 128658296627306) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719403) (lf 136352865108022) (lf 3288719403) (lf 3288719403)) (node (lf 5436465229) (lf 1103490769484300296) (lf 5436465229) (lf 5436465229)) (node (lf 3219847) (lf 6125057704176870785044) (lf 3219847) (lf 3219847))) (node (node (lf 1712273) (lf 15435743256) (lf 1712273) (lf 1712273)) (node (lf 1414164371814629418) (lf 1144016568389910586) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1826911) (lf 1103492969715548186) (lf 1826911) (lf 1826911)) (node (lf 3391803) (lf 7453340374375221149722) (lf 3391803) (lf 3391803))) (node (node (lf 8043618172539877081226) (lf 136354878160924) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17248559281) (lf 128656283091028) (lf 17248559281) (lf 17248559281)) (node (lf 1108012517094375590) (lf 1130512370872401982) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3539327)) (node (node (lf 125355399856260) (lf 105558753935412) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829979623499) (lf 15436906580) (lf 58829979623499) (lf 58829979623499)) (node (lf 2040053) (lf 828753600028393480) (lf 2040053) (lf 2040053)) (lf 918836587893719098)))) (node (node (node (node (lf 1335429) (lf 123158725189728) (lf 1335429) (lf 1335429)) (node (lf 1333091880531165192) (lf 15435726900) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 44535388921925) (lf 1144042956669141078) (lf 44535388921925) (lf 44535388921925)) (node (lf 1153058410180837560) (lf 972878683709308936) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 81000833945388945089052676) (lf 136350984929304) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12886352044) (lf 8634058111277509328950) (lf 12886352044) (lf 12886352044)) (node (lf 48933972254741) (lf 1130517865075179532) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293453) (lf 999900282278887444) (lf 3293453) (lf 3293453))) (node (node (lf 83417800140907063963435012) (lf 1026915283509805084) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35738356244535) (lf 109964048367680) (lf 35738356244535) (lf 35738356244535)) (node (lf 1144037465621381278) (lf 1130534359360454692) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3162439) (lf 828755801064947750) (lf 3162439) (lf 3162439))) (node (node (lf 1302683) (lf 1116998272247398444) (lf 1302683) (lf 1302683)) (node (lf 1459212463857246212) (lf 16644866248) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 15906726117) (lf 1130534362313244752) (lf 15906726117) (lf 15906726117)) (lf 16644136984))) (node (node (node (lf 4630585349) (lf 16644104276) (lf 4630585349) (lf 4630585349)) (node (lf 1053936882281627786) (lf 1144042956669141044) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1062963875027697860) (lf 1053967672163516512) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 69826438225983) (lf 828743704692031500) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 647185) (lf 981886979388424216) (lf 647185) (lf 647185)) (node (lf 1387137825643986964) (lf 864793388674187322) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136904298930377) (lf 1130512368053829652) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293463) (lf 7305703369191469744150) (lf 3293463) (lf 3293463))) (node (node (lf 819742003734659206) (lf 864776895999770652) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200686117047) (lf 1144019866924777536) (lf 140200686117047) (lf 140200686117047)) (node (lf 7181459523) (lf 1130512369530224682) (lf 7181459523) (lf 7181459523)) (node (lf 3359063) (lf 7674755353052736733222) (lf 3359063) (lf 3359063))) (node (node (lf 15101075601) (lf 1008900880974118956) (lf 15101075601) (lf 15101075601)) (node (lf 1468220762757849094) (lf 136353132757068) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 139654017663182) (lf 828743704423596040) (lf 139654017663182) (lf 139654017663182)) (lf 94567328809004))) (node (node (node (lf 13221798021) (lf 125359358738439) (lf 13221798021) (lf 13221798021)) (node (lf 103915728511141) (lf 8043645207327418089526) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448523) (lf 1130485978969063432) (lf 14027448523) (lf 14027448523)) (node (lf 9445881521099734106302) (lf 909828289194442764) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 5435957261) (lf 128656283090968) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925142) (lf 8265060181606887161914) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126020317460381850) (lf 1130514567211335702) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3457325) (lf 8191264178321450680342) (lf 3457325) (lf 3457325))) (node (node (lf 85232590957989897410068490) (lf 1053928081825890332) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953575613) (lf 981896882375311436) (lf 12953575613) (lf 12953575613)) (node (lf 9003074083391570215076) (lf 1103500667773452336) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457393) (lf 7674755358550294872112) (lf 3457393) (lf 3457393))) (node (node (lf 12013887651) (lf 1144050656337707052) (lf 12013887651) (lf 12013887651)) (node (lf 114912455598217) (lf 16643702868) (lf 114912455598217) (lf 114912455598217)) (node (lf 2007219) (lf 7453178234893030866952) (lf 2007219) (lf 2007219)) (lf 837769595577647158))) (node (node (node (lf 109960827576454) (lf 139653412905086) (lf 109960827576454) (lf 109960827576454)) (node (lf 3154468903) (lf 8265060179407863906358) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573321) (lf 1103496267042521096) (lf 123709085573321) (lf 123709085573321)) (node (lf 3293443) (lf 7453223277486374420500) (lf 3293443) (lf 3293443))) (node (node (lf 1812111379) (lf 125358956036120) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276699) (lf 8634058113476532584506) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909938767) (lf 1130525562596212762) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211583) (lf 7969903251635556663322) (lf 3211583) (lf 3211583))) (node (node (lf 1946329101) (lf 1008900880973856812) (lf 1946329101) (lf 1946329101)) (node (lf 5033730115) (lf 123158724870230) (lf 5033730115) (lf 5033730115)) (node (lf 61030076801067) (lf 1130522266477199422) (lf 61030076801067) (lf 61030076801067)) (lf 94567060045848)) (node (node (lf 10846928735012479320070) (lf 112163608428596) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291179273090748661770) (lf 128658296356948) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986667575) (lf 8191102041038283653128) (lf 7986667575) (lf 7986667575)) (lf 981886982677020730))))) (node (node (node (node (node (lf 155653) (lf 136351925231674) (lf 155653) (lf 155653)) (node (lf 126456052375686) (lf 15436677172) (lf 126456052375686) (lf 126456052375686)) (node (lf 120410282221763) (lf 139654620758100) (lf 120410282221763) (lf 120410282221763)) (node (lf 17114783927) (lf 7453250292487068925960) (lf 17114783927) (lf 17114783927))) (node (node (lf 352267) (lf 139654620864638) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 1008906378532257846) (lf 7449600047) (lf 7449600047)) (node (lf 8265082710607389065360) (lf 1130485979237498892) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3547567) (lf 8191102047635353419796) (lf 3547567) (lf 3547567))) (node (node (lf 14161191059) (lf 136354475016216) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150619963546) (lf 8634085135074296856634) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 105785658223678075989245982) (lf 1130500274499485732) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3375425) (lf 7674593222366639472676) (lf 3375425) (lf 3375425))) (node (node (lf 10537312397) (lf 1116992774689177644) (lf 10537312397) (lf 10537312397)) (node (lf 15235326147) (lf 139651399532630) (lf 15235326147) (lf 15235326147)) (node (lf 131407546245323) (lf 1130525565414785092) (lf 131407546245323) (lf 131407546245323)) (lf 102263909990424))) (node (node (node (lf 1597575) (lf 16644636811) (lf 1597575) (lf 1597575)) (node (lf 58827831894059) (lf 126458467663924) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388872717) (lf 9371954915616207143002) (lf 44535388872717) (lf 44535388872717)) (node (lf 2105595) (lf 8781505937789120135176) (lf 2105595) (lf 2105595))) (node (node (lf 112711552868493) (lf 128649974415384) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 9371954895824997842998) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 1130488178797658132) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260687) (lf 7674755343157132083220) (lf 3260687) (lf 3260687))) (node (node (lf 10000416900) (lf 125354794975260) (lf 10000416900) (lf 10000416900)) (node (lf 34638576148527) (lf 136352865189952) (lf 34638576148527) (lf 34638576148527)) (node (lf 1585320401457315920) (lf 138001058676774) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162443) (lf 7674638259462424887334) (lf 3162443) (lf 3162443))) (node (node (lf 12819095707) (lf 1008916279237279788) (lf 12819095707) (lf 12819095707)) (node (lf 112713432342661) (lf 136355146956906) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906480301) (lf 5534653800828964536328) (lf 15906480301) (lf 15906480301)) (lf 837755301926486044))) (node (node (node (lf 4630683653) (lf 15301959766) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 837769591886659638) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 1117021365481586784) (lf 1695823) (lf 1695823)) (node (lf 14093884494345342271550) (lf 7453178237092054122508) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1302673) (lf 109964048203800) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578646) (lf 918844287629230138) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6376087627) (lf 1130534358286712852) (lf 6376087627) (lf 6376087627)) (node (lf 3277083) (lf 972878684648833046) (lf 3277083) (lf 3277083))) (node (node (lf 13745439023113) (lf 126457260245020) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200551833759) (lf 1035951072483213376) (lf 140200551833759) (lf 140200551833759)) (node (lf 15772475619) (lf 1130525563669954602) (lf 15772475619) (lf 15772475619)) (node (lf 3277151) (lf 7010555475006696325162) (lf 3277151) (lf 3277151))) (node (node (lf 123158188490896) (lf 136350985273388) (lf 123158188490896) (lf 123158188490896)) (node (lf 8486430125394151096454) (lf 1026943874033778764) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449747505) (lf 828744803935240200) (lf 7449747505) (lf 7449747505)) (lf 102263641554996))) (node (node (node (lf 581639) (lf 126458870718560) (lf 581639) (lf 581639)) (node (lf 130303739076749) (lf 918844287360794678) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972619) (lf 1130496974085505032) (lf 14966972619) (lf 14966972619)) (node (lf 17249067201) (lf 6051207677487115059220) (lf 17249067201) (lf 17249067201))) (node (node (lf 1187981) (lf 136353132675096) (lf 1187981) (lf 1187981)) (node (lf 12886417590) (lf 1008908577555513402) (lf 12886417590) (lf 12886417590)) (node (lf 745501) (lf 1130494776270176282) (lf 745501) (lf 745501)) (node (lf 3506485) (lf 828753601236353050) (lf 3506485) (lf 3506485))) (node (node (lf 120409073885339) (lf 1026943870812553244) (lf 120409073885339) (lf 120409073885339)) (node (lf 17248559295) (lf 136353133690956) (lf 17248559295) (lf 17248559295)) (node (lf 135805726941383) (lf 138001461477438) (lf 135805726941383) (lf 135805726941383)) (node (lf 3187075) (lf 999903583229689918) (lf 3187075) (lf 3187075))) (node (node (lf 29140078338083) (lf 136351656099892) (lf 29140078338083) (lf 29140078338083)) (node (lf 936859236700815496) (lf 136354072313940) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2056419) (lf 828752500516749320) (lf 2056419) (lf 2056419)) (lf 981884783653765174)))) (node (node (node (node (lf 286739) (lf 136352327884864) (lf 286739) (lf 286739)) (node (lf 3288653833) (lf 112155823800372) (lf 3288653833) (lf 3288653833)) (node (lf 129207314768067) (lf 125359358738518) (lf 129207314768067) (lf 129207314768067)) (node (lf 141303956299961) (lf 7305703361494888349704) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1400971) (lf 1053928081825431576) (lf 1400971) (lf 1400971)) (node (lf 3288702993) (lf 136351656345654) (lf 3288702993) (lf 3288702993)) (node (lf 1008921229187940496) (lf 1130494775330652172) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3227913) (lf 828759098391920660) (lf 3227913) (lf 3227913))) (node (node (lf 12013756563) (lf 1144042956669141016) (lf 12013756563) (lf 12013756563)) (node (lf 12685107373) (lf 1053968769125007418) (lf 12685107373) (lf 12685107373)) (node (lf 140202833862815) (lf 1103489671851704356) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522881) (lf 7010555471708161441828) (lf 3522881) (lf 3522881))) (node (node (lf 1302559) (lf 8043618180232095678508) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 136354073215066) (lf 14161633475) (lf 14161633475)) (node (lf 131407411962027) (lf 1130525565549002822) (lf 131407411962027) (lf 131407411962027)) (lf 9060384792))) (node (node (node (lf 1335443) (lf 9060401236) (lf 1335443) (lf 1335443)) (node (lf 90068884532267570048622602) (lf 1053965465221333044) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912724082829) (lf 1053968771272491098) (lf 114912724082829) (lf 114912724082829)) (node (lf 2105581) (lf 7674755336560062316552) (lf 2105581) (lf 2105581))) (node (node (lf 112711552966797) (lf 109963377033240) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550856883) (lf 136354878373942) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348821) (lf 1130494775867523092) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195157) (lf 7453178242589612261398) (lf 3195157) (lf 3195157))) (node (node (lf 30238650343447) (lf 900819991501651996) (lf 30238650343447) (lf 30238650343447)) (node (lf 96111964126363120197550110) (lf 1117004870659440704) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321425) (lf 1130517866820010022) (lf 15101321425) (lf 15101321425)) (node (lf 3293515) (lf 891813892429758502) (lf 3293515) (lf 3293515))) (node (node (lf 14966841503) (lf 1144024268058640428) (lf 14966841503) (lf 14966841503)) (node (lf 8412634141899923931268) (lf 1008918473160163404) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69826438324303) (lf 7010393326728413020168) (lf 69826438324303) (lf 69826438324303)) (lf 981870490002604060))) (node (node (node (lf 11074084997) (lf 16644137046) (lf 11074084997) (lf 11074084997)) (node (lf 1351106279510458404) (lf 1035930181090885686) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449747535) (lf 139654621593726) (lf 7449747535) (lf 7449747535)) (node (lf 141304358887647) (lf 7453232280287582666764) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1302663) (lf 112163608428568) (lf 1302663) (lf 1302663)) (node (lf 105015777091735) (lf 1008916280176803898) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245066955) (lf 1130496975025029142) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260711) (lf 7969849206241004863510) (lf 3260711) (lf 3260711))) (node (node (lf 1269787) (lf 8265060165114212745244) (lf 1269787) (lf 1269787)) (node (lf 1144019871287656606) (lf 136354744238144) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15772442787) (lf 1130507971886301232) (lf 15772442787) (lf 15772442787)) (node (lf 3490145) (lf 7674755355251759988778) (lf 3490145) (lf 3490145))) (node (node (lf 11208532131) (lf 1117012565898772524) (lf 11208532131) (lf 11208532131)) (node (lf 114912455614661) (lf 9371954907919625748556) (lf 114912455614661) (lf 114912455614661)) (node (lf 974899) (lf 7453160220494521352200) (lf 974899) (lf 974899)) (lf 9328820276))) (node (node (node (lf 1630343) (lf 128658162409578) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488486540) (lf 125357748830262) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040845519) (lf 138001058430984) (lf 16040845519) (lf 16040845519)) (node (lf 1157564758855778496) (lf 7453160227091591118868) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 11879456905) (lf 16643686424) (lf 11879456905) (lf 11879456905)) (node (lf 16644571321) (lf 136351924781114) (lf 16644571321) (lf 16644571321)) (node (lf 696397) (lf 1130507970409906202) (lf 696397) (lf 696397)) (node (lf 3424567) (lf 7453277323980437848090) (lf 3424567) (lf 3424567))) (node (node (lf 8043492070650799079562) (lf 9371954881531346681884) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526449) (lf 123158724870228) (lf 12953526449) (lf 12953526449)) (node (lf 1108016365720846534) (lf 138003608961118) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3383707) (lf 7969903271426765963326) (lf 3383707) (lf 3383707))) (node (node (lf 125905692565637) (lf 1053944574500094004) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 1053965465221333076) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 7674584199774221926408) (lf 1859763) (lf 1859763)) (lf 1053942377423388726)))) (node (node (node (node (lf 1106053) (lf 13422878806) (lf 1106053) (lf 1106053)) (node (lf 401445) (lf 119852807913524) (lf 401445) (lf 401445)) (node (lf 8634058123378647646346) (lf 16644866134) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1153058410315284664) (lf 8781442887394336833544) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 42333143932933) (lf 94563637493784) (lf 42333143932933) (lf 42333143932933)) (node (lf 532529) (lf 1144014369366655030) (lf 532529) (lf 532529)) (node (lf 14698569923) (lf 1130507969470382092) (lf 14698569923) (lf 14698569923)) (node (lf 3195149) (lf 909828289731313684) (lf 3195149) (lf 3195149))) (node (node (lf 46731190542357) (lf 7527046286976412385308) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992669) (lf 9371999934020294885434) (lf 12684992669) (lf 12684992669)) (node (lf 1008928926708908190) (lf 1130517866685792292) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227973) (lf 909828290805055524) (lf 3227973) (lf 3227973))) (node (node (lf 4228112407) (lf 9371783753541599313964) (lf 4228112407) (lf 4228112407)) (node (lf 1459208065340948484) (lf 136354475868256) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 9224444023324234301610) (lf 1130525565817438282) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 15301926936))) (node (node (node (lf 872488965) (lf 123154631229524) (lf 872488965) (lf 872488965)) (node (lf 129205167038635) (lf 128658296356916) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724033677) (lf 9371999951612480929882) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941693) (lf 8781650052977196253192) (lf 1941693) (lf 1941693))) (node (node (lf 7527046286980976582794) (lf 1144014369366392856) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550824083) (lf 1144050657008795702) (lf 12550824083) (lf 12550824083)) (node (lf 1549287205854937112) (lf 134702523645972) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 3211543) (lf 828753600967917590) (lf 3211543) (lf 3211543))) (node (node (lf 84023517438318590189256710) (lf 900822190524940316) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115691405495) (lf 126456722784320) (lf 106115691405495) (lf 106115691405495)) (node (lf 17248821457) (lf 138001058709546) (lf 17248821457) (lf 17248821457)) (node (lf 3244369) (lf 999900283486847014) (lf 3244369) (lf 3244369))) (node (node (lf 12953297041) (lf 1035940076024594476) (lf 12953297041) (lf 12953297041)) (node (lf 12027664488512300269574) (lf 136353132740684) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 140203773452495) (lf 6051198663690790535176) (lf 140203773452495) (lf 140203773452495)) (lf 837764092583575559))) (node (node (node (lf 13221601413) (lf 136354072715354) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577771) (lf 900825490804703286) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989319) (lf 1130480481410842632) (lf 6375989319) (lf 6375989319)) (node (lf 140204310257855) (lf 7010555458514021908492) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1187857) (lf 123158724870168) (lf 1187857) (lf 1187857)) (node (lf 105015642742935) (lf 1144024268998164538) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126021967331868874) (lf 1130511268676403222) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244331) (lf 7674728322658879438870) (lf 3244331) (lf 3244331))) (node (node (lf 85231410240267290920763402) (lf 1008892084881096732) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 21475369022) (lf 1144050657679884352) (lf 21475369022) (lf 21475369022)) (node (lf 1099008066820260036) (lf 1130514568956166192) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3285391) (lf 7453340386469849055280) (lf 3285391) (lf 3285391))) (node (node (lf 11476983971) (lf 136354744074284) (lf 11476983971) (lf 11476983971)) (node (lf 114912455614601) (lf 1144050658485190732) (lf 114912455614601) (lf 114912455614601)) (node (lf 2056437) (lf 828747002958528520) (lf 2056437) (lf 2056437)) (lf 16644104244))) (node (node (node (lf 79174032212100) (lf 16644882571) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288719399) (lf 1144024268729729078) (lf 3288719399) (lf 3288719399)) (node (lf 6510223437) (lf 1130512367248523272) (lf 6510223437) (lf 6510223437)) (node (lf 3252619) (lf 6272631656766815633428) (lf 3252619) (lf 3252619))) (node (node (lf 14027202705) (lf 16643702808) (lf 14027202705) (lf 14027202705)) (node (lf 1414164371814629402) (lf 8265123232001670463546) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690034775) (lf 1130514567479771162) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440955) (lf 8781505947684724785178) (lf 3440955) (lf 3440955))) (node (node (lf 1286173) (lf 1117021360918183964) (lf 1286173) (lf 1286173)) (node (lf 9445602264933595545776) (lf 16644636756) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1108016365720617126) (lf 1103492972131467326) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 16644136967)) (node (node (lf 1026915284114751620) (lf 1008911876090232884) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979639883) (lf 128658162139220) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007269) (lf 7305658325498614562824) (lf 2007269) (lf 2007269)) (lf 102263641767994)))) (node (node (node (node (lf 1597573) (lf 15302459527) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 128649974677556) (lf 1400875) (lf 1400875)) (node (lf 5436448843) (lf 1026943874973302874) (lf 5436448843) (lf 5436448843)) (node (lf 2089211) (lf 999900281473581064) (lf 2089211) (lf 2089211))) (node (node (lf 81000834017446539126980612) (lf 13422198808) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879678096) (lf 9371927874227233570870) (lf 11879678096) (lf 11879678096)) (node (lf 5704818709) (lf 1130525561656688652) (lf 5704818709) (lf 5704818709)) (node (lf 3326221) (lf 1071957876316946452) (lf 3326221) (lf 3326221))) (node (node (lf 83418980732527781374738436) (lf 109961632186396) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35738356244527) (lf 109964048384064) (lf 35738356244527) (lf 35738356244527)) (node (lf 1144036915530023070) (lf 1130496976098770982) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3211591) (lf 7453250308979743342630) (lf 3211591) (lf 3211591))) (node (node (lf 1302679) (lf 918844286689706028) (lf 1302679) (lf 1302679)) (node (lf 112713432342723) (lf 139653279187070) (lf 112713432342723) (lf 112713432342723)) (node (lf 15906726093) (lf 1130525566756962392) (lf 15906726093) (lf 15906726093)) (lf 139647037456408))) (node (node (node (lf 1409392645) (lf 16644137044) (lf 1409392645) (lf 1409392645)) (node (lf 1053944578930204810) (lf 139654620758068) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 936861435992506508) (lf 136354744500320) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1720444884563640414) (lf 7453151215494289850380) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 385035) (lf 126456319918104) (lf 385035) (lf 385035)) (node (lf 169328347742228) (lf 8043645209526441345082) (lf 169328347742228) (lf 169328347742228)) (node (lf 15034163400) (lf 1103492969312894996) (lf 15034163400) (lf 15034163400)) (node (lf 3326231) (lf 7453277321781414592534) (lf 3326231) (lf 3326231))) (node (node (lf 86871553228934) (lf 8265006121918684200988) (lf 86871553228934) (lf 86871553228934)) (node (lf 140200686117023) (lf 8265123235300205346880) (lf 140200686117023) (lf 140200686117023)) (node (lf 15504023779) (lf 1103492970789290026) (lf 15504023779) (lf 15504023779)) (node (lf 3408215) (lf 7969903258232626429990) (lf 3408215) (lf 3408215))) (node (node (lf 105563720745104) (lf 125355868979244) (lf 105563720745104) (lf 105563720745104)) (node (lf 12027664488512300269574) (lf 8265123241897275113548) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139654017630414) (lf 7453151213295266594824) (lf 139654017630414) (lf 139654017630414)) (lf 125355869397036))) (node (node (node (lf 7231862348606289805445) (lf 125359359058016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390243469) (lf 8265006136212335362102) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 1130488177992351752) (lf 14027448519) (lf 14027448519)) (node (lf 9445881521099733975230) (lf 7453340366678639755276) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3288473609) (lf 16644636696) (lf 3288473609) (lf 3288473609)) (node (lf 9076626847213796245654) (lf 8633995063081749282874) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956382669815962) (lf 1130517865746268182) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3375413) (lf 8191291199919214952470) (lf 3375413) (lf 3375413))) (node (node (lf 102815008792731) (lf 136349911515164) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691389105) (lf 1008918480139583564) (lf 106115691389105) (lf 106115691389105)) (node (lf 1099008066820014244) (lf 1130522265537675312) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3482023) (lf 7969903263730184568880) (lf 3482023) (lf 3482023))) (node (node (lf 15235113123) (lf 109963377033268) (lf 15235113123) (lf 15235113123)) (node (lf 119310502109321) (lf 1008926169741606996) (lf 119310502109321) (lf 119310502109321)) (node (lf 2056439) (lf 8781343808202534502408) (lf 2056439) (lf 2056439)) (lf 109963377696822))) (node (node (node (lf 109960827576452) (lf 136355146457194) (lf 109960827576452) (lf 109960827576452)) (node (lf 4228243499) (lf 1035940076695683126) (lf 4228243499) (lf 4228243499)) (node (lf 123709085556937) (lf 1130517864806744072) (lf 123709085556937) (lf 123709085556937)) (node (lf 3326211) (lf 7969732111551181389844) (lf 3326211) (lf 3326211))) (node (node (lf 1812127763) (lf 1053962166686400536) (lf 1812127763) (lf 1812127763)) (node (lf 105015911211163) (lf 1117012566838296634) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451415) (lf 1130534358689366042) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244351) (lf 8191264180520473935898) (lf 3244351) (lf 3244351))) (node (node (lf 10537361557) (lf 136350984994860) (lf 10537361557) (lf 10537361557)) (node (lf 5033746499) (lf 15302459478) (lf 5033746499) (lf 5033746499)) (node (lf 61030076604459) (lf 1130525565012131902) (lf 61030076604459) (lf 61030076604459)) (lf 9060122648)) (node (node (lf 127005875298467) (lf 13422460980) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385855918090) (lf 16644882516) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 17114800375) (lf 6494019600652427411464) (lf 17114800375) (lf 17114800375)) (lf 125356808290311))))) (node (node (node (node (node (lf 548869) (lf 109964048818240) (lf 548869) (lf 548869)) (node (lf 3288653861) (lf 128656283090996) (lf 3288653861) (lf 3288653861)) (node (lf 129206375243971) (lf 126458467663958) (lf 129206375243971) (lf 129206375243971)) (node (lf 16577781943) (lf 8191120055436793167880) (lf 16577781943) (lf 16577781943))) (node (node (lf 614411) (lf 774704900767711256) (lf 614411) (lf 614411)) (node (lf 1450033) (lf 125356540067894) (lf 1450033) (lf 1450033)) (node (lf 941365585509941392) (lf 1130488178260787212) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3383707) (lf 6494019607249497178132) (lf 3383707) (lf 3383707))) (node (node (lf 10403111059) (lf 1144037459110920216) (lf 10403111059) (lf 10403111059)) (node (lf 9224218816401005428890) (lf 1117015865373229114) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025195727) (lf 134702523777060) (lf 123710025195727) (lf 123710025195727)) (node (lf 3408193) (lf 6494019616045590200356) (lf 3408193) (lf 3408193))) (node (node (lf 12684861589) (lf 900822191598682156) (lf 12684861589) (lf 12684861589)) (node (lf 13624729795) (lf 1008926176720978010) (lf 13624729795) (lf 13624729795)) (node (lf 131407546245291) (lf 1130534361507938372) (lf 131407546245291) (lf 131407546245291)) (lf 105562176487448))) (node (node (node (lf 1204363) (lf 981896878281670732) (lf 1204363) (lf 1204363)) (node (lf 58827831861283) (lf 136354072313908) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436448781) (lf 1053967671760863322) (lf 5436448781) (lf 5436448781)) (node (lf 2056429) (lf 7453376393276635529224) (lf 2056429) (lf 2056429))) (node (node (lf 95118293049477) (lf 16643424280) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691421747) (lf 1053967669344944182) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 1103472078591655956) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293455) (lf 7969903248337021779988) (lf 3293455) (lf 3293455))) (node (node (lf 10470203524) (lf 1053928081825628188) (lf 10470203524) (lf 10470203524)) (node (lf 69823216705591) (lf 1144024269400817728) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345490649) (lf 1130507971215212582) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195211) (lf 8191147093527231856678) (lf 3195211) (lf 3195211))) (node (node (lf 14966579355) (lf 125357748748332) (lf 14966579355) (lf 14966579355)) (node (lf 125907571875973) (lf 1144042961635360874) (lf 125907571875973) (lf 125907571875973)) (node (lf 1067481769849749676) (lf 6051162634893771505672) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 85770967351324))) (node (node (node (lf 4630814725) (lf 15436144726) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 837769592020877366) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 9371999954911015813216) (lf 5436465227) (lf 5436465227)) (node (lf 141304358953199) (lf 6493992581253686394892) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1695889) (lf 1053947873035026456) (lf 1695889) (lf 1695889)) (node (lf 101717107957927) (lf 109963645714490) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376087579) (lf 1130488178931875862) (lf 6376087579) (lf 6376087579)) (node (lf 3293467) (lf 999900282413105174) (lf 3293467) (lf 3293467))) (node (node (lf 48929945346069) (lf 136352864895004) (lf 48929945346069) (lf 48929945346069)) (node (lf 864796144299327646) (lf 8634085138372831739968) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15504007363) (lf 1130534359763107882) (lf 15504007363) (lf 15504007363)) (node (lf 3318163) (lf 7305703380186586021930) (lf 3318163) (lf 3318163))) (node (node (lf 1335331) (lf 1144008871808516140) (lf 1335331) (lf 1335331)) (node (lf 1035937878814244998) (lf 1035951073288519756) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 663601) (lf 7010438362724686807048) (lf 663601) (lf 663601)) (lf 13422878772))) (node (node (node (lf 1122439) (lf 136354475335776) (lf 1122439) (lf 1122439)) (node (lf 6936768500368374268044) (lf 109963377279030) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040714443) (lf 1103478674856214536) (lf 16040714443) (lf 16040714443)) (node (lf 17249018081) (lf 6124994653782087483412) (lf 17249018081) (lf 17249018081))) (node (node (lf 11879456909) (lf 5772050456) (lf 11879456909) (lf 11879456909)) (node (lf 136352328261814) (lf 125356808503354) (lf 136352328261814) (lf 136352328261814)) (node (lf 794709) (lf 1130496975293464602) (lf 794709) (lf 794709)) (node (lf 3522869) (lf 7453232287984164061210) (lf 3522869) (lf 3522869))) (node (node (lf 120409073901723) (lf 1035951070067294236) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115557171377) (lf 1144026468960944204) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805726941351) (lf 138001998348358) (lf 135805726941351) (lf 135805726941351)) (node (lf 3219847) (lf 1071971072872398928) (lf 3219847) (lf 3219847))) (node (node (lf 3557138469) (lf 109963645501492) (lf 3557138469) (lf 3557138469)) (node (lf 972888033719779464) (lf 1144034160575987796) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2056403) (lf 7010501413119470108680) (lf 2056403) (lf 2056403)) (lf 1008906381149601846)))) (node (node (node (node (lf 548883) (lf 112163608944716) (lf 548883) (lf 548883)) (node (lf 401447) (lf 1008918473160097844) (lf 401447) (lf 401447)) (node (lf 8043708269824413548682) (lf 136354475016278) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136905775325369) (lf 7453277314084833198088) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1663115) (lf 136349911056408) (lf 1663115) (lf 1663115)) (node (lf 401453) (lf 1144014369366638646) (lf 401453) (lf 401453)) (node (lf 1728595) (lf 1130496974353940492) (lf 1728595) (lf 1728595)) (node (lf 3260681) (lf 7453277320681902964756) (lf 3260681) (lf 3260681))) (node (node (lf 14161240211) (lf 139654620758040) (lf 14161240211) (lf 14161240211)) (node (lf 12685107357) (lf 136354878406714) (lf 12685107357) (lf 12685107357)) (node (lf 140202699612367) (lf 1130512369127571492) (lf 140202699612367) (lf 140202699612367)) (node (lf 3547567) (lf 7305703376888051138596) (lf 3547567) (lf 3547567))) (node (node (lf 2080595991) (lf 8264979109117012951084) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 1144034165542338650) (lf 15235375299) (lf 15235375299)) (node (lf 131407411765419) (lf 1130534361642156102) (lf 131407411765419) (lf 131407411765419)) (lf 9328820248))) (node (node (node (lf 1597587) (lf 9328836692) (lf 1597587) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 136354475016244) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886871749) (lf 136354878668890) (lf 130305886871749) (lf 130305886871749)) (node (lf 2105533) (lf 7969903241739952013320) (lf 2105533) (lf 2105533))) (node (node (lf 6346382602072256233604) (lf 981884780365135896) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282388643) (lf 1144040761404145718) (lf 12282388643) (lf 12282388643)) (node (lf 48934106603545) (lf 1130496974890811412) (lf 48934106603545) (lf 48934106603545)) (node (lf 3227925) (lf 6493992586751244533782) (lf 3227925) (lf 3227925))) (node (node (lf 47832447000599) (lf 819740899725983772) (lf 47832447000599) (lf 47832447000599)) (node (lf 96114251527134608856825886) (lf 981890277923520576) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 17248821471) (lf 1130525563401519142) (lf 17248821471) (lf 17248821471)) (node (lf 3342667) (lf 909828290939273254) (lf 3342667) (lf 3342667))) (node (node (lf 12953313437) (lf 918828887621337132) (lf 12953313437) (lf 12953313437)) (node (lf 1026930679425286276) (lf 125358016462924) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 140203773485287) (lf 7453115184498247565320) (lf 140203773485287) (lf 140203773485287)) (lf 136349911932956))) (node (node (node (lf 13221568645) (lf 1008926172358901850) (lf 13221568645) (lf 13221568645)) (node (lf 1351106279510409228) (lf 8633913996089433210934) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5302214727) (lf 136355147202666) (lf 5302214727) (lf 5302214727)) (node (lf 141304358887615) (lf 6494019602851450667020) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1695879) (lf 13422460952) (lf 1695879) (lf 1695879)) (node (lf 101717107859607) (lf 125357748863034) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066907) (lf 1130500273559961622) (lf 122610245066907) (lf 122610245066907)) (node (lf 3457321) (lf 8191210135125922136086) (lf 3457321) (lf 3457321))) (node (node (lf 50029725442067) (lf 1026932875696111644) (lf 50029725442067) (lf 50029725442067)) (node (lf 1144019321196298398) (lf 136354878455872) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 8634112179769926238370) (lf 1130511270421233712) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3514795) (lf 909828291610361904) (lf 3514795) (lf 3514795))) (node (node (lf 11476967587) (lf 1026943871886295084) (lf 11476967587) (lf 11476967587)) (node (lf 119310502125765) (lf 136354744336460) (lf 119310502125765) (lf 119310502125765)) (node (lf 811059) (lf 7674521149379438624776) (lf 811059) (lf 811059)) (lf 9060401204))) (node (node (node (lf 1122313) (lf 16644866187) (lf 1122313) (lf 1122313)) (node (lf 8707709974640019669132) (lf 126457260458038) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092566125297862) (lf 1130507969201946632) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3187075) (lf 8191029990041315360788) (lf 3187075) (lf 3187075))) (node (node (lf 14026940553) (lf 119852807929880) (lf 14026940553) (lf 14026940553)) (node (lf 1531963) (lf 1144016568389894202) (lf 1531963) (lf 1531963)) (node (lf 696349) (lf 1130511268944838682) (lf 696349) (lf 696349)) (node (lf 3522871) (lf 8781442897289941483546) (lf 3522871) (lf 3522871))) (node (node (lf 8043618172539944263818) (lf 136354743943196) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 141300197695665) (lf 15302459476) (lf 141300197695665) (lf 141300197695665)) (node (lf 1108016365720846502) (lf 138004682702958) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3408255) (lf 8781560010671462629438) (lf 3408255) (lf 3408255))) (node (node (lf 94569074278532) (lf 136351924568116) (lf 94569074278532) (lf 94569074278532)) (node (lf 50033081294923) (lf 136354475016276) (lf 50033081294923) (lf 50033081294923)) (node (lf 1728691) (lf 8781388844198808289288) (lf 1728691) (lf 1728691)) (lf 1053942377691824182)))) (node (node (node (node (lf 1138821) (lf 13422477323) (lf 1138821) (lf 1138821)) (node (lf 303113) (lf 123151745450036) (lf 303113) (lf 303113)) (node (lf 8634058124478159274122) (lf 16644882518) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9445854497302812229816) (lf 891813890416492552) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 42334217805837) (lf 981879282806915096) (lf 42334217805837) (lf 42334217805837)) (node (lf 106114751766673) (lf 8265123229802647207990) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569875) (lf 1130512367516958732) (lf 14698569875) (lf 14698569875)) (node (lf 3244301) (lf 936849887495585812) (lf 3244301) (lf 3244301))) (node (node (lf 46732801155093) (lf 774704903452196892) (lf 46732801155093) (lf 46732801155093)) (node (lf 864795044787617948) (lf 1144050657277231162) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1144037465621479582) (lf 1103500666968145956) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3260741) (lf 7453340379872779288612) (lf 3260741) (lf 3260741))) (node (node (lf 6375596055) (lf 864785692092792876) (lf 6375596055) (lf 6375596055)) (node (lf 1459212463387459588) (lf 1144037464077221984) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 9224435015574619766954) (lf 1130534361910591562) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 15436144664))) (node (node (node (lf 1409359877) (lf 15301926996) (lf 1409359877) (lf 1409359877)) (node (lf 129205167022243) (lf 16644882484) (lf 129205167022243) (lf 129205167022243)) (node (lf 130306155323533) (lf 1144050659424714842) (lf 130306155323533) (lf 130306155323533)) (node (lf 1153058959936815292) (lf 6051198665889813790732) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 253969) (lf 864793387331960856) (lf 253969) (lf 253969)) (node (lf 169328347856932) (lf 900825491073138746) (lf 169328347856932) (lf 169328347856932)) (node (lf 1549291054346977304) (lf 138001058529300) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3227927) (lf 7453232285785140805654) (lf 3227927) (lf 3227927))) (node (node (lf 84023517546404981246148614) (lf 837755298235498524) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115691405471) (lf 1053947873035190336) (lf 106115691405471) (lf 106115691405471)) (node (lf 1153045214564909264) (lf 1130507971483648042) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3342673) (lf 1071957877524906022) (lf 3342673) (lf 3342673))) (node (node (lf 15100780689) (lf 1117004869317263404) (lf 15100780689) (lf 15100780689)) (node (lf 1468216364241534982) (lf 1144026463994544204) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 139654017663206) (lf 6124985639985762959368) (lf 139654017663206) (lf 139654017663206)) (lf 837764098019508268))) (node (node (node (lf 11074183301) (lf 1144034161180262490) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 7527136373262611120182) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 1103463281693196296) (lf 7449731143) (lf 7449731143)) (node (lf 140203773386943) (lf 7453277316283856453644) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1140957193) (lf 15302459416) (lf 1140957193) (lf 1140957193)) (node (lf 7010591510958326464662) (lf 918836584202731578) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126021967331868826) (lf 1130512368188047382) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3260715) (lf 7674755344256643710998) (lf 3260715) (lf 3260715))) (node (node (lf 85232590831888008332066826) (lf 125354795237404) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028272) (lf 112163608494156) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099008066820260004) (lf 1103496269726875696) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3375473) (lf 7453367408067613327408) (lf 3375473) (lf 3375473))) (node (node (lf 12013854883) (lf 136354878292012) (lf 12013854883) (lf 12013854883)) (node (lf 119310502125705) (lf 119852807929940) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007267) (lf 7010456377123196321800) (lf 2007267) (lf 2007267)) (lf 16644137012))) (node (node (node (lf 900799099506311300) (lf 139653412872318) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228259887) (lf 918834385179476022) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502292496) (lf 1103492968507588616) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3260675) (lf 6493992585651732906004) (lf 3260675) (lf 3260675))) (node (node (lf 1204243) (lf 139646433148952) (lf 1204243) (lf 1204243)) (node (lf 1414162721943142426) (lf 1026940574290886714) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701915) (lf 1130517866014703642) (lf 69825498701915) (lf 69825498701915)) (node (lf 3473723) (lf 7453376403172240179226) (lf 3473723) (lf 3473723))) (node (node (lf 15944730714125) (lf 109962705928236) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 139651399532628) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 1130514569895690302) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 85770966892568)) (node (node (lf 125355869642884) (lf 1053947873035026484) (lf 125355869642884) (lf 125355869642884)) (node (lf 58829979607107) (lf 16644866132) (lf 58829979607107) (lf 58829979607107)) (node (lf 8523800663) (lf 7453232278088559411208) (lf 8523800663) (lf 8523800663)) (lf 102263910203450)))) (node (node (node (node (lf 1138823) (lf 15436677255) (lf 1138823) (lf 1138823)) (node (lf 58827026571307) (lf 16643686452) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535388921869) (lf 1035951074228043866) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056427) (lf 1071957875511640072) (lf 2056427) (lf 2056427))) (node (node (lf 81000834017453136398098442) (lf 5637570584) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 105564995944592) (lf 1026943872557383734) (lf 105564995944592) (lf 105564995944592)) (node (lf 12544182333624451366932) (lf 1130534357749841932) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3162383) (lf 7453340371076686266388) (lf 3162383) (lf 3162383))) (node (node (lf 85771907383428) (lf 85767544537116) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738356244511) (lf 981894682815184960) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843297) (lf 1103478676869480486) (lf 1843297) (lf 1843297)) (node (lf 3227975) (lf 828759099599880230) (lf 3227975) (lf 3227975))) (node (node (lf 1564831) (lf 109962706190380) (lf 1564831) (lf 1564831)) (node (lf 125907571876035) (lf 128658297127018) (lf 125907571876035) (lf 125907571876035)) (node (lf 15906726061) (lf 1130534362850115672) (lf 15906726061) (lf 15906726061)) (lf 85770967089180))) (node (node (node (lf 2483134469) (lf 139647037456468) (lf 2483134469) (lf 2483134469)) (node (lf 8633913990596238000266) (lf 7084387493895012302902) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1062963875027697804) (lf 1144039664711090272) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1720444884563640382) (lf 7231799293808627335180) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 81605370723245044590002182) (lf 1053944574500093976) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 8265006138411358617658) (lf 1499191) (lf 1499191)) (node (lf 16644833497) (lf 1130514567077117972) (lf 16644833497) (lf 16644833497)) (node (lf 3162395) (lf 8191147084731138834454) (lf 3162395) (lf 3162395))) (node (node (lf 100065692762246) (lf 918844285615964188) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015911309471) (lf 1035947773948280896) (lf 105015911309471) (lf 105015911309471)) (node (lf 15772459235) (lf 1130514568553513002) (lf 15772459235) (lf 15772459235)) (node (lf 3178841) (lf 8191264187117543702566) (lf 3178841) (lf 3178841))) (node (node (lf 123155906789520) (lf 126455380607020) (lf 123155906789520) (lf 123155906789520)) (node (lf 127007083520195) (lf 1026940575498846284) (lf 127007083520195) (lf 127007083520195)) (node (lf 1144045712696983758) (lf 8191020976244990836744) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 125355869429804))) (node (node (node (lf 73735) (lf 125359358738443) (lf 73735) (lf 73735)) (node (lf 130304007577765) (lf 8633941017687197483062) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966989007) (lf 1103472077786349576) (lf 14966989007) (lf 14966989007)) (node (lf 9445881521099197104318) (lf 8781505939988143390732) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 5435957257) (lf 139651399532568) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651826838) (lf 1117004870256787514) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794715) (lf 1130525562327777302) (lf 794715) (lf 794715)) (node (lf 3391797) (lf 8191327228716233981974) (lf 3391797) (lf 3391797))) (node (node (lf 120407194837147) (lf 1144000075715477532) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953575609) (lf 125358017413196) (lf 12953575609) (lf 12953575609)) (node (lf 131407143526599) (lf 1130525564072607792) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391859) (lf 8191264192615101841456) (lf 3391859) (lf 3391859))) (node (node (lf 8338730055520019054755) (lf 100061195714612) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119311039013001) (lf 125358956036180) (lf 119311039013001) (lf 119311039013001)) (node (lf 2023651) (lf 6125057697579801018376) (lf 2023651) (lf 2023651)) (lf 918834388870463542))) (node (node (node (lf 1138699) (lf 1144042957273284714) (lf 1138699) (lf 1138699)) (node (lf 7449468971) (lf 1117004869988352054) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556881) (lf 1103500665089097736) (lf 123709085556881) (lf 123709085556881)) (node (lf 3350935) (lf 6494001592850987663380) (lf 3350935) (lf 3350935))) (node (node (lf 10134659219) (lf 136354072313880) (lf 10134659219) (lf 10134659219)) (node (lf 102816351084699) (lf 9371927876426256826426) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364451407) (lf 1130494776941264932) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277119) (lf 6494001601647080685604) (lf 3277119) (lf 3277119))) (node (node (lf 10537361549) (lf 7084369473998944649260) (lf 10537361549) (lf 10537361549)) (node (lf 13356277955) (lf 15436677206) (lf 13356277955) (lf 13356277955)) (node (lf 1630363545429098570) (lf 1130534361105285182) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 9328558104)) (node (node (lf 100066766635142) (lf 13422477364) (lf 100066766635142) (lf 100066766635142)) (node (lf 99740291233317385788735498) (lf 139653412798548) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130791) (lf 828755799051681800) (lf 16712130791) (lf 16712130791)) (lf 125356808953914))))) (node (node (node (node (node (lf 155655) (lf 125357211607104) (lf 155655) (lf 155655)) (node (lf 2617548809) (lf 16644636724) (lf 2617548809) (lf 2617548809)) (node (lf 129207314784459) (lf 1053962166686400598) (lf 129207314784459) (lf 129207314784459)) (node (lf 1144050661371723958) (lf 828759097586614280) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1155211) (lf 109961631989784) (lf 1155211) (lf 1155211)) (node (lf 3288719405) (lf 126456051695670) (lf 3288719405) (lf 3288719405)) (node (lf 1008921229322190992) (lf 1103472078054785036) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3178761) (lf 828755799856988180) (lf 3178761) (lf 3178761))) (node (node (lf 12013723795) (lf 16644866072) (lf 12013723795) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 9371954898024021098554) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140202833862875) (lf 138001058660388) (lf 140202833862875) (lf 140202833862875)) (node (lf 3440961) (lf 7453250307880231714852) (lf 3440961) (lf 3440961))) (node (node (lf 12684861581) (lf 7527109346167288709164) (lf 12684861581) (lf 12684861581)) (node (lf 14161600707) (lf 125358956937306) (lf 14161600707) (lf 14161600707)) (node (lf 130307900137643) (lf 1130514570432561222) (lf 130307900137643) (lf 130307900137643)) (lf 13422878744))) (node (node (node (lf 1335435) (lf 126457528541260) (lf 1335435) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 125359358738484) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5167947789) (lf 136354744451162) (lf 5167947789) (lf 5167947789)) (node (lf 2056381) (lf 8191246156226359771144) (lf 2056381) (lf 2056381))) (node (node (lf 112710479093893) (lf 837769590141796376) (lf 112710479093893) (lf 112710479093893)) (node (lf 3959857203) (lf 136354744156214) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151126) (lf 1130493676355878932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326223) (lf 8191264177221939052564) (lf 3326223) (lf 3326223))) (node (node (lf 1237015) (lf 136349911253020) (lf 1237015) (lf 1237015)) (node (lf 69823216705583) (lf 918839882737614912) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101321433) (lf 1130512369261789222) (lf 15101321433) (lf 15101321433)) (node (lf 3244363) (lf 855785095410728998) (lf 3244363) (lf 3244363))) (node (node (lf 12819095703) (lf 126457260376108) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311429) (lf 139654621364350) (lf 125907840311429) (lf 125907840311429)) (node (lf 1957999) (lf 6272523563778688778248) (lf 1957999) (lf 1957999)) (lf 85771235786780))) (node (node (node (lf 9463472261) (lf 15435743243) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 8043618185729653817398) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 16644882660) (lf 5436465223) (lf 5436465223)) (node (lf 141304358953183) (lf 7453223273088327909388) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1302667) (lf 136352327270424) (lf 1302667) (lf 1302667)) (node (lf 101717107957911) (lf 109963645730874) (lf 101717107957911) (lf 101717107957911)) (node (lf 6107521051) (lf 1130493676490096662) (lf 6107521051) (lf 6107521051)) (node (lf 3326235) (lf 7305766419586253045782) (lf 3326235) (lf 3326235))) (node (node (lf 48929945346057) (lf 1144024266984898588) (lf 48929945346057) (lf 48929945346057)) (node (lf 1144019871287689398) (lf 1117015865775882304) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 15504007331) (lf 134702523875376) (lf 15504007331) (lf 15504007331)) (node (lf 3342687) (lf 7453277332776530870314) (lf 3342687) (lf 3342687))) (node (node (lf 2885984291) (lf 8265123224305089069100) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177416278150) (lf 8634085144969901506636) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 202317522141232) (lf 7231799291609604079624) (lf 202317522141232) (lf 202317522141232)) (lf 13422911540))) (node (node (node (lf 1237127) (lf 136354475368544) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486564) (lf 109963377295414) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966972615) (lf 1130500272620437512) (lf 14966972615) (lf 14966972615)) (node (lf 17249018049) (lf 6272568606372032331796) (lf 17249018049) (lf 17249018049))) (node (node (lf 14026940557) (lf 119852807913496) (lf 14026940557) (lf 14026940557)) (node (lf 136352328261814) (lf 126456320131130) (lf 136352328261814) (lf 136352328261814)) (node (lf 794701) (lf 1130500273828397082) (lf 794701) (lf 794701)) (node (lf 3359031) (lf 6494019610548032061466) (lf 3359031) (lf 3359031))) (node (node (lf 120409073868947) (lf 8634085118581622439964) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953559225) (lf 13422477396) (lf 12953559225) (lf 12953559225)) (node (lf 131407143297191) (lf 138002266783818) (lf 131407143297191) (lf 131407143297191)) (node (lf 3416479) (lf 7969885257028256448574) (lf 3416479) (lf 3416479))) (node (node (lf 29140078338053) (lf 102260219002932) (lf 29140078338053) (lf 29140078338053)) (node (lf 972891882211819656) (lf 125359358738516) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2056371) (lf 7305649318299359805448) (lf 2056371) (lf 2056371)) (lf 126456052113462)))) (node (node (node (node (lf 548899) (lf 13422878804) (lf 548899) (lf 548899)) (node (lf 319497) (lf 136353132675124) (lf 319497) (lf 319497)) (node (lf 8634004080183119200394) (lf 15436906582) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 141303956054201) (lf 7674638242969750470664) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1155085) (lf 94561490010136) (lf 1155085) (lf 1155085)) (node (lf 4362477613) (lf 981884780365398070) (lf 4362477613) (lf 4362477613)) (node (lf 5839167571) (lf 1130500272888872972) (lf 5839167571) (lf 5839167571)) (node (lf 3326217) (lf 8781442893991406600212) (lf 3326217) (lf 3326217))) (node (node (lf 1220629) (lf 774704901304713244) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 1144040761672581178) (lf 12953559213) (lf 12953559213)) (node (lf 140202699612319) (lf 1130514568150859812) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178821) (lf 7453277329477995986980) (lf 3178821) (lf 3178821))) (node (node (lf 4228112411) (lf 8633913990591875072044) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 125359359590496) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234498250) (lf 1130517869235929162) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 119855827861528))) (node (node (node (lf 1597603) (lf 119855827861588) (lf 1597603) (lf 1597603)) (node (lf 102815948431523) (lf 1144037459110920244) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713566560397) (lf 1144040763820064858) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007277) (lf 8191264170624869285896) (lf 2007277) (lf 2007277))) (node (node (lf 7526974222789667537028) (lf 1053942375476805656) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282388627) (lf 1117021362663014454) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348761) (lf 1103478675661520916) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277077) (lf 7453223278585886048278) (lf 3277077) (lf 3277077))) (node (node (lf 47832446984211) (lf 8264961085922410414108) (lf 47832446984211) (lf 47832446984211)) (node (lf 96114251527134608588390430) (lf 1008911876090396736) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101272273) (lf 1130534359494672422) (lf 15101272273) (lf 15101272273)) (node (lf 3178833) (lf 936849888703545382) (lf 3178833) (lf 3178833))) (node (node (lf 15100797085) (lf 8043699245025388494892) (lf 15100797085) (lf 15100797085)) (node (lf 1026932878448541828) (lf 126457528090700) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407411994831) (lf 8781280757807751200776) (lf 131407411994831) (lf 131407411994831)) (lf 136349911965724))) (node (node (node (lf 10000375941) (lf 1008926172627337306) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292645) (lf 1116994974383554614) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 139654621610110) (lf 6375989323) (lf 6375989323)) (node (lf 141304358756543) (lf 7453250294686092181516) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1695903) (lf 13422477336) (lf 1695903) (lf 1695903)) (node (lf 135802102669479) (lf 126457260490810) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245001371) (lf 138001058545686) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162411) (lf 8781505945485701529622) (lf 3162411) (lf 3162411))) (node (node (lf 50031738724379) (lf 1117004868243521564) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581121) (lf 1117021363334103104) (lf 1581121) (lf 1581121)) (node (lf 125909316706469) (lf 1130512369932877872) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391851) (lf 972878686393663536) (lf 3391851) (lf 3391851))) (node (node (lf 12013838499) (lf 1035951071141036076) (lf 12013838499) (lf 12013838499)) (node (lf 110514274869385) (lf 136354878554188) (lf 110514274869385) (lf 110514274869385)) (node (lf 1666396739890462770) (lf 8191029983444245594120) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 123154362794036))) (node (node (node (lf 1677860873) (lf 139653278687358) (lf 1677860873) (lf 1677860873)) (node (lf 8707709976289488437388) (lf 1053952276182155318) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 1103489669972656136) (lf 1712209) (lf 1712209)) (node (lf 3195139) (lf 7453178241490100633620) (lf 3195139) (lf 3195139))) (node (node (lf 1450129) (lf 123151745466392) (lf 1450129) (lf 1450129)) (node (lf 34638576050203) (lf 981886979388653626) (lf 34638576050203) (lf 34638576050203)) (node (lf 630813) (lf 1130512368456482842) (lf 630813) (lf 630813)) (node (lf 3359035) (lf 909828290133966874) (lf 3359035) (lf 3359035))) (node (node (lf 8043618171440365453450) (lf 1053968767111741468) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17248559289) (lf 15436677204) (lf 17248559289) (lf 17248559289)) (node (lf 1071983720075411622) (lf 1130511271360757822) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3441023) (lf 8191327250706466537534) (lf 3441023) (lf 3441023))) (node (node (lf 125355869642914) (lf 109964048203828) (lf 125355869642914) (lf 125355869642914)) (node (lf 50032947060803) (lf 1144037459110920276) (lf 50032947060803) (lf 50032947060803)) (node (lf 9224480056518695862450) (lf 6494001586253917896712) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 136351656796214)))) (node (node (node (node (lf 1204357) (lf 13422911574) (lf 1204357) (lf 1204357)) (node (lf 401417) (lf 15301509172) (lf 401417) (lf 401417)) (node (lf 1679437) (lf 139653412798550) (lf 1679437) (lf 1679437)) (node (lf 1121531563521802424) (lf 909828288926007304) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 80999653353768227677749252) (lf 1053936877918584856) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105564995944592) (lf 1035947773277192246) (lf 105564995944592) (lf 105564995944592)) (node (lf 119860928987282) (lf 1130514566540247052) (lf 119860928987282) (lf 119860928987282)) (node (lf 3260685) (lf 972878684514615316) (lf 3260685) (lf 3260685))) (node (node (lf 46732801187861) (lf 8264916049926136627228) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564735) (lf 918844288031883328) (lf 1564735) (lf 1564735)) (node (lf 9371954918371161129118) (lf 1130525563267301412) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3342661) (lf 6494019617145101828134) (lf 3342661) (lf 3342661))) (node (node (lf 6375858207) (lf 8265006130714777223212) (lf 6375858207) (lf 6375858207)) (node (lf 11953868503918561476612) (lf 128658162909290) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9224444022773874507946) (lf 1130525566220091472) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 16644104216))) (node (node (node (lf 2483101701) (lf 15436144724) (lf 2483101701) (lf 2483101701)) (node (lf 837764100167843978) (lf 136355146186804) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130305886822541) (lf 126459139850336) (lf 130305886822541) (lf 130305886822541)) (node (lf 2089087) (lf 6493920523659648335884) (lf 2089087) (lf 2089087))) (node (node (lf 385041) (lf 109963645501464) (lf 385041) (lf 385041)) (node (lf 169328347856916) (lf 7527136375461634375738) (lf 169328347856916) (lf 169328347856916)) (node (lf 1549291054346960920) (lf 1130507970007253012) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3277079) (lf 8191102048734865047574) (lf 3277079) (lf 3277079))) (node (node (lf 84023517546408279781031942) (lf 8264979100320919928860) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 140200686117051) (lf 136352327434304) (lf 140200686117051) (lf 140200686117051)) (node (lf 1859683) (lf 1130511270018580522) (lf 1859683) (lf 1859683)) (node (lf 3539285) (lf 7453340380972290916390) (lf 3539285) (lf 3539285))) (node (node (lf 15101075613) (lf 981879282807242796) (lf 15101075613) (lf 15101075613)) (node (lf 1468220762288046086) (lf 126457528107084) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 131407344877774) (lf 6493920521460625080328) (lf 131407344877774) (lf 131407344877774)) (lf 94567060373548))) (node (node (node (lf 13221666949) (lf 1144034161448697946) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125901) (lf 864791189650931766) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449862223) (lf 1130484879457419272) (lf 7449862223) (lf 7449862223)) (node (lf 9445881521099734106334) (lf 8781442889593360089100) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3288473613) (lf 15436677144) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925158) (lf 8043699252721969889338) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126021967331803290) (lf 1103492969447112726) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3309867) (lf 7969903249436533407766) (lf 3309867) (lf 3309867))) (node (node (lf 85232590957989897477251082) (lf 126454306865180) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 21475369008) (lf 112163608510540) (lf 21475369008) (lf 21475369008)) (node (lf 1099004218327990436) (lf 1130517867491098672) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3408241) (lf 8191246178216592326704) (lf 3408241) (lf 3408241))) (node (node (lf 15235080355) (lf 1117021361991925804) (lf 15235080355) (lf 15235080355)) (node (lf 119311039013061) (lf 15435743316) (lf 119311039013061) (lf 119311039013061)) (node (lf 2007251) (lf 7305604282303086018568) (lf 2007251) (lf 2007251)) (lf 139647037456436))) (node (node (node (lf 900799099506311300) (lf 139653412798475) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449485359) (lf 8043699250522946633782) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573325) (lf 1130514566271811592) (lf 123709085573325) (lf 123709085573325)) (node (lf 3285391) (lf 7305649324896429572116) (lf 3285391) (lf 3285391))) (node (node (lf 1543675923) (lf 1008926169741606936) (lf 1543675923) (lf 1543675923)) (node (lf 105016045559963) (lf 1035947773545627706) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701911) (lf 1130522264061280282) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522875) (lf 7674755346455666966554) (lf 3522875) (lf 3522875))) (node (node (lf 1946378253) (lf 94563637559340) (lf 1946378253) (lf 1946378253)) (node (lf 4765294659) (lf 119860189937750) (lf 4765294659) (lf 4765294659)) (node (lf 1925227) (lf 1130517868430622782) (lf 1925227) (lf 1925227)) (lf 85771235328024)) (node (node (lf 1368103) (lf 136352327270452) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 139653278580820) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523800631) (lf 7674593206973476683784) (lf 8523800631) (lf 8523800631)) (lf 981886982408585274)))) (node (node (node (node (lf 1204359) (lf 15436677259) (lf 1204359) (lf 1204359)) (node (lf 58826892337187) (lf 139646433132596) (lf 58826892337187) (lf 58826892337187)) (node (lf 42336231399437) (lf 8634085152666482901082) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056411) (lf 7305766411889671651336) (lf 2056411) (lf 2056411))) (node (node (lf 95118293082253) (lf 119852807651352) (lf 95118293082253) (lf 95118293082253)) (node (lf 12886352016) (lf 1035951071812124726) (lf 12886352016) (lf 12886352016)) (node (lf 52232775721031) (lf 1103464382010146836) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211535) (lf 7453376399873705295892) (lf 3211535) (lf 3211535))) (node (node (lf 85771907383428) (lf 981870486713958428) (lf 85771907383428) (lf 85771907383428)) (node (lf 69823350956091) (lf 125357748912192) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510338129) (lf 1130500274633703462) (lf 6510338129) (lf 6510338129)) (node (lf 3260743) (lf 7305703377987562766374) (lf 3260743) (lf 3260743))) (node (node (lf 1826975) (lf 109962706206764) (lf 1826975) (lf 1826975)) (node (lf 125907840311491) (lf 16644882632) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906676941) (lf 1130534363252768862) (lf 15906676941) (lf 15906676941)) (lf 85771235524636))) (node (node (node (lf 4630618117) (lf 119855827861590) (lf 4630618117) (lf 4630618117)) (node (lf 1053944578863022218) (lf 900822192269770806) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1062962225558880396) (lf 1053968771675144288) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1720444884563509310) (lf 7453160222693544607756) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1187979) (lf 136351924568088) (lf 1187979) (lf 1187979)) (node (lf 34638307581975) (lf 8633941019886220738618) (lf 34638307581975) (lf 34638307581975)) (node (lf 16644776136) (lf 1130517865612050452) (lf 16644776136) (lf 16644776136)) (node (lf 3195163) (lf 8781442895090918227990) (lf 3195163) (lf 3195163))) (node (node (lf 100066162565254) (lf 109961632448540) (lf 100066162565254) (lf 100066162565254)) (node (lf 140200551866551) (lf 9371927879724791709760) (lf 140200551866551) (lf 140200551866551)) (node (lf 15369789635) (lf 1130517867088445482) (lf 15369789635) (lf 15369789635)) (node (lf 3277145) (lf 8191327237512327004198) (lf 3277145) (lf 3277145))) (node (node (lf 123158188507292) (lf 1053936877918912556) (lf 123158188507292) (lf 123158188507292)) (node (lf 127007486189767) (lf 1117012568046256204) (lf 127007486189767) (lf 127007486189767)) (node (lf 909393) (lf 5682272789415183171592) (lf 909393) (lf 909393)) (lf 1053936880133685292))) (node (node (node (lf 188423) (lf 125359359090784) (lf 188423) (lf 188423)) (node (lf 130304007577741) (lf 1116998272918487094) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730831) (lf 1130493675550572552) (lf 16040730831) (lf 16040730831)) (node (lf 17249067257) (lf 7674755338759085572108) (lf 17249067257) (lf 17249067257))) (node (node (lf 5436219409) (lf 981896874993221656) (lf 5436219409) (lf 5436219409)) (node (lf 9076653868811560468630) (lf 9371864826031473524794) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 745557) (lf 1130534358420930582) (lf 745557) (lf 745557)) (node (lf 3424565) (lf 6493992588950267789338) (lf 3424565) (lf 3424565))) (node (node (lf 102814874558611) (lf 8265123215508996046876) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953575601) (lf 126457529040972) (lf 12953575601) (lf 12953575601)) (node (lf 131407143526567) (lf 1103512762401538096) (lf 131407143526567) (lf 131407143526567)) (node (lf 3252619) (lf 8191327243009885143088) (lf 3252619) (lf 3252619))) (node (node (lf 1351717) (lf 1008906378532012084) (lf 1351717) (lf 1351717)) (node (lf 972891882211819716) (lf 126458467663956) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2023635) (lf 6272631650169745866760) (lf 2023635) (lf 2023635)) (lf 100064618512438))) (node (node (node (lf 106507) (lf 1144042957541720170) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 9371864823832450269238) (lf 4228243495) (lf 4228243495)) (node (lf 123709085524113) (lf 1130525561388253192) (lf 123709085524113) (lf 123709085524113)) (node (lf 3449251) (lf 828753600833699860) (lf 3449251) (lf 3449251))) (node (node (lf 10403094675) (lf 1144034160575987736) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029098) (lf 1026943872825819194) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 105784551419033653416149022) (lf 1130496975964553252) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309887) (lf 828753601907441700) (lf 3309887) (lf 3309887))) (node (node (lf 12684861595) (lf 900819992575393836) (lf 12684861595) (lf 12684861595)) (node (lf 13624713411) (lf 128656283091030) (lf 13624713411) (lf 13624713411)) (node (lf 1630363545429098538) (lf 1130512371275055172) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 100064618266648)) (node (node (lf 126455045701766) (lf 119860189937716) (lf 126455045701766) (lf 126455045701766)) (node (lf 120410416455883) (lf 136355146186836) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712130743) (lf 7010528434717234380808) (lf 16712130743) (lf 16712130743)) (lf 126456320548922))))))
set_option maxRecDepth 524288 in
private def p31655 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4346070907ca19f186c866c61d0b71432e07f901ca193019430d861d00e603142dc500d80ce069c80650c7819e16e2862c35d01d206ea82ec2a7213d1b2e82e80610d9607e285ac0bd0ce21b42367c7630d9d423e85a908f1919430e30f861d1a7a3f2c69c50c1839207e285fc75f0d9142f66658cad18c642ee0a18130a173036c06b8c52a16f08141058c5ea16b09241228cfea167069c858c2cb215942be3af868aa15b019c09f50ab834e0b2c1a650a98b8634aa853c61f0c3a114422a8d291f96349a852c05f017a418409b50a38c3e186c252851b1a59428606f80bca13f0ad40eb82f2a13b1dac377509b81e214bc0e050998c3e18740468fcb082232542158d88a12f146c6a1509588f60702849c4a1180d42460b98154a11f090c644508d80923f0236ec6dd0569422e310861b0bce176c0ce902305b60d32844c7650d25421e6c490811b2d421602880aca1071d94368508188ce41a283fc69d0ec61a4283ec087008e02b2587c6210c3a186c58785a9161541ee033807520f3189c02380490311404e22c9012a0ef114422a8d868cfb1c8405e867d0d4d41d635080bca0e702f41da86a120e31d7c38e506f80c2018c693506d838a08fa809c0870c3e1874809506b86f612941dd50698c3e186c28d5065805608fa822c61f0c3a114422a90439aa63f2c6a74d498af60dec26483fc83eb02240fa4c919f96362a339d045206a405c81186731a651efe07a80fb203a3392339cd492056411481190350c42186c0ce8349069a0af41698c91199e01a4821818d01f6017c06b824504fa020c3df906501a2110c05e86a10ce61ad409b85c31ad2117422d8d6b20cf12946b2506581e2170c6b447bf8c3a02343df857b1acd410e0348ce91fea40a400b802b036601cc0f690429a93408c6a4505b809201ca824c45901a141160349045039641240ce905aa0bf417c05e50638ebe1ad2830c6b50ebe1a8282fc6a320bb3ef4098505b81c641140e58051010e01a481580d103fe352403485e30bb615ac22d83bf00ee416610b85c318f5415e2e18cf4a0ab414c67c81951989414e0c6819119b94146040808319c9413e02881eca08b06748225009810e060c80446b18ec61ac2822c61b0c420d341649045008e410a805d00b0d0d41362528136a09701a4824c2c903f9411e3a986c2a08b01a4310861b069a0b2407180732087341c6a4821118d54106310861d03a608fa81fc6210c360d6c1648346a07b0634098503b82fa40a281cd02d206940de3b286bea06b189c31290338c421874135826f205f022c817503184de40be0e6823e8e53118c28d47198ec61c62336c44700c6064405e869d0d4219b4339872f0e3a11d427983b28cef1afc338c7650d3d00260aa86bf0d8619c433b869f0e5202f400483f6a05b0674310861b06be0d22815d0231ad940a6310861f204f02240b650258c42186c1a650038bce176c033806905b6400a811c6210c3606741ae8348a043082c697501f81c201ca80ec1a31fe9406e35887630d0d40663b286aaa02f188430e9015811608ea809c42b0821404602380728e9f1d9c3a7500d859604e20fac6210c3e40320f7c1ef003207d2807c51b1b3d40360828170a0171d8c34e5009809e02b2803c61f0c3a114c22790059b1a3f2c6ca50038c42186c065834ca003030c1a64fff80d2072c0fe475984163582340c6810eb13ff631285e30ba6012c0268558878b01ac1be83c49ff7006c01781ec9ff301347c349c389f6270a7fbc0e900e53fd6310861f1fd302240b846ed88ce146a341c6830dd9075e7f486ee83ab07540eb85ee9fe71d9c36e4ff18bfe17c433382e10c293ee67dc80308d0b1a143814fef8bee18fa7f6c6850e060d4a7f5c2c30dcf1c0c36fc76b0dcd19fe36f83530cfe1c1a3b4c7691fd31dac36d4fe7939a13944dd4fe5825a0b0a7f1c61b0bf619627f0c67f0dd60b0a39cc76b0e713f7e310830106060ac411c4fdd8ec21b7a2a6c02b005a15327edc1db0471122e2f185d51efd120624080c509153f6632f86129faf005c01683a89fab073c0e68fc89fa73f2404581cd04713f462338faa9f9f01947e6c0eb00e53e461c28f909f9702342308385082918663328618860b188418583049f9318841824fc78c36198c7e2c30f0c693f0e03583c09f8301940748074800300140018001088e128c1d981331f7f1c7c7dec7530d6d3eee06480cd00613ee60e781d10bdd3ede035846107813ed603586110bfa0f227d9c06501e20f7403a4fb181d23ebe0cd81ba9f5b11ac0684ea188ba3eaa736cea91cda128c7504fab833e144a7d4c6670c313e9e074819b03793e960748fa380ca01ca7d0c0e900ca0f6c03a41c381fa047a0dfc1c3018606fa7cfc4b90c313e762f886189f3714ac22e84889627186c30e862116253e660778f9786d60a7a7cac4750e323e4e3b1872e9f230234230840c8a6714cc31a45298a5218d27c7cc77099231fa7c6c19f037606f47c2c6690c691456046837f1f09144628a80cf0a213e2e0cf8f898a56117428b43c380ca116c1e983c29f0f019407683d900e93e16214845908193e0e22d83d3078117962d185e50bae3e0618986349eff0c4431a4f7d83a608da7bdc5e50bae3de62d1863488ff11e423f80d09eef1dac3b44f75821a05aa7b9c2a906320bc27b8c28f0495) (ReplayFast.packedGroup 6 0xafc0a988c5225f418c360512d94ba2afa338c011017a19c433746a58d4a089c895c7450dad44a630e86211a0640bc698432f8c3618740e4912906560cbc17786390b7233ea894c6fb224f1d7c36481f8a247448c67d50fd839a43f2892c067035204ea891c2ef1a89448620a8d52a223063c0409110a237019c07e911a8e271d7c389511f839a09aa806c0fd20194476033911b833604ea88cc7010e41445e1ad829ea22b021c30e862104a208ea889c5b91a5d070e0c181c2a2230cac0a9910f8dfe1d14362510da0fe02f2885c05104aa44260e681eca20f1a7c05e467785de02f433b81529f2702f423a8f930d39441669882ef1a95440e0459040a1fb1874310808b049e08f287cc35b05bd407602e80d52039438e0a18cb4a03b025c0388ca7a15e1a52462c0fb0261228e2dc8d60912f020c113416d82de21f40b681f50112189c2f385db0c4a066481d903921f20b6236ec7670db905b680e82151a0e21f40fa8215203a331c044861f0c4206640b6817b194e050c43e819921ce33fc30e88a3112e438c462501d90fa05bc87e81ed03ea179c2ed802b0396407416f510185120d5a87ec0890c3e188400b819902e143e616f90411f3209aa877c31f06a1402e31386250c3a188411f826c99471db4378c7670de130463a986d496a3030c14f487d90fa328c87c8b5118213f3603280491f992d466128b51184a05bc2f385db20160dac16c500b984a05bc2f385db201641761b582d6a01705bc1668ce8984b03bc14f4c198e6a2a96380869a878301ac22d837d07812a4602a812294731b5c3a2869893eb3384492c0e504b60a5a485c08701ca096c842488ba05a339a43ecce91116338443e8c5b115f012c7d2487d915e21f40b7861b0c3a18844f58a3913ea228c18f814319d60b2c66248af99d2242c4578c5a9217222c43e816f118a050c66282cd11d3083c67148c58c361874310890b117a231418f905c911721f40b7861b0c3a18844458ce9115e316c108820719ce338c81f82cd19d633140a1890b117a0c7c46248af821e18743f580650c4e062483c901e911721f40b7861b0c3a18844f58a3913ea33a418f8ceb05920824671487d99d221f4670836b0426339a43ec88b18b621f47d2488b82de33a4170861d1212050c66282cd06d621fe671820b19cd21f608786270c3a01440c487eb1146286c08989248fd71fac088811512b11fae474811711151dae28e85108cf31b5c00887450cf11bbe66e863919bd1b36370875b0d9905be548816f0dde1dac3f5887d194607d40cc8ff5194200ac15f8aa490fb186c30e876b0dde0c9443f87eb14ba43bc30f862110fa07d40cc8ff502da00ac00b81b300e622bc60c836b18d6050c8784c199832316410b8ccc9833050c15f81fd18c121f63b586ef115e21f460c812d0336331260cc6ef0ed622bc3f5813f10fa04b46624ab1817a2a66805807095232a440b786ef0ed61fac52e90ef1532328c0cc8ff5005632d41b58cb104162a960fe8caa95331bbc3b588af15221fac52e90ef028643c41b58a99198a066c09f4a9983ea06647fa8ccd0056082c0fe8cc895232a44377861b0c3a2ac43f6861f15322974877862118b606640b681b7154213d42888c7e95231dac37780e90fd618740398ffd154905be30f8621184a022407f817b02dd21f630d861d15220c9460c47eb8c36187443e83250fd530963778a5d21de309487ccc5b213f0194812c0491fed3096674836b1823085c67348af8c3618744578325121504f603380fd027927862dc8cde8ed71874310861f15f2137c57446ef8dde1dac6758d6305c60dac30e862113d6189c3128d4b184a066481d8d0904de07944c7476b8c42186c1a390e506ba33a2377c61d1822278430e8c110ba6178c31282a705e61bbc3b586db056a077c2aa8aa4982343e430e82a91822077c812909f13e9409687e90251ac543fe0ce902d203a40ec0158017206a07b2812d025034633a287ec35d182233ac612836b1a95309604486270c3e189430e8621050a06640b8903b0056005c0f6823f04d5304687e82a905e61bdc38687711fde174c2f186250aaa187c30e8c2509f6304287ec2a905e61bbc3b586db0c36187451c890b056e045460050f9a1f23fb61548feca1f7418c36950f98c3a278487bc2a71fdb3fb417950f585260d427f6cfed0ddd43ce67581f519a143c666781f519d143b615382b6962708fc69a4a5d869e18743108a5d21da2c4a877c61d0c42297455f4b5186b633a252ec61b0c3a297418c832516a1297630d861d15620c7c52e468586a21a1437750ed86422932875c2a7056943a66ba84511af9439e044861d0c4208ea872c1a30699438e10d836b2076423c64782471a0507d60d081f48303022430f862103014386044861f0c4200cc01a8c93196e060607f818102dd437e154832505e540260719008a1bb186c30e90db88be16e2355c6ab0eca1a22864cce50af633ca4e1c285138619cc811820d1a45270e81189c31a4608141058d0718d6419e02590c89f1f3e3c62d49c38c42186c0ce834d2046187416985b50c36159c86c8ccf1ad6270c83389c4938743646b585db0ba6188c309861f1386272a86cc61b0c3a435e23585b8a1ab117c068504d84e209cc68d47bf80be350c69c87bf032a4132855c61b0c4242aa869c21119f9)) (q (ReplayFast.packedGroup 6 0x2f28b6c12703320cbc88190510316033c06580c700ba187c30e819b033a067c8cb919b22f2452c17780bd0d3e1a8c3b287530d7e1bf48a991711f9645b48cfccdd099233628cecd9f099240128b8d10322f20bbc30f861d1b1a362c26486391b0e0cc420a82bd22e1466e8cd827b04fa35c48a48d7ca337440c69a8d39229245026a4d1411a91452e067861f0c3a433c8038d8b22964592802c61f0c3a40128cbc61f0c3a35c46bd8fcb099235d28bcd0c30992350a093c199065e440c828818b00ba454c8bc812719f633948cb827d017944ee2bd8d74914703ec6654127824e228c8a9832f2206187c30e819d22ea34d46be919b19a212946ba857b0992301a6a4cd3504fa35f2093c8a322f2454c0cc832f220641440c5805d024e069c89d8d351afa09f405e869f0eca1c948cd8d491ae9466e0cc832f220641448bc818b00ba228c8a98d7d1a6a09f405e80cf018e187c30e917c8ddf414430f861b0c42466c57e815901f61bba8cdd12305de332c6a18639094a140a8cccf9905b1465e8bc9153019e031c30f861d231245f68be8414a32b105c2085193828601c28c0c41708e945fe0a1813291470664197910320a245e40c5805d22a6450405e86a30ea61d0c8bf9189114635148c08d3c9147454c8bf918903320cbc881905122f2062c02e9141017a1a7c3b286d105de228c11382412325228e8a9917f23120bbc0cc832f220641448bc818b00ba450405e86a30ea61bf445180c301960714881914103fa0af489f832aa327228c061829aa323017405e86a10ebe1c741bb83b4a31f33746608c9b01f605d40a9518d8c3e186c3108afd15e213248c5c4a519b1462619791030332461e0b69185a19233ea8c1c57b07f946060c5819b033e332c6a184a50c721324281514184f645028bfd17922a60664197910320a2062c06780c700ba187c30e841523023514141917ea30345e40cc832f220641440c5805d04f645fe05e917d8d421d7c38e8375126145ee15e81fca2f3454c22a8453033e367a8bbc4151a7945d60cf819d1af5458e81f8d6aa24342bc39948a3842e228c0ce8d4a9147085c067861b0c3a448482288a2a2430cbc88182171a62066467382ef019e187c30e86212242353c7e58d53229235842bd9162a293186c30e9148a2e709ec177800d001e05641fa822ca2430664197910320a2085c698827b0316017405e86a10ebe1c7406780c70c3e18741da837506f644828b8c02f03f945be252863915e145b607d916b89c6054a8b4c2431325459e31c80fb099205542748500a2cb3f2c6c95163898e2be28aec4ef07f5451625290a4a0ef41dc6c6844d1b2944ee6bd81a919a144d634e80bca253404c6ba4cd3a29a09d469a4ca199420a041418d24994334bc13f8d7c992332446c94c33839a081c68b4b3f840e44a2530d0fd040e33824f0c61f0c3634d469e8639099230ba498c05d07691d762bd8af8865f066c19780c70c3a1884664875d199608fc0e68207198d1d9e30d85b88ebb0cbc067861b0c3a27841978cc904f2067c66e91350332331430f861b0c3a1d7466c84c90af630cc31c908b19a11d763ae8199198a02040c580cf018e017430f861d1f96105466a802d00360dd41bf8cd300720ed438d871d0eca1d7c33786a1002202f407c80d51942320c0c1811e8ebb031c30e8621038a072411f8cca865f179c2ed8127167e1d9c3ae831705be0cba494d13b01790cbe15f827f0332062c067805d0416081c49489f519ce338487e832f19c924a6103820b057e067c49491451ad60dac6ae49298c3624c417791291a0e0dac52c8a61029e13d449481af14b5341e69990fd1a0d24c630f862122ba291a3aecb3f1262082c6b18d4b06d61d728b0c57b1a6924c6093908a8ecf24c41a78b3f024e082c845875d81860a7c6a545cf8ece1d742e74931869e2cfc09385e70bb60c5c16f8931033e4516061820b053e357289ec1c905de090411349f5833e33e2498ca5d057e44f41a78621126227d418f914493eb066430f861b0c4a18748b084a1094a13cc67b8cef15463f2c2978cf307e229fc4fa843ca2c3186c549515f8a5e0f442444931a27a186c8ae831f029e24c40d78aa309e62a4a8aec61b0c4229448a2c4fb14892cfe0938199019e031c30f85e70bb6186c30e862119c6422c0cf82df1a4a34b459f9113099234a47e584151a4e00bc252823f1a360bbc522832115e1444e30f861b0c4244f418c832115f92cfe067861b0c3a45148894a598c3e186c3108a59167e0c9455d5145833e34b4093908b1a4a179c2ed82df0332338c30d86210c72451468d82ef14a223040968af0a28b067c69681272116349431c819919c6033c063861f0c361874310823f005e073420a8cfd1a52132459f8d2306d645128adc37d0751456602a811ca2af16a4556515585de0caa8a9c0cf219d2c4e063861d0c4207140e48b12a2a3351487e8d1893eb0664105820713ea339a8a7c05d00e1453613d82711a95452e067861b0c3a11342288d8b1b3e45262b385bca28f15ec6c951458422347a0c0c033006a322c0c08caaa287017401c8070a2830a0c6a2513f869e0a7a803c457200d44f630f861b0c422a6c18f8a46a2771a8c89cc7530df944de1208296a26b187c30e844f08a633647e58cd4a267352c15f8ccca26303ec0c6808305de) (ReplayFast.packedGroup 6 0x1a843af871d0d921ffc35187530dfa1a7c3b286d1126209f4046861f0c3a0dd40078415045a03142d4913e8fff367c13e812700ba178c2ed86211a5a15d40e481f90ffe0af415f813f19b9470626291bb2382350a8e1c20b1ab947060468c32a37f178c2ed861d0c4246f62ba8b0aa37713142638d92a2c734b48b18672a2bf049c30d862122be0d221f7d1a3012e0fbc0a6c14d002146561229194a373023402e861f0c3a24c41dc837509e646068c08412a32b46548d151b7a046348a8dacd7106920d6c6b251af811a187c30e91aea3670dfc8d8c0e5088146be22c80f31b23364420a4d7da05635f28d6c7591a5d44fe8819141227e0cb28d5c5c31a61468e019809a9a2f1a8c3a986fd08b6361c0668d9504fa064417786390662345c15e813ea313031414f51778b86354a578c61d0c422bc28b6c20b1ace0d6c6a9466d8cda457623290ce8cdb4374336514b9aba082c696466d8c36187433685b8a157111402e837b076919b63368d931b2e03242348d8b229635ec6198d4322ba42ac829515d8cda364c1bd844500ba45741da515f86b635aa8aecd93088a0374040805d0e3a1d7c35080bd04e240b46ae514b8cda11a46c5837b0192111406e808100ba063c6198d4304f641ca619c61d0c4230ca86dc0db01aa323a849cd310416346a56fc20b1aad1d9e6a98679841634a2336c61b0c3a436c30d861d0b7219b433c84c903220204093861b0c42110c23484651b0e35d48498d8f069a467c06e82bd01f612948528271205a354a33cc4c90c3618742dc861d0c42032423286791a7919b630d861d21b6186c30e913b0cda09ec8a584c903221d9c040805d0c3618748cf8d8f01f6037422480bd0d3a1a7c35087630eca1d7c39786bf0da21c740a985b91b1e112406e80c9018a11a46c3909915be089a336c4c90c3e18746bc866d011a11940118414a297186c30e90db00ce1d9c30d861d0cda09ec89d861b0c3a16e404084c91b1e03740c8805d089202f4350875f0e3a1a7c3b286d10d7e1a743b1872f00ce049c06480c508d2361c84c822715be054c07a813aa133017400783b495bf05cc312824115be02b4059805308712b7e6c784490c361894310843d192e025456f84f508e919b62648d79213219b486147678ece452c6bd90231ad5364601180d08ecf18743b38d91099235d48118d669b23132430f861d0c420bbc6c88021003a008c066823f22ed42ae8558d6aa297187431082ef1a86022c619d041047e30cc696513b88ca16e23b3c4650ecd424e6ba90ab1acd3646264861d0c420bbc6c891790116410411f81cd21264266310808b0c3a08fc017861f08ca1052849c32f1a5136461778d909b3b038c0684d918c36187486d866d8992049c30f86250c3a18846bc808d08ca104420a8417005e0dd41bf8441011e3644336823f229519b604080dd0cd9364630e862104ea034411f80e51a6135e630e86211a7a2bc60458679a08208fc69481cd065f081c68741278c3618740678199024e035406e832f190a33d480985b923110cbe09380dd01aa033c30f861d0c4206740cf867921322bc4867832f1af235ec6c98d9f05de1d726bcc32f15e2049c06a80dd019e19e484c819d0c3e186c30e86211af22be457e8d910c7244ea6c8c61b15e2188430f8d7915fa033c09380dd219e066c66f8d9915de128427b8d9d0a5e2bca6bcc32f019e049c06e8679219e2bc406a9099033a066c30f861d05de33446be8d750af636448498d789b230674067812701ba19e419782ef1aee457c6b8432f819e0cbc09380dd0cf2433c578819f033a066c881861f0c3634d469c8ccb1a86351469f8639181212846a083d117192bc609380d501ba033c33c9099033e06740cd832f2206186c310919722f2457417790cf233a45b46c98639234636442508af0a34719e4067812701aa037484c916d1b1e457c6c3516d8cf2067c067832f024e035406e90cf233a440c8bc819d232e0bbc0cd915d0c3a1884264857b1b1645b46cd8147117945b609380dd033e365c067915f8186457a33cc19f033a066c09380dd01aa0cbc881861f0c36187431091530cf244a48d182ef15f22bbc57e91a50af618e468b916d19b946966cf84a519bd468e30f861d1af633446be8d7719261294809913b180d44a630f861b1a6a332c6a18d45094a18e46044679a2a6067c0cd819d024e037406a80db065e440c8a5915d22520bbc8b68d17099219e46ae516da2da45bc8c6cc9b2026365a8b7c61b0c4245ba8b6cc9d2026366268bcd951b2618e48c64679865e440c09380d501ba067c8a5819d22520bbc0cd915d01f6454c05b819920a20dec2648d9f193615ec33c8d17121606b449251299af635dc64984c9225145768cf8c832026336a8a5cd43191a34fc26490131a79228e2528aee8cf3017401b81c70cf208b2093c32f0332033c30f861d024e228c6778fcb22924622451c12703320cbc88190510316033c02e916d033606740cf919b229602f434f86a30eca1d4c35f86d10e4a1d0c8d4914922ba05548d288a2a2bb187430f91a91f9646ac8d391a301f605641778d750af645728d3ccdf234e35f28d5cd352186332c6a191671a8946a666a8d391ae2469e07d82ef02b146960aa815701f60bbc66851a399a233648d0d173230540fe81f8d32a2e318e48a346a78d4e))) (q (q (ReplayFast.packedGroup 6 0x349c6c6863915fa0bbc6864c95831e110c06480810c3a188423284691b0e349c13f80bd0d3a1a7c3b187650d221afc36887251afe0fdc00291731a72445411d8c950482026a6bfc27f018a03240408417083210746bf8c95222a014c69c913d016136460c7808122e6343669c820721fa3432377c14d0c3e178c2ed861b0c3a0ec437790cf0aea36446638d7c9b231bbc8678ca1088e0204093805d0c3e18740c780bd01de46040468d90a3031a843af871d0bb60ec42f18575088e05348c08930a38f460c20e91959a36445464551818c3e186c1bd8d931b2a1d6631c8c2e8ddf0ec40a6861f0bc6176c30d861d0dde35ec69281910eb241766be8d798aea331e61785a918551d66223814d010201742328d7506f642ac38d871d0eca1d7c39286a107ee02f420e82790e43324c88a8d348ddf111c1d8846f0102049c02e818f0e42328423680bd0d3a1d8c39787590dde0334064861f0c3a04ec552802d0a3a4602377c081031e017405e86a30ea61d0c34f87650d7e03240a6814b0dde30cc87e84a5198e081c66447598d421d7c38e844700ba0ee2390c18f019a03242238081024e017430e86210e421d6405e827b04fe34b468d84a5047e3324015813a954b031406685e70bb604fc82e81c08e4311940c780c9088e020402e861d0c42465405e827b04fe35e468d837b222a08ec1d98c8b04821c8420e8aa52345465602e869f0d421d943af86bf0e3a13141d9475988ca111c34f86a10eca1d7c35f871d126213160c7814d010200341bd815905de35e20a6c4c50eb2053406d80dd232a40b48e251b5a19e35f28d5c0bd20c204ca0a6c4c50c3e186c093814d0a35465630f861b1f1635da8bbc2d30699400e30f861b1f1640b46bb4d698c3e18741f7c08d0829054680180d0829b1d64262846708d635f40a691b102a2170c6a74151824e186c3108759098a119c8da814d8eb21314235845d029a35dc0a88d570ce6082c6954151824e186c3108759098a11740a68d7706920d6c6b4414d8eb213142358d7d07de053433985c31a950536262846b07de1d646be814d04fa118c2338443010201742f185db0aea1d9c81f8151017940fe350875f0e3a42aa1f7c4c508c61d64263902d1ae90536262846b0eb205341f791030ce634d21f7c4c508d611740a687591afa118c23384430bc6176c2ba91ab07de05460a88b0e87df0a041f79176850309dc1408d1e829b1d640a69103207e34d20a6c759098a11ac6be84670bc6176c2ba8b0f0eb213142218081024e186c3108151029e4654843814d222a34d41a4835b1a6505363ac84c508d635f42318443191a053464551958eb213142358d7d08c6110c69e8d29029b0a040a650878066107404c86930eca1cc43b54759898a049c30f861b0eb203748ca8f8b09e2421a8d8c45d08ce36228cac4c50eb2035406e91c7010e036c8e291c305de034c093806d0c3e178c2ed861b0c3a18841d891b10a2e472486791950aea404c208842f0a4e0f8456751c980d203428d8c4c508c646c28e3c61f0c363e2c64c51958c3e186c8678f8b1b1e36642bd9194a38b187c30d8f8b1aad470e30f861b1f16470664c91151a7d46ee6a29115193946c63ac80dd098a11742638d8ea32b0ec48df47598c3e131430d81270e521d62644c08d0c3e187420a837f0046104431291af236203423acc4c5024e187c30d87590886146a3acc4c5024e187c30d87591911463684c851a8cdb063c040866ca133119c2358d8c8eb31314093861f0c36146c3ac827b0102063c02e80bd0d3e1d94368918d098e1a843af871d05de131422e8d8f2132089c1209177018a0a6a8c6c4c50c3618748ca875904f602040c7805d017a1a843af871d098a42ac8c65195a1ae36528c6c1270c3e186c28d8adf88ba11ac6cc476b8c3e186c3b584748eb313143ac861f0c36049c3944759898a049c3ff918d0eb20a0c0c784c50102049c02e861f0c3602f4350875f0e3a2b7c8818d3d232a33f667e9068a35746ac69f5069824e41a267ed10308ba42ac69f4adf8eb20a0c0c784c5024e187c30d8f89029a2b7c644c4c70dda361a56fc283031e1d9c1f7c08100ba02f41bd83ef01161a7c3b2866f0102017430e8621047e006401581c5039a33f401b801101f2048c65543ef80ba02f4350875f0e3a049c30f861b2156146c22e8ade829b022c040805d017a1314093861d0c4243f488a823b047e09040e2814d2102361c34f87650cde1a743b18691010201746868c95006e0fba0a6c08100ba02f434f87650cde1a743b18691191200dc1038d2919160dec0a64c898d3e1d94337869d0ec61a44040805d1a1e32241bd8033029b053404b4f89850602040c7805d017a1a843af871d024e187c30d8d3d1f1246563768d389f13049c30f861b21563e2469f4759898a1ffc3ac518da10241da3accd4501164104697875922a3351404590411a5e081c8a85163a2c6361c22290dd1b11458e226844721ba363a8afc27504fe347a3ffc61f0c36049c3ff513f8c3e186c3ffc46b0a3519b607d82bf2149131633684c5237647040078d7b22c6457c8e1400f8ffe02040c782ef001d1ffe06a80dd2319003e6cf827d0c3a187c7e58d8b08aa023402e80bd0d3a1d8c348800f1aba170c6cb901308b2465464d400f8c3a187c7e58d9f1b16115413e805d017a) (ReplayFast.packedGroup 6 0x3443fc88570c72448a8b0c4c5219d424620e8824898b40b42624d6588d23592686c37b230530ce1d9800d06f604dc66c49318c3e186c3108afd15e613dc57744c5926213140c78c9508ce35c2262c931012a440c2628d49029a020402e861f0c3a02f434f87650e4a30cc1fdcd351ae235f47e583fb1ae930ce04a9103098a3524040805d017a1a8c3a987430d3e1d9435f8931018a0534093861f0c361874310918118663434177906d95f216a457e4d0d9a86119c69c4c33a20601a4040861f0c36188431c8afd0a020bbc28e90c322ce332c09d81bd01ea4242498c095024e24c40c7818d1a1a3342498c095220613146a4814d0102017405e906d0d3e1d9439289311af635f42318d7506f630ca498c095220613146a4808100ba02f4350875f0e3a1a7c3b286bf20da053467e82ef02b200344984cfda206350c23186a10ebe1c748818cfd1a7941b626280950102049c02e80bd0d421d7c38e906d22c234366868d62a2c3334425283b8a0db020402e80bd0d3e1d9435f814d0c3e186c310906d05de2bf48c8815702b218e46c2817301ea03e46618057023d41b635187530e8605348a886391a67147c2804d0d80d20b340fe802b0281131604a9103029a020402e846b08ca11a464a84c51ae234e46c382ef04f602f434f87650d7e1b4439291d0992b063c0c88d7a898b020402e8c95017a1314686827b1ac5343604a9103098a34ca64ac465065d13160628f96865f1a843af871d0d3e1d9435f90ab126213146ba4095a05a0cbc04a8d7701e60534093861f0c3a32548678d7d1a1a35c40358fcb20bb35d4068861f0c3a022c8b088509a1b35f430f85e30bb6186c30e83b11af1325619780951aee053430f85e30bb6186c30e845b08be417204ac14d024e187c30d80950886146c64a4cc78c3e186c7c58d88992b187c30e86ef200e367c22a845122ca3252377c443219d025604a832f20d2053430f85e30bb6186c30e846708d635e456f4095865e0534093861f0c361bbc86780951a5a34ac697863901e62154059c85701a102560c7808100ba0cbc37790cf194202f40a6861f0c3618743108cc707623f2c04a80b305de2be48b88afc816701ac09380b31b2e350c0798d7e816701ac0a681270c3e186c8e54095831e020402e80bd0d3e1d9439286d10d7e053430f86211b32454480280f305de07248b983f70ff2055c1138417012a05cc12080b31939331e650814d0c3e178c2ed861b0c3a15d4663869f0eca1b4435f818f029a02048a882ef0392055c0ac822701f20904661817720123272377c32f029a187c30d86210dde32848368d0d08b6365c6958d990c722bf41778d3f21fa081c689506d829a187c2f185db0c360ec42ba906d1a5a1d64697506d831e020402e80bd0d421d7c36480c9029a187c30d861d0c42475457b8c2f05de0c9431c8d4320da07e28eac18f0102017405e869f0eca1c9436886bf029a049c6cf8d9922a2116468b91d385de47468b991cf82ae471e27783f68ddf03340c7832f0102049c02e85e70bb6119422f84691b1e365c6958d8904fe02f4350875f0e3a41ac66d8f9905ae04fa197c6ef065e110c834432f865e1bbc093861f0c36146c0a6808108ce11ac2318d711afa35d41bd90ab18663e2638d8d918eca1c92197c32f0886111c2258445219e4012197c6ef024e187c30d832f0a3535fe04580d08ed70234208432f831e1bbc0a6808100ba119c2358463194202f434e869f0ec61d943978725065e349c6948d2f06f6471c3b5432f8102063c02e80bd0d3e1d9439286d10d7e176c23585e308ce15d4231814d065e361c6bf8d9107ed0cbe0a6861f0c420cbc552c2ef15ed0cbe040818f00ba02f4350875f0e3a45447c490fd21560cba377c6ef15e22a948e6c20f1a492bc630f861d089211146484aa5954a1bbc0a681270c3e186c8678ca1192a01ac5788d2d1a5e472e31c88571a0f03bc0684af18102063c02e80bd0c3a187c7e5869f0eca1c9435f818f029a020430d86211a0e2bc41778afd02ae05cc8e591832399472e09391cf1ad92bc630e861f1f961a8c3a987430d3e1d94392818f029a020430d9151239618e42808b8d0a424744578847307ed47468618d4107ee0f3420c8d369a0f1a7c3b286bf031e05340408127001a05640aa820705de05cc68391cf81de44f264ac61f0bc6176c30d8d8b1b1a15d43ac4aa58dde0534040805d0c3e18740648443154a35ec6b881911f9611a46ba8ca11afa02f434e869f0ec61d9434887251866001464a8d3507f715ec20d83fa992b187431091150476324c120841d013530ce8c183f71a6a107488a8c92954b110c377814d0102049c02e861f0c3a063c64a8ca1017a1a7c35187650ea61afc3a18d0d1f9630cc55251cd8c72364a8e5cd931a860fdc88a841d1935460634f87650da21afc0c78081200a45448b991ca954b063c22180811a5a34a469786390a0214748b38aa5199130ce30e861f1f961a7c3b28725029a186c8c091cb186618e45c683bf185d30ce22180c9029a020461951cb8d3e1d9439286bf031e110c06280c9029a0204802915107ee0bbc20b8419083a055c6c28c9d02e6014c0574c339866364c8c18d42a3031a7c3b286bf031e03140a68081024e00340ac8155040e0bbc0b98d07227b0dac0dd4d0d829a187c30d86211b16)) (q (ReplayFast.packedGroup 6 0x3242578cd450116410481048578502401c04a861f0c3a36646cb845508a2331c7e58d8e8fff41146b046ef8dde0a0610b82808f7f105c2424281801e0a041978281062e02540078d570b4e117c8da4281812a003c6ab814d010201746a5818f0f7e358414180bd0d3e1d9435f86d10e4a0a046a786c90ffe440c8d08d308fff116c6a58d61029a41a46ae86390c3e186c2f185db0ada30ba140c00f1a96063c3df8095029a1ffc88182808fff355c42b845d20d11efe007809521ba355a140c2811a61025604a84470896111457887ff20091d9e17782bf148d1b2630f861d2085025604a86c92056170c00780950d920cbe339832e8d931b242e1809515ee440c6a4808100ba1b243df818f017a1a7c3b286d10d7e052c3b34af78d92025457b47679a8a448c3b346c9801e02540a686c9001e022c3fbd0411a3e086c59f4095812a049c30d86210fee0d3461990cf05923592619c00f19fa30cc8674cfd9a9e11a486747f7812a003c0a6808100ba1fdc67e9103219e334c235846508d232546c38d711a7202f434f87650d7e1b44392917308360fda67ec61b012a1fdc8668c3388d2301e1058d268fef003c6a7846922920cbe1078d1e812b003c0a6861f0bc6176c30d861d07621fdc04a86731af240aa04ac095024e187c30d91650fee301c881814d001e0cba603c00f0fee02540a681270c3e186c28d885715ef170c81048578762176c2f185750c3e186c6a58d610eb235723fbc095219d0a06040805d001e453405e869f0eca1afc10d814d024e187c31091050fee056407a80fb20050256007814d0502440c04a86730d92215c0c787be90af0534007828122060254339832f8d923524040805d017a1a7c3b286bf0da20cbc3b382ef0f7f170c6be4767829a02040ac800b051a089a364c61f0c361874310910520da3582197cd310b86351204ac281024e186c310846b012a32548bb9052812b119423582812206003c0a6812700ba187c30d861d0c4202541a682bd05920b4c19786c904e20fec603822315dd1b26040805d017a1a843af871d0d6a30cc6b5905d23150fee6ae84a519990cbe1d88d431a7a332c1bd87bf094a1aec88c83b2812b1194007808100ba0cbc23282812206003c040805d1a6a34c413a809485030ec4007814d0c3e178c2ed861d07f615d4140818f032235f42e18d5d10ae118c615857b0ecd0a0600783fb05020204093805d0c36188405e8cfd0d421d7c3648af7069a0af486091b695ef003c1fd8cfd04360ec42ed85e30aea053457b820b1a4a34bc1778b0e95ef0ec42ed85e30aea187c310910515ed41366a58d851ac10a066508281205533f600783fb10ae170c8d643fb801e11ac1fd819122950fee0078cfd04360fec82682791a3d0fee093861b0c420fec1a4846520ba45b4694505d8102017481fd03f017933f631080c9001e020430e9093047e073467e905d04e6434a82ec00f10ad400e09d8ccc99fb119402e80bd0d421d7c38e8857041642ac6944857967e347a1fdc465001e0fec69288518416352a1fdc00f010201748af8094865f453404ac32f0179003e0a681270c3e186c30e809500d2440c007844301660fec8678cfd1afa11440ab80f301a2215c2d5885099fb401c0a681270eba32268408cc687f702cc22183b1089a055c8d790cf20ed055e6448d8e8167110c223844b088a40148a48c891b0d003e1fd800f031e40b48018c94801f40b400783fb012a440c034814d024e33f4867905d22c2055c059505d9aee35f407991af20b9055e30f862105de36143fc81568167187c30d8d451a6a34fc31c80f3016533f68d88cfd1a1a345c8a88d850eb945466bb845b1ae1361630f861b0c420bbc31c8afc9a2f33f46cc845b1b19343669f845b1a7133f622f84691b11003e81683fb012a440c0a68081024e017400790cf1a9202f434f87650e4a345c8b8808100ba025488183fb001e433c6a480bd00d20534093861f0c3618848a882ef15fa1fe431c815781a203cc6cc400f87f60254881808100ba055c2628d49017a003c6bb845d1af5003e34f87650e4a0fec2628095220605340408cfd001e11742318adf1a1a363a262c46b08be365a0abc3fb012a440c0a68081024e01742628d49017a1a7c3b2872502ae345e69a8d771afa46bc6868d7482af020402e80bd0d3e1d9439286bf09e20fec0a681270c3e186c310915105de2bf48c8815902ae18e46c2800d1b3214548e38d16a2a31a8c3a987430d3e1d9439283fb012a440c0a68081024e454469f8639235e140469e837b09ce0fda262c08108ca117c6c78d771a7e0dec13d82ef017a1a7c3b286bf0e4a473a1fdc1270c3e186c26283fb205a459628d8c9487f740b42628095024e459c1fd90cf22c235ec8408d70a2c3440c0a681270c3e186c28d875d8c3e18743108d8b1a86367c7e582ef0eba364a1fdc08100ba131404a9167233602f434f87650e4a440c0a6861f0c3a45848b283faa2cf131404a9103029a0204093805d22ce433c6a480bd0d3e1d9439291711a6a35f46868c891ae945c634f87650e4a025488181270c3e186c28d800f829a02046cf8d43001e34346c95167898a0254881814d0102017430f861d22c2352405e869f0eca1c948b28d351afa34346ba808d22f945962628095220601a40a6814b024e187c30d862101de) (ReplayFast.packedGroup 6 0x445411d808519c2321412080bd006e107483f809a985f037422180c900ba02540ab8c0999b232f4602c083006a050c55844c58bce176c05984c503ea0c9c066861f0c4203240938af782e200ac236d19903f90c9e310861d0192187c0938171005608fc07f80f503ea003c0b6832708c611b4556c19319be3364397c57b199511b68a0846c8d970afc85d446d81ba110c064805d012a34a40ab8cd90d9632f2193c1f50bce176c16f83b10bc615d4310861d0192187c0938171005608fc8a080ff01ea00b406e846f0886003c02e814d08da104c20b8aad064e44a404180bd0d3a1d8c3978af708e92bf681d8c9c95ef187c30d8c2f09ee3012556c00f029a450402e8d431a5a337466086cb83920afc0a186ca864f0ec42ed85e30aea450406e805d1262020c19349318c36351468d8ccb0c720afc55644c581ba110c007816d00ba33ec14184c5220641448648463029a33e405e86390d3a1a8435187630ebe1d4c397871d0e8646e469944c5801e33ec1d8816d0c3e178c2ed861b0aea338c49890c908c633e426287589263003c53044c5801e33ec1d885db0bc615d414180dd08de110c02e861b029a11b467c863910ee0c9e05e869d0d421d8c3af872f0e3a46e2059c00f024e187c31090dd07ea02cc675808902e2007c683800f21e633ac30f86210112049c0b880ff196e050c870805d0886119423584691aea35ec6b8837b126102ce30e861b016616e2140c61f0c4a0224043808d190a10f48488cf2816702cc86e83f5001e049c30f861b0c420324221846508d6053457e828119ea13146c781f502e2021466d80f5094a3024577832715ed2bf6007846b029a11a422180cd019243741fa812700ba187c310832f19de020c13d81f502e202f466a80f501fe1a8465c875f02861ad40988afd057e349a140c00f08d605342328443019202cc86e83f5024e187c30d86210502055c6798d93010609ec0fa817119b203d42528c0915de2bde19290a485030a04881800f08d6053422180c921ba0fd4093805d0c3e188457b81f502e203d407f90ab012a1c7c13d87531a86332c65686b7191312948bf4af78502440c007846b029a110c86e83f519ca09ec04a4281801e11ac0a684650886032486e83f5024e187c3108af71a52055c6798d9304fe020c1404af7801e11ac0a684430192049c30f861d0c422bdc0b8802b047e322413d827f1a35322686e83f501292bde007846b029a110c86e83f519c609fc04a40b3a1ba0fd400781270c3e18840598ceb011205c400f8d07001e43cc675861f0c420224093817101fe32dc0a190e102da0174221846508d611a46ba8d7b15ee35c22d5c08902e2007c68340b38c3a186c86e83f5016616e21fac00f024e035406e8c99207633d2059c00f08d6053423484650886033406480b304f6020c86e812700ba187c31080bd0d421d7c35a83f515fa16ac67a84c503ea05c466d80f501fe30ae252917f197d2bf6007812700ba187c3108cef03ea05c466a802b01ea03fc65c81430fef45ec09845ab801e049c02e861f0c4202546798d9303ea05c466c80f501fe12948bf8cbc87eb02cc041827b001e11ac0a6844300ba02f434f87650cde11a423280c921ba0fd43fb85ab1b1d0fd6041800f02da049c02e861f0c4233bc6938d8702e207241fa80f501fe004401a8cb88fef003c235814d08ca110c06481270c3e188404a8cf31b2634a4140c1f502e2336407a82bf228902ce86e800f024e1fdc14091031a7e3394059808915fa03bc8e44afd801e33940fa8ccb0c3e1884044812702e203fc6568143006a05b402e846508d611a40ab8d43065e2bde1fa8931894a01c41d988578e321a1a0a8c00f024e187c30e862119d634d404481508503433c3fb800f01921194235846905020cbc0ab814d04fe16aa3fbc0d501ba47022d5c0850886003c02e80bd0d421d7c38e809519ea13140fa906b19b50cbe00781270c3e18743108cef02a234e2140c00f024e187c30e862119c6054468d4157801e049c30f861d0c4233cc69e8151a0ca05c20a6c193032e33740fa8cf8812b0174042903e801f049c00780d301b6037404a814d21b6355c043832f08be408c0a8414da05a025600780dd01b6053414085ab012a47148268d5c812b053400785ab050202546be80dd024e036c06a8157235e35d42bd861f0c3a01bc47d4095824e053400780db01aa03741408157012a46bc2d580d30c3e187431082ef15f21fe48e4845d0fee36148a347f7824e053400780db01aa0374140815701a60254310861f0ff2472422e8d9f029a187c3108ac908f224c204ac09523991bbe30f85e30bb618742ba8c2a812b02542d5c00f01b616ac86d8d31010e1fda2d5c14d001e035406e82810c3e186c8dd91c30e4216ac8818d430c7201bc47f45ab801e0354107919482af187c30e86211aae35dc6cc91c105de361457c8d970af6363c23181568503437400780dd01aa036c6ab8d7723820256177800f029a187c310806f1171003e0078281012a1bbc81586730ffe082c85340958502053430f861b0c3a188457b86ef200e215c04a82ef15f22bf42d58f8b1b3d025614086ef200e025430f861d21d235f46bd8fcb08aa331a619c17303752cfe122898a94b3444c52c4af78502025400781270dde401c3ff8af108aa1144644861f0c3a)))) (q (q (q (ReplayFast.packedGroup 6 0x9560078cfb19ce116482b41818e520532059c0370c3a187c04a8fcb07d602cc60386c8816700dc04a80b30c3a187c04681270bce176c30d8621065e07d40b882df005a1054193845908c6336c6958d991b2e0afc31c84a5152502ce007812708ca35a40168ff510fd0256007816d012a02cc881846d03ea2ab404a80b3220611b430f86210112049c0b880ff006e13140fa914100ba186c0c08cd9197a34f401a81430106095405e8443200e146c6c9425580ba2a620c0c0950166440c236861f0c420224093817101fe00dc26281f52282017430d8085030202f4221844f08a2403a0c0c00f02da440c397805d0d3a1d8c34381810af6331c65641818d3a1d8c343805d19b902ce0598037001e049c30f861b065e07d40c08193029a1bb466a4181806e02cc0c086790d91060604a8ca1006e0cbc04481f5098a187c310812702e200ac07a80ff14c20fd410d81810ffe11445784181a1ce0904042861f0c420224093817101fe03d48148173098a07d402e80bd0d3a1a843b1875f0d221ad4365820b0302025c645825521a51b2e02e8ccd19621b2c68f43f595be41a443a40b3812a00dc007816d07ea440c23681f5098a2ab4236861f0c420224093817101fe07d48a083b120ee017442380b3181234f2059c61f024e186c28d914100ba021405e869d0ec61a1c007816d03ea187c3108089024e05c407f902902e6117449880b3210e15ec57e484788da187c3108089024e05c407f80f503ea0ec483b800f02da01744238085017a1a843af86b50e5e2ac42bd91a522fe330a558c05d195a32246a1472f8e5e337a423c05d1a7a336465e8d930106050c25291aa8b57354c698857b1ac10fd604a8037001e0cbc1fa814d0b560c9c49843f5806e0254650832f0c3e1884044812702e203fc07a802b03ea131430d8a610a3602546508037065e02240fa84c50c3e18840938171005603d407f8a61076241dc02e8847017a1a843af86b507ea025401b8ca1065e07d430f86210112049c0b880f5098a0ec483b820b1561211e2ed83b10bc615d40428cd91b2612944234ab19aa644cc66683fb010a4292530c61d0c4208fc6484095812a433a474c00f11d116ae00781270c3e186c28d814c898b049c81d90da87eb332465590a322fd0cbe007887e812b00dc007812700ba187c30e862101920334221845f08d611a41fa814d012a07d40b8802b01ea03fc11f8411065e353c6c38cd5197202140a180bd0d421d7c35a820b026245ec693432f806e188430e80c90c3e049c04a8171005608fc20880ff03ea003c235814d08be0cba208d14d19a634c2197cc2f042e355a059c3f500ba32b46638cca812b003c235814d08be0fd4234844319ce33cc67a8cef04ea025201bc00f02da049c02e861f0c3a1884059803719d643cc6be808902e2438401680ff196e050c197808304fa15ec6ba84150886116423183f51af60654558432f82a200de05981270c3e189430e8037065e440c2628a6108da11bc0468411082a46cc8e4432f806e003c093861f0c3a18842d5832f011a3f2c20a8cef005a05c2197c0b3006e049c262832e95bf187c3108089024e05c407f80f503ea003c0b6805d010a11442bd8d1b195a332c0a182bf02621adc3a986a3017a035443bd03b191921d6007814d0c3e1884044812702e203fc07a81f500ba35146cf8c990106401c35b87530d462b7c05e45ab806e049c30f861b0a36176c05985e3076215d46508037001e049c02e861f0c3618740a685ab011a105401683751fea33ec67c84550c720ed443b871d0ebe1a8405e80d507ea404c64245ab816600dc09385ab098a21d256fc0d515f921d62ed85e3076215d400781270c3633d467d8cf908da03cc31c808b10ea03422d5c0b3001e05346508037024e131406e83b120ee003c04a8cf2898b187c31085aa88db003c8c34037806e131406680b3220629840fa861f0c42032409381710056179c2ed846c94c3003c0b6812719ea33ec8d790c8898b003c01b8931029a0324059816d024e187c30e86211942131468b8a6103ea05c401580f501fe08fc686857b15be3f2c8d78d8895bf32441fa845b1b0d298667a845b19dd24c6064800f02da049c30f861d0c42117456f846319ea363c0b8857b005608fc69f44c58bb602cc2f183b10aea00dc00781270c3613148d78d9919ea365c0fa863919b6129460b44c5801e05340598ca1019205b4093861f0bce176c30e8621065e07d40b882df005603d407f823f192203542628afd0af640ec64b44c58bb6178c1d885751262350a197c00f02da33ec6718a61219100de06480b3001e049c30f8621098a0cbc0a68c9d2206450401b81f502e203fc8819141001e053406e844300ba32fc04180bd0d3a1d8c34385bf01ba017466f8cdd9986331e01a9192997f16fc6a24c9d801e1314197814d0166328464e432f8192003c0b6812721324204231832f0af6361a64ec0dd08860324093805d0c3e1874310803703ea05c401580f501fe08fc64883eb1f96430c6938cd51972020c15f814320bd3246221800f02da01746488083017a1a843af86b5193215ec6948cd90d9632f264cc05d19be330c3658d2e9923110c064805d00da055c68d8ccb010a0afc05e9061217900de06e84430192003c0b6805d0c3e18743108cef19f63f2c8648cf321fa) (ReplayFast.packedGroup 6 0xcbc11f4281801e32042288c6100c20a0233cc61f0c3a2a5c55483f114f519ce31081570c3a022c11f802121fa445411d8241029a02040c7867301d60c9a339d07720de003c63b828107f603cc22e80d0865f03ac19743fb8bb6178c2ba800f0c3e186c6408f8f0eb231fa0a6c62102ae1874045823f001e433c062814d065e316a0a6c157219e11a406286210c3a022c11f800f029a0cbc636414d8102053486e861d02ae022c310823b0482445487e906f22c60fec86780c50a07188430e808b065e08fa262c625087a187c30d8621233e336c641841d15ae2f041928a7687f7003c1408c76865f0084193c01900e50a060078c6118f6317c629827f007a107406c8255a21a026a0a6c25519d643640a64255a1b232520abc00f02ae0a04143832f064e01ac1fd8c6d1ac603ac1b5825503750fee2f385db05be187c30d862105de0fec6948cd91b2a0afc52886390dda364a1fdc2ef0762179c2ed82df0c3e187431083fb098a140c57c872f0af60afc697450387620fec30f861b0a361052262c5e70bb60b7c1d8846708db10543ae8a591b0a0dac6b644158992467c15f8d2c87f70bbc30f861b0c3a18845238a4d099215ec8c68d9e864f0cbc14082870bb6003c2f1861d0c4215d41fd8c6d1aea35f403280eb0af60c9c37743fb8bb60a042f18575065e0a1c2f3815705be188417783fb1a52336415f8a4a87f70cbc14082870bce176c0ab82df05de0fec2ed85e30aea187431084151a5e15ec52e8d2306d62afa20ac61d0c420afc3978b0a87f7176c2f185750c42292a197c281050e179c2ed815705be187c30d8d351a7a346c6658d45057e0cbc1d886ed07eb187c30d8d4322f20dd631c8a9a865f187c2f185db0aea131c54b42818bce176c0ab82df001e189486e832f10fa33ac6798c5b19c6331467a806501d60afc1fa846901a2021c1ba828087eb338c66282bf0c3e43646778cf9094a130c547432f82ae0cbc1fa806b076211a484090dd0bce176c16f861f0c4a0ecc07580d1010e10f41fd8d75232e35dc8488c9287f7187c30e862105de1f643fc88010fe2467c1f882bf1a510fd62f385db05be43641d983f51f32358a1fad0d921ba188417783fb233e0fd46948d871b260afc2528a4487f7187c3108a59148e2bbc1b588b9025a333a1fac6250c3a18848cf84c91a5a362c15f8a4d148a0fc42518a411b3610f421c80471f410ece2f385db05be003c30f862118c231646368f8f0ecd0cbe86e85e70bb60b7c007861f0c4a18746318d351a7a346c665806501d60afc197846901a2021c3f687e306eb10f41f887dc865f332c30f90d91a72350c25284c9151d05b60b68fb0864f2c2c0a7896f04ab41e4039421d85de09542ed85e30aea367c264821c850f461443e42558af646fa10ec61f0c422a920c0c00f0c3e178c2ed861d0c4231b463b8c8105de15ec57c8f8f210246f20b6d0791fed055e07780670bce176c09f8f9705ad054639286d10d7e132400791d318d9049e30f861b0d461d4c3a19097001e318c69e8d4508a2339469a861f0c3618e426480b30a02140c47f851d095e3e9c6a083d520f502ce6a285e30bb615d44f0407b809a01ea04ac047203d00de6b384c91ad5002e113800b0392056469484c91a59003e01b902d001e02540598036801f00dc04a8127220605440c0903b206a003c4e190ff211d003e04a8037030219cc0938151011201a481486210c360d241a681b301a211ac169800f199a06546ae4151806e0254093861b0c420d341699103001e415486c846c81771d4c357400f806e003c04a818101674574339400f806e003c059902d0989003e01b8095024e186c310834d05a6440c0a881572052432c0b98181207640d412a800f050e270a007c0bb001e05b46588d31191e00d40a1821d2039095666682711995055e01b800f19ca09c44454151806e0254093861b0c420d24034805d0c3e0544044902902e2432c07a81b301a2110c12a80bd010602140ab4255806e049c30d8621069a0b2415e805d0d421d7c35a825521c604c212ac037024e186c310834d0592003c8784181a05a00da0a8c037012a049c30d8621069a0b240078ce88167036c01b800f1115025647481f5211600de007812700ba187c30e8621006e02546758d4b21e602240fa8171098a00ac01680f501fe02cc6ba8fcb082a35c4221846508b2118c0a8823f1a9235f46bd8083032a0ecc05e40b3801e02548798ceb0c3e1884044812702e203fc65b814301ea007c0158037098a05b404280b31a4a440c69a84110af635f412a8181032a43646bd418180ba060405e4255888611348a48d7083030174350875f0d6a1fda059c03710a2025601b800f024e187c30d8095016601a4881841122ba060430e861f1f9602341f5800f024e188412a90050d9233bc0b8802d082a11642e18d8884ab187430f808d024e0174310832704aa40a40b884c5005a03d407f84150826110c22c8463065e0dd41d980bd010601fc43b43b380ba1a843af86b50b86336c6158d9686eb01746a28cdf180a330a197c173001e05b430d8d5d199a0fec6588d311ac218e48b780350286020c110901d138a02ac6474255801e049c02e861f0c36339c662905119f6036c22a80bd0d421d7c38e82551ad20dd41d984a50a3633e2193c12703ea09546b4802d0275)) (q (ReplayFast.packedGroup 6 0x1b1a005c14d00ea095409381810c3e179c2ed861d0c420dd40598d4308da0bbc2bd832f05162be452e83b3001502ce0a68075024e06042f385db0992361452c8d1b01660ece0cd82de86eb003c6318f8f1b0a31fa12ac157076506060078c8103023582093c14d001e049c63b8d291aa622bc12a423b9a1e354c313861b0c4a188469e826705de45a2093c14d001e049c11d8c61012b019404a82268477055c1138327221642da0c0c8af0475055e045800f0c3a188463380e9115e055c00c8047201608f20abc00f1f46319a093c14d00ea003c1d983c3024e02cc6308d1b1a5a11b4197800b1b09049e0a6862700ea179c2ed86250186066c0d682df02ae0dd4457826720f902ce0a6807507660f0c22885e70bb6049c05982df064e0dd2059c451024e038c0438075029a187c30e862100ce0344059818105de15ec236800b15f102ce0078c630166116c236412780c205341d9807522be063c040800f02ae0cbc6468c630166035c074846d08b6049c05e43c3801e189c30f86250c4232046a291231b3e22bc26482671a32090c4c543b3801e319c69886a308d908ee11d8d2e8517187c30e862115762afc264857b1b3d0a062e182051a2508ee1028d18844f022c31386250c3a1884818823a80eb1894313814d0c3a01d40458621047608fc0e6826f00420064140901f0c421874045823f039a089a140c00f203e319a12ac2051a1d089e00790b718c101d630e861b218e01d20abc14d02ae0cbc1d986a30501055e313862504d6179c2ed82df001e187c6318d311a36350c66584c9057e09544c04075829a457c0c78081001e01d463b8d291a7a01840e482ef064e04fa0a8c0df089202f209fcd3d1aa6003c63b86270c3e186c312862104d6325c12280d71316089c4c986d10eca1a7c05e84fd1b263e2c6c7843d088e261c6c38423130a0f3c6c04075829a187c30d81571f161a84351832f064e0542005c0470d460bbc078861f0c363e2c8af818f01021324696806100161d9434f86f9051602f409f829100ca0bbc078861d0c422afc1f88ab7212a01d209fc0650c3e186c7c5915f031e0d3c8aa82bd027e1052145c0471f66187c30d8f8b1b361874310844d07e60fb46c58adb07a610cc8468d8319821264574400b81021afc36883c300150546177861f0c363e2c0a6915f031e0204007862118c20ecc7c78c7f00c2072422781510eca1a7c37c80bd05160a4455d428b80ce0bbc0c78081069e455415e813901ea056436187530daa0a2c113432f85de05348af818f0102189c30f86250c3a188413586af065e091406b898b0f66263c26483f31a5a02f40e486a48d5f003c30f86211f1e2cfc62946a385de187c30d8f8b001e189c312862118ce357426488af04ce340c4c58247191e011c8048f871f6632c46a68d5b09322b82350c61f0c363e2c8af818f001e318c6988d1b1a86018422784c9064e003c63180650c3e186c7c58d4301e2020464680d7017a1a8c3a987430d4206f428e852f09fe3504250849f199634e409d802d1f051a8683c8fa48cf31a8c05e4157829a055c89f846c8ce7111485044c587e2261a236c32705010f0e120907d201205cc66080f902a50c9e0238065203d0a06313861f0c4a1884135843d05020bbc19783271aae365c12284c913150cbe313862504d6187c3108c8f1936132412a898a864f187c310841d130e2b5c12284c91ab90a06313862504d6187c6988c8d1a8634fc264841d135e0956457908e82af457c0c78081001e318463d8c6318ce018406f844505de072405e869f0eca1afc3688227048209141218c5318be021c028900901c6315c05680f902e6054a0a6c00f0bce176c30d861d0c420534063818b02ae33ac6798c5b19c60214030827f22a60a1c67d90fd222a08ec11f845119c232141208019007a0a0412a80d919ea27d431c819b1f660b7c6628cf7057e12845494281801e316c20f841d19da3e1c67a415782ae05342f385db03360b7c6b1836b05c5055e0ab814d018e003c2f385e30bb618743108281064e31dc6948d95065e0b7c66c82bf08da34f411f802f0ada0f0c33c446d9b2a186c30e862105de29442d48a4c864f05340cf832687f715ec89643f580c244c2193c5e70bb60cbc16f828102ae0ec40a680c70bc6187431083270436445411f802f07ea0dd42b683c286eb003c30f861b18c231646408f8f18fe0afc1ba43f58762178c2ed856d09890c9e1fa82ef08da0c9a1facd451a36332c15f83f4865f066c0a643278c3e18743108a4d148e15ec8ce4281a2a6053210ec61f0c3a18845268a4707e229020abc081029a033c83790cf20ee055c6ba8d251afa35c4589837b0336334407d821d0af634d439090fd1a1200f4008866f0eca1c6c8359174843b033c86786ef0992067c6bd41578bb6053406790cf0bc615d42f3861b0c3a08746948d950336055a10ec14d033e053406790cf0186032c063861d0c4208741fd80b3064e08fa0abc2df19b20afc8ab8aa8816702cc6a1414d829a003c1978c5a829b0534007832f18d90536040814d0c42055c30e808b047e008411d8241222a43f40c786730d3a0cbc14046798b7e363a262c625087a13143508679057e16fc69546a19a5e0afc30f8d992376467420e8a768503003c1408c768d3b03cc22d80d0865f055c04586210c3a) (ReplayFast.packedGroup 6 0x174177808304ea231435b86b50ea61d7c36a86fb04560a248aa4281828e02f479d416f8502429409b84fd0d7205bc198428189f613e449483308477017404186c10d861d7c3a986b50daa2314115814304824024740417182e208ea12ac08102e6060c0a980f91cd508ee12a827f0102063c11d82ef039208b436887650df245540b6834f05c507d60c7808102b207d407d8eba84770fcc7a341518306013c09240bd833e149c0de4071878608ec260828102e23c8478d8df51dca3ad4725827501060bbc02e80db031e03ec019824504561b4c36886d70ebe1d943a2868b0d6a1a7c37c8699017a468c04b817302a23cf4148834f037e149c79d814700e10a4613a832d0c6e11c47c58f3882a3036c02e8275017a054427e84f91e720cb4099834f028e06fc2978f3a85030a041e1823b0102063c1488f211e3637d475a8e4b04ea0bbc02e80db01f600cc122822b0da61b4436b875f0eca1d1435a86f90d32231409b91550662025c0a384fb069e05cc79d8f3d0a4e06fa148c08100c209fc1488f4705de07241f6c22d224e1b4a1e4c06b07910a4613f8061031e020426083f305de072411686d10eca1a7c37c91550662082c14886371b9602f41f684431c5e0fee0cf851a87e7082c70143ed84fe13f427d866c87873cdc7a983b38416388211dc23b05033b9412acdd904163baa11dc2550102063c11d818f010209fc1408f471d760bbc0e480fb06eb0564143c18104590a0613f8281069e082c143428b833e1462143c18f0102380c6e582ef22aa03ec8878158850307d41058e031b5a0bbc1228a3d12fa0c2c18141f584fe063c040820b0512380c6e582ef01f607d212ac2551dca0afc75542558102063c0b8823b9e423c6c75a8e4b04ea0bbc07d824503eb0564115818198221b0a0b8c2bf1d76082c6e5416f8e8a1bfa0b6cf4d0416385a0abcf2d027f0afc7604139a05a002a059c7010e5900de3b186bc801700dc0058089001e187c310819902e2007c00b8ff718ee31b40428199205205ec0b9903b03ea003c30f861b18ce316485c8c5318ae09d402f8193007602cc04b86930eca1a7c33980bd18f6113c7c58c7e8167003c120824521ce318a01bc03700d2002c0fa80890c3e179c2ed862103322bda04ac0e5053d01ce01683ae806f002c044861f0c4206640b8802b006e1874310823e806f187c310800b011206640b88017003e03bc0fa85e70bb60b7c007803700e631b201bc61f0c4202240cc8171002e007c077903b029605bc0fa803700e601d60078c6a806f03bc1b5807314b2003c3128c6118ee316463182bf07e215ec01b8c8121ba10f201bc07514a9002e0059103006e0a1c140800f18b6419c673821319c100de01b800b012a352c0078c6d01d2440c69a8d7500d2189c31288af00e634241338049008e41e40268243196e324c1458d6e812b003c63680e9220601a4313862502ad00de1d9800b00d2179c2ed8095027204fc0b682d9006e02cc6b640378bce176c16c8a5921b200da09fc0e90ba6176c311807900e641e40df82eb0972184209cc09501d20ecc177800b22060a04208818f20a201a431386230c4a18841a78373115e01e403982670032005c024804720f204fc09c823b057a455437f86fd0e8a1d4c362872b0daa06046a98cbd192e423c0ba89108303063c30f861b030245cc7c58255098e460c8d3423b80d2174c2f185db0c460ba4100861107aa15aa0c0c2ef031e463c2648d85234d04e6034819b059a04e209fc095001601a407486230502189c1b980731ffa011c0248019220622bc1a783b305de10440c79051030207f411d82bd059a43648aa86fb0dfe1bf43af87450ea61c7436286d5231e0dd468781c7027d0dd60c79173089e13241da91a8812b0ecc17782810016440c00786270c3e18943108c67012a0dd41e18abb0512262c635826703960fb21e1c00f21b23e3a1bac00b0c4e188c1b983ed00320f0a04ac00f18ce187c30d8c81012a0dd21e1d1030786038c043800f18ce01a4313861f0c4a18841f681cb18be099c12180ad131606b47d68f8e87db003c0c08c7300d2187c31081fd059a436462c8f8f114631fa1e1c00f18ce31dc313861f0c36189430e862104d6314c35782451f16263c4c5843d09890ece0059103050201a40078c6301d234f469886270c4a22bc03982670092011c83c804d195a32348478d37051710fc0ba841f12250a06005910300d2189c31280ef0502055e1458157076502ce0598d66876703bc14d428181de0a0414f432f83360342145c06900963fda140c00f06d631aa12ac44508a2366211dc6210ff5087685a822c830311a48a44157a02209b2093c04b1f9d002e0a6800b19c60834673400b80160534692820d1a9502567c5905880eb186c10e831f14fd002e0a68075012a002a059c61d0c420bbc1fd40958c3e186c7c581810166055c04a90588167060430f861b1f1602cc854861f0c363e2c82c88af050102ce0cf800f0bc6176c30e862118ce16ac882806501d220040688b0f08ce15d2005c075029a003c0058c771b2a364c31c8255001e31dc457823a8017049c03a814d001e060400580b318fe09560748502816711440c7861f0bce176c30d84c90c72296442a82df033605b4040800f044e038c0dd81c102e6060c28e8c570a0203e43a381550e02))) (q (q (ReplayFast.packedGroup 6 0x46a3a3cfd503d91d16099912f02a902ee08d80bb0ce91d0e10681f48e7f0df41e446f9804207b2367c6350b3e07ba0c0c153030208b2362c18d028e441c75284490a4e3a9a34cc5f105cd19361bb83b48a07116c1e4448b886a02c220ac59d04cd09a623480d084cb09a4319826487e7166c31a43b38742167c245855287071674135403d807a071c163c097147208a20fac271058e392c12280d703ea427c74081750076025c34886cf0452071c4578f0086631c2c1a9432d87060e042f742dd80a2098c21b80b085ab064439042c7864e07d610b8df480e319341a54003800601c40fa8eeb1e8e39547a981c904e63a3484f8281841e3832139c175045507d6106800282db03c424140718006002c038832702da383415e8f4703923d4c13d8eeb040e3c3c0288f4d1aa2002c07181f503360b1c13983071d1a03e423641f5831e3d1c177827b039208b436a913906621bbc369904720c6383475d81f501f61bb409b8287028e13ec0b98f5b017a3d720b6c327000605b41f94273809e060c20a416d80060c9c005816d00e108ee11690830df105b61d981c904e60af4005823b033608141058de902da31d46ec8051058e1054183818308da03e46dd423b81c607241398205041637a463a8dd91b960144177818f01f608b414381710da61b540b99063227202b409b833104c2098c27d8f8d1c5d08ae07c828681fb0b542f082dc8007002c03882bd1dca3cdc78d8f2105de09ec0c7823b1c96140c12280d704561b4c36a912b20c6411c89c869906621bbc1a780031bea00cc04b8173037e0a0475a80fd22b20844780428181f61bb409b8159028e13ec79d85271e79000e72580d71e360914772832d115e3ec47808173038e000a11dcf371e363c840058071057a0c9c6fa8ee504763ad40cd818f05de0a0436281831d011b1677282ef031e08ec75a819b050205cc13d80f902a644443628289225608aa140c0e304f606ec140834f0daa44e4195416f832e05ba004c0850011000e13d8002850f09ec143473581ba11d2397c44f20d51cb603f901c8e5717c47da469d80d61a72394c00f1f1d1c962f88f9e82a702040a9409b80fe026a114c08304510556040815482b302040ac43b780c60eda1dac0630769025e03f809687f302141fc43bb80c60eea1dcc063077107e603081f8826f017c09b413380be04ca09ac05f026904c602f813087ef02141fb409980fe026204ec07f013908b6041822c87fb02141fe422b810608aa391c06720b51bae3b086ea8d5b1d7c35647218ec644d2386c7630e451c2e386870a8def1c3437b46e58e1a1b9238ec74d0e951c5e3ad87508e031c043a347118e021cd237fc7010e2d1bf63a987428df71d4c39f466f8eca19ba33dc7650e21004633d80108ceb19d4008466f8cde0042377c2ef031e09ec19546ed81f6017c81e46d9833a431236bc08b1fb51b462f88fd88c3317c430c46cb8be23ea2364c06b1f051b0e0788f9a881b023420640b1810e02c22aac5f30aa907f603481fc881f02342074413811a104a2c8c61d0b210806034820083ff01a40ff420380d2080a11fc08b047d08de04582368473022c11c46c181163df211ec08b0479197630d865c8cb3186c32c43018c420c0232bc61b0cad196e30d865a8c2317c430844d58c3e13522cac61d0b29135e30f84d689b3187c26c44d38c3e134a0a0c067028101e60328078815f021c05740ad810e02b209dc0670275154e2f985528ab717cc2ad45578be6155a2acc5f30ab1164e30e85928b2f18742cb458f8c3a163a03bc06500ed184e2f886128c2f17c430b46158be21852183c621060d0c0e310830285ff188417f46bf81123dd20b5c08902d505a6044816889b7187c26d43c780d60f1a35ec3eb02711ae61c28fb68d6f01347d046b5801e3202357c00f18fd1a960078c7a8d47003c63b46a1801e31ca34fc00f18cd1a4e0078c628d17003c6304673801e3162336c00f18a5188e33086348ba7167c31a45ab9b7605d46d645038106392c740824501f205d4115818102a514061f98f1a89fb152401844f98dc213163ad86d888e310d4299441581c6021c05780ad037610542d1830f04cd11b6071808705de0a1c0b980af015a06f40dd85a30cd20c3c31a85d5197616543f589ea80e301c4228c19b215910560718087015e02b40de81bb0b4609847c2400381060bbc11686d70e8a1a641438003012d0a1e041818f05de0a1c0a94411808e019c80f43758cd20c3c7bc407180e20dd479b8f53040a0fb64578f1486eb0dd47758f211e8e3aec040818f05de03ec030827f03920afc11681710da61b4436b875f0eca1d1435a86f90d8a04dc8aa833102a60d3c27d81731eba03a40cf81ba86eb0c9c1968375040a22bc783437586ea22bc1028eae86eb0dd410283c39f4a012c7704375857e0724041806104ea0bbc1f6432d84ea019478d8ee51d6a392c041818f05de03ec122822b0dae1d14362815302ea40947404291831e018415f88c4838b14ac750407180e20f0a0b8c08106e901c603881711e423c6c7728eb501060bbc0c780fb038a45ac0ac42818106021c116822b038e09048428f00838b0bbc04182750d861d4c36a822d045607140e38241209e3c0211dc0fb031e036c02e82ef010609d411d815902a605cc0b78f3d0522038c1404291831e) (ReplayFast.packedGroup 6 0x66c0cf8ed508923b6211dc0870376034403382548457050c1038e78845303ec0a182871d3905c63ee8279039202dc00180ef045208ac84f86a31bb231d411d82a104f207240308083031606740cd819f1c42372c717816f85de03ec15f816f02e108ae077827903920e246ec8dbb07ea05cc115835f033a0704297852b1c5a38bc0a281910fb10fd670b80ef06d621d40df8dcb0a5e0514716438987123e647774389824e09e40e483f502e60e2233bc6030cad0e2607783270fc60e221fac0ef1f3219dc0dd81bf033a1fdc1fa467786be0c9c1fa4229800603bc3ee8279039201841f6909f0d46376463a8e2b045208ec150c1bb038205cc0c181851b5a00f46f48e1704bb03bc17586650c6a0974150423b86be38840abc2ef0476055a1f6c0031f32385c0018f991dde000c3ee8f9901de0fb419383f506be1fe21f6c0ef064e1fac1fa4229831606740cf8e21045238ba1c4c2731cb600f478a4273850e09cc07c803d1c750e1e1c483870bdd0a467cc80028453112409e421d810609ec33b413d810609ec177821c816f000c3ee813d01a602dc1148e0301ba03547a58e4f1a7a34ec1038f0700a2122c4624229816e1f740a6c8af04123c1a05bc13d0fba000c0a680d5016e21fc72141818a5e120205bc13d029a035406e80b701a61f7400181811cbe08a41488e5b1cb206741af900d07da38fa148c1c905de08b436990630522446c71f42299c7603e41148e5b06be22e2114c1c905de0a1c11681730da6418c148878310ea21420c0c14d0fba000c0c082072012096c7cc8f12830304f4001822903011b3e19683a88303053400787dd039204f405a80b701a6000c10386cf1ec23a4c78982ef01f2242c0b981808d9f244c07c89291ae61b3c78a492983920bbc11686d320c60a441438173121621d4757491399761b3c73c48c5853e1ffe1b883690c6905363ee814d1bb222bc1048ee0829b04f400182290299122e12f848a8ff3062418982968453034c3f1414d8452000c0a687dd027a02dc06987f90ffe22f684f8e168fff02dc0698fcd06d631d47108dad12260bbc06c8875033638ac0c281c1060614cc46288bc8ff3043c04781830ffe1fe470b43f59ec2072442842298fba0724001813d01a602dc114822b07ea16ae7d2819b002e04ea115ce21045636ea1fac0b712260c9c45783f504123c521fac1c907ea1e0a114c1730b561fe41148e590822385a114c1c90452244a3fcc1c910ea244c1938e5b0ff238fa489c1c91c42372c3fcc2ef052243ec11642299cb2434412082290da63d843fc8ec0922303bc1af8296827b1f74107813c8d9f039436748e987aa01da09ec003027a380c3ee8209024e3c1a462c59d054122e6079829e914700cc8a7488b8a56070243fc0e519e2003c1038ee10d9e3bba1b2c3650c6921f60198423229e21de6538098827b04f410787dc858f05d489b82c684b3062412c82a090a3214472c4875833644f2139ce4704e639e23c1ce3f04e639aa367c25b00a202c443a87830d9d21d61b682a090ab166c2ca485184e63a4a09ec0030fda04f23eccdcb1c2e40343ec8dbb05da03e40c043ed98660fb20fcc1f9220d211e29e85528fb3069c1ad82cb06891c8e1a4834b061a1f621f6c19d06be09e40e4818d01f606041768345057a1bb435981f9852e420c1208228827b000c07787dd000604f47788dd904f207e40b983271c8600f40938ee083f30c9c72181f91d563ec41e1c36b1ddd07e615f819303f2427c73741f984f2072407b81310d66420c1148247078504f63ee80030e4609e40e485ab07da3884177827307ea08b46dd8dcb0da604f485f82bd03f10fb613c803d07da07241398127213e39e22d5c08f04f207240b981750ffe38842d582ef045a1b4c36a906322720a440ab8faf1b951ffe3ff909f1d391ffe13c81c905de08b436986d520c644e414887ff1f620dac0ab8e928fff427c735478386ca0a82391c7830fba09e40e480030e4638846d682ef050e0fd411680f91b961b546dd819b2272060c0ab81ba8e471e0c3ee81c9064e396c14383f501f238fc3918e3a8ff70a1c07c8e928f0705cc3ee82790392020c03087831c4236b4177818f010e08b4369908320c6441c14884431b960cbe033832e8f071f7413c81c9010601840018065064e396c177818f045a1b4c8419063220e0a442218e3f03363ec4068878306d20c0a3fcd06305211fde023807708f602ba3f6c35f18491fae1af819d03751bbe13e907482af0d3c1b586ef057a04f40ab47e386be0a7a3eec0031f323cb23ecc2ab1f911ece19a80d08ecf06ac7d647658b7616e43b1c5430b2907d61bb83ba8007000c0fa8f4c8ec304ec0168fc28ebf0cb41d6426388d6098a3aec46707911d6e23383c68eb314f42ca475386fa0a062338fc284c719542dd40038006098c0fa82811e411b660158122807b091c01e42818db20a02163c03301aa0b1a36cc35d033a3d1c13c8e5501d222bc36c81c11e1e09940b98247007a03647ac8ff90a5e427c7ad8f551d1a062424c8633137e165429e89ba83eb08340fa4751854e0bc23a1c423013107d677281f51e35098e193826305023c8233ac2b51fe61c141a8450182663ef433a4263864e1d0c280426184c6098431a474d86fa3f0a3a1c74d064e082c3a18dd88e9b07d4772474b8932)) (q (ReplayFast.packedGroup 6 0x21064208c0589ca20aa59fc5a10ab51f963f287df89ca1f7a41bc86109ca20da589c06b00d22c3e29d85709617004c01081f08e2f18c438b4afd86160c020d0c1a102752aee0238aba95f3111420c83f707221c4c39345978a86165a57bc42f15e30dfc2064aef8c061962266c4cd1fd12b7e0ea81fc95b70c3431a4ad78992056255fc38d0bdd2aee0708076956f11942c4838d081d1f6609d82de8f4b0c243ec479d95621e7408a87a49563044c08887c88fa307943e84aad9cee39ec2518e62955318841848634954b180432b4a9b8cd23f12281c3e50a060fa2526c6030672293254cc19d1afd2a5e203843e952714ec2a94a8f8aaa154c02c86c494ff18ac200843c94f70c4c2d180ab04d50e961ce83a5006101ce00b80728ec70234045876294c33c64796857b1e6929762fe8a598cce184a15ccff30571291e0db84e30f5d20b643384e510752096046808909ad1fd63fa8e41083238f23fac41d083e3b4a3f0c12d1d891f2e01381fc8f5302340458095010e00a400a859b0f511eae2d3863c8f5310fc21e847b07591e9e27784e310491e8e2f987a18b4218d23cfc087011609ac13285a1148d1e3615282b68efb021c04481888eef0234044850709ad12362468311010e009400a80890e73048c0c4448d8e7212343d084ed0fc11ce639c87770efa045c3c64777822604443e547398eee1e7c08a87a6891b023404487f509da137c3d187770f3e1eac15482b709b2135c36d848d0f5213c439c85f9025a12b425347f5804a005408e8a51011602243c687f50f960aa415b86db0dbe20b42fc812d0586399c1778e6094ab17e47f247378f5e13b441d46e58dca1cda528c0c7004a0502526c6630cb51c5e0df826c8deb1c5c37a4a4b817e0a7a523c015004e07c2522cfe10edd2906244843c947b02fc14d4a3983a607fa4fad143203604c24f5c053016107660ec81db0bdd27860e581fe87fb11341bd83bb1f120ff2072c0e504a202c24e2c0ef137f0674068442d885a18d24d7c0ef1327067c068498f88d20f1a4c5c1cd046d261e02c875e930b00cc20e809892fb063407d81528e97010c3a5496f8b361642355c499229e1aac08d4931886a121a494c10b1fd1249602c80309227198432b48bd8c0a17ba43fc295061e168c051826a90eb11541da485183460bec1a247fb8afe1fe618b821b05fd1fde12f87eb81ca02c23f1cfdd0e0d1f7611085a91e911f6619982ab05fd1e0e33386348243049400b81208eb316a431e46d581ce02c2369c053085e1b161bf83a88d3b18442ee85548b0302ac0b181888ac719a429a455d8bd215542a9805907020ea227ec6f31fba43b2236c23306090fd62d4858087db14f42c743c3862e0c021c4c40709a50cae0b184d485eb150401842c78be6174a15fc5410a7e00c2150c30b0c690a460da81af01a10a1e119859084f308cc17f4273854e0bd212ec4650b6d096617d90e484ab021c6ce423b802e07b2116c37d079a3f0a115c053015d08a63b583ef06fe11020fcc05503e10726844871a826f017c252872f1f7e04da0dfc5f303e105c62a1858e82df00e41da8857229d055e02380ae829b168c21f413f899a1afa09ec5430b7102de06c803f0846026a04ac5990eb101be0b49027021a134a001c0031e3605341078e02800702dc001806f07da0a4445e406187ba01e201ec54b09f9003e2ae85630bdd000e0b8800f0fba09e405b8003012a04f4737813f1dee0f0c01e80ef019e06740cd819f1de23aac77d814700c23be4229852f09120f4477a413f827a39bc0078279078604fc778819d007904fe1e1800f04f204fc01ec03d1ddd04fe077819f1df61124030819b1d55018613c81c900c2020c0c981f8807b33c407781bb038205cc0c1818504ba390c01e8ee0827b03bc0a181491dde3aac77c836b0336070429785271dee3bec09e90b11de104f6224827903920184041819703f1025600180b70fba05c404a8c2504f207241af836b02ae3d8204ac0ef02de09540cd813d06be025209ec16f04aa066c11580ef001e09e40e480611ec20bbc0c7813d045a110c36a9047027e08ec428413f839204fc428416f845203bc1b5816f033a070429790b1037e050c0a48ed6837f39ac0a38ea482df0dac07781c900c205bc0dd8259010e1fe20b7c1c90316066c0cf816f01f2050c0a48ec91dae0a1c2978173037d05be13c81c900c2020c74e8e6b02de3a9a12cc0ef0376070434e81730a5e14ac12c8e9d1d4e3a7c0c784530279096607c8149050e3daa114c0ef04520d7c0ce8095837602543fc425584563b02114c22903923d8442881c904f208a47b082ef045a1b54823818f045603bc007813f04b2066c15082551215096600782291ec204fc0e480ef037605cc3fd413f839209e4177822d0daa44e40c7834f06d20cac18182bd027e3a4c0cd814101f2005c236422b82863a4a114c0ef06d608a40ce81bb0ff203bc1b58229033a07040dd87230cc2003c8598925030e08ac66b82be84530dac0778279039201841c482291d3a0b1c72d422986d603bc177822d210608a43c1887502e6096413942298106050c1148ea302e61b140df438986d603bc007892505423a746b9814302923b247b5819b10ea07040c38531057f18d412f829c854309e40e4806105de063c09e822d08861b54823822b0476) (q (ReplayFast.packedGroup 6 0x3341f74cad8cc22a920ebc1d70ea1076e0ed81cd0aa932ae1d08a9299130cdc6444ca78a7617f42b54ca193de0c844ed4c9d89ea13dc5ea4c5f8962317a1abc7e306ad326e00d81f09933174431a4c97804208fa644c66319111e0e2f8878296130c7c5844c95839a1562649c47b097214d2648c0590881323e1d381eb0ab132360cc80d099170e9c22046e58dca0aea644c65d0cb618046194c85818608fc0158168990717ec32d4c5f8956233a10ec18f04391c5e317871695f303a403c4aef86f22be209bc195026d2b5e2f58c5e9263064456b492381ce24c23a1c0d90e851606186858090fb036443e472f80c61cba396c0330e5922e622289228fe7069445c4725834a1fca0d0c10503411abe1908fee8917039c24546a18cca1c92339c0cb00ca01ac350861f019a186c339851b0d5d1b5e3318aee87db16641f64157834a055a35ec65f0d7904fe0d2813e8b17162c36b4c818cbe3f8a12bc5870862095c639cc73016231fe00c823898f7058c26b4c7782c631d626a85ed1f9131ce0628239005e103a636c467045931ae2f082fe98cf184c308856d0ad60b24233822d1ffe155a631c3370cb12bbe19c8aee98c300ac00b81f098bf0c04183830b0dad316e0e5820098b317ac2b84c578a7a16642aa4c538bda0b6a1dbc377076d30ce232858d0b6d30be330865a982317d46274c09974216a45ce44cd8c0a14ec2b54157821a1332070c0e102ad2cfe2a3803092470de420c83f6869b0d341a583091f9124660e982388cef0d2433b83449173118c2678516908b166c2a484050b1d20fe48c81e5124520f625684af17d920de0de8a9b037520d603c8fc1018a006c7e1482b82fa02ba3f9c4cf02d51f9e0f685588fcb125c2f747e18bbe17b416f47d1885212123e7c195094a04ca394c429075104c60ca81308e03061c31a46f980261be2339c4f1019a032c03380650046007c30f86731ad23fd42528729107d0db627f87010d750d961b683648f933cc41058f4e8d7b17ec30846a38d7a1a8a3ddc16305560c022b9c53b0aa915be2b985dd0add1ec6203858e8f23168c05584408f170dec1fb452381961fcc29187818f221a2e272878a807300e48a7860d872619ec344412b89ca1f22094c12b025219c20e4c1c90131148e333852308de17c40358065003e004c3c083e30f62048c306868b042e01a403387bb06d63ac23ddc06902860dac73e468b80d20194345801f0026048c0108db50f3a0c441b586351bde084c6ee855103e1183633387b10be2083c1068209019a032c032801300420dac3068de10a3207b40f885a11f8d1ec630987a18bfa20da3c7c5ff05c229623c0c4bb0f011e163d081f08f03148c237806b00ce01943c28c2b0cce3fc41f386110f0e1f6c3c08813025a3b723c2c52308de01ac03283e70f1d19d615286748c1f3fcc382829306ad05be1bb816e8a47183c3c085230f0a1e6e06680cb0a311e3e3c38813095e20623c0c0cd01961e02307c52300d2183c3c7879b041e3cfa3cdc5230c1e019c3cd8edb0f621eea3e6c67b07211eee3c7806700d23adc10588b91d791ec6291860f0cce1ec43dbc5fd0c211ec63ca84af10c11e6e291860f0f1e051c3c884ab0f151e3e035806700ca38c46e784a31c4d183e3c7806b019a01a430788448f1f17ec29187858cbe18423c0c5fb0a311dd600f801302451b8e0e0831103791836032820d1c21148e29180cb0dc6033428c80670f0218343ba87e70fc221123c0c6e30196033428c85230f0201940338785041e373a3c2c6e30196033428c852300ca007c009878518560b843f28123025a36f441581150f991e16107878180d2019c032801f002637e475b814302463a0a3bfc4e510791dd6066806b00d2183e2fe813d8ae204f42b945238dc6033406587910f36148c306877f0c1e29642ef85e10a321e041a684dd09d21e3c19587748f031e4406580c11ec60c943c08309060206f40b184dd0f1d183e3bf86e30f360334065878506960c8428c8f628c1b032c034806701fa17fc16d8a5905560d22150c6210541148e371879b0c1a183c25485228ef70c847f7877986a21d2638587708a471e442f8877b0f621e14170877f054a17dc2918fef0eda1dbc7f986eb056a08241604523854a0c943c085230e923fcc15a81e50ef21e4c2d08aa88f6301a4033834f05c61ec418b831f05be0aac3c047b180d601a414983510e063ddc32085a70ae61e5238ecff3056d1b8e37185fb019a03042448013004230240f88b1310391b8e36884a918220f5c608865f0bf617c406680cb0182007c009812318561b8c19b865b0a2606f418480cd0182058c554893103111b8e6088c2b003e004c09187b10f861f3c3e488310f6e43ac371871d0a451ede0ef81e50f6e2cfc41a47b18cbe186c2f880cd01960304032801300420dac1b381bd0c6a121c1d985a303e230bc3e887bb0f6130be73a82171b651eee0f287ba9857032c3f9c0c103811f0e3f987c3022a1e023e7c7cf09ca1e423e7c11509ca1f3a60bcdb7041e39f2608c0cb018201ac03283e318220b840e04c11981230442a885fb1626019c0328c171b9a21143ca812d0fcd305e2f880c100d2085c1078f23053e3f1c14d4c1196163026034806518123c0c1078dea981301a40328209042a37da368c5fb0da1301e10582071e11) (ReplayFast.packedGroup 6 0x19041fa8ba912960c343f38d83038119264b38bea8c83181c1fa86410eaa192427885230eaf167c1868ce707420e9c5208d488eab137c4278d2d109a3522320c30d0b3e0fd4418883313722cbc5f7828f0c8219242788d7305561dec54146419a5a35221fac60702c60fd433384c39a6a2ea21fac16317520fd426f8163011234b44268d570b3e154c1d08b8487eb0c340b189b917d62cbc5f787f3051e16a432087551eee32e467c82ab07ea130a320c59f0ff1130e3ab87550e9e3ddc31d86410b921fea1fac2ab17d60c342cf8bef0b52058c5ed84c307ea1fe62e3846f08720e845b543f58eae1d543a78f7707ea1fe46954d85941e13ac50e4a0b89ca282a6c1c0c50a31282e2738a0a9afb2854506c4eb1419181e3038bc99afa2f226c0c5a90bee18ea6a5c3371a9535f627284e717652f265f684eb179135ee231840e9297058c4a584d69af318ac2ad4bbb8a76155a5d4cbbb175102c60c480e3016134be00c802f07512ea669784e709ba2ea26b9cc6b1fa6155245ec5f30a7622f26b1cb5509ce2daa6abc5410a7e355a6a4c30d18d6167c2a98555073e3f546ab4d318aa6156c2a081ec9917167c0538c8a9a5b167c00d80a7074e332a658c28d04951fce3f98d2c98d717ac2a08d0c984313946104b3b83ca26e240cc1231ac51ce627284df1675181e69a830d0c0e058c32487390c9e0c0c0458d488e730c3430381630c921f9c2cf8519019203341ff873909b20e7c1d385ed092a00c40ed8fc88fcf031c698473988ba0ffc21c46498b3e1ce463d46079a6a167c3f3839f07420e9c3038a411032355c0ed86489483021c04680bf0192290240cc80f09ca2062324c30d1aa6355c17f86491af1181e3f38cb10c0e34d41cf83a718d535c6044801d1ac131ae186836302f6048c00f8d609843137c61046079ae632c43f383a707420e7c69a859f061a35c41b18c6b061a1df46bc8d57003e2c4c24b86069af300ac24b8d409aef354c17f4d7580420342303c6071a8220846ab4d738b3e32c43d28d7183b608e26b7cfc30add32c63358d34992b02240138d0c8fcf34d42cf8cb10cc61f9c6658c950142032c0e04c959a6a167c1868d710bc2192464a82fe996334d42cf830d196232ac33587e7199635bc0538c950f4a181c6a081ed0ab217ac0be8d0c9ae3167c6658d6f010e029c6a08d5691fb23f426f88ea9963167c3f3859f1996021c05380a1196235c46ab4cb1819a32c424484389ae315042a94d6f861a17a42f684970ab2057c7e947e7805e006c29f87e69adb17ec19b8d45190211ac28980c71a9935ae231846519a1359e23185189acb0c346868189003206cc0584d63861a35440ce83009ac30c04181808b1aa53576044808b0605356e05f80c70381355e1868d530062057c6864d5385620acc0184d4b8606022c6a54d518312038c0e04ccb999610fa6a7c28f06a135360d28d309a970cdc7ef4d4982c60c3469a864f1fbd162e17f858b0bdd351633183370cb5350e1bf840e9a8317cc31082b10a8217ba69fc7790c791f6619982ab0fb134f60f282b499cf154c673855a9a7715c42b68d3988d23f0a698c1ab1fbd34b64a58d311a7213747e58d2d17bd34e66988d3789ba2f8a655c59f195534d62f9859f15b534c66988bec9a6732e419087789a633f2c6968be89a5f2f6c2708baa8dbb1b743b64d2da276329a68fc5ff05560c3468f4d2b8b5215f42e4863c97e72fcc61c4d299ee2131438483509a4f0aac19f830097e713945f94d2583ca31fa4b3c4eb178d25664b384e509d225624b3cbeb09da259a4a5cc771296167c39c4d1f86020bfc0ad815f12321f6268dcd1b17c3139426e8be09a37307c5f5473b9fe61cea671c37f0825334632f8ce299130c24644866319a1345e68b8d1989c213745e44d179842139c5df4d138c0a151c2f74d0f9a1e308427189689a1f137427489609a1317a42ef8d089a1b08e47e44d0983f615d2683c5eb05fd340e5f284e1176933f62f88621055617fc2f74c95992a08e267dc5e10ae133e654084dd150533de4db84dd137133d667a84dd09c6254a67acbdb09d22542679c2ab060d33c6190867492bf13b44af4bbd89be13ac5de4c958a82325260fc4df09ca307a4afc4df09ca257a677c1fd0ae12b6e3108ada9783137c2758bc09777137c27584e51775308e26f84e5184533b607180ac99a30cdc6684ceb85561e9419985ff05c2246416b434182ca0d0426a85df0cb524be272892e85eb156c2aa83a705e933a63bc8cb88e730c3466c83ff02c631dc26a85e90bda3f4c1808559074e08e439c80211531339e2f58fd289a313442f74ce5822a221a39cc0a10e71338e2fd865698ff0a9415a4c77861a31da55fc38b157d31ce3168c749297252c63f8c73061a058c39c4ce18bae18d266fc30905560ccc180494b805608e24a4c94b19be2524273895299bf13a42778baa929713ac27284ed1295337602880ae99b7256c2778bb299b312540b384d499af0cfc301865a99ab0e14230840e99a70f7c02683e686630cc43b84cd198d6196a667c30505fe068c0b54ccd8bfa15d2665c3ef08b21102664c30f0f05331e32f8c82998b00ac11f4273829609ca661c02d1983006c0914cbf89ba2cba65ec3a10f2132c60118cb0997717c43328634997317dc190863c996f043c0a581889963)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17f42b84bcb855e0b5a589cbcb1e3a083c7034769a1d60c7c0eb42678ed232e204fc59d0a7a15540f4855300b216541bf809f08ca023418985f30c3a099c5ea86350cd62f6c29e85f30c3a17f458985ef00620404085818909aa067c12a4bdb8b3a14f45d585948f370a4c3bd426786fe11943cd840c813f14f42ce859508ca023404f826717b62eac3028b1305212fc624a84d484cf29ec0da829e813f0c4c1368267013e0a7a5edc3610c3a16741898cbb03be2f6c5f88d8498030c6433a4bf197e2300433a831906422c52600ca7d09d62a2a5f8cb2b09d62cda5eac465011a177c24a8bd500612f6e189859d050a09ac04f861d197607a40f582e503fa3e8c5e5c20d177f085c6f84bab88ca16ea1b0c3130a7a1674119859106c22eac0b18c75060619540d5872297572efc5d58ba8977f2eac2ce83130c3a32ec2484bab86c208cc3cdcc2514f50d8629e859d046616442ca808d0be62efc3cd8bcb0be608cc29e859d0b2a16442328bab06c217840468c8f080a3f1c6a98bd5962616ea3cdcbab0626058c63a83031f8e1e6c3b34bcb8be62ea45dfc59d0c3a2a6a1b0c08d06260c1417f815b02c60344011840d1a6a0d8453d4bab8626027c14a826a967f2f046814a958926103a53bc46707cd287e5b988db095a2e024e3c3e719a63e8a42fc16309b1217629a85090521216626f84eb14ed1fce302856c8fb3141c19547318bee0c84398477997fe137c61847318b520a3c69f46dd8e9218f2321cd910e6116962fe8544867b0cf429c45458cca12e43084539861a325405d81631a1a06d401080d107fe141463d44918922144e26f84a789c22eca248cbe309d62efa23ec47d08ee03421fac545167d0ae630287d8817702ec15c8355987613945fa4335983211d215bc4df1529079e33a82b5062e1b8418184c503c7086c12540bb86aa0ae45f380bb03ce078c2d241e786aa0ae409741e386aa02ec15c830d02c6352c0d9885b0dba177c2f485ed06023f2419a89191afe0ffc63d846708d615d461b412f89be306a05dc35505722d042538c1b01762a741aa82b918720fd461e85a9139a0a3c6058d1f09f617d418b87790c8502ee1aa82b9168227341478c390fe60d5415c8b41139a30e4186828f094e306c26f8a27054a217c42e885902e6302c24885f90a260c5c1a886750e0a1c0c0f181e70dbe3fcc2e782c3056e14e4096812f0175144e32f85131a9a320a253c35505722d044e6828f1872302c5f384a707ea347c61e8317120316a42fa8d3e894f0d5415c8a9d094e302a3f9cc3d0e770c842d48ce8894f0ae451382a5091e17e40b1885f0fe62eac480832b021e12b409684f1056e1cec25345a58cce17c415c85a515511bf633c86fd09fd1fe66118bee8a27197c64187f90a251f9e26f89c68c930b8c36843558572286c1aa86670c9217c415c830d02c61f9c55485e90bda169464a83011f9234340d98335123235d41ff8c7b08d6119c6668a1189ca2fc2385c4e518011b662728a1e86ab28445e586d917b6137414784e5193a2f841aa85f517a90d562d4863b0ee21c2c1aa83170642347c2728cf897cb137427289b697b7139467b47698ed231fa5e5c6491422259a476c4f509ee23b25d5c30d1aa206747ef4a118c921fcc3f3c163061a0cac26c87e71acd1fee2728a168dbb058c18684d906560ffc3f385188c930c343fd86488db3139450846498db2192432f85f115b60ae436e8a1b89ca13745ee4a1189ba2cb236ec30d1ab60ae40b187f30dba136415184310312043c7ef831709ca2cc44a5c353113b1f8c15b475589ca286a36cc75502c61b623fcc65f190211ac641475587ea0c3436e82a31ab63f7c18b84e5113a28444f889dd025a0d4c2fc8fea8dbb0c343fc8d0c84d301ac1344649861a1fec5d4830d02c61fcc324832b09b23434286850f0566103c6608d508c93006401586488c0f154c02c81ec8b1718842c542b98572252c50a86dd0572181c3aa865f1a6a282a506cb67095e23324a5c6dd0eaa139430382b90cbe34d4506483396f212b44694755861a058c4a587e717561d544194bab9296181c186866702c61f9c28c80c908c63f7c26c835d0bbe184a59dc53b18cd288680c871a8dbb0ae4261c4c30db3139426e8a128987285426f8a2085730c3430384c30cce34d415c816312961b746868d6500321b6236ec163061a17b415984d908c6103c00d8649824602c2261c6070c9217ec26186bd09761fcc19586dd09e2148a3f9c163061a1fca261c6070c92197c261475780a60622324c607061a0ae40b1894b18d613c43f385230eae1d5440c85ed05661364231840f00360dfc32480b08eab058c186860718d60aac3aa8cfc85730ae45d448e18b5232e215ccd2d0b3e0ae447083a11a61259e26e84e517c9238626e84e516d1213e48c884d85920bfa419c8190bda20c66b384d890330d2c18047f9803200ac40c42b98c0e0c3415c87f90ff7352c0b18d6c8ff30ae430386d107ea0b8a3f9c5ed0eab1254686801910311b761868d5b02c631ac2f986210bde350419582b30fce0e946a886499522155a1fac33f1a3d0ae630383f50cce34d4320860707ea199c69a864919d62ea44a584f10dba13ac15c89b08dbb2a0c59d82a50dba360215ccbab14f223841528d8103ca045415c876c8c832fbc2758bca87eb) (ReplayFast.packedGroup 6 0x3584714c2ef100538960458e01011a3894714856b0af6150c43d4de7811a021c3bb885307e220a423d843c9a5b021c05f80150116009c71d878f03e2379c696829f04c934b669682131c1538ee01381fd1be6005471d4d5789ae355c4294e3d802a009c0ff8df31c7708240f88de685eb167c17a4c978b3e154a16dc53b05b524de1368c971afd24d671d893709ca24d271dc4e909da2b8a49ccb2f09d224e24b4c95b09ca25a2311c4e909ca2552206c61b0c450ace1ff850509a5059e29e802d04660acc1438095060a11940b3840c9c63022c04680948dbb0c7c36e8ce69c5b133c7d5413581ee04d24e6c1e5139938ae38c873c9c4f058c66f485790ae17e270dc2330f49386628e84869c231c643874e07888e380e7ca85f898ff10cc115492781b217e420e81c8920b064c67548f581ba450a476c95b022a249a095c0430255162e47688f5120915d62ce84cb8a86164217ec2fd027e162a16dc9b30ae90b5e1c584cb07dd069e16b82db034e31fc09d4df9845e0c126fbc5ad0ad50b4616881fc9bd716842aa4de981d206f259dc65f19022cec66849af88d626ba6ecc40718f5265e0d289969b9317cc38084370b4227aa6dec05d00be018c6e44dbb99d20dfc0054db7864a0aa417844d18c4213447e44db18b3e156a6d6c5b50b6e11ac32d43c788b60f1a6cfcf7306321a126cecd9d0426082478e4d9d9e12083477f4d818cc6360432d4d9b81e214d26ccc1e514610b3e3e580d083ab080c0ff82cf03a9365e01980969b2b03ec0994d9381f605526c5c1a305f601ba6bdc4c91c35355e71384c91c490f061e583c09aa30dec22683b49a8711646a142f385520bca0d4c1a9215901860768060980b16842a94a458626167465d49b383a607f244bc19b1aa1220607481c090b711841c283c890831094126482f871a136426a855706fe35ea066c59901991f7e20384d88f87141c26a471d822a1c723cec9b50f3a266c2a285fd13651e860fd81ec8f3b26c427289ac871b17a426a84d9071a35ea3a0c463081913fe27f8155206e1d023c6c61d0b361e0a3c0c0591a0501b60368b128eeb17dc5228fee8d4f066404480f12091053e0cc8168813b0dec2268063010a063435391070166420c84483f7112e053c04e472582aa355c8a746ab832a1284675468b88a607d22fcc44d06f60eea291c1050e4912be01a86aa86b30d8c1ac863482570ddc24c8390819b14f42c8402390821dfc01186bd10b61f7c09580cd025a1a2a095c4af0f2d033601187df057a019c1748ec280471f7c3bf885b097a04ac3c0812d0cbe1e8429184f10cb60c5c42d84f30bf20a9416186e91fe61bc427282bd0eea20bc3c687a10cbe148c27886570cb6032c060879d00461f0c6a281c080470c5c33980cd0196008c1768d8d068a052c188818909ae1e0c2188583081d1f7e3ef84f11b151f7e3bf885b185629343ef47d78a860a1a3bfc85b180a216c3bf87d30fae13dc291477f9102216c3bf85229b17148c6c54d8f82c60c341804c898bbe32242694d8d854e0bca3bfc4f70efd1e863d08d8b9072139442d488190b6220406680cb0a3221246c58839003e004c3cb8123097a04547544881910213dc42448658de20bc2430ce6500ce01941078db090b7216c4324279861609e242dc86110b62f5629d806b00d22f52143c59d050d362e41c84ab10c933d6055814c92bf257c67a4c8f8b46323a54bc59b152d352e2d08d4a9b13187c30e8d8d20563f2c005412980be04a2462c0e711892cee2fe8b3a808301041bb849907290d5e1ab90ec852b0a540684d87809201da6c1c11721d9360619d80d0913b22746734d759d2e38640a18ec29ae708fc1364d71809a3f026b6c31f1a7d35a6043808d087d359e044808d09b1359618680890116031c3918d709ac70c7c4f24d57a06e1a222b2c5650bdd229e18f88a696b7358c27284eb16b5353630285708827104c0054d4b8a8207a42aa4103820606220edc1db047d35260cc8fe895672acc5a9415f8062057c6b04d41833a20624e1c221049519b634f89c30cd9334e0f28cd29a6302240458fc88c830c7c669421184221902681c08d1a05265e0d58300932b265427289969a5b02fc14b4bf182c22fc2695c51909ad319e29e855518ce347e02c85529387405c4e182450d251d0e01f8742847b073411e46078bd6073c303423b805608ea681c37f006133ae07b813299d335a4005409f8a7a027a15ac67f056930562f484d89823304460a4c6b98d62762559cb1506322aca673c31f06a5334e6a787e321d5333624a8161199a35ec26c4ccd89a6135420781611f7533060ae84d48f931f2470c4c9d84421da264ac5df1a75308e3028c3b0bdd2ed66118bb499070c7c51f4c07806a453a102c2051bc6301c77f496783ca43aa3fcc9670ff131fe16d8c75821217ba635cc5104422c52633c53d0b2a44242aa4c3b855a319a102c2051875027e04f859098cf0abc018448388ba120a62fcc5f1e4a085c6fc4c5f841a083c7084bb595820c9452f4a0d82c21362108c4e509ce2ed2102c211040a37c247bc0ab087923be18f82f091830c6446048ed91da23dc27d88ee91ff317c50648f591fe13cc47a4c3b9e3a301c7034c3980ae048a611c321063e293a3b7c6eb0edd306e08081030bdd302e171861297b7031406781c097ab)) (q (ReplayFast.packedGroup 6 0x85c03685ff044602fc00a808b004e02243168613043e0b3c14b81ed05963b7c78282c905de3c2a167c0c7017e0b3a10fc633018e02fc10f82cf862606ea10fc215042e017405f808d010e01f400a808b004e022414b81ed05963b7c7868e451e0a3c3c0ff82cd059211341bd80d500661d8c7568cf31e1620040c680fb0f6a09ec10f867080db01b411182e2859702fc00a8027052e0b2a036c01d018e032405f82cf044602fc03642238f1e123400e80c7019202fc3c782cf002a022c01380890caa0cdc1a685e114b20d6c11182cb83da090e1078217042a3bf2111c087002a022c0138265044607c20fcc0c9018e007405f808b0112024c39b81f9036e0c4412188030176086418282cf059621ca121c73703f206dc4338027048607fc43688231956139c414424383f2090c4398605161e21b2121c2ed091907e604881f9003a031c06480bf048507e64058737012621ec048821700ba02fc046808700fa022c04481f919e6200c16882970f8208847a38f451c9a3d0c226837b01aa0c7418d907285a302fc14f8313075507e639b809310f6024410b820f018e021c045802701121c8c094880305a20c4c525826504d61df42d081f88757021c045826b05a7168443642d1817e022c14b87c104423c5c1648f4084870b3c172806d853e01b209bc5f301af168454d409d8eee1cba049ce3110d9024604e80d70126024443985ff026e151440f4137826e1e3c12182258b3e0892121c0c9017e121c4048863104e0a4c2398e0e844b29041d08d6884330aac69840d7813a035c049413d81160224155830481af02fc14f878f10e502760498091017e022429d84cd1a9a07dc04e828505360a7c2d0878f19be15cc3ea880303be086436690ea813b04dc71880c90b72035c00a802703da15cc04e859f0f7213ac3ce40d78c3617cc06380bf010e022c2d0826b062620da049c0910756024c51e80930116022406b848d1a5a0c141ad85e114b221ca06bca4b012704dc048809305a2088c06b83370279088e043808b0b420b4a09ec015004e07b404e86490f81035e06b8093018e022c044834b069a1784439835d14b1035e0498091004e07f4063808b01122c3c165860106990276043808b1aae02746d282431b51027612282471bc1024e0488e31011a021c03e808b01120ff409b85bd0ee61fbc43d880b10e604f452888030af60c646ea8dff1b5638847048dc50446088411280d7089a0dec0c680fb013a19e433883f1208e024c0aa413d9c62022c0448303027a18cc28d472f89c6214a2dec09107fa16f440480270a7617f467745bd8122009c2de85fb0e5e14ec677472f990238c406485b68b7b024409b8e310e5e03242de88790fd221c42d483211c451cbe71880c90b72329a2bdc08b011238047208dd68a373ffc2b943fd8caa12321d5c0bf003a031c06482cf1c6214ec2b785710c0216e2169c30b04d50b46063848d06890b2e2f08c58827b022c044830715ae33ea048c091026f02fc00a8fa28253022c044833f19e5024643480c701160224165812901221784302834c81230eac1fe813702520b2c63880c7011a022c044813d0ad617ac2a1834d057a21ac0488e2f094a210a048c08700fa0224168857b1b5e38cc0488dda85a3022c0448df71ba104f6165813d0252009c16882d2827b032409e43ab859604a4046808909b2177c2f485ed0ad615c4169ce430192023404587650c56184c4364137859631c406480c7011a021c0148015011204dc1698da31b960ff4260851909b2177c2f4856b0756371c1d787a921ad0eae1bd844d083e0eaa1fec2cb1c8d0b4e09482cb0192031c04680250112050428d82d3182a353209bc13702520b2c06480c7004a050430282d3027904de638808d011236fc6e78dcb0992114c1bd813707570fdc3939071076904de6e7808d1b9602246df84c9010e368c20e8dcd026e20944294137811a372c0438da3019202fc0148015082e107c6e383ab0b4a121a094c2cb10da1ef42fe80c90f9604f2048c18d01f60dec22684a5099204dc39783fd0e361c7c81b8d911f7a24c40aa83f70266088c1128091012604a23dec089011633cc3c787bd10de1ff418f88068f7b005401381f11bca02fc109829f1c11195604580890f790b2e165865510d934b6045808906160c0a32ac08b01121b4432a82e1091a1ef618483028cab1b4469680bf002a022c013808903e20a7c1718cf30f7a377c1098dfa859734b416586d110f602340458dfd1c2e19542bd8e1c8cab0b2c0468e170112374c3688655104a35ec42942cb98e221b416582e1066e1232165c08b1b4e37d40448dd105c60af416482cb0ade370432a8df781f604dc7024df58cbe34b405f8015004e37d42b78655053e0b8c66b81f10f7b021c045826510d61ef411087fc9beb009c8254da7804e412c04680bf1bea083488b8e0c9aaf369c6ef82491bf534b630085431bed31c671e8d2d1c2a02246eb808b1c0231c405f8d571c521804712864b0caa387c71d82ef0c66200c55482a110160a743e0828f1c1538a66ab8e291ace391e06480c70a3539061778e1e9c53031c04580890bbe17a42f68e250ae238a432a8e409c5302246eb808b1c02387c1838e289c87031c04580891c830b241a64d578112375c0468d569c7702246eb808b1c02007401480151c3e) (ReplayFast.packedGroup 6 0x18dc608402980522272460c6651925210e330884284470f7411140ff82f603fa423c599108d16e630e861b0bb6178c2da857108d311a42dc40e781ce31fa0afc30d02bd22d61878d72916717f42b648a9802e3332453c4931929227600a8d648683143c1a0489396ee2e3427b8b8486db0db4675422b81c608aa415c0e31055223e02a8fb8910b06346ca4883848a365a3e8c4590fa121e62ef8c528873167c23d83a1087121ce18c88728e7f02ec2d18ada8a3717f428d8b0e87d30fa439f83e68eab21e43aa8a2a83bb07ec0ee4879946e28cc2d28a0490e70aa452a48718bea0c7c87787490c7d21be2d182a090db117c4df486b8b523132201c59f08060e7c21f486984de0994185823e906723fc4198b6a82db14bc0b6486781de0702431c5f10cce2aa2373c6e70581214e2cd8ada8f5713a448a4373866e0dcc6a247378b321cda2e7c2a90b9d14de29b85c90f561642425c79f0bd21f7a182c0630609210e30085090b66195a41dc3a11b610dce3318373135e1962417c7f51da1072606c8033039242aa416c3871f8520a6015802f1a5e0bd41d648278cd22aa2411c6010cb5202e1a2865a81731c6c34483bb0172453a404c319064a2c92257c0f9095d1bd602a8051031115fe185823302ce0d84667416b8afe1bd417840ff81fe06640b547b18b361ec21bac5d10bb60dd233ec02f046d152e2a5879e860b0c1422a867c82af0bec0ab480780963f021abc11106ad200e40189510222284a401c113022a247a400c08d08c6264a258c83d096230323fec47b088112c641e84b117b11fbe0cc8de88fd3240c47584ab11e51f766ba87dd1cd205246e147dd828e05146dc47d58bfe1f2e0d082d8890b168c242448d80d212323e0c5a10ab11ef62d380cc8f73315c417474581f61d123dac2211b6d1ebe1908d4e8f5329e42758a828f4f167411985948f3f101c42a46c792d213b42748bec87ef308469b8bec86b7168c47b4247848e0d6c1908325116902ce02488e8800b112406c841d09920554363904701661a5c1fb800501311e760298d028f3310043b9c59b02e1145e2938722891b072c24644cd8ee6145c26647738ee638da3bec9b31ffe09b23b9cf991c711d960268fa281d71194075464d888e193239bc53d0ab11cbe07990d48e47118c71646cd90a209643318aa48ca30bb449845698ca217ba11cc23f15fa08e22b0c5610ad217ba2b2cfbf0bf1157e2af8564860f2bf448c83068cf30ab46848d128ce3034414f846b149916f6225828320e907660ec823e8b2f0f4435c457b849e0a6a28bc0e91c7222bc71a82131f2e38da27ec10718e9133610b8da081d7019407580d0891b0cb449242d788c60b5a03dc3cf00f510862148d4287fb13f46c643f19a9e1f8c69e43ab96122d2a1adc24711822322123c24711650d365da8ab2863b34446858423190d0b2e18582ca86370c6c18e8915022a243a18ec111022625da18dc893110a045c447430586ee21d2169c46907910b3e00683ba84130b3c10782091bc50b3e77f82151be10b2e18281a305fd091e45388a88487145c03680d08123024460b41f9821605a2048c091041a36d20bbc1f9048605dc0fc82431bc1088e0768d86843f0c8464141f9842608541048dee82ef08346ee413d854e1c72094c0eb00f5047e1478d9e803b00a4012849680070074001882c80db0324063808d011234aa00ec06d019200a400e83c88123083c10b8e7c803b007401480150112047c3c78a5d012212341ae8d60823f000c6ad409d848e091473a400380da032401480031f8616941e44093861234c2001c003036e1ebc04987c1013a1ddc16587a6813b087c04987c1013a21ec001830f011619a403683b10192021c00a8027110616e42d48d8905a609b40df8634813b16743b1409381160b3c00187a51006027408f809310f5047e44181b70f5e03240438025002a022c0448577044216a42dc8ee91ca205d408f8e88813b06dc04e87ae80070b3c10f806d0192031c05f808701160224405800310f607e409488830b720d2439185a9027a1ebc3e0829d051e395c0bb8eec825301b410f82cf000621ec40580bf011a022c094880304460c6c3bb88530596138441442cb80da023404385a3029a10f41e5882284471ddc42982cf0252200c036821f000621ec165822310450b2e40580bf011602243e0829d051e08842638ee683f301b410f82cf0006202c045808919e6200c16581f886371f0414e828f04423d1a168c5a31f0107e643d80c9011a021c0458089110616e42d4831f1eda39743ee8ef30f82131c21088531052135c2d1852b0879000e40580c7017e0234043808b011215dc3b181f90c6616742cd85670b5a08643e0829d1052000c441834910060a3c18f84211ca50b3e049821f018e00944258141059e0b4452388528447379c1f8822285a3032401387771ace16e42ef85e903fa15b2167c7ef10f60324063880b0596220c2dc834b0b520c84767812d0f310b2e3bb885309be20ea111c5a31051087e03680c900520f220fcc08d0116165a048c309091901f6153889c80db024405f81f90446087c036829f0f3d01b60368223017e0a5c10a821700ba0234043807d002a022c013808903da0b2c7848f0f1dbe3c347228f05059a0b24226837b01aa3ab478583b5031a09ec33e421f842a))) (q (q (ReplayFast.packedGroup 6 0x13845aa43378b5e034210fc21f14a6087c4048ab4843f248418c821f14e50bf619b83090c06293436b82fd0f49235611087548cb336b432c43738c020dca1abc29306ad19de32e819d0ced223e06280cf037521860f28a0090bb35240c44519880e1462429c4dd171509b6189826c9093044c6724839815a10ea065c5070195004e0098a58875b004c1d6482f802620ba249c01309250dce00983729053004c44748218026214a400c01310012076009882887eb004c1fa479d80261e723c0c0130f011cbe009872e8ce3004c338481b802626fa409c01318450afe00982be8487004c121480f802635da14ac01305291fce00989ae82bf004c0af47db8026340a3d9c0130f6511f6009847c8f8b004c61d47bd8026354a3d6c0131ac10bd600982f4874b004c1d2479580262a623c2c0131389095600982548523004c148476780261d9a068c01301a111fe009847e8063004c018413d827a2db2089c1170226226a09ec13d0f091bf628383888bcb004c330885c8a73137c2758b58827b04f427ec4ed128104f6330813d09d62d7426f8b870a0e0d043ec8dd90bda179429c433b8a0e1f0c54a84d6852f13b414b413d96da2e6409e84fd0f0a1ddc19d413d8f0a2e6427e86fd159a17ec2838c2f062e186c32f85f1163e2354276894105a2269414783510e0a04f4500406f80de135a3c9c5a31f8d1a9e00980ab0f2233d435381888f1b13b44a2478786a2086c1428a7a8f0b13945c746fd96da13ac5ae433b802617ec2838cc703720cec6c08d6b142606dc03746f98dd22952339c3110f1916262d18cc889fb13f45b645198b36247a136c5a3015609b227ec4df170d0e0626f8ac8852f13ac49e4071861601c2131c2331a0e1e9a11fc23f05f61f7a11fc59b080e1e7c2c9854304c5081e1c48dd90bd207b20f8c46b0a3107b6203879f1b16135a0a6c5070bd217742698589020500f6009803c826f004c28387771566040a08ec4a50df9040e283891281af086c3de40cb99123512060c5ad154901ae2ce863480d308bc055806907020e2c0a6406980260c340af803105f6040a033c01318ee0cac117849280cb06640bd81ba804700ac1178d48804307ec3f9401f89fa04ea009c0c10026008c3c385a50f29004e033802100d2019400f80130246032c0bb406781ae01ac06082e100d2019c00f801310361e1c40787c510261f6c0918115025a218206bc0d7023a0a5c011411d818201ac33386150bfa1e5206bc0c110362072010c06b0182199c01040cb80d6019c032836b0fb900860098021019607b2060c02300d603040db87ac819701ac1878673002600840df8784818307c417486f9026e1e4c37c81f100d6035c009801f02e6047455880c106d62082060c01300d6007c0b9811d0ce603040348065019602bc2d18a9b18aa081c65440cb80d6007c0b980cb00d2019441c859d047e05a43d2825302ed08fe035802119be08fc1b58264907301ac187867300d2019c54d826f0bb2174487c413780d619cc09b41f19072035e37c8021002606fc035867301ae07c241cc06500d2082237cc06900ca030414d86f902ed208603480651ce236cc1058e74852f01ac009806700ca1f7400f81b7023901ae010801300d601a403280c1052e07b40bb406b80d620841758673019603040e0877f03752086034806501820a7c58581768f770c343dd47d395ae3b323cbc3130156168c137477f8626168465d40b5816a453a035c77f0f2e1dfc035806700ca007c009882102461f7461585270fa6212408a8e691d22129474c48218efe20e240ec77f1041206e25c80228eff1dfc40d8bd510391dfe35086d10efd2ed625c86bc96d71ec42f483888eaf2b5c76541ab80ae1d5a038c6210b3a08cc23683030bb217ac15581ab0c6a01c4143437386120cdc6ae83728bcf17ac2f085e70bda2b7c2b84b638b5a2cea592c6b907d92c261d08c9695e335e430885dd0aad15062a081cb0aa927364e68a26875b022464643a9875a0ea42cf85728fd313ac5b14393884600fc1bb864d1c220e4a22ac4550771026e222841d08ea306404d44b189621fa256dc4a309423d5a56bcad7094a12847b34ad79ed2128c7b74ab780c61154839482f8c3e17bc249c495092600c23fac7f5105e38fc2118ed48ffb168c3fe4ab38cc230bc429853494f31e9c232828687070c2c119838294b3022c7d642d581020b52528c20b1b710be6250888483f3068c17c81f89497030c0678488948f13d42798b82948b0cdc520c30905fd28de89282de946713bc275893e945701341d7494f99b613b4275894e813b02742664a138a0a135a502c86b189d264e24f84a11d8d25a62f085eb0ad9257626f896092a31194578493b8c06141c6174939880e1dca373c14b21ed0d4e373835292630c647f649258742211a490c21f15a5247e2d68170913f067440548039006239c08b889e91db247c47681130222287248fc8eb111a045c45242f386320bca48cc95d09d22fba48ac4e51241243e49c84ed09ca24ea13fc061088109ee13f827b1e31240e55b84d290db0c947f7485381e221b239fc8530e7d222e0cf888a915300ac45448a78bd2229a3c5c44d0f1523fe22381f481d7023407548f78336426a336d0350cd923a630e8a449147035445146ab828a1aaa345c49f0d1523260348d7e913b) (ReplayFast.packedGroup 6 0x28b42728a1c945f2cdc2728b46927324e43aa47ab89ca1eaa39cc73914f11b6636c8a2e954b2cd42728b4492df16a43aa46a78c3a1a9a3fec0ed088101ae30e806a815302a41d187fc8567359c15980d090ab029c6484231846209b23ccc3370f31163e2cd843d0b1e2154050801283e325bc0f84a79997e2cb20f8c30d0f6617a40f8496f8b361874186896f19c21eca4b7c16315fd25ae400896a8a1b14342d98aa490ff330c61c8cca90bf431c397913b06b521162ed8c98901f21144b7823500611ece203885e83e3101c3d88dd902ca07c2360c02f1935195e32b815e8d5f32e457086ae8caf08d440742638b5a1b02103c4070f4e098c2f4820684f308cc13c8a7910fe1eca17fc23305fd142633083430c062ca432b850901a12c2e2d385748d4f150c4094547843623ba17ec3130d4d07762a381dc847f0bf466f4069811601a2103c23f040d115e22b8b0a96930a3412649bf86222b2a303c3130c0d222615589bf0601026e06c809a9007200c44441dd855a07724d6c5f30aaa178c31a49799796449407e431b851a0c6a2b4c97913590e2630e84070f621e7c1188031092613641c4810b0ad1213651c884c86db06541b64237846e03325a0c61b001e0f8c09e42bf857e20ba13fc6b704fd2ce62d680cc84ff18cc193827e96630c9c093826a965f01347d24b2785262c9a058c6f501612ca62d880d0935b26e427389ac8dff014437f41d98c360762593c28d13312bfe20387df09ae17a432587b094ef17a42c74a4788fa10f24b9cbff09da25ca1f4ca7707d125ae23286569233180c16c91250cb5143e2878cc08fcb0274739432d865a1f9233eca47060100f601e867d00611bf64b5891884bb0d0c2838a9d04ba01ba179c2f315e63dca0f6c507029a1bf40f68a888d8318043604abd89ca2bfa55ccabd09ca2ae2571c4eb15c52c3e2cd840c94ab295460e84df17d12c2e07d84fe95e7086c0a5884a95c313c42d38b6a8d83150c4b786c10ad90bfe17f834b05fe068c7e44adf977213ac5ec4ad7921216a44864247868e091a558cbff15622baa564cbfd0b522fe22a4c5490cfb19f45644ad58b52300a4aec95d17c6138c4ad46158cca18521f9c61d07e52b2e30f8634848f091c288858b1edd2b262028854906320c426a476b8c3e189430e800b1b761daa55ac4050129291e0d080fc91273cc40a38eb28ed711043b54387870e3eec41644f589ea224c5238b94931f00d401984cc8eb71d6c4c78cd09567168c41b4ab1844227024aec4ed12b904de30181369427058c509829082d30d0c3018aa10a0e040c0378465081e0cec016816895430cfc49d4a9d8c06040a534c13d14111e063cb8a7b0f220d6c0e6808b00b20dfc3c0815f1989286e23d8cbc90b321645344825904a13ac2728bc692d325a459384e7165d25a627284eb165104be4b48a1b025d26c618c90f492f3139427589b092ef25dc272897893d3139c56a47fb8ff6289a4f3c9e709ca27a2056c0ad08752a6e2838cac94b7086c6db4a5794b6139452b4a99984a1e5a544c5df185d21263c887db06b520965d884e717d5044e089884912351fae3bb87ea80cf209403348838c3e0fca40ec0d511051786013881c85eb14fc17a41f98bc207e2010c5470041098e1858262911703c444548a9805a22a250ac13d17350d0e33083428a7f14fc50a47d585c21f52542c665181513fe0c884fe839310740e4481d80322072257c149095d00160c880049507038c6e44a298b32319a04fc59d013d203e6ae880e83f317b40fc87c28e171c2c6224a1997ee139461e4a0b950a139454e49658fce259460f8221138925964b28221132f2b8426e8ae2856f33e427282b692d3286c5f3496597c22faa44fc6610a0e227c617476f8ede1d624abca2909ca28623f5c84305211bfe12d87ea872b180409b401180221bfc1ca44e989d21394276896489d32fa4274895692c717b42f08adf12d105960b2896309ae17b44cb496382ca13622f3c5d90bcd25565de8bad09c22f724a0cb4109ca2cc2351c9410d4519b64b1866d1785108666a842107c91a8e3518954929b282c6be47a9929a1ea253acaa109ca2a224a6c4e709ca29d2497cb4909ca2ce2496c92f150613a4496494189da13ac4a640ad803602b2311c62312822f9a481c5dd120526864cd84e1134107e628381f9185d2196432876c952b17cc2cf840c950313b448d4a7382421332534ca8109c229d24b5c4ed09ca25aa497c4ed125d0fd61fa856c920717a428389030205296618987a28fcf2f943f38cf6942b0e7c64b491d8a762c3c1be8d3a922b245448e84e91429196630186588ab7167c2ad4a338cd23dfa21cca33178a13ac5f443df874211ec21c88471f960f7a303c61f0f45142e2f5850a8ab7000c2ad839f05e9142e30385548687180c1a1850b0cb5295626e84e517bd28ce27284e7175d1a8e2778bac8cdb13ac5f345618d4619b21dec3bd092e15824e2c4df09ca2bca48ac4ed12290cc6198863c8fc743ac3f190ee937f068416f49af862e1eea4b1c4e709ca2eb24a0c62309da258a49eca6909ca299214bc29714662d52495cb9109ce2d82133c1df04cd1dd649584ed14c913d644984f509f62de2096c12d09f61dd2499cacb09ce2b0a490c4df16e513f627e8b6c923f2dd4276894692272b1427689329013)) (q (ReplayFast.packedGroup 6 0x2c341598b4d02ca21ac44e8330822f0acc5a68a350a3e045c55583190b0a0cda08bc337022e0c5c28f8a3505662d342c2c3e90afb15f408790ed0db63fcc84e87050f0e1d422bec0ab06261b9c0c44117822e15f4627451f988e0fa41598b4d13aa0a3c08b8c4f0a3e0c5c18c8aab0afb2fec27284df188224ec616451f946a0acc5a683510e0a1bc43a8821b044231345fd853d0f3e2a5a08bca3505662d3428f82850afa1da410d8b43179e045c53d85848afb147c1598b4d022e15f42c2c28f13a915f628f81df050a1e5c1f4451f85662d3418f83510fc61c1437887511b1a052c10d81df022e0fa413689d50442313442583bc822f0acc5a68a35022e01f227bc31f0156339c3828ff30de243b465b8d8c877b0ef4616446d9a4a079437084c516910fa65fd84eb179d0dbe1b78c4085672fec159866909ca3102159cbfb066e0c441de8c2d0c3e13ac1598bce877b137c5fd436f89ca2fea19bc97109da2fea199c31f16b10ae669a8c4685670b1c623426b8ec60cda11acca1141105c63e98756814707b428385a30cc2175c31885d109aa196c0d182b301463214077826a82b7133c3a040ff8972230423d83e8813b02743f2408381061bba049c0bb01261f5407f85f3188d03fe18487a5046a024c0ff861d01fe056c1b7863482b7024c3ea8599188d03fe1998309055619f2049c0ff0cd21f5427b8d0f19be0aac236862b02e2024c0ad81b3066d03fe23684f70a8618143d282ab1c36337c3ea861d033228a45cc80ff0bde2aa4086858505720ef42b540ff8faa386c2368a29050e07bc66f819909ee0aac049862f02e20cdc07f8ca5036623b2236c4f70f4a0aac0498e1b19be0c243ea861d0b0e147c2be86350332034407f879908da06dc5d4457d99be0aac30e85430c0a18a42f7810d157e13dc24b451f89ee06cc0dc895e88db17cc0f7846c89ef181427b8e270bae0ccc18487d50f960dbc1f9894e89ef181415585431c4e386c3ea861d117a17bc0f7812108db23b4165cca5050f36644e94279803609e401785e30bb6186c30e81fd0b721ad42b68c0884f3186c3108abb00ee031407690010ed5075e0eb90ec840f14f464785f30616081c11982870f4e2ad43de8bab08da09e416582ff0d7e1a9a212c4f70041106e2fe8612876314ec2fe83a99ffe34ea1a9ca9318da146a194c28912cd0b060ef8c56804300845be41f785562134444402196f600840fb41fb851a259a010c3290c360084302853b0be6205c29f8c97074e34ec4098b6703f6124c160432993fa0084302853b0be6205c5c18329133e16846f58d4b0aa6077c0f5835316ae1f145b3882f05810d4e010841717021e3c58d83530a6e2b1a1a9c6050be6188415586ce8653008412081f7049b181429d853f192e0e9c69d87a10751008601085a7102a20445338353133e0a344fe81e51a4a1b8436d84c50d023ddc12683b1170617dc31e863b0b8e0ca40cb8449084a147c06c8f9287630d4c4cf8b8107622c6c4fe81e514ce349437084c51962086c2fe86670c220a3429d80210b6616b45bf8967158e29142f38d39045a3fec2ab43b1933e299c4fe8d251fe61c1488043878b8e106c2be43538b4214ec2a98d4b170217f40fe891c804300845c042c189be2dda010c021164a2dea0fbcb5709d62d9a02ac29319e100860108b1b16fe27f45c08b7b0be2297417085fd0a762cec6538a670ada2e0c1d882a503ee26cc2d48d8900aa0c5c1928ac712c6290202ac5f70ede0b02010cb7f13fa0a4c4e18b83170217f45bd853b0ada07dc02a8021158e14dc4b381df1bd6267a02ac9fd14ce0a942fb832106a500865bf89c3170616a41498b8116f6329c1d88d890bfa14ec2b685f1069e008467e82ab105a46247a882c9059a233c41a83071d7e384c0868143042a0e1c74780551e21270e09e8b3b1701259e0f284f9938613e44b34b25964a329a5cac48d0ae52e466b189ee96f307ac0f48030826303dc09849df85c617fc17549dd931e453a4ddc9df09ca27723d9c7b3042e08346f947b39c16083c78f41d583aa157c16285e68e3b018c042844d20e91be638e86f88b9b26ec0f28a168b1f02ec80a4547810e023421e423d817608f229bc2930fc514a62e685470a6d0596186861f0b36101c3d98dd902ca175c2f485290b1d22e64c580948c871cd432188b88187030c1a24735888a106439a470d8e1a22e2167c6b10e32129422982cf0f9d02c613080b095b73d7c56d8ebd093e3ae24c9c19d033e331a3e9c9930fa5053e293814f09a92d661448d2895fb350457e46158bfe1852440c62d0312066444045bb88be16ea5aac603067225e45264b479ea217147b241a78bbe069a2d7cf2b08a63cca066c5af01991cde2d087371ae50bd66a5803103d60bd25a2c61f0b112d0e2758bfa8fd31fa45b94b358be2186c32f82d0965b101c5144aff8bfe19943094ae189da2fd2432c8650c7926e60fd84928f6314f43d849198e720a3c3f347cb85561f2c18047c5873e0e9c3e249178616349a08bcbfb022e25c23d5cbff09ca310a2a6cb3309ca2d0a266c7ab137213b448b409d899a02741248e84855b00ac1568918803f007c2a6813a8fab0aac19987d519bd2a5e26f8c2c94f3068441843a38746029c54b41a78bd217b40d340a18b3607b40508407148d10162028cf4945b) (ReplayFast.packedGroup 6 0xf601e81cd0a95073e0e780a5003e199c2f8810506221f9c30f85d31fcd073e08280a5003e2d1409c812e814b007c2b48ba90c3e04141888bc90cce08a200fc01f039e02920e8c189043609ca038c163046601c20e7c1051792008c1aa41cb863215f20b0caeb09ca2c120aec493141a00c2091c9c109ca274200fc01f014b265411389770ad202940ef8fe70b3e15cc0ed40a5820a15a402a81230c1e43aa034c161092a1f7a02ac1f10175007e113861f0be2041418980a500462cd4036801f02c6160412385ff05562a647e486c118c21bd40348828803f089c08280a5166a01b42d1802306262a643608c61003e00c437a885502ba03c40e0401f820a02940118b3500da2a6402a861f0be207340e881cb039e29ec2a58b51069208944598a0b0bfe007c16f4055820a029459a8a99057a041403682470472008c18981df0d82318402a824f00621bd40a589311281093e082806d057a091c11c81df00aa008c0e68a7b050a25046008a2680ab279c55c8055160d091e011831302c62a6457e86c10dea1ef211cc4e5020a008c189894114322b9427b8a16845f2a342728aa2814b0414189861f014a197c114c7a30cd9029633685a1014a2a4c21c40a5814a1ea43368d4b042201b4117810517e213c411440a58cda041403680a50bd60abc602806d1a9608be1d28b5a814b17c42ff8d4b0b420c4c117816104720afc0528c2504dd08e60f481eb057d08be2ff83130be208bc0f486f5105e14f41c6422f8be217fc11782391a96124c3dc42398626006405281ab0e6d08be189816305560d847e488a9071a08bc15f81eb03561f02118c23115c62b62118c4e513d108a63cd8968844f04145d487e7004604ba112c85f0f2e40bc53d4201938a265a0edc9cf09ca26f2094c0a7074e10fa091c98909ca2632082c1050c45044e2fb83250c7a1db43788db715e6437a082c113125a048c37e85f712be187c4a485f30b3e04a436385890cce13345548935064a041431e876d0de236dc86f87b50436052c4258958820b04a44a4859f0be61b1c3338aa9126a257c30f8783020a162426681230dfa044c49685a70f6225643da86f31fba3492094c129121d057e1478cf08253044c496891502461bf44a4859f02520152091c9150c46257c30f89490be6167c091863502be243c1878309099a24d40fd84e912b216b43d8415f8be6257c30f89490b3e044c49681230c6a0a4c36385fb02be24d418584cd08da023c27484030ae614ec65583a882bf25242cf8113125a3004094c1df0ae613a2091c65f0d8d044e363862312be252411284e90217167c2ff85f10c3e2a4c655853b074e1f142f7882f0a82229a082c311122904064f884e513e5027e08988cd127e04444fd406789da2dba017c4ed16e5002e2f180230b4214fc6f585530742002c485843315761a7c2e286a48017189c00581292065002e30f85e30bb6186c30e800b1f960fbc232856b18121ad2005c5610015008e09c83130b4217cc011861d0a7a0fcc01781011836019c04f86450b21019e01188470be600bc011861d0a7a040460d813900ce057c4ef824f115e00ac18983f3074204142ff85fd04022c4a082c66b0c022e7a080c1010a7a323c7188b79046200c2080c39f080900be0918313015606240cc80231c62019c30e853d191e17cc1f98361027200bc335838910ba24a4015810d0bde180c30082011102219c25e84b105ce1f22033c0231c6217cc18983f30c3a02ac2d0853314fe0a42017c313015606240118e310c3a17cc1f983610a7a04e459a88e9124a0a5454c8105021a058408588070bde182c2ff86090fba20cc123402381560c4c2d085f30202008c017802d0036100c42485330c420ae2011c10101560c4c2d085f3004611dc299903919d1008e05585a1087a0404645854700ce119450d8791035e17cc189840d0272008c0af854f231229ec1138781198a1dfc1a5806905d6204c6048b4682bf04e454c40238156168421e81011916151c03383ff06262de47dd887f04da008c0c44067836a06bc18985a10be608a4565852d17e2019c5bc8936820304e405583130be608945ed82b302be186c2e9812307de076c6458d4b05ea124c0b08bf10a1e06243278867020208e453d41db827208944458bf103b5048e016801b073e048c17e42b9824621720afc13917b60acc29f815e85670d6c07882b882bf089414a813917b6057c1f742958272076e5bc8a9882bf04e45ed828b17e104e60ed82b301560c4c2d08d4b0a7e0bd409c8017116a26b41b1815e83b7023405f80c9036e0ae209cc2b30be61e4c2d081ad115e076c53d87ff06e20dac14a885f0bb6178c35a81390c2611842b58a0483b702ac29f81eb1a960acc2d0824f03b50ae61ad8cf5074212220edc5f3044e076c1ac815e856717cc3c980ab06260fcc71882b3036606b4068840114fe16ec1f642b3995638c430e85a10be614fc3ff81b3035a29ec1358799119235ba103c361040d045e08b833680e301c463b411786de0ae41de8317022e2c341598b4d1b1e1eec2f68aab0fb20c8462742b985662d3408b8b0d0662275414783510e063ddc15c8c4f16862f3c5fd84df185a0594626889d0eb10ae61f48661022e0ae45864331822e2c341868b43179e0cc43308f7b17f61f6454b433196862f3c62783bd022e)))) (q (q (q (ReplayFast.packedGroup 6 0x219c0328173030a149c2988ee30c6a3ccc07d8449000a08747968f1906fe161c12987ad202904960248f29004a3acc35b8df1028639fc02b8129036e0492094c0ed06e200947598d2100d2012479486b71be2050c73f87ed1e4e064c02f8e4901b2348c0de817302f63dfc77180fb02523ccc2248005043a3cb478c858704a6163a094c0d900fe01a46368f2b088e087478c801310023cd47968283221a261207ec7ed01f9011600185e4804b01146f881291e56446c73f8e4903423b8c0ba819b0276009403481c91e5a02dc09cc5bf1e6901160cd813b002e0112094d11b1cfe39240d08ee302ea066c09d80f500923ca409c83cd079e04a479841398ea61ae479980051e5904a60a48df0816f1194197406d9e62224c0a4911b1cfd01267248423071e11bc024806d016e1fb40948c24816f37c402e87ed025e30941b48371048202dc3488f2701ca3484691813904f6094c31a41399e4e036403f87210326063c01e412f80d20a6a094cf270112022c04686551dc63c6421d82ef0fe101b603680499c92011400a804b009239fc0898d9d084600fc072839302523cac38983d50732126479841298846036434a87330e8611d40b981750a3a1fbc77140e58896112479a87f31e6501160348fa28023049c0728eff1e3201140e3801082470c9c724411380d201e2083c29b1e390416083911c8203108c19a874280d303bc03440f3a2363aca034c0691e3903b62e28f1c80d301a42e28f2e80db01b46f840d78b863c72052c6870e323542036c2171e3901a60798f1d01da2efa01ecee303423aca00fc105003e090401e80bb00d2279c00f80a5054a34f40f1806d0b3e029400f8123020a090401e80bb00d22ae414782bd02c2073c36d8ff31eee1c14470835104220c5c66386bd06a60892036c01f020a090401e80bb03b601a601e822900d2007c052831919a501a608080a5007a007c14788d51b3d00f60f1803d00d21464052801f00da04e40ae406d83c600f40348519044901a60528123003e1ce40348201063208e2034c03d03c604141fb85f10cbe1cfa01ec1e3003e0904082803d00aa04bc052810503c6007c120803d00aa1fe42fb81230e720c8469a866b1232249469f8a550b4e2c9201ec1e30b36029400f8241020a035c203806900da08640898a19025200f42ad42198432035e0528123003e1ce43fc8201025e0c642fb82891b3e035c69f4113880e166c19281130b4e2dac2c984f104363fbc6518db6843302940f18123003e2ae410887af0e921aba09cc28f06321a1417940a5814a26ec052810503c6007c12082b700aa04e41198cd306520c7c53a822f0a320862119c0a50246295a10cc0a5150e139454f415d82461532052c15d014a1fe4119823d040204bc00f84c303ca04140f1830d0432048c39c8289048214f429f884718ae016411d880f0cae169c18b824f056908f60918739003e0c7c11cccd3098508ce00f8241020a02ec68d82010466130a114c22904660402052c0a5003e04140f1824100aa01b40b081db02160892052c239014a098c00f828903c60904596823d14321f8c3fd4263803e1c2c18f822799a61d52052c01f051204140f1824100aa007c1108577044e16a418f80a5049f172c69f4239803e08e411481fb020108e600f812303c6090459689408453048c55242278246007c385892f0db20ca4108cb0709ca2bb20e9c1e50c8105761088117020a078c00f824104520154108824f0006048c2f8865f0d7a0a6425d82250466089c2a48b2d080e220c1d181ef02ba09fc2a581d302ed08a652a8211849e078c00f8241020a08441fb85f10cbe1cfc13182010466346a108c24f0006078c091801f0a3208440858a2f045208e2108c211049f000c0f18123003e09040828a2d0be2197c39f829913ce130c080828f049e1d5480a822112ae042c11e81ef1e09093e26181e3003e090459687fa8463180c51b8cc684530ca43d54225820a078c00f824114aa0154112421183c6048c00f8241020a2504097822900aa14640ed832917e50406091810083c72f2400f81e303ca25320f1c01f024625a4120810503c602ec4128231065225320f1c94d003e048c4b48289175204140f187a9048e08c43f18cd304220c5c64085ad0871091e18682ab02c61eec7e4831704362d620f1c01f024625a41448ba9020a349460086750dc208c418b84c5061a058c0f18302847b007c12089cd09ca1732114ca11186d05ae11080a4824705ac516816b129a041418881230c3e1e0c2cf87fb02d7048c30f81050622007c120816b0be608a411c86670f06174c2cc80bb046108e600f8241020a2f2402a816084530414091816b003e09041768229179208cc3d5840700d222e42ad423383f6007a114c1050246187c2f98311003e199c3c185d30b3207ec412416b84520d52052c5a905e205ac37b85c9014908a6082866d0ce62fcc091801f048201540fd81da844f30fc2728bf8844b2b9c2728b00839f041400f824101762ba42728b028273290c2728a48824704e41fb801f0482073c0f78ba9020a0c443398783024602ec11e8965100e1a4a0e7c4c3003e07945d48105062209041fb86730f0602ec4b2901519fd04e65d4859f025d048e33383b2814b1dc43ac401f803e041405281230272073c1aa41db957a2b92091c1cf0245) (ReplayFast.packedGroup 6 0x23c002816d1e562774036872d0d0e105c12086b1006e11cc0728f330f9e3acc88e81a1005601cc0848ee30322054c26a82ed02ba338a072c033000a0364047816d1e5627743478711088e0dfc046852701ca1c8c0c141898d6e061679780331cfe00ec0028f290e861a54356803d0936046a01ec0331cfe03dc07c803c8307130401f8ee282db0f3435c4161885205b20aec951046d00fe0198e7f02ea03e43438689006e422401f8154828b00cc73f8ee302ea37c406a800500d23ca443e84af1e5e3cc422c81438a5e121a01fc0331cfe05d40348191031e3ccc79384630f2a1e1401f4133806639fc01a8005229d04a61bf804d07b21ca2092c4c10a29044e22c810580d20eb2080c0331cfe14740ba80fd0a5e3cc207ec0331cfe03e42298005093e13fc26085151e5203ee3458a210e95000e00180690b7e09a479a40f387aa01e2076cabb1c9103ae47a91210e690396231874115ee105c72480d908e902ce29282608067048401981831c9100fe78c881d1e3900ce84f803f1e5205cc00f817b1dc603cc002818d006614ac2978f331e620be435990371b26130426485151e5900ce6f880331e5d029e0c680050d6200dc39086ed12fa0c8c15e82ed068a3c9a019c18d0066001403688a3082e10743438f2d006e364c2608951027100fe01f80d5213e37c201fc173003e1474034803f1e62029c11180b31e5e3cac2238100814f05cc0028df110fa14bc7974081a15e228a01fc0f30102128c2508f2b1e6605ec233803f071e023c0b9801f1a423b8c0c680fb014e105c04c8691006e055426083fb030a14ac5878fcb0875029e77180fb031a00fc0b9842701321a4401b815509823e442638f2c810300fc0b9800501021c7c34b83b701323cac20b841f1e5a3e44260817b1dc606343a24081800a3ef4442817b1dc501b645180d510ed01966f8800511462c4c104890b1c91017e38c86b107760034099404f8a423f44799404591ea10641bc87cd0d11010600285110b163cca012c45d090d004671584b2801f128c004c857114500160078df100da0024724800f1be2035402e807f000a3cbc034852f002206f405e818b033a066c7998f271d6600941e883d71e5616bc79484a506ee0eec838907504ea09ec78e857b0411009603480051e5e14bc0088a4b037900460028f2f0a5e0024724800f1be200cc06a806902e60044244848108b6116422f84171e563cb479a809906f61a5483888748023001479783d71e520f447958377000614bc0048e49001e37c406a807f00d2085c78e8209184a1fb4008857b035a3c9c771827b0e5e05ec79a8e7f060a050c0cb8eb300be3cca008c0031e560024724800f1be2035403f80051e5e30943f681ad1e4e1cbc0c78f3505062ada007c0051e5e01840028f2f001e14ac7998f311ff23ca408983d31e561a2c38d867b213e22bc73f80411dfd003e007909f1cfd003e0878f31028a3acc7d3806903361b8c00481a1031100260028f2f1a46003c0c1817d030e39fc0128011082e029c215843508663cb47948379001237c455d8fb307a63cc47958145089a04ac759870f112e1c643c1883d077500260028f2f002210ac7968435082e0094007817d1dc6060c73f80f902e63484691814302923acc79888f700ca017c1ac87ff1e663c9c78e844f099209d406d80088023004402280498dfe0822022cb1300230094007817d1dc602040c18e7f01f2001479780691576011c7fc83dd07a63ca47988f2b0932018c1bb80111e3a121c22f85c11e69009600781831cfe0014797852f1e620524012400f800a3cbc03483271be2003c0de852f1e62224c0a480451cfd003e193800f1be100961938df0801f066c0128eb2800b01a40078005009e06ea002c005064e0122027c04f001e00140348d211a4606c40588df101ca40246768e7f002e050c09d8eb281cb348c6908069000a003c02781b1016219a4130883704be0812058c0e115664342027c005064e01a400781bd0093066c75980051be200960a18024801f003c0028069030639fc0248df102863acc0cd804f0382015c02f8f3300be066c23790ad02762d545f883e309e9017e0cd9125035204245aa805e80cb01a40cd81c10322063c7998f27224a06a419c810900bf29e428840579a42348c02b87ff1625015e029806900ad013e00281831cfe01246f881491e62061c0348d211a4614c431a804f1e52014c02bc2dd086e1fdc102404f800a05f477181831cfe01246f881491e62149c79985310a3a013c79684c90c85013e69180051a42061c31a80491be203740c18e7f02fa3b8c07c8173001e3cac22380630862095c0588f19040a08743f68f2680930c9c002400f800a0c9c0074045809e070a007c005001e00960a88e7e801f37c40a18eb3223a00b400782d30271003e6f881431d66066c85681051a42348c0d3800f027100160028045004a3acc6f881431cfe03b409081ad184901160248f2900d21d92002c0251d6603b40248f291c9211bc03480fd000a3cc444981451be239fc84683cf00ae3c9c1af834b0376011443340579e56128c00180e500be036403f819300ae3ccc3f98f350b7a41c422a40579e560364290813901d63cb420e8e02800b012479480ed004a3acc02f8e4901b201a46908d230d6e37c40a18e7f00ae1fb479381250376)) (q (ReplayFast.packedGroup 6 0x37c40008eb31e5612942518f331e6200cc73f803500223cb47958005001e3cbc06e80a5229d003e79580111e5a00140e2800f098210cc3c58e4901021c9a012c0331cfe37c40008eb301ee00447968f2b089a0014794803f1e66009479781c509821e2c39390711aa100960088f2d089a001406e816e801f149c0348024800300cc73f8eb301ee00447968f2b089a0014034841700023cbc0078f29007e3ccc22e808e80a71c7c88c8fbd0d1e02d4675400f9d66000479784171e5601a40298e49001e37c41ec805f1e66065402b405f8a56120a02bc00f1be21adc79884a3006639fc0088f2d000a1594675400f80223cb4002805f001e3cc2029ceb300023cbc20b80111e5a3cac22680331cfe00146908d2301ce05f4771818d00a63c747fc8df1006a036c02b8f3100bf0f5c0c040578946453c02f868680a7014c24588c48003105c0198e7f01ee00447968f2b06f6018c042800500d2107420c8e491e52014c11589eb105605cc771818d00ae037406f8df11e3a1adc128825b1e623c6477f84a30002071c2804057831a00cc73f80f71e56004479680570d66418c81b871d02aa1324799819f04aa11ac79a827704fa3c741288f1880af06340198e7f01ee00447968f2b089a018c042800519d61f3c2518f331e62067c35b8df1006a453c02b80a70d0d012621a84850da9011e22d87be807703e47714011802201a40238e49007611642158142807700ec794808d000a01a479780491be2017406e88f50d0e00dc01e806d1e5611841c2832f1d66034440083ad031606747998ee313ea3c9c22482d5050609ec1918f350b1a056426083ee80db001401d8f29009237c447a86870e321932024c123008f00cc008803b1cfe011c7718175000e01846f88f290086001403684170289011e01d8f29002200cc73f800503423acc07b85171e66011c0248f2b0b5e00fa024c5970021011e00881a11d66145c79980331cfe03dc01d8f29000a01a479780471e5611841d64047888e00fe3e784a50d7644640fa403b802200cc73f8005007639240b68f2b007e3cbc00380d902ea3b8c35b8df113ba1a1c0d08eb3059e145c799403f802211641eb816080770dfc2178053075e00ec00886d307ae3cbc2328138807701a421789eb1a961e7402980af15ee025c5f84011807e3924008804700760124794842f079e1b12024c07302e6004403b8ee3012e3ccc0198e7f01f200fc7248f31000a1d2c02486a880e700fc7248011008e025c7998f31006639fc0028069015e10ac2178f2f1e52148424c84b7006639fc39e80498d621aac05b403b807e39240088047012e3ccc79880331cfe01a4795849f007602bc20b842b085e3cbc79488ff1c2204aa01dc0971e663cc4795849f0b5e00440198e7f00ee3b8c07c803f1c9200140b980fb1e5210bc0948f2f0a4213fc26089510ade23c2008c0971e6601dc771803f1c923cc41f58069007601cc797845908560124795801102e6386407e4011893e00cc73f800501ce3ca424c8010816f1044759409780d22002047c52b090d01de046806900ee3ccc23181a501a101de01f8e4902fa01dc01f8e4907d6044c79780731e62148427880331cfe03842178f290932254c29a866512b501de0898f2f1e6205cc1f58073006639fc2908449000a01dc75984a109c60db2039cdf101ba00ea01fcf31011a00cc73f8005012e37c406a88a300e63b8c0ba84af007e001c0928f2880e7025c1f580731e66133c0e2808e812f025c1c286c9012e11840198e7f000e05d40828ee280f701a403d40998d863cca04bcf2b1e6200cc73f8005011e04a47948499012e3ccc24f801180221a2a04bc88b0d9623aa047c0331cfe05e400340778a463ec42b18fa680e737c406a803a809310ac35c83d31be2036c0248f1c80773cb4798803b1e5e14846f88005006639fc01a914f0d1a1bec02686b91e56127c25a404d9be23cc479780331cfe001401a914f0d0e1ac43558eb30336000c1f3403b9be201a422c803b090e11640198e7f006a00140348417085639240368175075a3b8a01dcf31006639fc002803b08f610a47948499119900ee6f8806900761f44589820907961bfc7958e4902260404771403b8a3a3cc40198e7f006a00147948499229e1a3437d84b6801b215c8a74007809a2c4c0268099048237c40c2800d00b200cc73f807301f23b8c04480f71d66001c07a8f2f01b200ec002806900da228c20b841d215e3cb41bf87db02b607347998f19089202dc4888f351e4e065c041404d830a003402c8fa4801b01a477f800d04820924083400d9e5e03640198e7f0076025c34a9071030a023c0268073001a01a403b83cf1e56111c1da408f811e02666f880050e5901ce002818500e637c43968241011e01640978f1d048a442478c408f848201a414d820480e70614034807b1e5e023c0c2837f00e6105c51585bf0b8a3cd478e8465081e049c62b40739e5e3cac22380731e6203640198e7f0076001404c86950d3641c43568711023611d425583b8811f01cc79780d9006639fc01d80051e5a107404c86950d5a046c0c28005006639fc01d8f2f1e623cb420e806d1be2036404c869b0e22111403484750956249c03d8f2a80e73cbc0198e7f007600140c48df100e63cb420e806c80e706246f881851e5e03640198e7f0076) (ReplayFast.packedGroup 6 0x45a000c00100ae014c2838661033a017c06280d3036a366c07880e901c6030c66c814100c612e409e406380a6141c28e84c105ce019408185df09a61f0c42d88511b7a00fc476807f1d2a3a1c7458e691d323a4474d844b00c5019602985b70706001a031c271032a047202fc19d00a61ddc283805f103611941a28c7b0375017e0ce85070206177c3e180530eee198402f80d080af014c3bb805723121e1202bc0ef0a0e1984617865d0bbe134c23280568003014c330861f000203bc14e8a59111e015a000c0530a0e198400084d709a606642ef865b1016040c4288163012a223c2db40618f1a2dca000c5070002334408b405f911e058c33b40018eee141c330846518660a442db81ed0a7a160c02b8d9b01d2038c00084b9151d000602982e7000201764768b271d15000613289e1000223b45288e8a80af1ddc28383ad10362a243e140538eee014c0d881b901a1014e330850d019e141c06581b700de35ac08b405199fa0cfc15587e1021208c2027c8a5003e226c2d288a0809b12e400f40498b4a007a00ec8430bf6151436885f10c3614ec59d801d049a01245dd891d1fae0b14196404984763fec24b8fc303aa34ea00ecb3b0b5a14ec42185fb0a8a1b443308611068617c430d8deb0b422a4c116891d05920754663801d0aba0b5c0598a46808f198419f86588033006443440459a3e1552021c221066501061018a3919e500fe4768a72807b14f43d381e903d6059c205803080770aac19e87ba807314ec2a98037845a146a01ac53b0b322ce44c5855480670c4c05581d104d900962d08a930ae6146c02c915a80230c7c480400f851200361908d3e8013147400f4007964e07bc143829905d63c22002c66318c5000e0018217042637b2001ce13042a3c42000c00100063cca000c0051e52000400483cb1e5e001c6f880dd001a0132001c0051e52000400483cb1e5e067c0014005801a3cc40198e7f000e37c401a800100223cb40028d211a4612640228f2f08b6085477f800f0d12228c0328e491626061c46286ff08e2248a007c0331cfe00347988499000a001c6f880111e5a0de401a82151dfe01a433d90190722105c20f8e4919ba05cc0be803b0e95003600480071be200040088f2d000a0f441e68f2f1e52037420c8379007100260078f2f000200347e1801b006639fc0038df1000a01a46908d230012301c45180db1c923c7402488c480130044796802500123ca41bc80331cfe001c6f880350c1900b609e88dc804b003c797800100d2011a007c0111e5a00247948379000e37c400280dd083200e2006c0091e52001c6f8800100223cb4002845b08ce3cbc79988f501d6008434384f30e190026000837d1f86119c7998d39078a004479680051a42348c01e8009034211440d38ee309b6132446840098002119c79983c11e5e3cd42218eb3001a002406b400d832a001c6f880dd1e6a01740198e7f000a3c6404190af180d002600084671e663acc0ca80071be2037479a80cf00ba00447968085006639fc00280090d0e42bc35880370b7a04c479382bd06be1b341a286511dc500260038df101ba04ca003c00100f6002479880071e5e00040088f2d006639fc0028f2900860de420c849907222bbc38a84c10df612dc28e804e8013000403480f2800f01847fc800107a6116c0038eb303361d82003cf311e5200041e980ed00223cb41bc841f006639fc24c8043072e00cc73f870f0d621aac04c4001806639fc002800f0002001c7fc8f2900c23cc424c88e4800f37c40198e7f006a00040068173001e00447968f2b06f6018c04280051a42348c00485f90172392488c901902fa1a3c7718c0701f2036c33781191e3a07844628eff00a2122a000c00d02e6001c7248f2f000200b406e8024805b0044796800f1e5617e488c868f001a05cc0038e49000200cc73f8005180e00962088df0801b003c0008f2b00223cb40198e7f000a0094797802d1f4e37c401a80dd001900b60128f2f001e00040cd8f2b00223cb40348d211a46147401680b11c92036420e8e06805b009479780111e5a3cac226803f1be10096012852f00590096000819b00d206f2007c025001e00b60168000807f004479680331cfe001401a80dd01d6453c794868f0e2211d420b841d04563922016c033033639fc03481bb215a3fc44764025801e00040088f2d006639fc0028069223a068408480bd1dc63ccc26d84c91005003e000819b00223cb40198e7f000a05cc0078df1006a009488e803d034204248568ee3005a149c2978f331e5e064426480dd0e4900b6034803f038100960008f2b1e62127c7998025002e4492012cf310002066c012802d215a185450f402d90663cc2012cf2b1e62127c799800f0002066c6908d23004a00b485681a1034e00fe5aa8831008100b60078f2b1e62127c79980250002066c03481c0804b05cc000819b1a42348c295852d0276001c1f0802d1c922a0c3808437075d003e2d580019e5601a4759800f000212942518f331e6202f40b983271c920184003400180023acc0088f2d1e5617e40198e7f01ee0044796837b089a00140348d210e361c7c6c88fbd07f204d43e78885120a15dc15e8f331dc63c9c044876714c2055c12c82fb0ca60762007ceb31e56004479680331cfe00146f88035001e014c2fc400f804a))) (q (q (ReplayFast.packedGroup 6 0xa03bcb2f115e2bc2001c5990b6a002c281855100062b2431c8bc080e716943338073079211e42b1401b836e1a8c005c667003e002c1ba86108017007c03a800b0b4a230423d81b9138e216c3ae801b073620e2034c1211cda0c6c56d400b80ee01d4034801f00163fc40328451024201e404f8aac80f320fc27685cc80ef01d400f86b900ee158c233828103721d3405640778cce1edc1e34075836e007a034c01f0016167c333869c801707bc3658069100e167c33387b71fe2316c2f886110bb6002c5198365013e0242039c4670e55002e0908a910476318400582d080cb019433387b680cb01cc0108667181e01943084073976e13ac5eb406b98c22a4202ec4b90cca18444ef8f9c80a30c4c0354041917e003c02488ba806f14ec3c780250aae00ac2f081fc805b0b8403a400f91b600b4007878f1155003e15e802d009e199c00788d900ba22440f28d25051a235c37085fd098a092c10d80090b322a4c06680370c2100fe0128572805b230c027802d054a00fc46e832105260fc4448800f11b2167419085f7001a0d4446b85a70e0a150c3eb85910de2296c45b403f801e00fc46c402d801e2364016803f827a2d8c46b403d8c5a0c3466b833f19fa014409f8040805b01cc016804f007e22dc186803c80e700b445585ff009e01cc01f88b70556002446b800f11b2166429e85f10c3a15cc0228a29221213444688cbb09ba234a01fc03f11b901ce2f8800f11b2187409e865f0b3218d2016c00f11b21874016813d0cbe1e8c189803d910e13b4466402d9156013c461800911ba003c46c8789005a077c29b88b7040e00f2016c00f11b216742b988d6801f236c03b8891005a01e445580731186003c32488dc80e7002403c88ab005a01dc448828d11b617c4333804f03ca259c69288b70dc22aa426286810b3e171c42088ca805b16a4039802c80f3002446b8077119a093427588ca80ef236c02ec0770f1e0172039c8db0b4e16a403988dc80bb002446d88d7004a017203bc8d70012230c46d807705c601e446e865f119a13b426f88870c0e234203cc04f11b601740ef85a10a7601146a582930f121f8c45b8cfd0926233426f88d080ef236c2fe86130c2e199425d40739676235a036c001003d01a641d88af00c501962ee8b08801f17dc00740638b4a03fa02ec53b1bd5016e0b281f080a70d1c30e861f04f2104a01ec2ab007a15fa012c3b10a7e00947fd403f9122074c461403596460a3c4d44011801229c40088035007e167c2f98aa9147e1dd4011867312fe07ec537403f806a0b8c20d8a6c806b199449e401194c613ac532400989fa00245c78011036e2c7a008c011171e00d45358a15084a1e6a008c4fd00220c3401a8b990cca17c450a8a6b064200fc1518a0105260fc439d89a500d62e5a01fc011061a280401a8a6b054a28541908011069e04f414983f10e76269417f8b96806b2e6427e8011003e19942f88b6d061a0aac31084df09d62e1c5ae87bb11060b4419e4011959a13f45cc8011172e285400f88e9134a218429b8a00802328540108293002100ae2fe891d0aad0066192816a800b16b430080050069005e55d80791ae21ff2000c03f00d2016c00c80010a0e19840608823072a210c02987770c3e01743e181a301a203bc12a88ed00c601940a78315202a00ac00b82c703e625b404e806c80cb014c00c877700022a6c28386611046210c01f87c3034611f406880e909a601a40fc805b0c3e2a8417b82e7058e32cc2168b4080c701a400c8661007e23b4029805b00c62a8443782e71965018e01f850700ba19840008a9b0eee208c3e181a3108601a400c88ed01a203a407781f900b6187c051855f0121017600c8001072a018c02e84bf0cc200fc2eb886f092a000430080530eee02a444f911d00c90176031806900b6006400086611086014c3bb807306820344077805c80e701a400c8053007e198430f8315058e01be570896c80db13b44e040638032014c175403f8032141c330800110460e5406088430eee0cec0d1806300da1ddc00088430a0e198441180c10676068c06880ef00a601a40b4885100b6006428e825501d223b4173803f1d2636e47438e8b1d2a263c122809a80db000442185070cc2030419d88230c0201a40b480530346202c17b8851120607e402d801909a223b434c8cb280d31fac0004065937221e202dc0010fd6048200cc00110861ddc14881210c3e00043008a9b1086141c33080c10be20e5425c87771326034407788231042095414881f900ca05a4085805b0b4611043af89870031016e03280010eee210c14885070cc203040b4810b1326335c03781f9153603440748255104620842f880530c3e405418a81ef03ba10b45a0805b09250196029864880c711fc25f40018eee141c330800100c606d40bd87c309ae177c4b5829080c70484000c001022d017e372849c8003000409b8a9d0a0e198466b83430eee12e402f814d0b622ca4050829100de160c547813c80bf1ddc00081370a5e2a74283866119ae0d0c12e85b7036a119426b817f02fa19c430f8cbb0a0e2a742db8465068604dc3308cd704ba2fc409d84b912762bfc1648af900be2cd454a81ef02ed017e3ad813d14b2017c2a8817680bf00843d980570fea129462f405796c22b0c4cd81fb13f100060008507198e) (ReplayFast.packedGroup 6 0x3e0088b5106d606b400740118be203bc2f98011050e034414f85f1009e17cc2ea85d10bb218c4314862f06d60d7c6238a3117ea0efc08a85710036054488d82d90ef900462f8804f01de17cc31886290c5e0a7c1b58d0514622fd46308010803b17cc2f8896c802f17cc2f88bcc801f18c431485f10c5e048400740119522045400d400f91da006a004c01f001206dc004802f001e005c008809f21da007401082a70db61b7c016878f0ee900b62fa83251fc9004600f802f001200442f888271226007c01780090cca00442f88173006a26fc1c0803e8013003c010803d007200fc256848f002e04540168011006e017c1c78a93001100fe00f8011005e24fc01a8ac4807b00b401e801d002e00dc29b403d900a00b4017803d1632137c2758b1d162e042c004403d801e005c15382ed003a18dc10f8a5300421be458c4039807200bc27680488073005c016800f022200dc30782ba806f00440ef8573001100b600e8b21005a0c7c5678b6f005e004400f803509da250a016cb2116de005c00f8011005e003c08a8067128600d456783fd03ae052c10d802f0022007c01a8acf09be13ac5c48b5f0afa212c4d382211739009619082a51295007600e8ba116de00b400f401d803a0044017803f005e17f400e813d003e00bc01b8a84803b007c00e802516de2e84016c00109be2e22012c01f005e199420d401d805e0b8400f800f002e199400e881f16422e8430d813d007a2b3c1ab894314b2269c0fd8b9d036a142200ec021001200bc00f800f002e1994008857315261edc0ef838f095200745ba8115091e017a00ec0010039005e017801f0cca00445018017141229a400088430f6e007401c4017804227ec012848f002e276c2fb8637003e0044017823513de2a0401a89e5001e21cc37486830de2173c3b88f730a5232e42bc8754804b005c4ed8637005e007c33280110be2218c03489e5001e0aa409689ff137e2a0200bc9fb004a27bc017801f002217c427584ed13f2246c00b802d1465009614989fb150200bc00f89fb004217d41a78a030c6e17f43e380110be200d44f28b9110e234fc27884fb0b4e27fc30f8cbb17e20c4c4ba80250ae614ec54980450a1612341fa4025940621842758025127227e201ec5fb067e011c03f803d03ed00de0178667002217c401b8003137e247a01bc4df16e900d6310807280570a3c6b640118012167c008805a804b27940218a08802300242cf802500222c5c2758078802318cc31280090c561e8c00884eb133a18cc3128009002213ac27080350b3e18ac3d1859903ca00aa008c0350c6e18cc315862500121e8c017859f0b322d844cd880d051e1cec008805716be01ec20d4035806a00dc31986250012167c31587a30b320a5c02a8001000614e44044055925602ec0fd8932806f00d4004859f0c6618ac31287a3133626842738001134500d63198625001218ac3d189ab03ca00d43198625001218ac3d189ab051e167c5b28599174a13e42778ad3128e00dc2708163000500d63198625001218ac3d189ab0b3e2d942cc801103ca01542778947048e1384001402b804a00bc4ce829700922da45b88289193a33c4562824714c90096012802b0b3e0022015cb5f09d62dba012c035005e00242cf853b004a00ac0fe8d2f1775016e4fc84eb13f501565d28a0915a607ec4d540358f1e00be50387e9001200bc4a2808515a201545d380611646008c01a808900b600845d185f50e7616a403b8a7080ab0c3409e8023152a2e4c02a8852810b023c5d38b73003e137c042408f805e25140308b23063e15f466989a8811324845c5408580022e2a030c07500c1020e35c82da802300444ed40819fe61c144d840499666012458c407b8a76181403d8d4d08d215b203dc53b19fa0aac31085f30c0a0b24183884f021a18cc5ca8a9280f32c6459b801f0b4a2cca034ca09064a279201bc2a5051e079a009c4cb022d00160098960800701e40018005184e16842f9895d062610340118d16800b01e40018005171600dc08b8cab092100de0018006800b01e401b800300f20014613401389da2f8a002c5f3139601a40098afb03f630c400281168027004c049823e80d3272c1468117000a30c44b38afb05d20dca01bca25000700dc32f85fb00060d3c0348c0a809b01340054003806e007c2d284b900062cf201bc037069e0204171807a81032da42728b85027a00745c4403d8a7a00f203fc65f0bf6196c15681ff12f100de09e8b1d006e2e2203dc65f08362e2203cc079171a30a400f83df167d01e661a804d171901ce1868cba80d3007c2ff854480270d0c36b8a4d0f4a06e4009404f803e01a4483804f118e01cc18886690be6167c56588fc809f23f4027806d121900ce0878032809f241c039804f117e01e4034c06911c501e631b802300b622644848ad7051e23cc39d85f5116201de4d78d3e80e7223427688ea809f0c7c02782a707e2226403488e30afa223487a87051fe6360c475406989d623aa032d11f04dd00c601887bd1bf1006e6598cb50c69002e00f81b700160a5c001c5a50d96199c7f8836b06ce006c30885db0f4601dc001807304063fec0bb40038cce1b2c00d8077001606dc1b386110bb61e8c42285990bbe2ed40dc836b06ba3fc403284510b4a271c295817100d20f94210839d09a6)) (q (ReplayFast.packedGroup 6 0x8400a84eb0afa29f200ac015008304540274015810243b2005c037007e0084005807915160c640e589c1051e047c5588015002100fe0108aeb007e002e005801e807f2b045278025069a2c5426f84eb15ba0fc44c8803d050a1e5c0ef82b4807b1cec6998001022e169c02a4021804227b400180331b0900e62cd80510a861dcc2ca85a704362192010c9f7143a278c26f801f09d600845078045147600fc4bd85f7005500de00f8513004100c601b8039007600c402e8020807300ec02c8030806f010c56e4031803200c405d403589d62f4a00cc0110b32000a00ac2c10ce9000e00184df0029005e0188017136a006400180338c56010200cc03109be270200bc03100320a6401982e5002e0c3401a8037056207f46ce40379f9226cc6ce4033855600c400c89990526007c003805913b200a4000859909c2000a014c30d00660c5c27080470601006e27589c08033016c00f401789c2011a00ac1170012000c2538cab0021000e02380170c42005404680bf018e032401480030036090a00ac0150522188400d830d002e00c40678049007a000c2f6804b08c2119440c8d0d0032045a00ac621061a005400b8031017600dc025800300a611ac53b4037806e19aa00bc30d002d00c600880310046144a018c03900be0c3431080310f4614b4335405f80720c34310805f008e00c43d1806108c6014c2f683630601018601881b70515017e0db805e80730c340308038802f005c00f40618b42005c02fc0231a3100e61b08023061a188402389170f4600c4327864b0c8e0c0c18085ed00a6335416d81168063011c1868003007200f404685e9071616840188b7903561562001c0470005017626f8bb280b706dc01d405989c2008202bca1d03ca270201fc5a7007e045c02ac0510ee5000e26b800280a713640014051880e000a025c409000501262828002808f058c001404580223614011803a808713840368002807700444a78117005b32ac0044025854e0a94527401d97a613ac601400d9fe61bc4016400192e601145ff8043169e00944eb803b155e003458884e505120aa40008c5100862d3c190817306a21c1438387030de21bac7bb801d009d00360008c5100762abc2fb8043169e00944eb804500062ffc0b184eb17a20104008828f001a1dec08b85a709e232ac19584d718e6177c041403b804a275c022800317fe010c5a7800118a213ac5e8803b16220c7c0218227169d00965ff80250eaa00046288043169e2c4418f857d09d62f42012c047155e010c02280030eaa2ffc5a7800118a20094275810f0b022f42023c87b008a000c0b1831317fe0aac3dd8fc9003e284c2758bd107fe06d43ca404589be2ffa021c01f036e25ca020cd350021000600f80010ef100fe4b78a3a807b1354001403997e2000a01ac30d0dea1d1a008c03500de00440368c4a802300e40088b4a807306dc1aa40358006137c5fa40338b520d4469f87050e1217243a78681070d0046008834f000e0a4c037834f00e2304c62485f50e7616a403b8aa680230d3c1d58011069e0eac87a40118e063ddc0198c49182617d431f863d09e2169c5b5801080671c0c7bb87590bea304a017c4b9001100b687590ed03be00ca005c001001500860008002801f003c028401b801e28ca00cc00f0cf1005e007840c802b003c31a400b89be000e004801b003e12e400580030b4a2cf2001c009003e000c00d85a51445001615480188007006c00f80030b4a0022001c01f17be00140f2802f022a0aec004801b0042000c00a802d00c62162002c01f002e003c0018637069e006c0028021003e199401a8a590046168402e82a100a500d60178021000626044db8115004900be0018035005e22540108731115900d601c88fb005e225400d80050b36007c01a81d3008100be002802f11be008c47c403991be00be27588e6805b007c1a7801b05c61a8457c40179392000c4aa80050626006c33284f7002e2bd2010c01f003617fc2a28008803b17dc192886d005a437c31e84570585006e2488c2700360e84004401b984e006c29d81168037325c61340138b4e004a00ac3210cfd00160028015003e01740044017801e21ba00ac005009a0022007c01b0be618c4317800f009607bc0df81cd1661003e00a801b001e17cc31885f10c5e00741ee83db064e09bc2208287063a005a00ec021005e00742f888ed096217c40db82ea805f006c00785f30c6217c43178d15050e0c9c13740218036427c317800f0c62008413785f30be20b2a010c3270035007600d800f1a8e22bc1098d048037006c0078039005e347200dc5f30be2311c00780390042355400485bf1abe159c1f3801b0be217cc17584bd036e007201cc2170042171463c4021807200840078217042a340201cc00f18ca00841098c5c804f2b545ff40218042009a00ecbf509da0072017c00f041e08346324027804e002401783e4806f06cc0d680d0805f17c429784bc804f009c004800f07a231f410b8d58804f006c2f985f1005e31bc0138c5509322fd2017c5f300d600dc0a48147193e00bc22840378be2013a017c00f195e0b341058ca8804f17cc035402180b2003c2f986310c5e07bc36081bf075e10cc032401b98d2003c10b8d46802b17cc2f88b98801f002400780150116009c0438717147900465e684eb17e9) (q (ReplayFast.packedGroup 4 0x1401b801d0006004400d8003002e00140058005006e0034000800f0cd6001c08b831f008a00ac2ce86f10ea206d40d7821b04d615d2008c0070006005c0028013176500360038003002e001400680110027283c56e804100f90046275800d8b52001c0018017000a2bac56f85f50db9000e001800780f200140214003800a000c1478007001a074c005400d861a0064155800100522b7c2d48bb30bea137c69f80470785002e57584eb15b9001e6c28005800a045c0168006800b008c0084003800a0bb40018033006200640008017001600d400180330032000400b800d0e6213ac53e400d800600cc021400b980601e43988a8a800b0084012803f001600146018079151617dc0068313002a0a1401c821b0026009c36e403991de1bc4015c70519cd004e2ce84150026099a00ac73b1b3e34cc000821b1616045a006c9c100ae057a002c021004a00fc005834d001a005400283f113050016012834d002a00e401a85f709d626d4002811f00560044000821b0b32004a01cc025069a005401c89d9023e137c10d8c6b0022014404a403989be0a4c01e401594be2d4c4cc85f702d600042758b2b09be00e408b400d80160d3401f8021004a005452f8b53001a010e2758b2a801b17dc006876d0eb2045c00084df00710056005834d007e) (ReplayFast.packedGroup 1 0x3e001400180010011001600f8005000e007a001c00313bd00062a28000800f18640004005805e0002001c009009a000601d80750076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31655 : (runProg 6 (evenMask 217) (s31655,get4 s31655 0) p31655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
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
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h52 h56 h64 h76 h80 h84 h87 h90 h106 h107 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u51 := (R u56 (R u52 (R u20 Z2673 20) 52) 56)
  have u50 := (R u56 (R u52 (R u20 Z2679 20) 52) 56)
  have u60 := (R u56 (R u52 (R u20 Z2684 20) 52) 56)
  have u36 := (R u56 (R u52 (R u20 Z2685 20) 52) 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s31655 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4408,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5357 u36 36) u50 50) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1900,(R Z5785 u106 106),Z1900,Z1900⟩,⟨(R u121 Z3055 121),Z6822,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4730 u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5465 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2077 u120 120),Z6028,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3335,Z7101,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4883 u50 50) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1496,(R Z5567 u51 51),Z1496,Z1496⟩,⟨Z2425,Z6358,Z2425,Z2425⟩,⟨Z3613,Z7495,Z3613,Z3613⟩⟩,⟨⟨Z683,Z5214,Z683,Z683⟩,⟨(R u65 Z1694 65),(R (R (R Z5678 u36 36) u60 60) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6608,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z3994 u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4506 u36 36) u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1032,(R Z5390 u90 90),Z1032,Z1032⟩,⟨(R u46 Z1933 46),(R Z5821 u60 60),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6850,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z288,(R (R (R Z4794 u51 51) u76 76) u90 90),Z288,Z288⟩,⟨(R (R Z1234 u84 84) u120 120),Z5490,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2196,Z6104,Z2196,Z2196⟩,⟨Z3385,Z7155,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4945 u90 90),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1560,(R (R Z5593 u36 36) u51 51),Z1560,Z1560⟩,⟨Z2459,(R Z6410 u28 28),Z2459,Z2459⟩,⟨Z3651,Z7582,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z742 71),(R Z5250 u36 36),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1750,(R (R Z5701 u36 36) u51 51),Z1750,Z1750⟩,⟨(R u126 Z2816 126),Z6713,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4064⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4594 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,Z5420,Z1076,Z1076⟩,⟨(R Z1976 u110 110),(R (R Z5845 u51 51) u60 60),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6912,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4825 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1363 u28 28),(R Z5519 u60 60),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,Z6160,Z2295,Z2295⟩,⟨Z3445,(R Z7251 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4996 u36 36) u50 50),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1595,(R Z5632 u50 50),Z1595,Z1595⟩,⟨(R u121 Z2542 121),Z6480,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3752,(R Z7633 u28 28),Z3752,Z3752⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R Z5275 u60 60) u106 106),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R Z1813 u107 107),Z5731,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u56 (R u52 Z2885 52) 56),Z6752,(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩,(R Z4248 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4654 u51 51),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,Z5442,Z1119,Z1119⟩,⟨(R u71 Z2016 71),Z5980,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3293 126),Z7037,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4852 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1427,(R Z5543 u106 106),Z1427,Z1427⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6240,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3568,Z7314,Z3568,Z3568⟩⟩,⟨⟨Z632,(R Z5034 u60 60),Z632,Z632⟩,⟨Z1641,(R Z5659 u36 36),Z1641,Z1641⟩,⟨Z2655,Z6532,Z2655,Z2655⟩,⟨Z3861,(R Z7735 u28 28),Z3861,Z3861⟩⟩,⟨⟨(R u20 Z866 20),(R Z5323 u90 90),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1866,(R Z5764 u106 106),Z1866,Z1866⟩,⟨(R u121 Z2957 121),Z6795,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4332 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4452 u51 51),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u52 (R u20 Z974 20) 52),(R (R Z5362 u36 36) u90 90),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z1911,(R Z5795 u107 107),Z1911,Z1911⟩,⟨Z3103,Z6830,Z3103,Z3103⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4743 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z1193 20),(R Z5469 u106 106),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2081 u120 120),Z6048,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3352,Z7117,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4899 u60 60) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1530 126),(R (R Z5575 u50 50) u60 60),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2435,Z6368,Z2435,Z2435⟩,⟨Z3617,(R Z7512 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R Z703 u110 110),(R Z5225 u106 106),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1701 65),(R (R Z5682 u36 36) u51 51),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2757,Z6636,Z2757,Z2757⟩,(R (R Z4004 u36 36) u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4548 u60 60),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1046,(R (R Z5398 u51 51) u90 90),Z1046,Z1046⟩,⟨Z1951,(R Z5827 u50 50),Z1951,Z1951⟩,⟨(R u126 Z3200 126),Z6868,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z292,(R Z4800 u76 76),Z292,Z292⟩,⟨(R u57 Z1248 57),(R Z5499 u51 51),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,Z6118,Z2242,Z2242⟩,⟨Z3412,Z7167,Z3412,Z3412⟩⟩,⟨⟨Z496,Z4953,Z496,Z496⟩,⟨Z1571,Z5601,Z1571,Z1571⟩,⟨Z2488,Z6428,Z2488,Z2488⟩,⟨Z3666,(R Z7589 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5256 u36 36) u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1760 u106 106),(R Z5709 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u56 Z2827 56),Z6720,(R u56 Z2827 56),(R u56 Z2827 56)⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4614 u60 60) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,Z5424,Z1088,Z1088⟩,⟨(R u7 Z1986 7),(R (R Z5858 u50 50) u60 60),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3244,(R Z6961 u28 28),Z3244,Z3244⟩⟩,⟨⟨(R u71 Z326 71),(R Z4837 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1372,(R Z5524 u36 36),Z1372,Z1372⟩,⟨Z2310,Z6184,Z2310,Z2310⟩,⟨Z3501,Z7259,Z3501,Z3501⟩⟩,⟨⟨Z561,(R Z5002 u106 106),Z561,Z561⟩,⟨(R Z1603 u87 87),Z5637,(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨(R u121 Z2550 121),(R Z6496 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3759,Z7659,Z3759,Z3759⟩⟩,⟨⟨(R u1 Z823 1),(R Z5286 u50 50),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1817 u107 107),(R Z5736 u60 60),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2939 57),Z6757,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4274 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4676 u50 50) u51 51),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1125,(R Z5447 u36 36),Z1125,Z1125⟩,⟨(R u71 Z2022 71),(R Z5990 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3306 126),(R Z7043 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4864 u76 76) u106 106),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5547 u106 106),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6256 u28 28),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3574,Z7342,Z3574,Z3574⟩⟩,⟨⟨Z646,(R Z5040 u60 60),Z646,Z646⟩,⟨(R u80 Z1646 80),(R (R Z5664 u36 36) u106 106),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2659,(R Z6552 u28 28),Z2659,Z2659⟩,⟨Z3880,Z7779,Z3880,Z3880⟩⟩,⟨⟨Z897,(R Z5333 u90 90),Z897,Z897⟩,⟨(R Z1870 u116 116),(R (R Z5769 u51 51) u106 106),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u121 Z2961 121),Z6800,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4352 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4477 u36 36) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z982 20),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1921,(R (R Z5803 u50 50) u107 107),Z1921,Z1921⟩,⟨(R Z3118 u116 116),Z6836,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z262,(R (R Z4772 u36 36) u76 76),Z262,Z262⟩,⟨(R u20 Z1199 20),(R Z5477 u107 107),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u57 Z2095 57),(R Z6064 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3372,(R Z7130 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z452,Z4923,Z452,Z452⟩,⟨(R u126 Z1542 126),(R Z5582 u60 60),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2448 u107 107),Z6382,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3633,Z7521,Z3633,Z3633⟩⟩,⟨⟨(R u7 Z720 7),(R Z5233 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1734 u36 36),(R Z5689 u36 36),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2767,Z6660,Z2767,Z2767⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4562 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1056,(R (R (R Z5406 u50 50) u60 60) u90 90),Z1056,Z1056⟩,⟨Z1960,(R Z5833 u60 60),Z1960,Z1960⟩,⟨(R u126 Z3206 126),Z6878,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z296,(R (R Z4811 u60 60) u76 76),Z296,Z296⟩,⟨(R u121 Z1279 121),Z5505,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2255,Z6128,Z2255,Z2255⟩,⟨Z3422,Z7216,Z3422,Z3422⟩⟩,⟨⟨Z514,Z4965,Z514,Z514⟩,⟨Z1579,(R (R Z5611 u50 50) u106 106),Z1579,Z1579⟩,⟨(R u80 Z2499 80),Z6452,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3690,(R Z7593 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u80 Z794 80),Z5261,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1765,(R Z5713 u106 106),Z1765,Z1765⟩,⟨Z2865,Z6731,Z2865,Z2865⟩,(R Z4190 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4636,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1105,Z5430,Z1105,Z1105⟩,⟨(R u7 Z1993 7),(R Z5871 u60 60),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3254,Z6981,Z3254,Z3254⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4841 u36 36) u76 76),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1378,(R (R Z5530 u36 36) u60 60),Z1378,Z1378⟩,⟨Z2339,Z6200,Z2339,Z2339⟩,⟨Z3519,Z7266,Z3519,Z3519⟩⟩,⟨⟨Z615,(R Z5013 u106 106),Z615,Z615⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5649,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2605,Z6510,Z2605,Z2605⟩,⟨Z3806,(R Z7696 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R u65 Z847 65),(R Z5296 u60 60),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1849,(R Z5748 u60 60),Z1849,Z1849⟩,⟨(R u121 Z2949 121),Z6767,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4290 u50 50) u90 90)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4696 u51 51),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u7 Z1132 7),(R (R Z5452 u36 36) u60 60),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2033 56),Z6002,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z3320,Z7082,Z3320,Z3320⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R (R Z4871 u51 51) u76 76) u107 107),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5558 u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2401,Z6270,Z2401,Z2401⟩,⟨Z3591,Z7364,Z3591,Z3591⟩⟩,⟨⟨Z651,(R (R Z5049 u51 51) u60 60),Z651,Z651⟩,⟨(R u80 Z1652 80),(R (R Z5668 u36 36) u106 106),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R Z2663 u116 116),Z6576,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3886⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5342 u90 90) u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1879,(R (R (R Z5774 u50 50) u51 51) u106 106),Z1879,Z1879⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6808 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4486 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u20 Z991 20) u28 28),(R (R (R Z5377 u51 51) u90 90) u106 106),(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨Z1925,(R Z5813 u107 107),Z1925,Z1925⟩,⟨(R Z3123 u116 116),(R Z6844 u28 28),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z269,(R (R Z4782 u60 60) u76 76),Z269,Z269⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z5484,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2151,Z6084,Z2151,Z2151⟩,⟨Z3378,(R Z7134 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z461,(R Z4931 u50 50),Z461,Z461⟩,⟨Z1554,(R (R Z5588 u36 36) u106 106),Z1554,Z1554⟩,⟨(R Z2452 u107 107),Z6400,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3642,(R Z7568 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5245 u60 60),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R (R Z1738 u36 36) u50 50),(R (R (R Z5696 u36 36) u50 50) u60 60),(R (R Z1738 u36 36) u50 50),(R (R Z1738 u36 36) u50 50)⟩,⟨(R u126 Z2803 126),Z6688,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R (R Z4044 u60 60) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4582 u60 60) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1072 u87 87),(R Z5414 u90 90),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R Z1971 u110 110),(R Z5839 u50 50),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3231,(R Z6891 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z306 7),(R Z4818 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5511 u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2285,Z6144,Z2285,Z2285⟩,⟨Z3428,Z7241,Z3428,Z3428⟩⟩,⟨⟨(R Z540 u76 76),(R Z4981 u106 106),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1586,(R Z5616 u106 106),Z1586,Z1586⟩,⟨(R u57 Z2524 57),Z6468,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3716,Z7618,Z3716,Z3716⟩⟩,⟨⟨(R u80 Z804 80),(R Z5270 u106 106),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R Z1790 u36 36) u51 51),(R (R Z5723 u60 60) u107 107),(R (R Z1790 u36 36) u51 51),(R (R Z1790 u36 36) u51 51)⟩,⟨(R (R Z2875 u87 87) u120 120),(R Z6738 u28 28),(R (R Z2875 u87 87) u120 120),(R (R Z2875 u87 87) u120 120)⟩,(R Z4216 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4649 u50 50),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1113,Z5435,Z1113,Z1113⟩,⟨(R u71 Z2007 71),Z5964,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3259,(R Z6995 u28 28),Z3259,Z3259⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4845 u36 36) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1390,Z5535,Z1390,Z1390⟩,⟨(R Z2346 u110 110),Z6212,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3531,Z7280,Z3531,Z3531⟩⟩,⟨⟨Z625,(R Z5017 u106 106),Z625,Z625⟩,⟨(R u80 Z1635 80),(R Z5655 u36 36),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2611,Z6518,Z2611,Z2611⟩,⟨Z3829,Z7718,Z3829,Z3829⟩⟩,⟨⟨(R u65 Z854 65),(R Z5312 u60 60),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1857,(R (R (R Z5759 u60 60) u106 106) u107 107),Z1857,Z1857⟩,⟨(R u121 Z2953 121),Z6773,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4316⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4708 u51 51),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),Z5457,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2061,Z6010,Z2061,Z2061⟩,⟨Z3325,Z7089,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4877 u50 50) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1485,Z5562,Z1485,Z1485⟩,⟨Z2412,Z6284,Z2412,Z2412⟩,⟨Z3608,Z7384,Z3608,Z3608⟩⟩,⟨⟨(R u46 Z670 46),(R Z5201 u90 90),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u1 Z1666 1),(R (R Z5673 u36 36) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2732,Z6588,Z2732,Z2732⟩,(R Z3982 u76 76)⟩,⟨⟨(R Z943 u51 51),(R (R Z5352 u36 36) u90 90),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨Z1894,(R (R Z5779 u51 51) u106 106),Z1894,Z1894⟩,⟨(R u57 Z3034 57),Z6815,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4392⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4416 u60 60),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R (R Z5358 u36 36) u51 51) u90 90),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1902,(R (R Z5788 u60 60) u106 106),Z1902,Z1902⟩,⟨(R u121 Z3057 121),Z6823,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4732 u60 60),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5466 u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2078,Z6036,Z2078,Z2078⟩,⟨Z3339,Z7104,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4887 u60 60) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1497,Z5568,Z1497,Z1497⟩,⟨Z2427,Z6360,Z2427,Z2427⟩,⟨Z3614,Z7496,Z3614,Z3614⟩⟩,⟨⟨(R u80 Z689 80),(R Z5220 u60 60),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1695 65),(R (R Z5679 u36 36) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2748,Z6620,Z2748,Z2748⟩,(R Z3996 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4508 u36 36) u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1038,(R (R Z5392 u51 51) u90 90),Z1038,Z1038⟩,⟨Z1937,Z5822,Z1937,Z1937⟩,⟨(R u126 Z3195 126),Z6855,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z289,(R (R Z4795 u76 76) u90 90),Z289,Z289⟩,⟨Z1235,Z5493,Z1235,Z1235⟩,⟨Z2198,Z6108,Z2198,Z2198⟩,⟨Z3386,Z7158,Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z4946 u50 50) u90 90),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1564,(R (R Z5596 u36 36) u60 60),Z1564,Z1564⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6412 u28 28),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3661,Z7583,Z3661,Z3661⟩⟩,⟨⟨(R u71 Z745 71),(R Z5251 u36 36),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1751,(R (R Z5703 u36 36) u60 60),Z1751,Z1751⟩,⟨(R u126 Z2818 126),Z6714,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4068⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4600 u50 50) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,(R Z5421 u106 106),Z1077,Z1077⟩,⟨Z1977,(R Z5848 u60 60),Z1977,Z1977⟩,⟨(R Z3237 u61 61),Z6926,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4826 u36 36) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1364 u28 28),(R Z5521 u36 36),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2297 46),Z6168,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3446,(R Z7253 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z548,(R (R Z4997 u36 36) u51 51),Z548,Z548⟩,⟨Z1598,(R Z5633 u51 51),Z1598,Z1598⟩,⟨(R u121 Z2544 121),Z6484,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3754,Z7634,Z3754,Z3754⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R Z5283 u60 60) u107 107),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1814,(R Z5732 u50 50),Z1814,Z1814⟩,⟨(R u56 Z2888 56),(R Z6754 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4258 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4656 u51 51),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,(R Z5443 u36 36),Z1121,Z1121⟩,⟨(R u71 Z2018 71),Z5984,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3294 126),Z7039,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4857 u60 60) u76 76),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5544 u106 106),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6244,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3569,(R Z7322 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z635,(R Z5036 u50 50),Z635,Z635⟩,⟨(R u80 Z1642 80),(R (R Z5661 u36 36) u60 60),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2656,(R Z6536 u28 28),Z2656,Z2656⟩,⟨Z3866,(R Z7738 u28 28),Z3866,Z3866⟩⟩,⟨⟨Z869,(R (R Z5325 u60 60) u90 90),Z869,Z869⟩,⟨(R Z1867 u116 116),(R (R Z5766 u60 60) u106 106),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2958 121),(R Z6796 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4464 u60 60),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z976 20),(R (R Z5363 u90 90) u106 106),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1914,(R (R Z5796 u50 50) u107 107),Z1914,Z1914⟩,⟨Z3104,Z6832,Z3104,Z3104⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4747 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z1194 20),(R (R Z5471 u60 60) u106 106),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R Z2082 u120 120),Z6052,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3353,(R Z7118 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z430 65),(R Z4900 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1535 126),(R Z5577 u51 51),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2437,Z6370,Z2437,Z2437⟩,⟨Z3619,Z7513,Z3619,Z3619⟩⟩,⟨⟨Z705,Z5227,Z705,Z705⟩,⟨(R u65 Z1703 65),(R (R Z5685 u36 36) u60 60),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2758,Z6644,Z2758,Z2758⟩,(R (R Z4010 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4554 u106 106) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1047,(R Z5399 u90 90),Z1047,Z1047⟩,⟨Z1954,(R Z5828 u51 51),Z1954,Z1954⟩,⟨(R u126 Z3201 126),Z6869,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z293,(R (R Z4801 u36 36) u76 76),Z293,Z293⟩,⟨(R u121 Z1274 121),(R (R Z5501 u51 51) u60 60),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2243,Z6120,Z2243,Z2243⟩,⟨Z3413,Z7182,Z3413,Z3413⟩⟩,⟨⟨Z499,(R Z4954 u36 36),Z499,Z499⟩,⟨Z1574,(R Z5606 u60 60),Z1574,Z1574⟩,⟨(R u80 Z2489 80),Z6432,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3668,(R Z7590 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u71 Z751 71),(R Z5257 u36 36),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1761,(R Z5710 u106 106),Z1761,Z1761⟩,⟨Z2839,Z6722,Z2839,Z2839⟩,Z4092⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4616 u60 60) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5426 u51 51),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),(R (R Z5862 u50 50) u60 60),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3245,Z6965,Z3245,Z3245⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4838 u36 36) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1373,(R Z5525 u36 36),Z1373,Z1373⟩,⟨Z2332,Z6188,Z2332,Z2332⟩,⟨Z3503,Z7261,Z3503,Z3503⟩⟩,⟨⟨Z599,Z5005,Z599,Z599⟩,⟨(R Z1604 u87 87),(R (R Z5641 u50 50) u60 60),(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R u121 Z2551 121),Z6500,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3762,Z7673,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z840 65),(R Z5290 u60 60),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1845,Z5737,Z1845,Z1845⟩,⟨(R u57 Z2941 57),Z6758,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4276 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4680 u50 50),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1126,(R (R Z5448 u36 36) u50 50),Z1126,Z1126⟩,⟨(R u71 Z2023 71),(R Z5992 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3315 u120 120),Z7047,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4866 u60 60) u76 76) u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5549 u60 60) u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6260,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3575,Z7347,Z3575,Z3575⟩⟩,⟨⟨Z647,Z5041,Z647,Z647⟩,⟨(R u80 Z1649 80),(R (R Z5665 u36 36) u106 106),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2660 u116 116),(R Z6560 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3881,Z7783,Z3881,Z3881⟩⟩,⟨⟨Z909,(R Z5336 u90 90),Z909,Z909⟩,⟨Z1871,(R Z5770 u106 106),Z1871,Z1871⟩,⟨(R u121 Z2962 121),Z6801,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4478 u36 36) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u52 (R u20 Z983 20) 52),(R (R Z5374 u90 90) u106 106),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨Z1922,(R (R (R Z5805 u50 50) u60 60) u107 107),Z1922,Z1922⟩,⟨(R Z3119 u116 116),Z6838,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z265,(R (R Z4774 u76 76) u106 106),Z265,Z265⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5480 u107 107),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u121 Z2126 121),Z6068,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3373,(R Z7131 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z453,Z4926,Z453,Z453⟩,⟨(R u126 Z1546 126),Z5583,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2449 u107 107),Z6384,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3635,(R Z7525 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z722 7),Z5234,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1735 u36 36) u50 50),(R (R Z5691 u36 36) u60 60),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨Z2769,Z6664,Z2769,Z2769⟩,(R (R Z4026 u50 50) u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4564 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1058,(R (R Z5408 u51 51) u90 90),Z1058,Z1058⟩,⟨Z1963,Z5834,Z1963,Z1963⟩,⟨(R u126 Z3208 126),Z6882,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z297,(R Z4812 u76 76),Z297,Z297⟩,⟨(R u121 Z1280 121),(R Z5508 u60 60),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2266 u36 36) u60 60),(R Z6130 u28 28),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨Z3424,(R Z7217 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z515,(R Z4967 u36 36),Z515,Z515⟩,⟨Z1580,(R (R Z5612 u51 51) u106 106),Z1580,Z1580⟩,⟨(R u80 Z2500 80),(R Z6456 u28 28),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3691,(R Z7594 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u80 Z798 80),(R Z5263 u51 51),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1787 u36 36),(R (R Z5715 u60 60) u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2868,Z6734,Z2868,Z2868⟩,Z4197⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4644 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1106,(R Z5431 u36 36),Z1106,Z1106⟩,⟨(R u7 Z1995 7),Z5956,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3256,Z6983,Z3256,Z3256⟩⟩,⟨⟨Z334,(R (R Z4842 u36 36) u76 76),Z334,Z334⟩,⟨Z1384,(R Z5531 u36 36),Z1384,Z1384⟩,⟨(R Z2342 u110 110),Z6204,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3521,Z7267,Z3521,Z3521⟩⟩,⟨⟨Z620,(R Z5014 u106 106),Z620,Z620⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5652 u60 60),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2607 u116 116),Z6512,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3823,Z7699,Z3823,Z3823⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5301 u50 50) u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1851,(R Z5752 u60 60),Z1851,Z1851⟩,⟨(R u121 Z2950 121),(R Z6769 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4306 u60 60) u90 90)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4704 u51 51) u60 60),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),(R Z5453 u36 36),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2044 56),Z6004,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3322,Z7083,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4874 u60 60) u76 76) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5559,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2402,Z6272,Z2402,Z2402⟩,⟨Z3593,Z7369,Z3593,Z3593⟩⟩,⟨⟨Z652,(R Z5052 u60 60),Z652,Z652⟩,⟨Z1654,(R (R (R Z5670 u36 36) u60 60) u106 106),Z1654,Z1654⟩,⟨(R Z2664 u116 116),Z6578,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z3966 u60 60)⟩,⟨⟨(R Z915 u90 90),(R Z5345 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1885,(R (R Z5775 u50 50) u106 106),Z1885,Z1885⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6811,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4382 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4490 u36 36) u50 50),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R (R Z5378 u90 90) u106 106),Z1023,Z1023⟩,⟨(R u46 Z1926 46),(R Z5817 u50 50),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6845 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z270,(R (R (R Z4787 u36 36) u76 76) u90 90),Z270,Z270⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z5487,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u46 Z2154 46),Z6092,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3380,(R Z7136 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z462,(R (R Z4940 u36 36) u90 90),Z462,Z462⟩,⟨Z1555,(R (R Z5589 u36 36) u107 107),Z1555,Z1555⟩,⟨(R Z2453 u107 107),Z6404,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3644,Z7572,Z3644,Z3644⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5247 u36 36),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1739,(R (R Z5697 u36 36) u50 50),Z1739,Z1739⟩,⟨(R u126 Z2806 126),Z6692,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4046 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4584 u60 60) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1073 u87 87),(R (R Z5417 u60 60) u90 90),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R Z1972 u110 110),(R (R Z5841 u50 50) u60 60),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6895,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4821 u51 51) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5513,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6146,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3430,Z7242,Z3430,Z3430⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4984,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1589,Z5625,Z1589,Z1589⟩,⟨(R u121 Z2535 121),Z6470,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3718,Z7619,Z3718,Z3718⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z5271 u50 50) u106 106),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R Z1791 u51 51),Z5725,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R (R Z2876 u87 87) u120 120),Z6742,(R (R Z2876 u87 87) u120 120),(R (R Z2876 u87 87) u120 120)⟩,(R Z4230 u50 50)⟩⟩,⟨⟨⟨Z87,(R Z4650 u50 50),Z87,Z87⟩,⟨Z1114,Z5436,Z1114,Z1114⟩,⟨(R u71 Z2010 71),Z5968,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3260,Z7003,Z3260,Z3260⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4847 u36 36) u60 60) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1391,Z5538,Z1391,Z1391⟩,⟨Z2347,Z6216,Z2347,Z2347⟩,⟨Z3563,Z7284,Z3563,Z3563⟩⟩,⟨⟨Z628,(R (R Z5019 u60 60) u106 106),Z628,Z628⟩,⟨Z1637,(R Z5656 u36 36),Z1637,Z1637⟩,⟨(R Z2612 u116 116),Z6520,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3830,Z7719,Z3830,Z3830⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5315 u36 36) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1859,(R Z5761 u106 106),Z1859,Z1859⟩,⟨(R u121 Z2954 121),Z6778,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4322 u36 36)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4716 u60 60),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R Z5459 u51 51),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2067,Z6012,Z2067,Z2067⟩,⟨Z3327,Z7091,Z3327,Z3327⟩⟩,⟨⟨(R u1 Z398 1),(R Z4879 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1487,(R Z5564 u60 60),Z1487,Z1487⟩,⟨Z2413,Z6292,Z2413,Z2413⟩,⟨Z3609,Z7385,Z3609,Z3609⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z5206 u60 60) u90 90),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u1 Z1672 1),(R (R (R Z5674 u36 36) u50 50) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2735,Z6592,Z2735,Z2735⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨Z958,(R (R (R Z5353 u36 36) u90 90) u106 106),Z958,Z958⟩,⟨Z1895,(R (R (R Z5781 u51 51) u60 60) u106 106),Z1895,Z1895⟩,⟨(R u121 Z3045 121),Z6818,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4397 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4424 u36 36),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z971 20),(R (R Z5359 u36 36) u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1903,(R (R Z5791 u51 51) u107 107),Z1903,Z1903⟩,⟨(R u121 Z3059 121),Z6826,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4734 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,(R (R Z5467 u50 50) u106 106),Z1182,Z1182⟩,⟨(R Z2079 u120 120),Z6040,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3341,Z7107,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z424 65),(R Z4888 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1498,(R Z5570 u60 60),Z1498,Z1498⟩,⟨Z2429,(R Z6362 u28 28),Z2429,Z2429⟩,⟨Z3615,Z7501,Z3615,Z3615⟩⟩,⟨⟨(R u80 Z690 80),(R Z5223 u36 36),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u65 Z1698 65),(R Z5680 u36 36),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2749,Z6628,Z2749,Z2749⟩,(R Z3998 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4524,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1041,(R (R Z5395 u60 60) u90 90),Z1041,Z1041⟩,⟨(R u46 Z1939 46),(R Z5824 u50 50),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u126 Z3197 126),Z6863,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z290,(R (R (R Z4797 u60 60) u76 76) u90 90),Z290,Z290⟩,⟨(R u57 Z1239 57),(R Z5495 u50 50),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,Z6114,Z2207,Z2207⟩,⟨Z3388,Z7159,Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4948 u90 90),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1566,(R Z5597 u36 36),Z1566,Z1566⟩,⟨Z2486,Z6416,Z2486,Z2486⟩,⟨Z3663,Z7585,Z3663,Z3663⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5252 u36 36) u50 50),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1754,(R Z5704 u36 36),Z1754,Z1754⟩,⟨(R Z2821 u120 120),Z6717,(R Z2821 u120 120),(R Z2821 u120 120)⟩,(R Z4082 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4602 u51 51) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,(R Z5422 u107 107),Z1079,Z1079⟩,⟨(R u7 Z1981 7),Z5849,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3242,Z6948,Z3242,Z3242⟩⟩,⟨⟨(R u71 Z322 71),(R Z4834 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1369,(R (R Z5522 u36 36) u106 106),Z1369,Z1369⟩,⟨(R u46 Z2299 46),Z6172,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3447,(R Z7254 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z550,(R (R Z5000 u36 36) u60 60),Z550,Z550⟩,⟨(R Z1600 u87 87),Z5634,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R u121 Z2547 121),Z6492,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3756,Z7636,Z3756,Z3756⟩⟩,⟨⟨Z811,(R Z5284 u107 107),Z811,Z811⟩,⟨(R Z1815 u107 107),(R Z5733 u51 51),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u56 (R u52 Z2897 52) 56),Z6755,(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩,(R (R Z4266 u36 36) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4666 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1123,(R (R Z5444 u36 36) u106 106),Z1123,Z1123⟩,⟨(R u71 Z2019 71),Z5986,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3302 126),Z7040,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4859 u76 76) u106 106) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5545 u50 50) u106 106),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6248,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3570,Z7326,Z3570,Z3570⟩⟩,⟨⟨Z641,(R Z5037 u51 51),Z641,Z641⟩,⟨Z1643,(R Z5662 u36 36),Z1643,Z1643⟩,⟨Z2657,(R Z6544 u28 28),Z2657,Z2657⟩,⟨Z3868,(R Z7762 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R u20 Z875 20),(R (R Z5328 u36 36) u90 90),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1868 u116 116),(R Z5767 u106 106),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2959 121),Z6797,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4472 u36 36),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u52 (R u20 Z977 20) 52),(R Z5366 u90 90),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨Z1919,(R (R Z5800 u60 60) u107 107),Z1919,Z1919⟩,⟨Z3107,Z6833,Z3107,Z3107⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4749 u60 60) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5472 u106 106),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2083,Z6056,Z2083,Z2083⟩,⟨Z3355,Z7122,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4903 u60 60) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1536 126),(R (R Z5579 u51 51) u60 60),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2441,Z6376,Z2441,Z2441⟩,⟨Z3620,Z7515,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z716 7),Z5228,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),(R Z5686 u36 36),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2761,Z6652,Z2761,Z2761⟩,(R (R Z4012 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4556 u106 106) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1049,(R (R Z5401 u60 60) u90 90),Z1049,Z1049⟩,⟨Z1956,(R (R Z5830 u51 51) u60 60),Z1956,Z1956⟩,⟨(R u126 Z3203 126),Z6870,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z294,(R Z4805 u76 76),Z294,Z294⟩,⟨(R u121 Z1276 121),(R Z5502 u51 51),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2246,Z6124,Z2246,Z2246⟩,⟨Z3415,Z7204,Z3415,Z3415⟩⟩,⟨⟨Z503,(R Z4956 u106 106),Z503,Z503⟩,⟨Z1577,(R Z5609 u106 106),Z1577,Z1577⟩,⟨(R u80 Z2490 80),Z6440,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3670,(R Z7591 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u80 Z787 80),(R Z5258 u106 106),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R Z1762 u106 106),(R (R Z5711 u50 50) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2862,Z6725,Z2862,Z2862⟩,(R Z4114 u60 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4622,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5427,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R (R Z5864 u51 51) u60 60),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3246,Z6971,Z3246,Z3246⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4839 u36 36) u76 76) u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1375,(R (R Z5526 u36 36) u50 50),Z1375,Z1375⟩,⟨Z2334,Z6192,Z2334,Z2334⟩,⟨Z3512,Z7262,Z3512,Z3512⟩⟩,⟨⟨Z606,(R Z5006 u50 50),Z606,Z606⟩,⟨(R Z1605 u87 87),(R (R Z5645 u51 51) u60 60),(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨Z2556,Z6504,Z2556,Z2556⟩,⟨Z3763,(R Z7691 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z843 65),(R Z5292 u50 50),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1846,(R (R Z5741 u50 50) u60 60),Z1846,Z1846⟩,⟨(R u57 Z2946 57),Z6759,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨Z141,(R (R Z4688 u50 50) u60 60),Z141,Z141⟩,⟨Z1127,(R (R Z5449 u36 36) u51 51),Z1127,Z1127⟩,⟨Z2024,Z5996,Z2024,Z2024⟩,⟨Z3318,Z7050,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4868 u76 76) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1447,(R Z5550 u106 106),Z1447,Z1447⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6264,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3579,Z7352,Z3579,Z3579⟩⟩,⟨⟨Z649,(R (R Z5045 u50 50) u60 60),Z649,Z649⟩,⟨Z1650,(R (R (R Z5666 u36 36) u50 50) u106 106),Z1650,Z1650⟩,⟨(R Z2661 u116 116),(R Z6568 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3882,Z7786,Z3882,Z3882⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5338 u60 60) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1873,(R (R Z5772 u60 60) u106 106),Z1873,Z1873⟩,⟨(R u121 Z2963 121),Z6805,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4479 u36 36) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u52 (R u20 Z986 20) 52),(R (R Z5375 u90 90) u106 106),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z1923,(R (R (R Z5809 u51 51) u60 60) u107 107),Z1923,Z1923⟩,⟨Z3120,(R Z6841 u28 28),Z3120,Z3120⟩⟩,⟨⟨Z267,(R Z4776 u76 76),Z267,Z267⟩,⟨Z1222,Z5481,Z1222,Z1222⟩,⟨(R u121 Z2128 121),Z6076,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3375,(R Z7132 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z456,(R Z4927 u106 106),Z456,Z456⟩,⟨(R Z1547 u90 90),(R Z5586 u60 60),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2450 u107 107),Z6386,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3637,Z7533,Z3637,Z3637⟩⟩,⟨⟨(R u7 Z723 7),(R Z5237 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1736 u36 36) u50 50),(R Z5692 u36 36),(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,⟨Z2770,Z6672,Z2770,Z2770⟩,(R (R Z4030 u51 51) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4566 u50 50) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1067,(R (R (R Z5410 u51 51) u60 60) u90 90),Z1067,Z1067⟩,⟨Z1966,(R Z5837 u60 60),Z1966,Z1966⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6887,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4813 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5509 u36 36),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2267 u36 36) u60 60),(R Z6132 u28 28),(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨Z3425,Z7221,Z3425,Z3425⟩⟩,⟨⟨Z517,(R Z4969 u106 106),Z517,Z517⟩,⟨Z1582,(R Z5613 u106 106),Z1582,Z1582⟩,⟨(R Z2501 u110 110),Z6460,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3696,(R Z7596 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u80 Z799 80),(R Z5266 u60 60),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R (R Z1788 u36 36) u51 51),(R Z5716 u106 106),(R (R Z1788 u36 36) u51 51),(R (R Z1788 u36 36) u51 51)⟩,⟨(R (R Z2873 u87 87) u120 120),Z6735,(R (R Z2873 u87 87) u120 120),(R (R Z2873 u87 87) u120 120)⟩,Z4200⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4646,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,Z5432,Z1108,Z1108⟩,⟨(R u7 Z1996 7),Z5958,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3257,Z6986,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4843 u36 36) u50 50) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1388,(R Z5532 u106 106),Z1388,Z1388⟩,⟨(R Z2344 u110 110),Z6208,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3522,Z7278,Z3522,Z3522⟩⟩,⟨⟨Z621,(R (R Z5015 u50 50) u106 106),Z621,Z621⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R Z5653 u36 36) u106 106),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R Z2608 u116 116),Z6514,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3826,Z7706,Z3826,Z3826⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5305 u51 51) u60 60),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1853,(R (R Z5753 u106 106) u107 107),Z1853,Z1853⟩,⟨(R u121 Z2951 121),Z6770,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4308 u60 60) u90 90)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4706 u51 51),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1137 7),(R Z5454 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2052 u36 36),Z6006,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3323,Z7084,Z3323,Z3323⟩⟩,⟨⟨Z387,(R (R Z4875 u76 76) u107 107),Z387,Z387⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5560 u50 50),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2404,Z6276,Z2404,Z2404⟩,⟨Z3594,Z7377,Z3594,Z3594⟩⟩,⟨⟨Z657,(R (R Z5196 u36 36) u90 90),Z657,Z657⟩,⟨Z1659,(R (R Z5671 u36 36) u106 106),Z1659,Z1659⟩,⟨Z2665,Z6580,Z2665,Z2665⟩,(R Z3974 u76 76)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5348 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1888,(R (R (R Z5777 u50 50) u60 60) u106 106),Z1888,Z1888⟩,⟨(R u57 Z3030 57),Z6812,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4384 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4494 u36 36) u51 51),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1027,(R (R (R Z5380 u60 60) u90 90) u106 106),Z1027,Z1027⟩,⟨Z1928,(R Z5818 u51 51),Z1928,Z1928⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6847 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z271,(R (R (R Z4789 u76 76) u90 90) u106 106),Z271,Z271⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5488 u50 50),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R Z2160 u58 58),Z6100,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3382,Z7139,Z3382,Z3382⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4942 u90 90) u106 106),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1556,(R Z5590 u36 36),Z1556,Z1556⟩,⟨Z2454,Z6406,Z2454,Z2454⟩,⟨Z3645,(R Z7578 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5248 u36 36) u106 106),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1741,(R (R Z5698 u36 36) u51 51),Z1741,Z1741⟩,⟨(R u126 Z2807 126),Z6700,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4586 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1074,Z5418,Z1074,Z1074⟩,⟨(R Z1974 u110 110),(R Z5842 u50 50),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6909,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4822 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1341,Z5514,Z1341,Z1341⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6148,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3441,Z7245,Z3441,Z3441⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4991 u36 36),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1591,(R Z5627 u51 51),Z1591,Z1591⟩,⟨(R u121 Z2538 121),Z6472,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3725,Z7620,Z3725,Z3725⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z5272 u51 51) u106 106),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1794,(R Z5726 u50 50),Z1794,Z1794⟩,⟨(R Z2877 u87 87),Z6745,(R Z2877 u87 87),(R Z2877 u87 87)⟩,(R Z4232 u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4651 u50 50),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1115,Z5439,Z1115,Z1115⟩,⟨(R u71 Z2012 71),Z5974,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3261,Z7008,Z3261,Z3261⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4848 u36 36) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1392,(R Z5540 u60 60),Z1392,Z1392⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6224,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3564,Z7287,Z3564,Z3564⟩⟩,⟨⟨Z629,(R Z5020 u106 106),Z629,Z629⟩,⟨(R u80 Z1638 80),(R (R Z5657 u36 36) u50 50),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2651,Z6524,Z2651,Z2651⟩,⟨Z3835,Z7720,Z3835,Z3835⟩⟩,⟨⟨Z859,(R (R Z5317 u90 90) u106 106),Z859,Z859⟩,⟨Z1862,(R (R Z5762 u50 50) u106 106),Z1862,Z1862⟩,⟨(R u121 Z2955 121),Z6793,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4328⟩⟩,⟨⟨⟨Z194,Z4718,Z194,Z194⟩,⟨(R u7 Z1145 7),(R Z5462 u60 60),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2071,Z6014,Z2071,Z2071⟩,⟨Z3328,Z7096,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4881 u60 60) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1490,Z5565,Z1490,Z1490⟩,⟨Z2415,Z6352,Z2415,Z2415⟩,⟨Z3610,Z7490,Z3610,Z3610⟩⟩,⟨⟨(R u80 Z680 80),Z5209,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1689 65),(R (R (R Z5675 u36 36) u51 51) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6600,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R (R Z5354 u36 36) u90 90) u107 107),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1897,(R (R Z5782 u51 51) u106 106),Z1897,Z1897⟩,⟨(R u121 Z3046 121),(R Z6819 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4400 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4448 u50 50),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z973 20),(R (R (R Z5361 u36 36) u60 60) u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1905,(R Z5792 u107 107),Z1905,Z1905⟩,⟨(R Z3069 u107 107),(R Z6829 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4739 u36 36) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z1183 20),(R (R Z5468 u51 51) u106 106),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R Z2080 u120 120),Z6046,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3351,(R Z7108 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4892 u50 50) u60 60) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1499,Z5571,Z1499,Z1499⟩,⟨Z2430,(R Z6364 u28 28),Z2430,Z2430⟩,⟨Z3616,Z7506,Z3616,Z3616⟩⟩,⟨⟨(R u80 Z692 80),Z5224,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u65 Z1700 65),(R (R Z5681 u36 36) u50 50),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2755,Z6632,Z2755,Z2755⟩,(R (R Z4002 u36 36) u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4536 u51 51),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1044,(R (R Z5397 u50 50) u90 90),Z1044,Z1044⟩,⟨(R u46 Z1942 46),(R (R Z5826 u50 50) u60 60),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u126 Z3199 126),Z6866,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z291,(R Z4799 u76 76),Z291,Z291⟩,⟨(R u57 Z1242 57),(R (R Z5497 u50 50) u60 60),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2212,Z6116,Z2212,Z2212⟩,⟨Z3390,Z7160,Z3390,Z3390⟩⟩,⟨⟨Z493,(R (R Z4950 u60 60) u90 90),Z493,Z493⟩,⟨Z1568,(R Z5598 u106 106),Z1568,Z1568⟩,⟨(R u80 Z2487 80),Z6424,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3665,(R Z7588 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5253 u36 36) u51 51),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1757,(R (R Z5707 u36 36) u60 60),Z1757,Z1757⟩,⟨Z2825,Z6719,Z2825,Z2825⟩,(R Z4084 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4603 u51 51) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,Z5423,Z1082,Z1082⟩,⟨(R u7 Z1984 7),(R (R (R Z5855 u50 50) u51 51) u60 60),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3243,Z6953,Z3243,Z3243⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4836 u60 60) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1370,(R (R Z5523 u36 36) u107 107),Z1370,Z1370⟩,⟨(R u46 Z2304 46),Z6180,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3449,Z7258,Z3449,Z3449⟩⟩,⟨⟨Z555,(R Z5001 u36 36),Z555,Z555⟩,⟨(R Z1601 u87 87),(R Z5636 u60 60),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R u121 Z2548 121),(R Z6494 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3757,Z7637,Z3757,Z3757⟩⟩,⟨⟨(R u1 Z817 1),Z5285,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1816 u107 107),Z5734,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z6756,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,(R (R Z4268 u36 36) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4668 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1124,(R (R Z5445 u36 36) u107 107),Z1124,Z1124⟩,⟨(R u71 Z2021 71),Z5988,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3303 126),Z7041,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4860 u76 76) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5546 u51 51) u106 106),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6252,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3572,Z7332,Z3572,Z3572⟩⟩,⟨⟨Z644,Z5038,Z644,Z644⟩,⟨(R u80 Z1644 80),(R (R (R Z5663 u36 36) u106 106) u107 107),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2658,(R Z6548 u28 28),Z2658,Z2658⟩,⟨Z3875,Z7778,Z3875,Z3875⟩⟩,⟨⟨Z881,(R (R Z5330 u90 90) u106 106),Z881,Z881⟩,⟨(R Z1869 u116 116),(R (R Z5768 u50 50) u106 106),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u121 Z2960 121),Z6799,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4350 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4474 u36 36) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u52 (R u20 Z980 20) 52),(R (R Z5371 u60 60) u90 90),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨Z1920,(R (R (R Z5802 u50 50) u51 51) u107 107),Z1920,Z1920⟩,⟨Z3116,Z6834,Z3116,Z3116⟩⟩,⟨⟨Z247,(R (R Z4768 u76 76) u90 90),Z247,Z247⟩,⟨(R u56 Z1197 56),(R Z5473 u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u57 Z2086 57),Z6060,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3359,Z7127,Z3359,Z3359⟩⟩,⟨⟨Z440,(R Z4921 u90 90),Z440,Z440⟩,⟨(R u126 Z1541 126),(R Z5580 u51 51),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2443,Z6380,Z2443,Z2443⟩,⟨Z3632,Z7516,Z3632,Z3632⟩⟩,⟨⟨(R u7 Z719 7),Z5231,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,(R (R Z5687 u36 36) u50 50),Z1712,Z1712⟩,⟨Z2766,Z6656,Z2766,Z2766⟩,(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4558 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1054,(R Z5402 u90 90),Z1054,Z1054⟩,⟨Z1957,(R Z5831 u51 51),Z1957,Z1957⟩,⟨(R u126 Z3204 126),Z6871,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z295,(R Z4809 u76 76),Z295,Z295⟩,⟨(R u121 Z1277 121),(R Z5504 u60 60),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2249,Z6126,Z2249,Z2249⟩,⟨Z3417,Z7209,Z3417,Z3417⟩⟩,⟨⟨Z509,Z4959,Z509,Z509⟩,⟨Z1578,(R Z5610 u106 106),Z1578,Z1578⟩,⟨(R u80 Z2498 80),Z6448,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3689,(R Z7592 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u80 Z788 80),Z5260,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R Z1763 u106 106),(R (R Z5712 u51 51) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2863,Z6730,Z2863,Z2863⟩,(R Z4116 u60 60)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4624,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1103,(R Z5429 u60 60),Z1103,Z1103⟩,⟨(R u7 Z1992 7),(R (R Z5868 u51 51) u60 60),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3247,Z6976,Z3247,Z3247⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4840 u36 36) u76 76) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1376,(R (R Z5527 u36 36) u51 51),Z1376,Z1376⟩,⟨Z2336,(R Z6196 u28 28),Z2336,Z2336⟩,⟨Z3517,Z7264,Z3517,Z3517⟩⟩,⟨⟨Z609,(R Z5010 u60 60),Z609,Z609⟩,⟨Z1606,(R Z5648 u60 60),Z1606,Z1606⟩,⟨Z2596,Z6508,Z2596,Z2596⟩,⟨Z3803,(R Z7693 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R u65 Z845 65),(R Z5293 u51 51),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1848,(R (R Z5745 u51 51) u60 60),Z1848,Z1848⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6761,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4692 u50 50),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1128,(R Z5450 u36 36),Z1128,Z1128⟩,⟨Z2030,Z5998,Z2030,Z2030⟩,⟨Z3319,Z7062,Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4869 u76 76) u107 107),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1461,(R Z5551 u107 107),Z1461,Z1461⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6268,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3589,(R Z7356 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z650,(R Z5047 u51 51),Z650,Z650⟩,⟨(R u80 Z1651 80),(R (R (R Z5667 u36 36) u51 51) u106 106),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2662 u116 116),Z6572,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3883,Z7791,Z3883,Z3883⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5340 u36 36) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1876,(R Z5773 u106 106),Z1876,Z1876⟩,⟨(R u121 Z2964 121),Z6807,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4364 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4480 u36 36) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 (R u20 Z989 20) 52),(R (R (R Z5376 u50 50) u90 90) u106 106),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z1924,(R (R Z5810 u51 51) u107 107),Z1924,Z1924⟩,⟨(R Z3121 u116 116),(R Z6842 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z268,(R Z4780 u76 76),Z268,Z268⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5483 u51 51),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6080,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3376,(R Z7133 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z459,Z4930,Z459,Z459⟩,⟨Z1553,(R Z5587 u36 36),Z1553,Z1553⟩,⟨Z2451,Z6392,Z2451,Z2451⟩,⟨Z3641,Z7567,Z3641,Z3641⟩⟩,⟨⟨(R u7 Z725 7),Z5240,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1737 u50 50),(R (R Z5694 u36 36) u50 50),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨Z2771,Z6680,Z2771,Z2771⟩,(R (R Z4042 u60 60) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4570 u51 51) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1070 u87 87),(R (R Z5413 u60 60) u90 90),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1969,(R (R Z5838 u50 50) u51 51),Z1969,Z1969⟩,⟨Z3211,Z6890,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4814 u36 36) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5510,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2268 u36 36) u60 60),Z6136,(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,⟨Z3427,Z7224,Z3427,Z3427⟩⟩,⟨⟨Z519,Z4972,Z519,Z519⟩,⟨Z1583,(R (R Z5615 u60 60) u106 106),Z1583,Z1583⟩,⟨Z2507,Z6464,Z2507,Z2507⟩,⟨Z3715,Z7599,Z3715,Z3715⟩⟩,⟨⟨(R u80 Z800 80),(R Z5269 u106 106),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R (R Z1789 u36 36) u51 51),(R (R Z5720 u51 51) u107 107),(R (R Z1789 u36 36) u51 51),(R (R Z1789 u36 36) u51 51)⟩,⟨(R (R Z2874 u87 87) u120 120),Z6737,(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩,(R Z4214 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4648,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1112,(R Z5433 u106 106),Z1112,Z1112⟩,⟨(R u7 Z1997 7),Z5960,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3258,Z6991,Z3258,Z3258⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4844 u36 36) u51 51) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1389,Z5534,Z1389,Z1389⟩,⟨(R Z2345 u110 110),Z6210,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3524,Z7279,Z3524,Z3524⟩⟩,⟨⟨Z623,(R (R Z5016 u51 51) u106 106),Z623,Z623⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5654 u36 36) u107 107),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2610 u116 116),Z6516,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3827,Z7715,Z3827,Z3827⟩⟩,⟨⟨(R u65 Z853 65),(R Z5308 u60 60),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1855,(R (R (R Z5756 u51 51) u106 106) u107 107),Z1855,Z1855⟩,⟨(R u121 Z2952 121),Z6772,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4310 u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4707 u51 51),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1139 7),Z5456,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2058,Z6008,Z2058,Z2058⟩,⟨Z3324,Z7088,Z3324,Z3324⟩⟩,⟨⟨(R u1 Z389 1),(R Z4876 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1476,(R Z5561 u51 51),Z1476,Z1476⟩,⟨Z2407,Z6280,Z2407,Z2407⟩,⟨Z3596,Z7383,Z3596,Z3596⟩⟩,⟨⟨(R u46 Z661 46),(R (R Z5198 u90 90) u106 106),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u1 Z1663 1),(R (R Z5672 u36 36) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2719,Z6584,Z2719,Z2719⟩,(R Z3976 u76 76)⟩,⟨⟨Z917,(R (R Z5350 u60 60) u90 90),Z917,Z917⟩,⟨Z1893,(R (R Z5778 u50 50) u106 106),Z1893,Z1893⟩,⟨(R u57 Z3031 57),Z6813,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4496 u36 36) u51 51),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1030,(R (R Z5381 u90 90) u106 106),Z1030,Z1030⟩,⟨Z1931,Z5819,Z1931,Z1931⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6849,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z287,(R (R Z4791 u76 76) u90 90),Z287,Z287⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5489 u51 51),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2194,Z6102,Z2194,Z2194⟩,⟨Z3384,Z7152,Z3384,Z3384⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4944 u90 90),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1557,(R (R Z5592 u36 36) u50 50),Z1557,Z1557⟩,⟨(R u46 Z2456 46),Z6408,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3647,Z7581,Z3647,Z3647⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5249 u36 36) u107 107),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1744,(R (R (R Z5700 u36 36) u51 51) u60 60),Z1744,Z1744⟩,⟨(R u126 Z2815 126),Z6708,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4590 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1075 u87 87),(R Z5419 u36 36),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z1975 u110 110),(R Z5843 u51 51),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6911,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4824 u60 60) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1358,Z5517,Z1358,Z1358⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6152,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3443,Z7247,Z3443,Z3443⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4992 u36 36) u106 106),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1592,Z5631,Z1592,Z1592⟩,⟨(R u121 Z2541 121),Z6476,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3729,Z7627,Z3729,Z3729⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z5273 u106 106),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1797,(R Z5730 u60 60),Z1797,Z1797⟩,⟨(R u56 (R u52 Z2884 52) 56),Z6748,(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩,Z4240⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4652 u50 50),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1118,(R Z5441 u60 60),Z1118,Z1118⟩,⟨(R u71 Z2013 71),Z5976,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3291 126),Z7022,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4851 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1393,Z5541,Z1393,Z1393⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6232,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3566,Z7309,Z3566,Z3566⟩⟩,⟨⟨Z631,Z5029,Z631,Z631⟩,⟨(R u80 Z1640 80),(R (R Z5658 u36 36) u51 51),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2652,Z6530,Z2652,Z2652⟩,⟨Z3854,Z7727,Z3854,Z3854⟩⟩,⟨⟨Z864,(R Z5320 u90 90),Z864,Z864⟩,⟨(R Z1865 u116 116),(R (R Z5763 u51 51) u106 106),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u121 Z2956 121),Z6794,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4330 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4720,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),Z5463,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2074,Z6020,Z2074,Z2074⟩,⟨Z3333,(R Z7097 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z418 65),(R Z4882 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1495,(R Z5566 u50 50),Z1495,Z1495⟩,⟨Z2423,Z6356,Z2423,Z2423⟩,⟨Z3611,(R Z7491 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u80 Z681 80),(R Z5210 u36 36),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u65 Z1692 65),(R (R Z5676 u36 36) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6604,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z3990 u76 76)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z5355 u36 36) u90 90),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1899,(R (R Z5784 u60 60) u106 106),Z1899,Z1899⟩,⟨(R u121 Z3048 121),Z6820,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4402 u51 51)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31655 ok31655)
