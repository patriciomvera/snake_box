import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s39256 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 11543085063) (lf 7453277323980437848090) (lf 90117)) (node (lf 4228243499) (lf 125357748158536) (lf 4228243499) (lf 4228243499)) (node (lf 44535523156041) (lf 9150566947541339553850) (lf 44535523156041) (lf 44535523156041)) (node (lf 8121147495) (lf 138001058660388) (lf 8121147495) (lf 8121147495))) (node (node (lf 1155085) (lf 1026922976333217803) (lf 1071957878195994672) (lf 1155085)) (node (lf 11585104751532957909018) (lf 102261695397928) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610379350171) (lf 1035937872572366920) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326211) (lf 16443179096) (lf 3326211) (lf 3326211))) (node (node (lf 48929945329673) (lf 3489988632) (lf 48929945329673) (lf 48929945329673)) (node (lf 6644392003) (lf 7527172396562072010796) (lf 6644392003) (lf 6644392003)) (node (lf 140752589668512) (lf 9371981937213971415130) (lf 140752589668512) (lf 140752589668512)) (node (lf 3309873) (lf 6493992579054663139336) (lf 3309873) (lf 3309873))) (node (node (lf 1026915284114751620) (lf 11543085096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512069) (lf 1117002666804314164) (lf 13490512069) (lf 13490512069)) (node (lf 7315742765) (lf 1130514566540247052) (lf 7315742765) (lf 7315742765)) (node (lf 3318163) (lf 7305649320498383061004) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597603) (lf 14228217940) (lf 7305658340891777351716) (lf 1597603)) (node (lf 26941189365801) (lf 126458065109076) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569923) (lf 8265060184905422045248) (lf 14698569923) (lf 14698569923)) (node (lf 1007725) (lf 1103478676869480486) (lf 1007725) (lf 1007725))) (node (node (lf 647185) (lf 1117002668079775816) (lf 122058139484248) (lf 647185)) (node (lf 12953559213) (lf 112157300195368) (lf 12953559213) (lf 12953559213)) (node (lf 6241820749) (lf 9150566957436944203852) (lf 6241820749) (lf 6241820749)) (node (lf 3326221) (lf 1103492972534120516) (lf 3326221) (lf 3326221))) (node (node (lf 6375612447) (lf 102258474123288) (lf 6375612447) (lf 6375612447)) (node (lf 55530505183301) (lf 8412670155297269645356) (lf 55530505183301) (lf 55530505183301)) (node (lf 13134604257418382426148) (lf 1144050653250650218) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3350935) (lf 792708306576998408) (lf 3350935) (lf 3350935))) (node (node (lf 1333091880732491784) (lf 105564659515436) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 8043708269824413548682) (lf 1026940568519524404) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438291503) (lf 137998642053140) (lf 69826438291503) (lf 69826438291503)) (node (lf 3359083) (lf 101164465717260) (lf 3359083) (lf 3359083)))) (node (node (node (lf 11074117765) (lf 17046683659) (lf 7305793448880598712356) (lf 11074117765)) (node (lf 864788446912544912) (lf 15301689444) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1098999269653364884) (lf 1026926275271098432) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1810621) (lf 1103512761730449446) (lf 1810621) (lf 1810621))) (node (node (lf 1140957193) (lf 1026940568519524363) (lf 1140957193) (lf 1140957193)) (node (lf 12819325103) (lf 1117015860944044072) (lf 12819325103) (lf 12819325103)) (node (lf 105785658228184424664121374) (lf 9372062994310682837068) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293467) (lf 138002265931850) (lf 3293467) (lf 3293467))) (node (node (lf 123158188531856) (lf 981890277923356696) (lf 123158188531856) (lf 123158188531856)) (node (lf 117111747289221) (lf 8486529189186280128556) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911075) (lf 1130494775062216712) (lf 16040911075) (lf 16040911075)) (node (lf 3342663) (lf 891787498916200456) (lf 3342663) (lf 3342663))) (node (node (lf 1417261) (lf 14630469684) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 139646433312820) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2105521) (lf 137999044706330) (lf 2105521) (lf 2105521)) (node (lf 3252619) (lf 738671708655091732) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79791760605864921497911300) (lf 954857688331354156) (lf 101166210482214) (lf 79791760605864921497911300)) (node (lf 12819308711) (lf 1026915279751708712) (lf 12819308711) (lf 12819308711)) (node (lf 53332287234073) (lf 954873079279550536) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249067257) (lf 1130507971886301232) (lf 17249067257) (lf 17249067257))) (node (node (lf 792721505079361672) (lf 327704) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 106115557171377) (lf 1035922479140732972) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332690051105) (lf 9150621005030519259220) (lf 53332690051105) (lf 53332690051105)) (node (lf 3522857) (lf 6493884492663606050824) (lf 3522857) (lf 3522857))) (node (node (lf 8338730055520019054755) (lf 1117009263874179096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893181639) (lf 1144016568389681204) (lf 13893181639) (lf 13893181639)) (node (lf 2040009) (lf 1130525561388253192) (lf 2040009) (lf 2040009)) (node (lf 3473749) (lf 666609716033650700) (lf 3473749) (lf 3473749))) (node (node (lf 103915728511117) (lf 136351925076026) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465223) (lf 7822338323837052616762) (lf 5436465223) (lf 5436465223)) (node (lf 2007219) (lf 1130512368859136032) (lf 2007219) (lf 2007219)) (node (lf 3539325) (lf 8191237155624174780436) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 155655) (lf 1138740) (lf 738678305724858400) (lf 155655)) (node (lf 7449600047) (lf 139651399532616) (lf 7449600047) (lf 7449600047)) (node (lf 12396576851988690042896) (lf 1026922976736215098) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 206716307161204) (lf 1103490771363348516) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 9887797121270329483274) (lf 102263910383674) (lf 891809488611885104) (lf 9887797121270329483274)) (node (lf 103916399648923) (lf 1035933474257109032) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610245001371) (lf 9372062992111659581512) (lf 122610245001371) (lf 122610245001371)) (node (lf 3514795) (lf 134706147819630) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 123151745089560) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 900814490588217388) (lf 15235326147) (lf 15235326147)) (node (lf 7181475939) (lf 9150612004428334268512) (lf 7181475939) (lf 7181475939)) (node (lf 3424565) (lf 738665111585325064) (lf 3424565) (lf 3424565))) (node (node (lf 88859811084653856798556166) (lf 13422362664) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 110514207752328) (lf 1026932871938015284) (lf 110514207752328) (lf 110514207752328)) (node (lf 13429720636300764741676) (lf 1130525561656688652) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3490145) (lf 8191093036038052151308) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1409359877) (lf 15033171975) (lf 8781415881189735350308) (lf 1409359877)) (node (lf 91880723694654925561987088) (lf 123159932829786) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 51132995624981) (lf 9371864829330008408128) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056429) (lf 1103486373450989606) (lf 2056429) (lf 2056429))) (node (node (lf 385055) (lf 1008918476045942860) (lf 882809986475393086) (lf 385055)) (node (lf 69823350956079) (lf 1035944469373550632) (lf 69823350956079) (lf 69823350956079)) (node (lf 14832853197) (lf 1008918473831350348) (lf 14832853197) (lf 14832853197)) (node (lf 3260687) (lf 134703328460868) (lf 3260687) (lf 3260687))) (node (node (lf 1318945) (lf 123151745187864) (lf 1318945) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 9371900847131911159852) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134604257418382180388) (lf 138001460928574) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3522881) (lf 909828288926007304) (lf 3522881) (lf 3522881))) (node (node (lf 90067113590792198824411146) (lf 119858310889516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 981897982089117834) (lf 1144034160575987764) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17114718439) (lf 1130534358286712852) (lf 17114718439) (lf 17114718439)) (node (lf 3506539) (lf 693635712381304852) (lf 3506539) (lf 3506539)))) (node (node (node (lf 13221798021) (lf 9328558120) (lf 891802892078989348) (lf 13221798021)) (node (lf 3557187603) (lf 136354877866086) (lf 3557187603) (lf 3557187603)) (node (lf 14967005383) (lf 1116998268758081600) (lf 14967005383) (lf 14967005383)) (node (lf 69826975096895) (lf 1130507971483648042) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 2214731785) (lf 1117012563684425818) (lf 2214731785) (lf 2214731785)) (node (lf 1581121) (lf 1117019159478976552) (lf 1581121) (lf 1581121)) (node (lf 123710025195727) (lf 9150566961834990714964) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277089) (lf 16442392656) (lf 3277089) (lf 3277089))) (node (node (lf 6644080675) (lf 1008916274136809496) (lf 6644080675) (lf 6644080675)) (node (lf 7822338331541218279556) (lf 9150620983040286703660) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911015) (lf 134702523547656) (lf 16040911015) (lf 16040911015)) (node (lf 3342667) (lf 1071931485487562760) (lf 3342667) (lf 3342667))) (node (node (lf 24741897609229) (lf 868404) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 8486367067296275890234) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 738678307671015456) (lf 974931) (lf 974931)) (node (lf 3449251) (lf 828753600833699860) (lf 3449251) (lf 3449251)))) (node (node (node (lf 109960827576452) (lf 94567328989228) (lf 909818389563260966) (lf 109960827576452)) (node (lf 1564851) (lf 1144008871808172072) (lf 1564851) (lf 1564851)) (node (lf 12691900407449987383320) (lf 8412697192288196706376) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2105593) (lf 138000521101360) (lf 2105593) (lf 2105593))) (node (node (lf 1220629) (lf 12885426200) (lf 1220629) (lf 1220629)) (node (lf 141300197630113) (lf 7084387488397454164012) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332555800609) (lf 9372062998708729348180) (lf 53332555800609) (lf 53332555800609)) (node (lf 3260715) (lf 828743704423596040) (lf 3260715) (lf 3260715))) (node (node (lf 55528357437477) (lf 1035951066443415576) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035941177416278210) (lf 981890277923356724) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 61030211084331) (lf 1130484879725854732) (lf 61030211084331) (lf 61030211084331)) (node (lf 3211609) (lf 6051225687487578062860) (lf 3211609) (lf 3211609))) (node (node (lf 6936768500368374268044) (lf 116561118134336) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375989323) (lf 918836585679126586) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 87969185333280) (lf 1859795) (lf 1859795)) (node (lf 3441023) (lf 6272631660065350516762) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 548883) (lf 12885426187) (lf 909828290536620064) (lf 548883)) (node (lf 16040468655) (lf 125358016593996) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 1116994970223198266) (lf 1728595) (lf 1728595)) (node (lf 2056315) (lf 137999715794980) (lf 2056315) (lf 2056315))) (node (node (lf 112711552835717) (lf 954868683447631936) (lf 909834889216999492) (lf 112711552835717)) (node (lf 102816351084699) (lf 954873077803057192) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224362949183415074970) (lf 8486457149184428113996) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227913) (lf 1130514569895690302) (lf 3227913) (lf 3227913))) (node (node (lf 10404368998033136959498) (lf 900814488306286616) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14161633475) (lf 8043699245025388494892) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 9371981940512506298464) (lf 15369789635) (lf 15369789635)) (node (lf 3359035) (lf 6494019600652427411464) (lf 3359035) (lf 3359035))) (node (node (lf 15503581351) (lf 15033172008) (lf 15503581351) (lf 15503581351)) (node (lf 99739700883462732043010058) (lf 1144026463994478644) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676941) (lf 1103472078591655956) (lf 15906676941) (lf 15906676941)) (node (lf 3424613) (lf 7453250294686092181516) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483134469) (lf 15435874311) (lf 792723700276658212) (lf 2483134469)) (node (lf 11215908654132547092496) (lf 136354072559706) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 102762974726248130400632900) (lf 9150539929242110165056) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105581) (lf 1130512369261789222) (lf 2105581) (lf 2105581))) (node (node (lf 1187979) (lf 112159515033676) (lf 891820483728162884) (lf 1187979)) (node (lf 96114251527134608856825886) (lf 1008926169741606952) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1008927827197329612) (lf 1026932872340865100) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3227925) (lf 1130514570432561222) (lf 3227925) (lf 3227925))) (node (node (lf 10625612834976808763408) (lf 136347495333912) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 125907840311491) (lf 981879283881033772) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369543845) (lf 1103463281693196296) (lf 15369543845) (lf 15369543845)) (node (lf 3227973) (lf 7231979435594699227144) (lf 3227973) (lf 3227973))) (node (node (lf 96218878664867) (lf 11543593004) (lf 96218878664867) (lf 96218878664867)) (node (lf 59928820162635) (lf 1117015860944044084) (lf 59928820162635) (lf 59928820162635)) (node (lf 17114718383) (lf 1103475377529241626) (lf 17114718383) (lf 17114718383)) (node (lf 3260783) (lf 6272631656766815633428) (lf 3260783) (lf 3260783)))) (node (node (node (lf 581639) (lf 126450682626059) (lf 8781415882289246978086) (lf 581639)) (node (lf 29140480991253) (lf 139654620758136) (lf 29140480991253) (lf 29140480991253)) (node (lf 14899888326) (lf 8486421118188385828936) (lf 14899888326) (lf 14899888326)) (node (lf 14093884496544902398014) (lf 1130514568553513002) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5436088337) (lf 1117015862219309152) (lf 5436088337) (lf 5436088337)) (node (lf 175926222913568) (lf 1144050653250650152) (lf 175926222913568) (lf 175926222913568)) (node (lf 140202833862863) (lf 1008922871877861460) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162407) (lf 138004682096720) (lf 3162407) (lf 3162407))) (node (node (lf 11476967587) (lf 1144024264971190296) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172896167501956) (lf 9372062976718496792620) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1892581) (lf 1103489669972656136) (lf 1892581) (lf 1892581)) (node (lf 3211601) (lf 6124985642184786214924) (lf 3211601) (lf 3211601))) (node (node (lf 11068532857727317475340) (lf 109963645616186) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1062970472097464516) (lf 7822320309438543102010) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1007667) (lf 1130494776672829472) (lf 1007667) (lf 1007667)) (node (lf 3187075) (lf 882806691967041556) (lf 3187075) (lf 3187075)))) (node (node (node (lf 106507) (lf 125353654517812) (lf 792726998811541546) (lf 106507)) (node (lf 16711688377) (lf 123151745187880) (lf 16711688377) (lf 16711688377)) (node (lf 52232909905995) (lf 8412724213885960978504) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105537) (lf 1130534360165761072) (lf 2105537) (lf 2105537))) (node (node (lf 10182981044251920580612) (lf 14630469656) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9445602264933595480224) (lf 837764095804915756) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 12986944728738600452128) (lf 9150593986731289870426) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3391789) (lf 666607517547266056) (lf 3391789) (lf 3391789))) (node (node (lf 88255274378863047984037892) (lf 1035953265466703896) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 40136939708425) (lf 105560230330420) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288176133265261609034) (lf 1130493675819008012) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3391835) (lf 7453178237092054122508) (lf 3391835) (lf 3391835))) (node (node (lf 8707709974640019669132) (lf 126456722931776) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449862223) (lf 8486457139288823463994) (lf 7449862223) (lf 7449862223)) (node (lf 991349) (lf 1130534359092019232) (lf 991349) (lf 991349)) (node (lf 1138712) (lf 828753601236353050) (lf 1138712) (lf 1138712))))) (node (node (node (node (lf 1335429) (lf 13690830859) (lf 882793493264105504) (lf 1335429)) (node (lf 12819226791) (lf 139651667968076) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 8265042170506912530496) (lf 14698586323) (lf 14698586323)) (node (lf 1007675) (lf 1130525563267301412) (lf 1007675) (lf 1007675))) (node (node (lf 918828891648401546) (lf 954873081494143048) (lf 108863999836230) (lf 918828891648401546)) (node (lf 9224218816401005428890) (lf 1144024264971190312) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241869909) (lf 8265123241897275113548) (lf 6241869909) (lf 6241869909)) (node (lf 3195149) (lf 1130525565012131902) (lf 3195149) (lf 3195149))) (node (node (lf 14631002250) (lf 1008900880973791256) (lf 14631002250) (lf 14631002250)) (node (lf 46734143692867) (lf 9150503889449974857772) (lf 46734143692867) (lf 46734143692867)) (node (lf 1035953273856082082) (lf 9371981942711529554020) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3162431) (lf 8781415865796572561416) (lf 3162431) (lf 3162431))) (node (node (lf 26940786663433) (lf 16643981352) (lf 26940786663433) (lf 26940786663433)) (node (lf 113813212455107) (lf 116555346772020) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826438324327) (lf 1103478675661520916) (lf 69826438324327) (lf 69826438324327)) (node (lf 3359079) (lf 882806691430170636) (lf 3359079) (lf 3359079)))) (node (node (node (lf 10000343173) (lf 868363) (lf 101166076264484) (lf 10000343173)) (node (lf 106114751766673) (lf 15033253984) (lf 106114751766673) (lf 106114751766673)) (node (lf 102762974726248130400518164) (lf 8486484164185122619456) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007261) (lf 134701315194918) (lf 2007261) (lf 2007261))) (node (node (lf 1695883) (lf 1035944471856726100) (lf 1071964470836330564) (lf 1695883)) (node (lf 140200686117051) (lf 1117012562409111592) (lf 140200686117051) (lf 140200686117051)) (node (lf 69825498701903) (lf 9150621000632472748108) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162395) (lf 138001997561926) (lf 3162395) (lf 3162395))) (node (node (lf 123708011454609) (lf 102261695397912) (lf 123708011454609) (lf 123708011454609)) (node (lf 112713432342661) (lf 8486511174787770613804) (lf 112713432342661) (lf 112713432342661)) (node (lf 65427854647335) (lf 1130491476527284232) (lf 65427854647335) (lf 65427854647335)) (node (lf 3211591) (lf 7305793433487435923464) (lf 3211591) (lf 3211591))) (node (node (lf 783720904639398026) (lf 12885426228) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 42336231399437) (lf 1144039658134208564) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958125) (lf 1130507970409906202) (lf 1958125) (lf 1958125)) (node (lf 3482023) (lf 7231862348601457147924) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40134926016521) (lf 139646432772107) (lf 855785095410728998) (lf 40134926016521)) (node (lf 1387172460461588500) (lf 918828887084204072) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526426865737) (lf 8043735289215570313288) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153061709118554302) (lf 1130525563669954602) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 11879456909) (lf 1144040757645852683) (lf 11879456909) (lf 11879456909)) (node (lf 106115691389089) (lf 954857684640104492) (lf 106115691389089) (lf 106115691389089)) (node (lf 17114587343) (lf 1026937270387376212) (lf 17114587343) (lf 17114587343)) (node (lf 3309863) (lf 1130534363252768862) (lf 3309863) (lf 3309863))) (node (node (lf 12013854883) (lf 1008922871206674456) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 1026922976333217844) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892553) (lf 1130514566271811592) (lf 1892553) (lf 1892553)) (node (lf 3342673) (lf 7010429357724455305228) (lf 3342673) (lf 3342673))) (node (node (lf 97318390292621) (lf 123157785346106) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 8486403096093294919738) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 111830139851395718072385586) (lf 134702523744288) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3416479) (lf 7305793440084505690132) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1155211) (lf 864793392365174842) (lf 909820588586516522) (lf 1155211)) (node (lf 34638576115739) (lf 139646432870440) (lf 34638576115739) (lf 34638576115739)) (node (lf 104576584825608357357961242) (lf 8486529204579442917448) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227907) (lf 138001998348358) (lf 3227907) (lf 3227907))) (node (node (lf 14228299908) (lf 868376) (lf 14228299908) (lf 14228299908)) (node (lf 4765294659) (lf 8265006130714777223212) (lf 4765294659) (lf 4765294659)) (node (lf 140752589668572) (lf 9150612001129799385178) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522861) (lf 7305631303900850290696) (lf 3522861) (lf 3522861))) (node (node (lf 94569074278532) (lf 1144040757645852696) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852101) (lf 981894675969933364) (lf 48933703852101) (lf 48933703852101)) (node (lf 109412288176132714901618730) (lf 134702523580428) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3342685) (lf 6272631652368769122316) (lf 3342685) (lf 3342685))) (node (node (lf 3288719399) (lf 112163608428616) (lf 3288719399) (lf 3288719399)) (node (lf 14966972615) (lf 8265123232001670463546) (lf 14966972615) (lf 14966972615)) (node (lf 2040053) (lf 1130496975964553252) (lf 2040053) (lf 2040053)) (node (lf 136348770959384) (lf 7231889373497756303386) (lf 136348770959384) (lf 136348770959384)))))) (node (node (node (node (node (lf 155653) (lf 11543085067) (lf 101165405241370) (lf 155653)) (node (lf 7449468971) (lf 126457259802696) (lf 7449468971) (lf 7449468971)) (node (lf 53331750412361) (lf 9371927876426256826426) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800679) (lf 1103486373316771876) (lf 8523800679) (lf 8523800679))) (node (node (lf 9887652990688889487364) (lf 1035930178205564986) (lf 855780692129726512) (lf 9887652990688889487364)) (node (lf 11585104751532957843482) (lf 1116994970222805032) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 121510733373595) (lf 9371981927318366765128) (lf 121510733373595) (lf 121510733373595)) (node (lf 3350935) (lf 16845832280) (lf 3350935) (lf 3350935))) (node (node (lf 48930482233353) (lf 105557411561496) (lf 48930482233353) (lf 48930482233353)) (node (lf 13356277955) (lf 7822320301741961707564) (lf 13356277955) (lf 13356277955)) (node (lf 140752589652128) (lf 1144034160576118874) (lf 140752589652128) (lf 140752589652128)) (node (lf 3326257) (lf 828752500516749320) (lf 3326257) (lf 3326257))) (node (node (lf 125355869642884) (lf 426024) (lf 125355869642884) (lf 125355869642884)) (node (lf 110514274869385) (lf 1144024264971190324) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693645) (lf 134699570298892) (lf 7315693645) (lf 7315693645)) (node (lf 3375457) (lf 7453223273088327909388) (lf 3375457) (lf 3375457)))) (node (node (node (lf 106663500660868) (lf 14630469639) (lf 747687704002871332) (lf 106663500660868)) (node (lf 35737416622121) (lf 14227947604) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 8412634137495366893632) (lf 1744981) (lf 1744981)) (node (lf 893021) (lf 1130500274633703462) (lf 893021) (lf 893021))) (node (node (lf 253963) (lf 1144024264971190283) (lf 130854232637528) (lf 253963)) (node (lf 105565801365676) (lf 1117004865827602472) (lf 105565801365676) (lf 105565801365676)) (node (lf 12839366271999406669900) (lf 9371927886321861476428) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3162383) (lf 1130514570298343492) (lf 3162383) (lf 3162383))) (node (node (lf 4228112411) (lf 109955995041816) (lf 4228112411) (lf 4228112411)) (node (lf 55531042054213) (lf 8486457131592242069548) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134568224772871192612) (lf 137999045009434) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3375425) (lf 792708307113869320) (lf 3375425) (lf 3375425))) (node (node (lf 1400875) (lf 109962706092076) (lf 1400875) (lf 1400875)) (node (lf 927853687049044106) (lf 1035947767908483124) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13503516619794991923246) (lf 134700107235348) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3391851) (lf 855760900920426508) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221601413) (lf 17046790270) (lf 882795692287361060) (lf 13221601413)) (node (lf 1466419) (lf 136354743648356) (lf 1466419) (lf 1466419)) (node (lf 1098995421161226388) (lf 9150611986836148224064) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445858999802391134396) (lf 1130534359494672422) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 2214731789) (lf 1035947770391609434) (lf 2214731789) (lf 2214731789)) (node (lf 17114325179) (lf 125351439925288) (lf 17114325179) (lf 17114325179)) (node (lf 12913288357932668928030) (lf 8265123246295321624660) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3178785) (lf 138002265997386) (lf 3178785) (lf 3178785))) (node (node (lf 1335331) (lf 1026926274868150296) (lf 1335331) (lf 1335331)) (node (lf 125907840311429) (lf 1026915280154820652) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007367) (lf 1130496974085505032) (lf 15504007367) (lf 15504007367)) (node (lf 3195211) (lf 74772696924168) (lf 3195211) (lf 3195211))) (node (node (lf 26941055131685) (lf 15033172020) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947084) (lf 1144050653250650164) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140753462198448) (lf 137999044771866) (lf 140753462198448) (lf 140753462198448)) (node (lf 3375481) (lf 8191093040436098662420) (lf 3375481) (lf 3375481)))) (node (node (node (lf 79791760605869320014209030) (lf 981879282806915083) (lf 101166210547750) (lf 79791760605869320014209030)) (node (lf 1564857) (lf 1035922479140667432) (lf 1564857) (lf 1564857)) (node (lf 66526963769369) (lf 9150539933640156676168) (lf 66526963769369) (lf 66526963769369)) (node (lf 2105599) (lf 1130512369932877872) (lf 2105599) (lf 2105599))) (node (node (lf 1812111379) (lf 11543085080) (lf 1812111379) (lf 1812111379)) (node (lf 106115557171361) (lf 94565113954348) (lf 106115557171361) (lf 106115557171361)) (node (lf 53332690018385) (lf 9371981933915436531796) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162411) (lf 6051198663690790535176) (lf 3162411) (lf 3162411))) (node (node (lf 1351717) (lf 1144030862041055256) (lf 1351717) (lf 1351717)) (node (lf 15503794375) (lf 900825483422728244) (lf 15503794375) (lf 15503794375)) (node (lf 136354878750920) (lf 1103512759717183496) (lf 136354878750920) (lf 136354878750920)) (node (lf 3490133) (lf 666609716570521612) (lf 3490133) (lf 3490133))) (node (node (lf 130304007577741) (lf 139650460008506) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376005711) (lf 8043699252721969889338) (lf 6376005711) (lf 6376005711)) (node (lf 2056419) (lf 1130514567882424352) (lf 2056419) (lf 2056419)) (node (lf 3359103) (lf 891794095449096212) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 286731) (lf 12482723847) (lf 828753601639006240) (lf 286731)) (node (lf 11879702699) (lf 116561923440716) (lf 11879702699) (lf 11879702699)) (node (lf 12396644407632502292496) (lf 9371972912422530613306) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1693419988264583256) (lf 1130512369127571492) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 95117487743109) (lf 1116994971498381370) (lf 909823887121399856) (lf 95117487743109)) (node (lf 103916399583387) (lf 105560230330408) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029675210) (lf 8043735291414593568844) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3383707) (lf 138004682702958) (lf 3383707) (lf 3383707))) (node (node (lf 50031738740763) (lf 125351036780568) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624729795) (lf 9150485875051465343020) (lf 13624729795) (lf 13624729795)) (node (lf 6778806339) (lf 9371972933313251541088) (lf 6778806339) (lf 6778806339)) (node (lf 3473717) (lf 828753600028393480) (lf 3473717) (lf 3473717))) (node (node (lf 10847144907794660253702) (lf 13690830888) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1663051) (lf 1035940071326974004) (lf 1663051) (lf 1663051)) (node (lf 1941733) (lf 1130534357749841932) (lf 1941733) (lf 1941733)) (node (lf 3514795) (lf 8781388846397831544844) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 15033171979) (lf 828759099465662500) (lf 2483101701)) (node (lf 11215841098488869093392) (lf 125358956118106) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 51133264076821) (lf 8043735284817523802176) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056413) (lf 1130507971215212582) (lf 2056413) (lf 2056413))) (node (node (lf 647199) (lf 1026932871938015243) (lf 891817185193279550) (lf 647199)) (node (lf 69823350956063) (lf 116555346772008) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305045) (lf 9150593979034708475980) (lf 15101305045) (lf 15101305045)) (node (lf 3293455) (lf 1130525565414785092) (lf 3293455) (lf 3293455))) (node (node (lf 53330676293663) (lf 125351036878872) (lf 53330676293663) (lf 53330676293663)) (node (lf 112713432342723) (lf 8265123224305089069100) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789637) (lf 138001863581764) (lf 15369789637) (lf 15369789637)) (node (lf 3547567) (lf 101164197216264) (lf 3547567) (lf 3547567))) (node (node (lf 90068884478223274941366282) (lf 123156845821996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 1026943867054456884) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 1130491477735243802) (lf 16040911055) (lf 16040911055)) (node (lf 3539307) (lf 828750302298767380) (lf 3539307) (lf 3539307)))) (node (node (node (lf 7231862348606289805445) (lf 116557561364520) (lf 909817290051633188) (lf 7231862348606289805445)) (node (lf 1532083) (lf 139653412798566) (lf 1532083) (lf 1532083)) (node (lf 1827027) (lf 7822338331533634011208) (lf 1827027) (lf 1827027)) (node (lf 69826438225983) (lf 1103489672254357546) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3288473609) (lf 1144034161448697946) (lf 3288473609) (lf 3288473609)) (node (lf 35738356162593) (lf 1144040757645852712) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202833862875) (lf 9371927890719907987540) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326241) (lf 16845045840) (lf 3326241) (lf 3326241))) (node (node (lf 2886000675) (lf 1026930672914726936) (lf 2886000675) (lf 2886000675)) (node (lf 8412634141899923931268) (lf 9371981911925203976236) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 138001058430984) (lf 15503777959) (lf 15503777959)) (node (lf 3457357) (lf 5682263784414951669772) (lf 3457357) (lf 3457357))) (node (node (lf 26941055082509) (lf 16643981364) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849485) (lf 864793390150582330) (lf 121509793849485) (lf 121509793849485)) (node (lf 974899) (lf 1103472079396962336) (lf 974899) (lf 974899)) (node (lf 3473785) (lf 6494019607249497178132) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13422895236) (lf 1116987274916986924) (lf 91265371340838) (lf 13422895236)) (node (lf 1466535) (lf 105557411659816) (lf 1466535) (lf 1466535)) (node (lf 1794139) (lf 981894677043822664) (lf 1794139) (lf 1794139)) (node (lf 17249018081) (lf 134701986283568) (lf 17249018081) (lf 17249018081))) (node (node (lf 46732801122323) (lf 13422362648) (lf 46732801122323) (lf 46732801122323)) (node (lf 7121298999747529801888) (lf 7379535393577343860780) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 53332287299617) (lf 8412724223781565628506) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309867) (lf 7231790284410349322248) (lf 3309867) (lf 3309867))) (node (node (lf 55528894308389) (lf 123152416636952) (lf 55528894308389) (lf 55528894308389)) (node (lf 1646665) (lf 1008911876090232884) (lf 1646665) (lf 1646665)) (node (lf 59930564976683) (lf 1130488178260787212) (lf 59930564976683) (lf 59930564976683)) (node (lf 3227993) (lf 6125012663782550487052) (lf 3227993) (lf 3227993))) (node (node (lf 8707709976289488486564) (lf 119859653066816) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449731147) (lf 9150503897146556252218) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 137999447425056) (lf 1859763) (lf 1859763)) (node (lf 3506559) (lf 828752501724708890) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 548899) (lf 12886040640) (lf 101165807829024) (lf 548899)) (node (lf 11745452199) (lf 126457528238156) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 1144016568390074426) (lf 6107603027) (lf 6107603027)) (node (lf 1040507) (lf 134701180977188) (lf 1040507) (lf 1040507))) (node (node (lf 774698310208405636) (lf 1035933476740448320) (lf 107764488208452) (lf 774698310208405636)) (node (lf 9224227824150620029098) (lf 981894675969933352) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956382669815962) (lf 954875278302806092) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260681) (lf 138001460625470) (lf 3260681) (lf 3260681))) (node (node (lf 10404369013426501148682) (lf 918828887084204056) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 15235375299) (lf 8265060173910305767468) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 1117015860944126048) (lf 15369789603) (lf 15369789603)) (node (lf 3391803) (lf 828755799051681800) (lf 3391803) (lf 3391803))) (node (node (lf 126455515504802) (lf 15301640232) (lf 126455515504802) (lf 126455515504802)) (node (lf 99740291179273090748661770) (lf 1008922871206674484) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676909) (lf 1103473178103300116) (lf 15906676909) (lf 15906676909)) (node (lf 3457381) (lf 765688908372852748) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630618117) (lf 15435874315) (lf 882806693040783396) (lf 4630618117)) (node (lf 106114751783085) (lf 139652607492186) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762974726248130400632852) (lf 9371900858127027437632) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2105565) (lf 1130514568285077542) (lf 2105565) (lf 2105565))) (node (node (lf 1433745) (lf 1117004865827602439) (lf 891820484265033796) (lf 1433745)) (node (lf 11732696719070832476190) (lf 1026940568519524392) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1826911) (lf 9150611993433217990732) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 134703462613062) (lf 3277077) (lf 3277077))) (node (node (lf 10625756950164884619280) (lf 139646432870424) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125908377182403) (lf 9150566939844758159404) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074083391570215076) (lf 1130484879457419272) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260741) (lf 7305766411889671651336) (lf 3260741) (lf 3260741))) (node (node (lf 102816082665643) (lf 136350985551916) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921869) (lf 1144037459110920244) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203773452495) (lf 1130496975293464602) (lf 140203773452495) (lf 140203773452495)) (node (lf 3285391) (lf 6493992585651732906004) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 126453166161960) (lf 828759099599880230) (lf 1122313)) (node (lf 1387172460461703204) (lf 94561490010152) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53332287332425) (lf 918844282260521032) (lf 53332287332425) (lf 53332287332425)) (node (lf 14093884496544365527102) (lf 134701583564842) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5436219409) (lf 125351439925259) (lf 5436219409) (lf 5436219409)) (node (lf 106115691421873) (lf 864785690750517292) (lf 106115691421873) (lf 106115691421873)) (node (lf 14967070927) (lf 9150593983432754987092) (lf 14967070927) (lf 14967070927)) (node (lf 3211559) (lf 134705073340504) (lf 3211559) (lf 3211559))) (node (node (lf 12013838499) (lf 954875276826345496) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 900822184887795764) (lf 1630279) (lf 1630279)) (node (lf 16711999717) (lf 1130511267736879112) (lf 16711999717) (lf 16711999717)) (node (lf 3244369) (lf 6272559594774731063308) (lf 3244369) (lf 3244369))) (node (node (lf 11068532859376786243596) (lf 112162668904506) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 990904631520952460) (lf 8043681238323460374586) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 811091) (lf 765699905435287584) (lf 811091) (lf 811091)) (node (lf 3219847) (lf 101165002522644) (lf 3219847) (lf 3219847)))) (node (node (node (lf 221195) (lf 126453166161972) (lf 101166478983210) (lf 221195)) (node (lf 16644571321) (lf 125351036878888) (lf 16644571321) (lf 16644571321)) (node (lf 52232909905947) (lf 1008916274808094792) (lf 52232909905947) (lf 52232909905947)) (node (lf 17248821441) (lf 138001461477438) (lf 17248821441) (lf 17248821441))) (node (node (lf 1220740) (lf 15033171992) (lf 1220740) (lf 1220740)) (node (lf 9445602264933327044768) (lf 9150422824656682041388) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 12986944728738332016672) (lf 9371954915616207143002) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3440941) (lf 6272586614173472079880) (lf 3440941) (lf 3440941))) (node (node (lf 88255274414894044026257412) (lf 1144039658134208536) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933703852103) (lf 1144019866924613684) (lf 48933703852103) (lf 48933703852103)) (node (lf 109412288176133265261609002) (lf 1130494775330652172) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3440987) (lf 8781343810401557757964) (lf 3440987) (lf 3440987))) (node (node (lf 8707709976289488437388) (lf 12885770304) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893198023) (lf 954865382698156090) (lf 13893198023) (lf 13893198023)) (node (lf 958565) (lf 1103473179177041956) (lf 958565) (lf 958565)) (node (lf 2684551179) (lf 7453232287984164061210) (lf 2684551179) (lf 2684551179))))) (node (node (node (node (lf 1597573) (lf 13691347020) (lf 891800692518862880) (lf 1597573)) (node (lf 16040452263) (lf 119860995244116) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 8412616123096857378880) (lf 14295916739) (lf 14295916739)) (node (lf 2089211) (lf 1103512761596231716) (lf 2089211) (lf 2089211))) (node (node (lf 918828891447050372) (lf 1008916274136809479) (lf 108863999901766) (lf 918828891447050372)) (node (lf 9224227823600260169882) (lf 954875276826345512) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241869901) (lf 8412697194487219961932) (lf 6241869901) (lf 6241869901)) (node (lf 3244301) (lf 1130534361105285182) (lf 3244301) (lf 3244301))) (node (node (lf 119859250946186) (lf 1026915279751708696) (lf 119859250946186) (lf 119859250946186)) (node (lf 55530236715075) (lf 9371864818334892130348) (lf 55530236715075) (lf 55530236715075)) (node (lf 1876069) (lf 1117018059967381604) (lf 1876069) (lf 1876069)) (node (lf 3211583) (lf 828759097586614280) (lf 3211583) (lf 3211583))) (node (node (lf 26940786647049) (lf 17046683688) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410416455883) (lf 1117009263874179124) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438324303) (lf 1130500273425743892) (lf 69826438324303) (lf 69826438324303)) (node (lf 3408231) (lf 891813890684928012) (lf 3408231) (lf 3408231)))) (node (node (node (lf 11074084997) (lf 1138794) (lf 101166076330020) (lf 11074084997)) (node (lf 12953460909) (lf 136354475212896) (lf 12953460909) (lf 12953460909)) (node (lf 117112149942421) (lf 8412724209487914467392) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007229) (lf 137999850078246) (lf 2007229) (lf 2007229))) (node (node (lf 1695919) (lf 116555346771979) (lf 8781650085962545086532) (lf 1695919)) (node (lf 12953575599) (lf 1144034160575987752) (lf 12953575599) (lf 12953575599)) (node (lf 69825364451407) (lf 9371981929517390020684) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195163) (lf 1130525565549002822) (lf 3195163) (lf 3195163))) (node (node (lf 12886220944) (lf 900825483422728216) (lf 12886220944) (lf 12886220944)) (node (lf 125908377215173) (lf 1008900881645305900) (lf 125908377215173) (lf 125908377215173)) (node (lf 13208400242012121219142) (lf 1103472077786349576) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3227975) (lf 882780299124572168) (lf 3227975) (lf 3227975))) (node (node (lf 837765199746654346) (lf 13422362676) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 59928820162629) (lf 1117019159478976564) (lf 59928820162629) (lf 59928820162629)) (node (lf 2105583) (lf 1130511268944838682) (lf 2105583) (lf 2105583)) (node (lf 3359091) (lf 7305649324896429572116) (lf 3359091) (lf 3359091)))) (node (node (node (lf 40134926082057) (lf 918828887084204043) (lf 882806693175001126) (lf 40134926082057)) (node (lf 12819308723) (lf 954857684640038952) (lf 12819308723) (lf 12819308723)) (node (lf 48933972287513) (lf 8265096218100487585864) (lf 48933972287513) (lf 48933972287513)) (node (lf 1153061709118423230) (lf 1130534359763107882) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 10805715081) (lf 136348770959466) (lf 10805715081) (lf 10805715081)) (node (lf 106115691323553) (lf 981879282806980652) (lf 106115691323553) (lf 106115691323553)) (node (lf 1144037465621479630) (lf 9150611997831264501844) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3326247) (lf 5460866824533992112136) (lf 3326247) (lf 3326247))) (node (node (lf 15235080355) (lf 1026937269984591896) (lf 15235080355) (lf 15235080355)) (node (lf 12027736542807803314182) (lf 1035930175722176564) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16711999689) (lf 134699301863432) (lf 16711999689) (lf 16711999689)) (node (lf 3375445) (lf 7231790286609372577804) (lf 3375445) (lf 3375445))) (node (node (lf 95119232770189) (lf 125356808634426) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472097415308) (lf 900822187169611834) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056437) (lf 101165808181280) (lf 2056437) (lf 2056437)) (node (lf 3441021) (lf 7453367392674450538516) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1269899) (lf 918836587893719098) (lf 8191264189316566958122) (lf 1269899)) (node (lf 34638576050203) (lf 900822184887795752) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825608357357895706) (lf 1026930673317609544) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3252619) (lf 138002266783818) (lf 3252619) (lf 3252619))) (node (node (lf 14228299908) (lf 16643981336) (lf 14228299908) (lf 14228299908)) (node (lf 5033730115) (lf 8412580083304722071596) (lf 5033730115) (lf 5033730115)) (node (lf 123709958095008) (lf 9371972930014716657754) (lf 123709958095008) (lf 123709958095008)) (node (lf 3178801) (lf 720650712538939400) (lf 3178801) (lf 3178801))) (node (node (lf 125355869642914) (lf 136347495776280) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535120437257) (lf 1008916274136809524) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 1130507969470382092) (lf 1941613) (lf 1941613)) (node (lf 3162463) (lf 6493992581253686394892) (lf 3162463) (lf 3162463))) (node (node (lf 4228259887) (lf 116561655005256) (lf 4228259887) (lf 4228259887)) (node (lf 16040714439) (lf 8412697184591615311930) (lf 16040714439) (lf 16040714439)) (node (lf 2007269) (lf 1103478676735262756) (lf 2007269) (lf 2007269)) (node (lf 139646432641035) (lf 7305676349792728727578) (lf 139646432641035) (lf 139646432641035)))))) (node (node (node (node (node (lf 286725) (lf 11543863340) (lf 7453376403172240179226) (lf 286725)) (node (lf 4228243495) (lf 13422641224) (lf 4228243495) (lf 4228243495)) (node (lf 53331750395977) (lf 9150593969139103825978) (lf 53331750395977) (lf 53331750395977)) (node (lf 2039929) (lf 1130507971080994852) (lf 2039929) (lf 2039929))) (node (node (lf 9887797105876965343236) (lf 102261695397895) (lf 7305793455477668479024) (lf 9887797105876965343236)) (node (lf 11585104749883086422042) (lf 1144016568389681192) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610245066955) (lf 1117002666804592712) (lf 122610245066955) (lf 122610245066955)) (node (lf 3416479) (lf 134705074077790) (lf 3416479) (lf 3416479))) (node (node (lf 1261056276323049492) (lf 116553870016536) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 13624713411) (lf 8043681230626878980140) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 9372063002007264231514) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 7305649318299359805448) (lf 3375413) (lf 3375413))) (node (node (lf 1368103) (lf 12482723880) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 981896874993221684) (lf 13490512009) (lf 13490512009)) (node (lf 7315693613) (lf 137998105182220) (lf 7315693613) (lf 7315693613)) (node (lf 3408225) (lf 738667310071709708) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1089541) (lf 14630469643) (lf 7453250307880231714852) (lf 1089541)) (node (lf 35737416605737) (lf 136353669906516) (lf 35737416605737) (lf 35737416605737)) (node (lf 48933972369429) (lf 918839884214009920) (lf 48933972369429) (lf 48933972369429)) (node (lf 1711434936395595868) (lf 134702523793446) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 385035) (lf 1144024265844047944) (lf 7305793463174249873470) (lf 385035)) (node (lf 1564735) (lf 1008922871206674472) (lf 1564735) (lf 1564735)) (node (lf 15101305051) (lf 8412724216084984234060) (lf 15101305051) (lf 15101305051)) (node (lf 3211535) (lf 134703328395332) (lf 3211535) (lf 3211535))) (node (node (lf 6375596059) (lf 116553870114840) (lf 6375596059) (lf 6375596059)) (node (lf 55531042086981) (lf 954857686116761644) (lf 55531042086981) (lf 55531042086981)) (node (lf 13134604253569890156580) (lf 137999716098084) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3408193) (lf 882806691161735176) (lf 3408193) (lf 3408193))) (node (node (lf 58827831877675) (lf 112161729380396) (lf 58827831877675) (lf 58827831877675)) (node (lf 981897982156300426) (lf 119853881704500) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 13503584176538449985582) (lf 137998642118676) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3441003) (lf 891789697402585100) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11074183301) (lf 94560953106443) (lf 882795692824231972) (lf 11074183301)) (node (lf 3959857203) (lf 139653278580836) (lf 3959857203) (lf 3959857203)) (node (lf 9003002017000365523092) (lf 9371972915721065496640) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089087) (lf 1130500274902138922) (lf 2089087) (lf 2089087))) (node (node (lf 3288473613) (lf 119853881704459) (lf 3288473613) (lf 3288473613)) (node (lf 17114325167) (lf 1117018059967332392) (lf 17114325167) (lf 17114325167)) (node (lf 12913288357382577569822) (lf 8412697198885266473044) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211553) (lf 1130525565817438282) (lf 3211553) (lf 3211553))) (node (node (lf 2617548835) (lf 918844280247222296) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182341) (lf 9150611975841031946284) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007335) (lf 1103478674856214536) (lf 15504007335) (lf 15504007335)) (node (lf 3244363) (lf 1071931485487497224) (lf 3244363) (lf 3244363))) (node (node (lf 26941055131661) (lf 15301640244) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939107644646129676) (lf 8043645209526441345082) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1007735) (lf 1130525562596212762) (lf 1007735) (lf 1007735)) (node (lf 3408249) (lf 8781388850795878055956) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9664798852) (lf 1026915279751708683) (lf 999900283486847014) (lf 9664798852)) (node (lf 1515687) (lf 94565113888808) (lf 1515687) (lf 1515687)) (node (lf 66526426767385) (lf 9371900862525073948744) (lf 66526426767385) (lf 66526426767385)) (node (lf 17249067233) (lf 1130514568956166192) (lf 17249067233) (lf 17249067233))) (node (node (lf 3422773267) (lf 426008) (lf 3422773267) (lf 3422773267)) (node (lf 106115557105825) (lf 1116987273641361452) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332690018337) (lf 1117009263874359380) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195179) (lf 6124985639985762959368) (lf 3195179) (lf 3195179))) (node (node (lf 55528894275619) (lf 1026940568519524376) (lf 55528894275619) (lf 55528894275619)) (node (lf 15503777987) (lf 918839882200645684) (lf 15503777987) (lf 15503777987)) (node (lf 61030211084387) (lf 1130534357481406472) (lf 61030211084387) (lf 61030211084387)) (node (lf 3539285) (lf 8191020978444014092300) (lf 3539285) (lf 3539285))) (node (node (lf 103915460010125) (lf 109964048269376) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449747535) (lf 8412634134196832010298) (lf 7449747535) (lf 7449747535)) (node (lf 2056403) (lf 137999447359520) (lf 2056403) (lf 2056403)) (node (lf 3383707) (lf 909808493958610964) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548875) (lf 12482723851) (lf 7453250305681208459296) (lf 548875)) (node (lf 11879702695) (lf 119860458373196) (lf 11879702695) (lf 11879702695)) (node (lf 12396644407632502259728) (lf 1035930175990972474) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 206716307144792) (lf 1130514568150859812) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 112709673787525) (lf 1144016569262653498) (lf 104465953390654) (lf 112709673787525)) (node (lf 105015911276699) (lf 1116998268757737512) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956933029675162) (lf 8265096220299510841420) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178761) (lf 1130511271360757822) (lf 3178761) (lf 3178761))) (node (node (lf 50031738707987) (lf 94561490010136) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161600707) (lf 9371846803936382615596) (lf 14161600707) (lf 14161600707)) (node (lf 7181492323) (lf 1035951066711900256) (lf 7181492323) (lf 7181492323)) (node (lf 3506485) (lf 7305658325498614562824) (lf 3506485) (lf 3506485))) (node (node (lf 10847144907794593103878) (lf 14227767336) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979623499) (lf 112157300195380) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941709) (lf 1130488178797658132) (lf 1941709) (lf 1941709)) (node (lf 3375461) (lf 828753600296828940) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630585349) (lf 15033524320) (lf 7305703376888051138596) (lf 4630585349)) (node (lf 11215908654132681342992) (lf 126458467762266) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48933972254741) (lf 8265096213702441074752) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056381) (lf 1103489671985922086) (lf 2056381) (lf 2056381))) (node (node (lf 647215) (lf 1035940073810214988) (lf 891817185730150462) (lf 647215)) (node (lf 69823216705583) (lf 1117009263874179112) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101305037) (lf 9371954907919625748556) (lf 15101305037) (lf 15101305037)) (node (lf 3326223) (lf 1103512763743715396) (lf 3326223) (lf 3326223))) (node (node (lf 53330676293657) (lf 126450682724376) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111478853827) (lf 8412697176895033917484) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789605) (lf 138001997799494) (lf 15369789605) (lf 15369789605)) (node (lf 3178821) (lf 101164197281800) (lf 3178821) (lf 3178821))) (node (node (lf 90068884532267570048622602) (lf 125355869110316) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921925) (lf 1035951066443415604) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911023) (lf 1130493676758532122) (lf 16040911023) (lf 16040911023)) (node (lf 3342701) (lf 720657310145576980) (lf 3342701) (lf 3342701)))) (node (node (node (lf 73735) (lf 125351036780555) (lf 90165859713060) (lf 73735)) (node (lf 1466531) (lf 16643981418) (lf 1466531) (lf 1466531)) (node (lf 1728711) (lf 8043699260418551283784) (lf 1728711) (lf 1728711)) (node (lf 14093884496544902529118) (lf 1130511270018580522) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5435957257) (lf 1026943867054456843) (lf 5435957257) (lf 5435957257)) (node (lf 175926223028272) (lf 136347495776296) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321423) (lf 8412724220483030745172) (lf 15101321423) (lf 15101321423)) (node (lf 3195173) (lf 138003608223824) (lf 3195173) (lf 3195173))) (node (node (lf 3422904355) (lf 109958276907032) (lf 3422904355) (lf 3422904355)) (node (lf 8412670170696942895236) (lf 1116987273641803820) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143297191) (lf 1103486371437723656) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490125) (lf 5903624713299868942348) (lf 3490125) (lf 3490125))) (node (node (lf 11068262641749675245580) (lf 17046683700) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121509793800333) (lf 9371810782835944980538) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007715) (lf 1130493677161185312) (lf 1007715) (lf 1007715)) (node (lf 3506553) (lf 765693306419363860) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13422952585) (lf 105562444922932) (lf 828759099868315690) (lf 13422952585)) (node (lf 1564839) (lf 116553870114856) (lf 1564839) (lf 1564839)) (node (lf 52233044189211) (lf 9150566955237920948296) (lf 52233044189211) (lf 52233044189211)) (node (lf 17249018049) (lf 1103503966308384816) (lf 17249018049) (lf 17249018049))) (node (node (lf 46732801155093) (lf 13690830872) (lf 46732801155093) (lf 46732801155093)) (node (lf 9445602264933595545776) (lf 7527109346167288709164) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 12986944728738600517712) (lf 8486511200076538052698) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326251) (lf 7305577260705321746440) (lf 3326251) (lf 3326251))) (node (node (lf 55528894341157) (lf 1117015860944044056) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453701) (lf 1026926274868150324) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076604459) (lf 1130491476795719692) (lf 61030076604459) (lf 61030076604459)) (node (lf 3277145) (lf 6272586616372495335436) (lf 3277145) (lf 3277145))) (node (node (lf 8707655931444491223180) (lf 123158187999296) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989319) (lf 9371864826031473524794) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 1103503965234642976) (lf 1728691) (lf 1728691)) (node (lf 3539327) (lf 7453223280784909303834) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13422362635) (lf 101165807894560) (lf 77978150488493595035746308)) (node (lf 12819226795) (lf 13691076684) (lf 12819226795) (lf 12819226795)) (node (lf 6107586579) (lf 9372062984415078187066) (lf 6107586579) (lf 6107586579)) (node (lf 1007723) (lf 137999715860516) (lf 1007723) (lf 1007723))) (node (node (lf 918813498284261508) (lf 1116998270033264704) (lf 107764488273988) (lf 918813498284261508)) (node (lf 9224227824150620029082) (lf 1008916274136809512) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810525) (lf 9150539935839179931724) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 134702925807678) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957989897410068490) (lf 954857684640038936) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8338874188302428700867) (lf 8412634126500250615852) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007363) (lf 9372063005305799114848) (lf 15504007363) (lf 15504007363)) (node (lf 3440955) (lf 7453250292487068925960) (lf 3440955) (lf 3440955))) (node (node (lf 26940786663461) (lf 15435874344) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385855918090) (lf 1026937269984591924) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906480301) (lf 1130494775867523092) (lf 15906480301) (lf 15906480301)) (node (lf 3506533) (lf 7453277316283856453644) (lf 3506533) (lf 3506533)))) (node (node (node (lf 4630683653) (lf 15436177510) (lf 891813892295540772) (lf 4630683653)) (node (lf 11879702701) (lf 125359358771296) (lf 11879702701) (lf 11879702701)) (node (lf 102762974708232082422267924) (lf 8265123235300205346880) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2105533) (lf 134701315129382) (lf 2105533) (lf 2105533))) (node (node (lf 1695889) (lf 1117004867103031372) (lf 909834882237677636) (lf 1695889)) (node (lf 12953575611) (lf 1035947767908483112) (lf 12953575611) (lf 12953575611)) (node (lf 53332690034767) (lf 9371972922318135263308) (lf 53332690034767) (lf 53332690034767)) (node (lf 3490073) (lf 138001997496390) (lf 3490073) (lf 3490073))) (node (node (lf 10625756967207516225552) (lf 918836583665713176) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 117111747322053) (lf 9371927868729675431980) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 1130488177992351752) (lf 1892455) (lf 1892455)) (node (lf 3342661) (lf 855758701360300040) (lf 3342661) (lf 3342661))) (node (node (lf 102815948431523) (lf 139649520484396) (lf 102815948431523) (lf 102815948431523)) (node (lf 51132458688581) (lf 1035953265466703924) (lf 51132458688581) (lf 51132458688581)) (node (lf 140203773452463) (lf 1130500273828397082) (lf 140203773452463) (lf 140203773452463)) (node (lf 3309935) (lf 828752501322055700) (lf 3309935) (lf 3309935)))) (node (node (node (lf 22541666164741) (lf 9329000488) (lf 7305703377987562766374) (lf 22541666164741)) (node (lf 1387172460461703188) (lf 837764092583575592) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526963769429) (lf 9150503904843137646664) (lf 66526963769429) (lf 66526963769429)) (node (lf 140203773386943) (lf 138000118448170) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 9731940489) (lf 1144039658134208523) (lf 9731940489) (lf 9731940489)) (node (lf 106115691421857) (lf 900814488306352172) (lf 106115691421857) (lf 106115691421857)) (node (lf 17114587355) (lf 9371954912317672259668) (lf 17114587355) (lf 17114587355)) (node (lf 3227943) (lf 138003608223832) (lf 3227943) (lf 3227943))) (node (node (lf 15235063971) (lf 1026932871938015256) (lf 15235063971) (lf 15235063971)) (node (lf 56629748359235) (lf 981886979388424244) (lf 56629748359235) (lf 56629748359235)) (node (lf 15504023753) (lf 1103490769484300296) (lf 15504023753) (lf 15504023753)) (node (lf 3260753) (lf 6493920523659648335884) (lf 3260753) (lf 3260753))) (node (node (lf 97318390292645) (lf 116560715481146) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062962225558880396) (lf 8265042167208377647162) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811059) (lf 1130496975696117792) (lf 811059) (lf 811059)) (node (lf 3375485) (lf 101165002588180) (lf 3375485) (lf 3375485)))) (node (node (node (lf 352267) (lf 136348770959412) (lf 7453367404769078444074) (lf 352267)) (node (lf 1531963) (lf 126450682724392) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 9150593976835685220424) (lf 52232909840411) (lf 52232909840411)) (node (lf 3187075) (lf 134703329247300) (lf 3187075) (lf 3187075))) (node (node (lf 14228299908) (lf 15301640216) (lf 14228299908) (lf 14228299908)) (node (lf 9445602263833815416992) (lf 7527136367765052981292) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 12986944727638820388896) (lf 8486529214475047567450) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3457325) (lf 828750301493461000) (lf 3457325) (lf 3457325))) (node (node (lf 125905692565667) (lf 126450951569432) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453641) (lf 918844280247222324) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288176133265261412394) (lf 1130496974353940492) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3473755) (lf 828750301761896460) (lf 3473755) (lf 3473755))) (node (node (lf 1433647) (lf 136352327729216) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 9150539925943575281722) (lf 14966972619) (lf 14966972619)) (node (lf 958549) (lf 1130494776941264932) (lf 958549) (lf 958549)) (node (lf 109960491499544) (lf 6494019610548032061466) (lf 109960491499544) (lf 109960491499544))))) (node (node (node (node (lf 1335435) (lf 14227767303) (lf 909815091565248544) (lf 1335435)) (node (lf 16040583343) (lf 123159530176596) (lf 16040583343) (lf 16040583343)) (node (lf 1794259) (lf 9150485886046581620800) (lf 1794259) (lf 1794259)) (node (lf 2056411) (lf 1130534359360454692) (lf 2056411) (lf 2056411))) (node (node (lf 139275) (lf 1008916277022687304) (lf 111063023091786) (lf 139275)) (node (lf 12953559227) (lf 981896874993221672) (lf 12953559227) (lf 12953559227)) (node (lf 6510321749) (lf 8486484170782192386124) (lf 6510321749) (lf 6510321749)) (node (lf 3260685) (lf 1103490773510832196) (lf 3260685) (lf 3260685))) (node (node (lf 2214846491) (lf 1035922479140667416) (lf 2214846491) (lf 2214846491)) (node (lf 55530505150531) (lf 8043735273822407524396) (lf 55530505150531) (lf 55530505150531)) (node (lf 59930162274341) (lf 1144039658134257764) (lf 59930162274341) (lf 59930162274341)) (node (lf 3277119) (lf 7231916385199915925512) (lf 3277119) (lf 3277119))) (node (node (lf 1333091880732508196) (lf 11543150636) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 120410282221763) (lf 1144030862041055284) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438324271) (lf 134702523645972) (lf 69826438324271) (lf 69826438324271)) (node (lf 3424615) (lf 909828289194442764) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221568645) (lf 16643981323) (lf 999900283352629284) (lf 13221568645)) (node (lf 11879686289) (lf 139653010145376) (lf 11879686289) (lf 11879686289)) (node (lf 121510330671253) (lf 8486511185782886891584) (lf 121510330671253) (lf 121510330671253)) (node (lf 1941725) (lf 1103503965637296166) (lf 1941725) (lf 1941725))) (node (node (lf 113261375783050) (lf 1144030862041055243) (lf 108857557385286) (lf 113261375783050)) (node (lf 17114341567) (lf 1026943867054456872) (lf 17114341567) (lf 17114341567)) (node (lf 69825364451359) (lf 1117004865827848268) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244315) (lf 1130534361642156102) (lf 3244315) (lf 3244315))) (node (node (lf 15033704592) (lf 918839882200645656) (lf 15033704592) (lf 15033704592)) (node (lf 117111478853765) (lf 9150593961442522431532) (lf 117111478853765) (lf 117111478853765)) (node (lf 13208400242012121219110) (lf 1130493675550572552) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3260743) (lf 882780299661443080) (lf 3260743) (lf 3260743))) (node (node (lf 837764100167843978) (lf 13690830900) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535388872717) (lf 1144040757645852724) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958065) (lf 1130512368456482842) (lf 1958065) (lf 1958065)) (node (lf 3391859) (lf 7453223277486374420500) (lf 3391859) (lf 3391859)))) (node (node (node (lf 79790579942186610048679940) (lf 918828891312324652) (lf 891813892429758502) (lf 79790579942186610048679940)) (node (lf 12416606375) (lf 981879282806915112) (lf 12416606375) (lf 12416606375)) (node (lf 66526426865689) (lf 8412670170690432434248) (lf 66526426865689) (lf 66526426865689)) (node (lf 9445881521099197104318) (lf 134702523875376) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11879456905) (lf 139646433312779) (lf 11879456905) (lf 11879456905)) (node (lf 141300197744817) (lf 1008900880973856812) (lf 141300197744817) (lf 141300197744817)) (node (lf 1843297) (lf 9371972926716181774420) (lf 1843297) (lf 1843297)) (node (lf 3408169) (lf 6051162634893771505672) (lf 3408169) (lf 3408169))) (node (node (lf 12013887651) (lf 1035944469373550616) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106405347334) (lf 102261695397940) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2040037) (lf 137997836746760) (lf 2040037) (lf 2040037)) (node (lf 3391829) (lf 7305577262904345001996) (lf 3391829) (lf 3391829))) (node (node (lf 103915728511141) (lf 126456320278586) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 9150485882748046737466) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 138001058627616) (lf 2007267) (lf 2007267)) (node (lf 3473789) (lf 882786896194338836) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1400971) (lf 981886982677020730) (lf 909828291610361904) (lf 1400971)) (node (lf 32439015923739) (lf 918836583665713192) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584816600607743361050) (lf 9150611991234194735176) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293443) (lf 16443179088) (lf 3293443) (lf 3293443))) (node (node (lf 18143619751945) (lf 17046683672) (lf 18143619751945) (lf 18143619751945)) (node (lf 5033746499) (lf 864785693569187884) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214564941984) (lf 1035947768177016922) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211569) (lf 720650713075810312) (lf 3211569) (lf 3211569))) (node (node (lf 1026915284114751620) (lf 139646433312792) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166948361) (lf 1026930672914726964) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742821) (lf 1103489670241091596) (lf 7315742821) (lf 7315742821)) (node (lf 3244383) (lf 828752500785184780) (lf 3244383) (lf 3244383))) (node (node (lf 7449485359) (lf 119860189937736) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 8486484160886587736122) (lf 16040845519) (lf 16040845519)) (node (lf 2007253) (lf 1130500274499485732) (lf 2007253) (lf 2007253)) (node (lf 327687) (lf 7453250302382673575962) (lf 327687) (lf 327687)))))) (node (node (node (node (node (lf 548869) (lf 425995) (lf 828752502127362080) (lf 548869)) (node (lf 7449468967) (lf 136352864600136) (lf 7449468967) (lf 7449468967)) (node (lf 101553310987325458780586000) (lf 9371954898024021098554) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1693419988264583256) (lf 1103489671851704356) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 81000834017446539126980612) (lf 102261695397899) (lf 882802289357127728) (lf 81000834017446539126980612)) (node (lf 105016045559963) (lf 1026926274868150312) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245066907) (lf 1144024264971468872) (lf 122610245066907) (lf 122610245066907)) (node (lf 3449251) (lf 138003608961118) (lf 3449251) (lf 3449251))) (node (node (lf 10330573015638421438472) (lf 119852807553048) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 14161584323) (lf 8412616112101741101100) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 8486529217773582450784) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 738665111048454152) (lf 3391797) (lf 3391797))) (node (node (lf 10846892702916925472774) (lf 12885426216) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13490495625) (lf 1008918473160097844) (lf 13490495625) (lf 13490495625)) (node (lf 7315497005) (lf 137998105247756) (lf 7315497005) (lf 7315497005)) (node (lf 3440993) (lf 738667310608580620) (lf 3440993) (lf 3440993)))) (node (node (node (lf 872488965) (lf 14630871130) (lf 765702102512386084) (lf 872488965)) (node (lf 35737416572945) (lf 139652204838996) (lf 35737416572945) (lf 35737416572945)) (node (lf 51132995625029) (lf 9150503900445091135552) (lf 51132995625029) (lf 51132995625029)) (node (lf 2105595) (lf 138001058676774) (lf 2105595) (lf 2105595))) (node (node (lf 647179) (lf 981896878281670732) (lf 882809985938522174) (lf 647179)) (node (lf 69823350956091) (lf 1026937269984591912) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832853205) (lf 8486511192379956658252) (lf 14832853205) (lf 14832853205)) (node (lf 3244303) (lf 138001863278660) (lf 3244303) (lf 3244303))) (node (node (lf 6375858207) (lf 119852807651352) (lf 6375858207) (lf 6375858207)) (node (lf 97926090784102505085681668) (lf 9150539918246993887276) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076771388835266596) (lf 138000521404464) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440961) (lf 891813890416492552) (lf 3440961) (lf 3440961))) (node (node (lf 58827831894059) (lf 116559775957036) (lf 58827831894059) (lf 58827831894059)) (node (lf 981896882577490058) (lf 1117012562409111604) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 13503584176538181550126) (lf 1103503964429336596) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3457387) (lf 6051225691885624573972) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221666949) (lf 94567328481320) (lf 891802891542118436) (lf 13221666949)) (node (lf 3557187619) (lf 15435907174) (lf 3557187619) (lf 3557187619)) (node (lf 1098999269653250196) (lf 9371981922920320254016) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69826975227999) (lf 138001058709546) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 5435957261) (lf 119856096428122) (lf 5435957261) (lf 5435957261)) (node (lf 1144019871287689390) (lf 1144039658134208552) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 15101321435) (lf 8486484175180238897236) (lf 15101321435) (lf 15101321435)) (node (lf 3244321) (lf 1130534361910591562) (lf 3244321) (lf 3244321))) (node (node (lf 2885984291) (lf 954873077803057176) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167502018) (lf 9371972904725949218860) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911047) (lf 1130500272620437512) (lf 16040911047) (lf 16040911047)) (node (lf 3293515) (lf 999873890375893000) (lf 3293515) (lf 3293515))) (node (node (lf 59926672416811) (lf 15435874356) (lf 59926672416811) (lf 59926672416811)) (node (lf 121509793849541) (lf 8265006138411358617658) (lf 121509793849541) (lf 121509793849541)) (node (lf 974947) (lf 1130534358689366042) (lf 974947) (lf 974947)) (node (lf 3424633) (lf 6494001592850987663380) (lf 3424633) (lf 3424633)))) (node (node (node (lf 109960827576452) (lf 94565113888779) (lf 1071957877524906022) (lf 109960827576452)) (node (lf 12819259559) (lf 1116987273641295912) (lf 12819259559) (lf 12819259559)) (node (lf 12691792317210304249880) (lf 8265123239698251857992) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17249067201) (lf 134701986218032) (lf 17249067201) (lf 17249067201))) (node (node (lf 5570256915) (lf 12482723864) (lf 5570256915) (lf 5570256915)) (node (lf 106115288670369) (lf 1144008871808237612) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332689952801) (lf 1144030862041235540) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244331) (lf 6493920521460625080328) (lf 3244331) (lf 3244331))) (node (node (lf 29140078370853) (lf 1026943867054456856) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503843527) (lf 954868679756480564) (lf 15503843527) (lf 15503843527)) (node (lf 61030211084363) (lf 1103463281961631756) (lf 61030211084363) (lf 61030211084363)) (node (lf 3178841) (lf 8781316788803793485836) (lf 3178841) (lf 3178841))) (node (node (lf 130303739076749) (lf 112163071557696) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 8486421110491804434490) (lf 5302214727) (lf 5302214727)) (node (lf 2056371) (lf 134700912541728) (lf 2056371) (lf 2056371)) (node (lf 3408255) (lf 828750302701420570) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 286739) (lf 12483387450) (lf 882806692772347936) (lf 286739)) (node (lf 12819243183) (lf 123158993305676) (lf 12819243183) (lf 12819243183)) (node (lf 12396644407632368042000) (lf 9371981919621785370682) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 140754200461496) (lf 134701180911652) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 112711552868493) (lf 900825487919087680) (lf 891820490707484740) (lf 112711552868493)) (node (lf 105015911211163) (lf 1144019866924613672) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029609626) (lf 8412670172889455689804) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211529) (lf 1130512370872401982) (lf 3211529) (lf 3211529))) (node (node (lf 10404224882845061103626) (lf 837764092583575576) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 15235342531) (lf 7822338316140471222316) (lf 15235342531) (lf 15235342531)) (node (lf 15504023779) (lf 9150621011627589025888) (lf 15504023779) (lf 15504023779)) (node (lf 3522869) (lf 747672310840082440) (lf 3522869) (lf 3522869))) (node (node (lf 15503515811) (lf 14630469672) (lf 15503515811) (lf 15503515811)) (node (lf 58829979607107) (lf 1117004865827602484) (lf 58829979607107) (lf 58829979607107)) (node (lf 1941677) (lf 1130491477332590612) (lf 1941677) (lf 1941677)) (node (lf 3391845) (lf 7453232280287582666764) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1409392645) (lf 15301640203) (lf 792723699739787300) (lf 1409392645)) (node (lf 11215908654132681310224) (lf 14630600794) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 51132995510293) (lf 8412670166292385923136) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105589) (lf 1130511269750145062) (lf 2105589) (lf 2105589))) (node (node (lf 81605370723245044590002182) (lf 112157300195339) (lf 104459510874174) (lf 81605370723245044590002182)) (node (lf 11732417495893935505438) (lf 1144030862041055272) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14832804045) (lf 8486529206778466173004) (lf 14832804045) (lf 14832804045)) (node (lf 3195157) (lf 1130534361507938372) (lf 3195157) (lf 3195157))) (node (node (lf 53330676293649) (lf 7113965592) (lf 53330676293649) (lf 53330676293649)) (node (lf 117111747289283) (lf 8486484153190006341676) (lf 117111747289283) (lf 117111747289283)) (node (lf 125909316706469) (lf 1130480481410842632) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195205) (lf 1071957875511640072) (lf 3195205) (lf 3195205))) (node (node (lf 90068884532267569981440010) (lf 126455380754476) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132727140427) (lf 123152416636980) (lf 51132727140427) (lf 51132727140427)) (node (lf 17114718415) (lf 1130494776270176282) (lf 17114718415) (lf 17114718415)) (node (lf 3211631) (lf 6125057704176870785044) (lf 3211631) (lf 3211631)))) (node (node (node (lf 319495) (lf 125353654517800) (lf 828755801064947750) (lf 319495)) (node (lf 12550824099) (lf 17046683754) (lf 12550824099) (lf 12550824099)) (node (lf 1827015) (lf 8412634141893413404744) (lf 1827015) (lf 1827015)) (node (lf 14093884496544902529086) (lf 1130512369530224682) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3288604689) (lf 123152416636939) (lf 3288604689) (lf 3288604689)) (node (lf 175926223028256) (lf 139646433312808) (lf 175926223028256) (lf 175926223028256)) (node (lf 17114603743) (lf 8486511196778003169364) (lf 17114603743) (lf 17114603743)) (node (lf 3227941) (lf 134706147213392) (lf 3227941) (lf 3227941))) (node (node (lf 11208532131) (lf 1117002666804314136) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 1144008871808679980) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1071983720075411622) (lf 1130507969201946632) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3178833) (lf 6051198665889813790732) (lf 3178833) (lf 3178833))) (node (node (lf 11068532859376786292772) (lf 105565599039546) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130305886822541) (lf 7527172404258653405242) (lf 130305886822541) (lf 130305886822541)) (node (lf 1007699) (lf 1103473178908606496) (lf 1007699) (lf 1007699)) (node (lf 3539321) (lf 792714904183635988) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1138699) (lf 125351036878859) (lf 7453277332776530870314) (lf 1138699)) (node (lf 104465954128038) (lf 119852807651368) (lf 104465954128038) (lf 104465954128038)) (node (lf 51133398212635) (lf 9371927884122838220872) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105569) (lf 1130525564072607792) (lf 2105569) (lf 2105569))) (node (node (lf 46732801122309) (lf 14227767320) (lf 46732801122309) (lf 46732801122309)) (node (lf 9445602264933595545760) (lf 8043618180232095678508) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 12986944728738600517664) (lf 1008926170412744794) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3375405) (lf 666607517010395144) (lf 3375405) (lf 3375405))) (node (node (lf 55528894275589) (lf 1144037459110920216) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933166964805) (lf 1035933474257109044) (lf 48933166964805) (lf 48933166964805)) (node (lf 58830516477995) (lf 1103472078054785036) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359067) (lf 7305604284502109274124) (lf 3359067) (lf 3359067))) (node (node (lf 8707709976289488486540) (lf 125357211287616) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731143) (lf 8265096210403906191418) (lf 7449731143) (lf 7449731143)) (node (lf 1126034062429536434) (lf 1130525562998865952) (lf 1126034062429536434) (lf 1126034062429536434)) (node (lf 196619) (lf 6272640667264605274138) (lf 196619) (lf 196619))))) (node (node (node (node (lf 1138821) (lf 13422911560) (lf 7305793446681575456800) (lf 1138821)) (node (lf 16040452267) (lf 136353133035596) (lf 16040452267) (lf 16040452267)) (node (lf 1745107) (lf 7822320312737077985344) (lf 1745107) (lf 1745107)) (node (lf 1007707) (lf 1103503965503078436) (lf 1007707) (lf 1007707))) (node (node (lf 7527046280383705464964) (lf 918844284475113544) (lf 909835988728627270) (lf 7527046280383705464964)) (node (lf 9224227824150619963546) (lf 1117002666804314152) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510321755) (lf 9371900864724097204300) (lf 6510321755) (lf 6510321755)) (node (lf 3178765) (lf 138001460691006) (lf 3178765) (lf 3178765))) (node (node (lf 12483518602) (lf 981879282806915096) (lf 12483518602) (lf 12483518602)) (node (lf 1613893) (lf 918828889097732140) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 9150621013826612281444) (lf 15504007331) (lf 15504007331)) (node (lf 3473723) (lf 765686708812726280) (lf 3473723) (lf 3473723))) (node (node (lf 22542605918217) (lf 868392) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385788735498) (lf 1035944469373550644) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 1103475377126588436) (lf 1957999) (lf 1957999)) (node (lf 3539301) (lf 792710506137124876) (lf 3539301) (lf 3539301)))) (node (node (node (lf 9463472261) (lf 868359) (lf 909828290805055524) (lf 9463472261)) (node (lf 12953460911) (lf 126458870415456) (lf 12953460911) (lf 12953460911)) (node (lf 102762974726246480931749908) (lf 8412697187890150195264) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007277) (lf 137999850012710) (lf 2007277) (lf 2007277))) (node (node (lf 1433739) (lf 1026937269984591883) (lf 107758045757508) (lf 1433739)) (node (lf 106115691405487) (lf 119853881704488) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825498701915) (lf 1035940071595622476) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522841) (lf 134703462678598) (lf 3522841) (lf 3522841))) (node (node (lf 87046201075363972919787536) (lf 1035930175722176536) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907840344261) (lf 8412724198492798189612) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029808136231) (lf 1103469878763061256) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162439) (lf 855758701897170952) (lf 3162439) (lf 3162439))) (node (node (lf 6862972516324592599178) (lf 12482723892) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 59928551710789) (lf 1117018059967332404) (lf 59928551710789) (lf 59928551710789)) (node (lf 1144045712428351662) (lf 138001058578458) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3342703) (lf 7010501419716539875348) (lf 3342703) (lf 3342703)))) (node (node (node (lf 22541666230281) (lf 136348770959400) (lf 792724799788285990) (lf 22541666230281)) (node (lf 11363716796102272647188) (lf 864785690750451752) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332287332377) (lf 9371864833728054919240) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153061709118554334) (lf 138000118513706) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 10805715085) (lf 1117019160754192486) (lf 10805715085) (lf 10805715085)) (node (lf 106115691389105) (lf 918828887084269612) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202699612367) (lf 8486529211176512684116) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260711) (lf 138004682096728) (lf 3260711) (lf 3260711))) (node (node (lf 11476983971) (lf 1117004865827602456) (lf 11476983971) (lf 11476983971)) (node (lf 12027628456416746422278) (lf 1008908577555300404) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2040039) (lf 1130512367248523272) (lf 2040039) (lf 2040039)) (node (lf 3293521) (lf 828743704692031500) (lf 3293521) (lf 3293521))) (node (node (lf 103915728511147) (lf 119859250413626) (lf 103915728511147) (lf 103915728511147)) (node (lf 1062970472097464460) (lf 8412616119798322495546) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 679987) (lf 1130500274231050272) (lf 679987) (lf 679987)) (node (lf 3391869) (lf 855765298966937620) (lf 3391869) (lf 3391869)))) (node (node (node (lf 614411) (lf 139646432870411) (lf 882798990822244394) (lf 614411)) (node (lf 34638576115755) (lf 136347495333928) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825608357357961290) (lf 9371954905720602493000) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195139) (lf 134703463465030) (lf 3195139) (lf 3195139))) (node (node (lf 1736853) (lf 15435874328) (lf 1736853) (lf 1736853)) (node (lf 1597507) (lf 7822284272944942678060) (lf 1597507) (lf 1597507)) (node (lf 123710025212065) (lf 1026940568922259546) (lf 123710025212065) (lf 123710025212065)) (node (lf 3506477) (lf 7231844327605877866504) (lf 3506477) (lf 3506477))) (node (node (lf 125905692565637) (lf 1117019159478976536) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964745) (lf 954873077803057204) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288167125515646877738) (lf 1130500272888872972) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3490139) (lf 6125057699778824273932) (lf 3490139) (lf 3490139))) (node (node (lf 3288719403) (lf 139650862661696) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 9371900854828492554298) (lf 16040714443) (lf 16040714443)) (node (lf 958517) (lf 1103475378200330276) (lf 958517) (lf 958517)) (node (lf 123154631229464) (lf 828755800259641370) (lf 123154631229464) (lf 123154631229464))))) (node (node (node (node (lf 1597579) (lf 14227767307) (lf 828753601907441700) (lf 1597579)) (node (lf 1450033) (lf 125358553464916) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 9371846814931498893376) (lf 1728707) (lf 1728707)) (node (lf 2056379) (lf 1130496976098770982) (lf 2056379) (lf 2056379))) (node (node (lf 253969) (lf 109960491778120) (lf 12348751952) (lf 253969)) (node (lf 12685107373) (lf 1026932871938015272) (lf 12685107373) (lf 12685107373)) (node (lf 6510321741) (lf 981896876067078220) (lf 6510321741) (lf 6510321741)) (node (lf 3293453) (lf 1130512371275055172) (lf 3293453) (lf 3293453))) (node (node (lf 4228128799) (lf 1116987273641295896) (lf 4228128799) (lf 4228128799)) (node (lf 46734412161093) (lf 8265096202707324796972) (lf 46734412161093) (lf 46734412161093)) (node (lf 13134604257418382426180) (lf 9372063007504822370404) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3309887) (lf 7305703361494888349704) (lf 3309887) (lf 3309887))) (node (node (lf 1333088032240467976) (lf 102266124582956) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 981897982156300482) (lf 1008926169741606964) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 69826438291535) (lf 134700107169812) (lf 69826438291535) (lf 69826438291535)) (node (lf 3457383) (lf 101164465651724) (lf 3457383) (lf 3457383)))) (node (node (node (lf 10000375941) (lf 16644137080) (lf 1071957877390688292) (lf 10000375941)) (node (lf 12953460881) (lf 126459138850916) (lf 12953460881) (lf 12953460881)) (node (lf 1098999269653364932) (lf 9150593972437638709312) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1941693) (lf 1130525563401519142) (lf 1941693) (lf 1941693))) (node (node (lf 1187857) (lf 1008926172627337306) (lf 1187857) (lf 1187857)) (node (lf 140200686117039) (lf 1035951066443415592) (lf 140200686117039) (lf 140200686117039)) (node (lf 12913153249393756454942) (lf 1144026463994724428) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277083) (lf 134703731048522) (lf 3277083) (lf 3277083))) (node (node (lf 15033958561) (lf 954868679756480536) (lf 15033958561) (lf 15033958561)) (node (lf 125908377247941) (lf 9371954890327439704108) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400242012120989734) (lf 1103473177297993736) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3293511) (lf 891787498379329544) (lf 3293511) (lf 3293511))) (node (node (lf 837765199679471754) (lf 14227767348) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59928820162573) (lf 136347495776308) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941681) (lf 1130514567479771162) (lf 1941681) (lf 1941681)) (node (lf 3424627) (lf 738671708118220820) (lf 3424627) (lf 3424627)))) (node (node (node (lf 79791760533807327459983364) (lf 954857684640038923) (lf 909828290939273254) (lf 79791760533807327459983364)) (node (lf 1515699) (lf 1008900880973791272) (lf 1515699) (lf 1515699)) (node (lf 66526963769417) (lf 8486457146985404858440) (lf 66526963769417) (lf 66526963769417)) (node (lf 1148555359906676926) (lf 138001058758704) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 11879587985) (lf 1144050654123114616) (lf 11879587985) (lf 11879587985)) (node (lf 141300197744801) (lf 1026915279751774252) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332690051161) (lf 1035944469642133588) (lf 53332690051161) (lf 53332690051161)) (node (lf 3457321) (lf 6272523563778688778248) (lf 3457321) (lf 3457321))) (node (node (lf 15235113123) (lf 116555346771992) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106338197510) (lf 1116994970222805044) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876169) (lf 134699301928968) (lf 1876169) (lf 1876169)) (node (lf 3424597) (lf 7453151215494289850380) (lf 3424597) (lf 3424597))) (node (node (lf 97318390243469) (lf 12483117114) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 9371846811632964010042) (lf 5436465227) (lf 5436465227)) (node (lf 2007251) (lf 1130507970812559392) (lf 2007251) (lf 2007251)) (node (lf 3506557) (lf 882786896731209748) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1663115) (lf 1008908577555300359) (lf 101166881636400) (lf 1663115)) (node (lf 11585104751532957909034) (lf 981886979388424232) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610379350219) (lf 9371972920119112007752) (lf 122610379350219) (lf 122610379350219)) (node (lf 3318163) (lf 16845832272) (lf 3318163) (lf 3318163))) (node (node (lf 48930482233365) (lf 94560953106456) (lf 48930482233365) (lf 48930482233365)) (node (lf 5570650179) (lf 9150449846254446313516) (lf 5570650179) (lf 5570650179)) (node (lf 1153045214564941984) (lf 9150621008329054142554) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3244337) (lf 6272631650169745866760) (lf 3244337) (lf 3244337))) (node (node (lf 125355399856260) (lf 1144050653250650136) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933703852041) (lf 1035937872303685684) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742797) (lf 1130512367516958732) (lf 7315742797) (lf 7315742797)) (node (lf 3277151) (lf 7010501415318493364236) (lf 3277151) (lf 3277151))) (node (node (lf 3154468903) (lf 123158724870216) (lf 3154468903) (lf 3154468903)) (node (lf 1071978770998051014) (lf 981886980462428218) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8523817079) (lf 134702523777060) (lf 8523817079) (lf 8523817079)) (node (lf 327691) (lf 765696604417376282) (lf 327691) (lf 327691)))))))
set_option maxRecDepth 524288 in
private def p39256 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c1c1298197249709946d7524981fa36ac13282e71b5e06646da524781d218ac2ed85e500921114922c9c9248723e40768a228cfb1e0433e52418c1248fe31287c50fb21f5a36fc7b90dbd48f62f284508c1717c4209845d0932182a91dc5ff0c1148e628184da8ee31f643b847c78f921f1a91bc6ab015d48d68ab8db8a467455c6db475d8fb21d72918c5f7048a0952917c2d71b6d48b612282528d0b1a14312522181ae45aa3f1c7e50fc6452a357c6af0fa61a3a90dcdb30ada36fa700ce012435459606d91649c03098c10e826d1302389c0ca81991c02352c01d9220a1c3438469a522b821612f46e2522983ee07e470f522785fa0052912c0392441488e06a91bea40717dc90152218c36019403580b50ab216da8d6c61b0b6e0f743805117843a07e4027861b029646b41ee85b70a6a445c8eb521f8c52170a901c245240548766ea811d22ae36ca90dc21f239148660d59209815e464c37246e38fa21b8a8fdd20923f635d290bc0d500c9485630e8e512232393a909c04f03fa46d2908c07d042a187c0df81432359483e0a58537031948363e086d4a41706540cc8d3ca413072c0e28df88d8f1b1c903c7c10d21481630e8d592232355a901c2530d120a02388c7e50e21480630e91191d6947fe06780cb1a7147f62fb8253229218228fdc1c31ae1443601c910ca3f338cc29b8eb0a3ef1f4c34c516fa2de08aa86cc61d1b5e36fc29b91191b791a2e2ec862521b21eea328c68b0ca147d62f8868b229547ce75a844f1d9947c66bf844f1b11460e2ec91830f1947be3e986e4a3db013c8eb51eb823a02bc04291e98d461f4434b51e78086025a8dfc079237d47964d789c702da28fa33ac0270cfe01840c4868d002619d439b8358a3c70fac1f78eb0a38b1d04341c0af0d061ab233fc6d10db219d433f868d0e7e47128f0c6a7015d19ee05786a30d4e19d433d868d0e7647168e28060a3bf1f0439d51dd8db21e0439f51db809e014471851d984c63a1a8ebc14b0311475629b82fd06bd474e027861f030e45cc0a18e45042a06fa8e8c61d07d60fbc8e7ce652232398a8e6d1191d75472e6de91191b7d472631486270b85471e3e986fc8e0302bc355822d0cfe1c028e2c00706b1470e03980751b65470606980cb1ab945ae03c916aa37f00dc049516d815e45b434651bd8f661afa8b1c62d0c4e187c30d80d722c546ee01b8064a3730b248d451b7a22a08a28dac0af23671a9c8d8c67b0daa45ca8bfd17f1be146be1ee80bca35b07e402791aba2fa02ba8c3d1870da146a61149115030d469e3e886d0a34b1f4c35d51a38c5a18a430f81ef03e6468603e8215233f05440df519d8fa21cda8cdc3e100a204948ccc0af0d4e465e33d91958e760d5a8c9c7d30d49464630f861b041e0b6c163518f8d8604ca8bed17d0d55459631686270c3e186c8b2518d8c3e20ec0d2880ea317187c30d82d9058d46260208092a30f1f4434651858fa61aba8c1c7e50f75460630f818380fa060a8bfc0d11da143fe03f90fea2fb061c8bdc67f0db145e63f391778fb21e8a8bac6d9015e19fc3554183842a06ea0bdc17b0032060a8b9c14b030d45c6114916f815e1bec8b6c7d10d4545ae01f8092a2d318741f683e922cf3af488c8ec6a2cb02cc06e916385ea0b1a8b0c6290bc6176c01d803d0a65457e2ff864f21934324303515d803600840bc515b8c064566327868b8fc61a2c3eac7d50c49455e30f861d22ab01ec08d50cb8bfe432a8a9c2631d15454630f861b043a0b1a32cc6630b52196289dc5fd066a12bc21f4689a2761c42307c5fd0c1d05660ac815b0bdd182e21987630c161a243e6514f862e0f6a8a6c6010c0d452e2ff913ea25b44b438851498f8a45063ec87068d0f1f1c3438727059913c631284f122821f5a8a3c5f90cda09c43075145a206008a8a1c12d059d45063ec8784a27f184c32847098e120b3c3438726a27b1f8c89dc7e50e0944e612a91058c4a441438451378b1a190a3dfc7bf0bb11d7e3e4875ea26b186c32c46b58d121ad2899c04502f944c616b82d90b8618f4281476f8fca1dba897c76f225b1f943e1512b81be0902894c61f052a0a5c12781b8a24f1f243845125847e08dc05e45b98b72190a891c15f042e06e2890c2130371447e2578591067e0f423c3c4ed0f8e1f243c3511d82a60544889511b81ba0192871c30b21c5446603f83f306160ea288bc22b222b1b443e886fa8533187c14f8298a227187c14c47198fa21c62888c2a10c85443e05a813ca21b036c033454386d2150c2f7510b8172008a884c5f30a52441e3128791220b1f243ed510382a605542f7510180fe358487fc3f5075143f606d813aa1f70ff405e50f9895a0f5a87bc3df081543d606d813ca1e7036c032477b8fa21dea878c4ad07b543be2fc860ea1db037403450eb870e01a2874c40721cf1cdc872c7d10e9d438e03f83f3074143866ac84751ac1437e09d813d0ce613dc32150bf8c4a0b343eb87d90e491a163ed86870e121f5c34287c5217d437624d8617071a15fc23b90db8c4a1dbc86cc7e50fa9435e10b81baa1ab17c4304852121a71f143c7c7d90f1d43462f285df0b2a433e2568642a19b185c24d838d08f9432e304864f21931f0c863c7e50fc543162f8845f0c19430e20d8022a18317c485fc60b0b96094a303c5f10c0d) (ReplayFast.packedGroup 6 0x2bc35387c10e761a943e986bb07f63ac41ba810f25ab00441ab522788ea0494039922725b64af696a9214a44f187c7608e5107c601f44bd81bf25a6050c0a892d8a2c74afc7058e630cef070c700410d821a042c8b1867723b3476474c467780e6187c13d8e5900fa25ec10b92db037e38fc762814302a2081470c819700563b34026861b019a0f7c8ba80af0a6a1a942db87d307f619dc9138ebaa2c7187c95e92dd257e087430d82c704c611d4315861d0c524b5c03f83f7074a0ea405e8305047e458c1ed52dd88ea4af496e861d25ae01fc1fb83a905ee4b7c0fa821d23363a4a96fc62908ea4b5c03f861d07ee0e9431583a9060a0f6c17b861b017a16dc06c855925be3a4c1319162a5bf0dd48cd81a714094b76315861d0c524b5c03f83f7074a4b6c1d48e49060a087413183db017a03648b152d79d22098c73d52bd88ea042c039861f04f64b5c95e807d12f6085c0df814302a24b6496dc61f00fa085c0df80210c3a0fdc1d452d9809a186c7588ec11c6638341fd80cd07c608140cb85b70a6a45d296bc27b02164b5696a83ed08ea01cc315861d0c524b4c03f83f7074a0ea401082f7060a0f6c96b80d7233602f410b8e54a5a7013430f8e511d8201f44bd8217019a4b4a96ac3ed08ea01cc315861d0c52187c96a807f07ee0e941d4802105ee0c141ed92d72336395410b81bea33701cc066837523354b5e30f81f503f602f40df80d91c894b56026861f1bc6394476080c900fa25ec10b92d3837e0dd47198151040a3834968c0af032e00ac967c6a7240e0182966c54d1d694b2e13d8114a593098472352c78d5a02ba962ced908ea459a960d25f1c9e153496052c3a58608041018e8f0a9a3a6a961d25f1c92393c2a69278a58348541f58e5aa57749e495d51678c3a459a95fc61d1d1e3a6488c84751d214af690a84751cb14aee72482031d3549d61d49275060a3a32262c64b09894ae632582b2a56f15440bf52b5809a02bc35487b30e3a1a9c3e0873b0d4a1f4c372837105f20d6429a819302863a0e0d48e83055d4ace8b0921b1b8d0e5e2b68396a563187430d864b08ea28ca93cc20124f149d635387c10e760bdc010804d06e249d41ac50e589ce4392957d2070ea5153630d854c871f080413d8011002604541c781ae8cf7013433d52ada38a0d72955d1191d89478e8f18ebd07ce3b1a954c6a3015d2ba6165827b15d14a9e93d81fb1c9149de057916f0d461f4437d92771c92070c70252a5a38636cc0a59174a39718741f483ed23954a8e2a38e62a54309ec5fc529fa53e081c1048e2aa53f390c1028e9aa39b473476252918d1a4a4294ec64b08ea131294dc64b04f60aca94cc56d17fd45d68ba8188a52f00440885295a22a062a949c56d1c9146260e18d7b2312381288ad115045d4a461b4836b00c14a3e3ec928d8f7a1762945c14b04f607040d4405d809a065c015805ca51309ec157528786fe3a5a942c0831ae54a0e0e09281804e020a93fc5350b6d49f672d8d9b1c3949ee10081f71cc115362a685b6a4f3082472d5277859608ba93ac53503254976273840ca3a315242db516987e245a28cfc7b30e39464e05786a30fa21bec1174e838592397e0e082409b2b0fa405740559b2a066402a8e5f0bce1a646ee919104dd385600a80af232619da6f5c7810dd51a660818e8280ab36540cb819900aa07d410281ff1b4a1a646cd82631c91369630f8dfd1c8a363e03e919e8d33098c70240558c0a365402a8699020203f46f546998d3218146ca80551b4a348c6c74da58d32040c6918da48e3f1c7c6e34d9b82a2497234cc6051b2a01540cb8dcd0206385202ac1970332015402b92630d311c7e13d8e5a8d3337f434c8e6105b209ca34cc04d1a46366c8ab8db501c60a9413982c90d3235dc93492610e3d1a6609180e300e60a9430f871f24c201f40a881bd037e070410b80831ce21a648e892668e3f048c039871e8e631f043984d958c0a389c6ca8e3b020637449318e230336348c6fa527382a207ba938c7210e8149be03c861f03b206ea936c3ab012936566ca81011c751c7e157810f0e3e1e04360526ba3d202ba934c04103b605440bc52678fa6499635280aea4c70b9c13950e5815e103487286a2a4c3391413d8e60a4bf01f44bd525d8c3e01f40ea81bca4b7481c34d525984f606a292bc075035148ee2f8923aa4ab08941685253854e0b32925c62d0c52187c0f981f1244b082c0df497b8c3e25ea8b0d1570e0d1c4e3ec87129b1b1ecc3744707932e45846da87071a6a06649258db68e0f45843838d8d0c4e18a401c8065016648942e15251807243ca8b0c7071b1a458401c911aa2c3458469a524f847605e2926c75924931c843505247841e0b1a8b0c7071b1a265c4be8daf032e36b4691c04501e51a7e37587810d3d24e603c80d903be4622497c7c70e4d1a0e34187588e0f1c1c074862b0bb6179422092428e0f1c1c30d861f16ba2f045b88db7054e098c6dc4707932e36dc383892f127236b48b082e71b5603fc6e147078e0e34d46db8997127236b40b58d2322c336d40ca924a9a4703740329161148124e63838d351b6e098c49c497d84ca36da4bdc157042606fa49cc62d0c4e491c879911b05e11c1e6db82711a46265c30d861f249225f449c892f12f61c1c3ec87c524751c1e1228d23132e)) (q (ReplayFast.packedGroup 6 0x187488c92df1db23aec1f78203009a02bc35187d10d4e1f0439d92910d521ecc38e86a50fa61b943a7820d1d9a4b4497085350326050c0d7859905654b4603f861d05ee4b42948ced91d760fbc0268e3f0a6e0d72355c10d111a3b6430e8acf22323aec1f7807f00e639644bd8e3f040e14dc94886ab1d32048c97e5291911a39640659291041639ba97ec07f12f638fc96f861d22323aec97e867b033239ba96fc61d22324b7c75d52fd8c3a446475d807f0416458c96fc3751d992b3e4468acf257b033476652839c7e3b642f1861f1d7649be2a7922b8a6e3032909c20b24dd2b3e086888d1db23b141f592831d321aac72c856d257a04344468ed90d56396403981090c36187c96f8e6f03322b3c909922b15014b7e30d861f041e4b7c16346ab80e6013430d861f00fa25ec10a91811c7e06fc16381c1040e050c0a882c91c32065c0c386d90da21e043e886ab0df602bc114811d1cde46446f75283821a223476c83eb00e601340918209015e1a943e986bb0dca4a0c92f8e590ada09ec97cc1af001e043a941c10d111a3b641f580730246013410480af0d4a1f4c3728e3f250639642b6827b029606ba941c88d1c7e043476c83eb00e6048c0268209015e4a0c737819925f14bee29b835ea5f301f410480af0d4e1f0436a861f22de4bde0e081bd0286061a941c07d0d461f4434b888d00e6187c105926f03764a0c6c452f584c239fa979c0af0d461f443a786a70f821cec03f861d06ea10241d5835705ee0e9a978d1911bc94bbe74782c705ae39e2975c61b0c3e4ba671592e9058d2236975888ca5db0c1406c83daa5d7187488c923ca5d30b5c7134e9ba2a63a6a973c04d1c863af47388eaf033200b41b88060a5a30e9c1d58408a523032c06080cd1caa39a49378d84a2fb009c0434eab8f021ed42d34c0f9d8e178c30d861f181d223608684751d8e45a40928073009a3b04066888d03ea02bc35487b30e3a3aac728917d1d2208641078e331cca06649094c0f8a9e47e46074eab8c4e18a45efc20b0b85223623a8ec1019a04347639169024a01cc0268bdf2522394410180af0d4e1aa43e087b30daa1c74755888d253709b4748488d9d8e186c31386290c3e09ec325888d017a301c06f85c2980f3b04315861b0c4e187c27f8de309ce301a755c2030c36187c7198eab1d22479c1635291809a187c03e897b037e38cc010814302a2081c70680af032e00ac35191750fa214d494891f897bf11d476080cd021a3b1c8b4812500e6013430d861f07fe0d4c5ef8e51040602bc35386a90f821ecc36a871d22fa4afc16391e71c66098473d51e7809a45cc0cc8e7b05ae39928bec4751d8e3aae092820325352f7e05c810d08ea3b1c8b4812500e6013430f897b037e38cc0a18151040e3834057819722f9043630e8bdf021a01fc88c83f7074a0ea475d83ab05ee0c14755802d06e23b34039804d019a0f8487381f50422086c10e8e6f1c7e3a640cc8123259d439e1f080cd0c3616dc29a840921ce4b82086cbdf1d8a01cc0268ecd019a0f7c08681f50422086c10e82171cde38fc74c8e590332048c8da410d97be3b34066804d0c36187c8f3810d1cb24b440548123023a3a646f782c7232209b41648e6f1c7e4b960cc9114a5a3186c2db853517be3b149738e9925a24b9496cc3df009a0bf496c52e78c3616dc29a83df019a01cc0268201015e1a9435387d30f821aec372873b071e4b84972c5471d754b8602692d986ea0d62086cbdf021a187c03e897b037e38fc0a892d91c31479e5ef8ec51d9a479c8ec5115a22a45ca96fc2d71d0d4b4676283df019a01cc026873b0f821a9c05781ff257b09b471f51e797be0fec75d8375016a02e41ef80cd021a01cc026812322c6396410080af0d461a943e887d30e9e1b9420483ab071a0eb41d981ad1d5636248cdc1c123cd458e026861f12f606fc71f8151040a4b4470c4bdf97be08740fa80bb016e11d430e9163257e3a4474983a905ee466a8b1cbdf043608440fa80bb016e11d40928073009a18748b192bd22320e941d483ab05ee0c1496f8e371cd23ad4753819901960fb40168371259f4b3c05752df824a01cc02680cd07c6466c0578e9f0d460dec96bc7d10e9e102295ec04d1d82399471980cd07c6052c913c1992355458e5ef821708ea049495e4bdfa44e0434315861d0c36189c31492df25c216dc96b807f22320e941d4802100360c1405e83db01ae023c06c84ff0aa215640be916317be4b8e1ba83711d4d2f7e30d861f17be12dc5ea52d7a44e11d496b52e1a44e11d41fb92d6a5bf11d409280730c3a186c30f92df0b6e4b8403f92db07523954724921505ee0b1c892919b1c8a152491452e18c36187c7488ec11ca20b1c06683e300fa25ec0dd8e33047639940cc9210a5bf187c05c83f71ca225ec0df8e3302a2383496cc197130949de6c081ef15d307145745227854a04940868073009a18ac30e861b0c52489c0d1820125b201fc88c83f7074a0ea405e85b70042006c17b8305017e0f6c06b808f01b215242a8817d25be3ad47188de11cc60f8c0cc9276a5bf0494039804d07da466c7088e371bca39a40cb9276a5b311d40928073009a186c76080cd07c602bc35387c10e764b642db853525be151c75852df87c64b76026837506b94b6603984751d820334092804d07c6) (q (ReplayFast.packedGroup 6 0x3a6c05d861b0c3e15b4606853725d12f9e02c810d07fa3a6c37d820307ba02ec039804d021602bc35387c10daa483c97546fb821a0ff431386290b86016437d925f2592392237dc059021a0ff474d83f507f20f7405d80b900e601342f1854f1ae22fb45f386fb2426392470f9191040e475490e91c48df701646bd86fb232204746b64be78c5618a404083b307ae2f9a5f6c61b0c3e394474881bb04760b1a5f3c61b0c3e2fa45f6859917cd35c602c83dd017601cc30d861f021635c411586fb2426392416382d71c8d1bee02c810d07fa3a6c1ee8d750df635ca6b8c059021a0ff474d83f507ba394471986fb840e35c2115c02705fa0ecc042869b0f821cec37d4059821a08ac066805926112f661fc8eb480b308ac06080cd1b0a01e40658e691d9609ec05f80530c3a178c30f835300b249bc2de92011da2153c1d28e37079214dc971838917b149be10680bc80b304341fa8058a40316f4207cec11da215b42074ecb9b0a484c72a40598456033406080cb0142043402692811d8239a46c282fd2426395413d856d0a721f4c39c83570c3e016454045398d761b94765440f86a6178c30f926f1c6d08ae086853907160fd495e822b081e48048e8c61b07ca47448b3440f80fe187408683f507520c1488c8e9f0c36136c26e83a5075638c498785bd1cc648040cc802d009a0dec03086910f821d4c207530f8c3a44641c5916707ca3ad2115d2bd021a186c29c83f504560fbc1f08ed123a21b4603f861d07ea0ea418285bd0402013471b8e691d4e0664016837100c21a343e886d122e54c361bd8406a61701fc30e83a9060a0e94314820d017a036487852bd8a7201fc30e810d07ea0ea418291190c36136c1d283ab05ee08ac10080730246013405786a30fa21d3c35387c10e764af426e92011d720dfc20352bd809a4b8c1ab4539821a14e495e930b25f9153610d854ca617043429c92bd07be4c262278eb4a5ef0b2c5e546c780c604de36381368a7308ac1008123021a01cc02680af0d4a1f4c35d86e50a724bdc76592fca5ef14e40868ed726024bec97b92fd889e3ac297dc61b23a14bde30e810d0c363b5c26d84dd045608040398123009a02bc35287d30dca1a8c3e8874f04f612cc97b814b035e0e3487b91f2a5f3013429a917503324a8a76bc3f907fa3af229cc22b040201cc091804d015e1a9c3e0873b0d4a1f4c37286bb04f614e47658ec30f460d5a761c3771d851e8e35d80730f453b2e13d8201024601cc2b692f88f4700440874539821a186c29c87a31d8e0ff48e847a3845608040398123009a02bc35387c10e761a943e986e50d760e3c76b821b25f514e697e822b040201cc091804d015e1a9c3e086d50d4a1f4c372827b021a12cc308861b0c3e3b2c7198e65029606640d781a923ae160428685710a721e8c3ec87e70c9a2a12765c22b040201cc091804d015e1a9c3e0873b0d4a1f4c37286bb071e1bec1ab83771d953b5e115820100e6048c02680af0d4e1f0439d86a50fa61b9435d810d071e1bec76b52fda5fa16f476352fd845608040398123009a02bc35387c10e761a943e986e50d7604341c786fb1dae084497dd2ff06ad3b5e026861b25020d5c1af83770a6a16dc76b528187fa3b4237dc04d250108ae091810d00e61bec1c5822b25ce4b6c97d916707ca480297dc3ef07c23b42973c38b242a38be1f08e54845718741fa807f07520c1417b802122320a94026861f25f625ec96d81bf253e082c05786a30d4e1f443e0868d0e764b9c717822b1c6138be026835706be0dc429b8e2ea5f7187430d83f509b6137403f83a9060a0bdc1d283ab0716485472692fb06e21cdc3e8874f080e395237dd2fd0df60f941f58ec08df74bf41048123021a01cc02680af0d4e1f0439d86fb24be39449819307a4be0bf497dc04d06ae0ddc72b528186ea0d5a37dd2fd0412048c08693051ae24a04086812300e61bec97bc44f1c611bee104804d015e113c115c07d0d4e1f0436a86a30fa21bec104804d0c3e398c0cc92f7041208aa940c20900e6048c02680af0d4e1f0436a873b06a64a0471991f91cca06640c4801306bd4a06039804d015e1a9c3e0873b05fa4a041ab83771c754a0617e804d015e1a9c3e0873b25f535c603e8073009a02bc086861f0416366c90981bb037e07040a18d7125024a16315861d0c36189c1fc84db017a037c28152818d461f4434b80731c1635fc01580829ae301cc02680af0d461f4434b8d7100564a140268537032e45d26b8c6a30fa21a5c03992811ae14c1610480730246013405786a70f821cec7288e1f23aa4c0e2278e4ea3ab01348ea52fd821a1aac76392fd07be3b4297ece5b00fa25ec152929f024601cc02680af0d4e1f0439d92fd2603113c75e52fd85fa4bf497fc3771dad4bf60268356a4fb1a9c3e086d51cb601f44bd8e43054a4a7c026927d032e05140c346ab8c360ff435591d184364742355c5bd23b21aac22792dfa57a3ac4968c3df1d694af61f383e11d8147660fd82051c451aae2de83fd024601cc026861b015e1a9c3e0873b0daa1aac2278e4f111a085c93f4acf8c36085c2a385b6911b013430f8e311c9e398c03e8217037e06640a181888d57186c1fe804d25a60bf41af83570a6a0ddc2db82171cad0436086888d159e1aac8ec9291a57a01cc091827b2392) (ReplayFast.packedGroup 6 0x2bc35186a50fa21f4c346874325464a1c9454e8b8c3a0f8c1ef91cc9c17382c37d80590b7a4a7c978807302460134057861d22321a943e9874300b201cc30d861f252e3b5413d8c031d160e5c8b14e8ba3aa4a6c7454ed58c3a446435487b30efe1a943e9874302460164039927d1daa192c26084e325d6395a94dc0df25354bc630e861b0c3e3aec75e864b180609ec72792eb84164baa977c04d015e1a8c3e8868d00c200148ba52eb8c3e01f40dd92e9847a02f2956c0df0279382e37d805900e6013430e86110c3602e405d83dd1c163a646948e8f024a44641fd8e91253e3a6c05786a30d4a1f443e986970d761b943a192a3000e004400982ff060204549568e4904fa15b468181ab072a191c2c392d3875e1a2a956c61f242606ec6bd81c10766021a951c397072239241d992131af54a2e30e91191d220134315862905ee001c17d80611d1a065c70283810a62012449c83d70695458e3258ec49dab3b1472c839124260ecc6c44e0b8df6013402c928b07ba01cc091929f015e4a8470586a90f661dfc8b1837f02460f742628ed4a5431a943e986e50d76048c039916724fa0e3c9505163a52e458a950c6a50fa61d0c1ee80b501720164039916707220eac1d683b31d5e362c0218094a2c7187488c86a90f661dfc35287d30e86016430f916324fa09ec1b08bd2a2c7048c1ee80bb0172016403984c522c63b141cb8e58a52f1a943e986bb024601640399296a5370b9c09d4e0b80b2187430d861f1d7638c475e864b180609ec7278d9b1c16065c55d528b82460f7405d80b900e6187c1fb83fb1d6238c410280af0d461a943e887d30d2e1aec37287431d3e0e44003838f2493393c90981bb1afe07040434e9f840a02d405c807307560eb41d98e9f1afe484c0218e4f2516025a8fcc12300e60134003838f00c2393c0cb8d9b1c151bee039804d07c20dd437d85bd253e492474c812523f1492637d85bd253e0dd41f08073009a048c8fcc0af0d4e1f0439d8ea6a3ab189c31584ff00b2187430f8ed91be249f427392a09d4f0d4c1ab835d05ee0bf495e91f91d8d1bee1ba83e100e6013437d8e991c5604942de8e9b253e14dc95647419af6484c72446fb87c201cc02681230df64a7c05786a70f821cec35287d30d76048c1ba83e100b201cc026929706ad1bee1fb8123017602e41ba83e100e6013430f822f015e080410292d31c3e0bf490981bb06ae35cc0e08741076649248be422f809a1a9435387d30f821aec39d8357021b048c02c807300220bf408a827b25a5016602c810d0192032c0668e9325e239a2086c6fb045e4bec8e486fb021a187430d84db0c56189c8ea8ea6845f043437d86270c5208bc75385c3252b187430d84db0c56189c8ead1910a0508be11786fb0c3616f48ea81f50b6e151c95181f91c61475637d85bd045e3a9c761c04d0c36187c10e82c70b6e0b2429a8547254638c40cc92949d4f08bc0868059073f113c747422f8df60e7c11792fb23911c0e05786a30d4e1f443e0868d0e76017c1adc00706ad08be1cf91c923aa0e7c30e86fb25361c0c1f3822f06e23b0c03f83a9060a3a9a117c6fb073e475402c92e92536013430d861f0b6e14d47498e371cd24bac163819906b60b24117529b9c6e07e47344703a3aa0e7c30d86fb00b2013430f929b06ee3a5c10e82c70b6e0b2429a92eb1c6e39a41af8199045f1d0411787210e054bae17b82fd257a3b0294dd1d5073e1bec039804d253602bc35186a70fa21f04346873b06ae0bdc00382fd257a018473281991c654a6e02c810b1cd24a6c974c21d1d254a6e30d861f0b6e156453d81991c6d47561cf861d021a186c37d84db09ba01648e4919786ea0f8402691d5043a39ec1ab82f705fa4af4748439f8c3a043430d86fb09b601641cf92c9232d480608e826d1bbd465e31586270a050e7e1cf861d021a186c37d84db2616016494d804d0df6043430e861b09b613741ba83e1232d47561f0861b0b6e14d4900439f8df60164039804d0b7a3a6c1f7839f23aa38ec39d87c10d4e02bc08e92c925e2377a964d1911d2538ee1f78353009a38ec17b82fd257a47e4761835ca57b187490ec07f075147561038e369c770fbc026835706be0ddc29b8e3a873f016437d85bd1d360fbc30e810d0c36136c26e8073009a0dd48ea839f243a14dc95e8e2b04064644057811d1ba1487602686fb021a187430d84db09ba01642de8e9b06ea487295ec3530c3a187c8fc853700fe0ea470f8021244948761f792019cf60d721cfc3ef06a6187435186a70fa21f043a7873b080e0d5c1ae83ab05ee0e7c8fc51d586ea016437d85bd1d360fbc30e810d0c36136c26e804d232f0bf473fc3571cf71cdc3e8874f08191bee08686270c520ff42e1861b0176187c02c810d07f24bbc08683fd0c4e18a42e1861b0176187c02c86fb1d260b1c16b8e7e8df704341fe86270c521bec2e14be786ea01345f646fb80b204341fa8be7253639ec5f38059021a0ff474d86fb04060dd41ee80bb00e6013417e856d23aa064c0a181af232e1b9a8eac61f06ea15645ed4e7b97ce04341fa805925360f740398059021a0ff474d86fb040601340858d71815e1a9c3e0873b06ea2fb617e835697cf016408686fb07ea02ec30d861f17ce2fb474882c705ae39ea5f6c10d07fa0fe42f1854f00b2)))) (q (q (ReplayFast.packedGroup 6 0x13430f867b076206fc0a8822b1c56398470281f9033200ac967422b86ea04c4039804d23b208aa33dc3f7016a02e41ba813100e6013493d80af0d461f443a78409045e0eac7158e911cc20ecc1d6819922de35ec8cd8e8c87630fdc17fc13100e601347228e4903f608ae11780ae826304c492f820d04560f7417f867b25824b348b483b11d360fac26243b1a2d2016430e861f076209ec75a887d250919ee17f83dd07ce0fb4262c61d0c363b34760930b09b50bfe1ee861d0c360f841f283df1d16459c26d854d26163ac2115c13104560bfc09192c9240113065ec84c11caa131474983b10c8f187430d861f04f6192c60144c59da213061fd8eb485ff08ac09892f505fd0c060578ed50d490bfe115813124be016402680731d2638ec72a422b82620834039830105fe048c900919101be35fc05e844f00f201fc7478d7b04563a4217fc13104da0c04098820d00b2187426082ff25f6131474d8e991d1e446494286fb1d211316106925f00b2187430d861f0762136c980930b260609ec5ff887d0ada4a1475843b18c3a187c75d8e591db2446413d92991d890bfe039804d060204c410684c1258602bc35287d30e86497c02c861d0c22186c30f85bd076234a47248e9b1d1e446417f8e9089830c04098925f00b201cc026861d0c360dd426085bd257602bc35287d30e8613147248e9b1d320e5426d930b1d21131635387c10e761a943e987430d7604c492f805900e6013430e861b098a136c985835722c6004496544c580b201cc76c8e5925220e5476244c1860204c4106925f00b201cc026861d0b7a4aec05786a50fa61d0c1d88e491d360e54748807f24e90ec61808131041a497c02c81090c3a186c30f83b101be02f443e88cb0c961c7a1d8c6a90f661dfc259813124be016430e861b0c3e47543258c03098209ec2738dd4875f12cc15690e4860304c41368300872f0fec73c439585fa0e5a180ce730602048c6bf83f91d1d0c06739813124be19ec95d805900e6013430e86110c36187c05786a50fa61d0c2628d291c923a3c74d911907f23a4474c82ff8ada4a8c5ff8d03072a0bfc180827d0c8e0ebc1d8868a898b04c492f867b257601cc02680af0d521ecc3bf8e7300b2187430d861f25421314741827b17fe300c2b6859917fa152c75d83f51d613a0e72c83f91c9d39ce0988e83024639ca741c13124be19ec95d805900e601340578eaf0d4a1f4c3a18e831d323a6c1fa8e9105fa4a8a741c13124be19ec95d8073009a02bc35487b30e3a1a943e986e50d763abc05a820d00b247e413d8115001e3a0a8fcd25f1cb20fd48b1c6a70f821cec92f93071ca13abe33d81311d5e39ce1328e729d5f01cc02680af0d4a1f4c35d835309660ffc1ba80b5017204c410680590c3a186c30f916304f6300c95a8bd3022a192c75780e3060a36a41d38047066a03d28b1c6a90f661dfc02c84c524f919ee098925f00b201cc02683fd07f635fc33d8e8f1c9e38ee13d82011bbb02bc35287d30d76044a6bfc123024a3a6233dc073009a35fc057867b1bba08047394ddd8262497c33d8e46855b18ac313812909ce13fc1564d7f8cf60fdc1ba822f1ce519ee1328130855b187430d861f17f233cc67781a7055a3922086c6a70f821cec35287d30d764b64970810d1d2104c633d81311afe16f48a9916907de47ca6bfc3dd07c24a5474546998c36083c30f82c705ae46446ee41318cf6186c107861f058e0b5c8c88131023a3772098c5bd0cf6454c30f820f0c360b1c16b8e270c3619ec107861f058e0b5c164919100e6013410380af0d461f446ee86c30d3204c25f3c125023a37ba463c1ff22e51bee30e807d2526231a33dc67b1d2619ec02c86fb17ce16f498483ef1da12f9e1ee861d0b7a45a476c83ef07d64aac97846fb8df619ec5f3812300e601342de929f015e1a9c3e0873b1afe38ec9844ea7820604ca6bfc04d26024bfc7534be780b218742f1861b0c3e02e405d83f907fa0fd49408bd91c6e3b042a7853719fa2ff4680856d054e4c1461c823b03751bee0918073009a19ec2de929f015e1aa43d9877f0df63b34091805909891bee0918073009a02bc35287d30d76016493e827b022519ee6bf867b1c561bec30e861b22c6136c2de84dd073e0dd473d8be6a2c7016403983f907fa0fd47478e9b1d2214dc17e92d925463b5e39c8ed58fa61d0a33dc67b1aff0f841f283df0b7a459a33dc6fb0cf616f494f844f1afd3ae603e820b017935fe30e861b0b7a01cc091804d015e1a9c3e0873b17ce1a943e987430dca1aec35187d10e9e1a3426d84dd1c623af475c837f080e0eac6bf8eb11d3f01fc1d24d7f80b201cc8fc83b3072e35fc9098e4e97cf01341ba8ea68cf7048c37d8073009a0fe41fe83f5253e02bc35387c10e7619ec7188be71c6519ee0398123009a02bc35287d30e861b9435187d10d2e0fd41fc80bb0172016430f867b06ea3b5c7588e9f072a0e442b68007249119ee0398123009a02bc35287d30e861b9435d86a30fa21a341fe83f907ea016433d8eb11d3e47e41c8467b80e6048c02680af0d4e1f0439d86a50fa61aec02c867b04f6382e96a81148cf701cc091804d015e1a9c3e0873b24fa4c1429b8d9b0cf64b640cb8e0c8df70164039804d0c3a1bec7458e0b1d3238ac747812522323a442de929f1d36) (q (ReplayFast.packedGroup 6 0x4c605d80b9250a04c233dd157019a0f7405d80b9001e4584026861d0c3e36f46e39119243636fc6cd9213037601dc6d68d6b038202bc01583b323d2021a324c5bd22ae192233ace5b0a6e387a324c0cd07ba003c8b0804d1b8e0824324925f2386486c1fa810d25e519260078dc704120dd406683dd22c236bc29b864924360fd42b74649801e01346cd92131b5a35ac0cb86748adf003c6e38daf0a6e0d4c2f1854f041203341ee804d0c3604346e2864b11b2148e05786a70f821cec96e44c5840a387a1d8c54d073f455c6de4397801e03341add1571b8108be8ce868c8263003c30e861f0237046c6de410d824e455c6e240ad815e4b5c3514055809a01dc8e292d8801f003c06580cd1cd2015400780c90d3101667158e9b0c3a178c2a78e8f0a6e33f202ac059001e032c06080cd00aa18742f1861b0c3e39a47498ed11d9609ec3238bff18063b342b685991d822ff488c83f5098a153a02ac00f019a030406580bf1cd236141088079017a0ff41fd923c801f04340988055001e08bc05683dd01560164039861d0c3e39a497d8e370332445c53f81a5156d02b60568e68845f08bc08642ff85962f12117c22f001e015430e8e9305fe3ad488c8ec107d247ca17fc00f07ba4bec02a83e707da3b043688ecc845f08bc08642318c3a4732117c00f01ce3924717921507160fa43558e5881cf0f7496d8acf25bd003e098800f239103960268199076102b672a821501c9003e0078055015a09b471b40ad815a039c0fb861b001e08ae30f81c7843a0b1c1648115809a4b92073c00f043a02b402a80e58c36187c16382c9009a395403e897b230206fc71b81c1028606640fc91a8801f043402a80e700e60134056813101ca497c95380af0d4a1f4c37286bb038e3a4c02a805900e6187430f827b10fa045400780e3035207040e281c31b42361470892fb008a02d404941c7a4be3952072c0e5021b04c48e440e782463a4a072c0e5015a015402c861d0c3e38dc0868e9281cb02b402a861f1c6e3954749820500fa085c0df812302860392056c055026239a202ac13100aa0f7405683e107ca0f7c745916723a23b0c073844f07ca0f841ef916700b2187430f8e311d1e3ac40cc92db0cf64b9a086c1990cf5039e30e91ce80ab04c4313862900aa170a072c073009a489a02ac10d00aa039497d8261072d039609880e501ce3b0c91481f9159e38c2073c073009a0ff41fd8e311d7606640fc8125242202bc8d98e4e81cb398c1fd8acf0a9a3b0c3488e4480ab0434098805900e6013430e86110c36187c115805524be4bec95383fd07ee0fec6bf8d2d1d623aec7478e4f015e09ec3528bff18061f4c2b5856f0c921aec3728743071e04541c880e701ca4b4a02ac10d00aa048c1cf8d7e80ab0434115822f026201cc026861b00aa3a3c7158acf033207e4724814b25f216dc05b80b322de07040e2918880ab0434115859702620164039804d0c3a184430d861f03f602bc35186a50fa21f4c34686bb0dca08c413d8bff1806015408a837b001e039c07281a9038e070c17f8bfd0a1a180c29d87990f361f943ec878d0f7a148c2ec8bfb1a4a14c469542ff8a8e4be47184231826201cc026810d045607ec05786a70f821b5411782ff1c9e08c42a3836b06f60da41818e4c85ff186c10b8acf0b6e14d4446422f80e6013430f80b901760ff41fd8d7f1c623a3c1028199015e1a9c3e086d522de07040dd91731c9d08ae2cb813100b201cc026861d0c22186c30f8e611cc6349c091911907f62b3c732854d1c8a498471191d902962ffc60192f9015e15bc5fe86a50c061f4c29d86bb0f3604543ec80e701ca4a32086c1310c4e18a42e1822f06ea016430e86110c36165c08682a5043a16dc2ac85510aae31bc6348c6d0be6432a086c22f25f6187430d810d024635fc26d84dd232d04361ba813100e60134086927b015e1a8c35286a70fa21f4c3e0868d0d761cec115805504f638ac0cc835b00c1015602c8073009a187430f8bd3022a000c030805f0ac20154600422b80e60134098927b015e1a9c3e0873b0d4a1f4c35d81a300b24984705410d826208ac08691d903f238aa086c22b045e0dd4039804d0c3602bc11892db042e49fc086423180e6013405786a70f821b5435187d10d1a387c0cc8061000a061a115c1311cc2391496d822a845f04c431386290b8608c41fe822f04da35fa117c23104da0fdc0988073009a0bfc93d80af0d4e1f0439d8375009a08bc5f68e9085ff0fdc118925f06ea0bfa118c1310c4e18a42e180bb0262013430d861f07fa08c405481251afe38fc73782c703320b241d891151cb10ec605d80b90c3e06fc0dd8143038246a2118c1310462068c1d892290d2307fc71143b18462186c05d861f07620b1c1fb8073009a02bc35387c10daa1a448f38e328d2301cc0268d708463187c05d861b07620b1c16483f701720dd40988073009a1bec0df81bb02a2070438f88cb03f237d4015819b00c21a443e086ff0461232e05d8131009a388c7328da505fa00ac0cb873780c21a343e8873706ad1c7e05d80b90c3e186c16382c90df606ec0e083f7009a02bc35387c10e761b5438f91ad22e214d40cc92d91c651c7e05d80b91c4636940cb91d28df701347228e1f03f206648c9467b84f629fa1d8c3f7017602e41ba813100e6) (ReplayFast.packedGroup 6 0xe118800f1a6a187c001807d0416103c0df42318c3e000c03e820b037e003c1188d4f0cf608c471585bd1d363a3c29b85e30a9e000c0d187411d22484c315862907ae3a4c1d98a12846301cc2de861f000601f410581bb0382484c6cd812307fe08c233dc0dd003213061c280688463003c1188d5887ff000c03e861f041606fc1ff801901ba02f41b080688463003c6b283eb1a82013c11843ff824601cc2de91e323b6187c001807d041606fc0dd81c12426366c1ff840f81ba0e5a1ffc00f046235621cbc01900c908c60078d411aba34f4697820500620ecc0638059a4d6021a001c5e30c3e000c2de92b3024635fc7488e2b1c923a6c227856d0a9e3a3c02c8537021630320e3c3530c3a4afc5174003872e16f49598699081e0e5c2de92b300060ffc2278353038e18741188e91257e3a6c2b68a2e8463113c1a992b3238609ec260867b0d6608c233dc27b089e0d4c30e861f07d615b44428bff08ea14e46f787d30d4a02bc06891f2898309ec22783530c3a187c96289d687633b64315862707610ffe34c83ff081f43f42f3867a87ff178c2a783ff081e3a421ffc62b0c3a186c313827b07fe3b1c607864b24723b121ffc62b0c3a186c313923904f6186c30f83ff0ada304c325928287ff18ac3138ed908ea0ec627f86ab1da1000e2de83970c56189c34c800307fe0fe41d843ff8d320ffc26690f480070e5c2de869907ba02d40e391c30982113c8ed80031d2238cc75886751d8e09ec29b80af0d4a1a9c3e987c10f461cec1ac836b00d9000e2de85e323860e5c34c84c1089e153c25981c70006103e7158e8f1d3614dc2b68a468007476c1ee861d0c3e09ec207800317fe15b46f880d11bb9103e20791f2800709ec2f1854f23b60f7430f80030ada14e460687d30d4a02bc0688dd10a6e3782001c3dd1c8637c40a580d1015e1a943e986bb0dca06bc1c6810f0006038c8f58da91b1600fc90b44c187fe0d4c2608e911d8a3b1c13d86b38c96301a260c6270c5613fc1ee81c709823a6471f8ed91bde3b3402780d124ce14e2260c61d08ea13043558ddf1d36139c2b68cee8d57187430f827b0c8e2fe42738df08d33003c30e85e30c3e35046a78d591aca09ec2b68bff21c2113c2a7922b1aad19ee173826e8ceb3b040688de28c933a4c0688dde8753003c69c80d11ab90e5e0e391c3001e350c7288e1f009e16f472d83eb07520e5c05743b189f243d21d4ce511cb60fac70f804f0d4e1aa43e087b30e761dfc1d483b11cb10ea67288e5b07d60ea46d94397872e3952262c0d11ca90ec62278e4f05fa19d41af43a9a53a39221cbc0c71aea08ae01b9216838f071c10081ff1c55071e2628e48823711d474340e588ea027e27384be801f046c1369157038e01fc3248397013e02a408d800f0c3a186c30f8daf1b6a08ac6d98215058e06fc164802101ca0ea2115c649001e36d46d781990c3a071c88c8dbd07160e5c055809f0152046c026822b22a643648eb867f06ea3702115c397013e02a408d861b0455071e8ab81c686b71ecc35941c78c920e5c04f80a90236003c026861b0c3e36bc6da8199038e01f48c08215037e070416381432371071e0078397013e02a408d861b0c3e0d6c0e38db2872f455c08d83970d32455c33d86490c3a446408d800f009a178c6d78dbd1b6a06640fc83b122a6153c1f78537254a2144908467ba2ae046c33d869984c2003c6db467b872e19ec8ab861f0236186c0fa82c7001e36bc0fc922f1b6919ee8ab8649001e36d46df8daf0cf60f7c6e0467b8332003c6df80770236013405792110d4e46c46d946498236003c30d861f041e0b1c16b9232873f0ff497d413187ba0f9c2a68e8e8237003c91a811b02620e7c8e4856f87ee4bea1cfc61d0262446408d800f009a0e7c04f80ab021a0fd495e82f7060a455c6dd8db51b7a36bc971802d03321cda1cfc61d02624464007839f023604c48ab91d907620e2c007804d1b8e36d46d790d907de032c0cc856f257a0c146dd837125de19fc00581888adf003c1fa856f1b810ec630e9119001e01341fb92db257a0c148ab8dbb1b6a36f46d791c3005a0dc4065819900c21a343e886a3015e0f846e041318236472400781310c920ec432481310236455c33d469194ae29541538a688cf747640078dbf1b7a36bc227800f1b7a2b3c6d980771b6a0664065804d021a37148e591b48c93455c098800f1b7e4bec17e83e70236003c6da80cb0c92370c30e861b09b61374007804d06ee0d5c73d8dc08c93003c6d781990c92085c6d9814b07ce01dc0fd80cb009a04348d5464985fa003c8b0861d0c3616dc2ac8dc106ea439c1c68a92874b49ec9538e448263046c8ab800f07fa04341cb83fb07ba01346da8dbf1b8236f40fd80771ae1046e00792350b7a18ac30e86290262046c92f915706b601fc1d283a925da49ba08dc00f0c3a187c324867b00fe446408d467b8b7a04c48ab92eb06b519262de929f0262003c026861d0c3e19241c5807f0752008417b91571b8e36bc86c83ef06be1cfc3c086d9244a003c026920f1b6519262de929f22ae0d4c8f1800f009a371c6d78dbf06b614dc17e8d9b06be36b439f8145032e1e0436c818886b7003c95941318262003c1ad41318b7a003c3248131021a1a4492f92790cf51a460078649026204342de929f0cf5))) (q (ReplayFast.packedGroup 6 0xd5c92f836b06da01a401e8e4c8753048c92f92bb001e187c6b28d4307d615b413d88850a721f4c35283a9015d0ab61568de5018e35b2156c0d1018636120e3c3e725a1027e001925f238617946bf809f1d22392474c8475055a3a6c2b681c708a10ab674c83e91bbe497c0738e930c923a3c15684e700a206be05786a90f661dfc25f409f8006497c04f8e5104f63b146f1862b0c4e187c27f8ec109ce276204fcd7f0006083492f91c30b7a1acc06e925f013e00ec0a784010325027e0d7854d1bde03441ef809e835f3b341d88e54813f189c31584ff24f2187c04f854d1db2396413d856d028e221490481ae8a9b189c31584ff0c3a186c23a83b11cb61aac6ea42318c4e18ac27f861f00a2393c75d8eb51bc209ec273887e81cf0fec2a6409f8c3a187c6fc8e191b9a09ec23a82308007000c04f8dbf01ce1a4438092b3001e232c69a47019b5e187430d83fd09b6370c26e8db51b82034c1ef804f089e2ba46de469181ce027c6df8077000636e46d791d90e0236d40078d350c5a186c314861f0e82232c6d68db303d606540e186908e0336e40868db5009e37148e5800f1a6a0b243a08dad032a23641158d6a81cf027c6df80031b7247646da8dab01ce47246dc8daf0e020f9c2278dbc8e0301dc067811f009e02bc35487b30e3a0b2c30f8701038229546d98aeb80fa435a52ac707034a0aba073c003013e36e4313862d05e236d46d582cb1b8a36ac0078d351b7e1c1c315861d0c4e18a46e084ff09ce30d41c68c2104560f5a04fc0030c4e18a40738e91013e170c7158e6114aa3a4c74b861d0c360ff426d84dd01a60f7c027844f1d1e2ba617e83731cfd29567158e9908ea39840078d4f0e8238140ca88cb1cc23814316861d0c5239240f581c314b9027e07380031d2247247158a55013d2b3e10b85b6952700ec0344a5587fa18ac30e861b0c4e48e204fcddf023a01cc73080cf009e07e474c83e9015e1aa43d9877f08ea027c74948cb81b601f430f8741119601924bdc0d70275191e0078d4321c2191c6b048d9839603148b848cb803200dc92581bc81cf189c00180e7243d06a613d80730dca14e40d481c51b150ffe007861f1aca350c69c856d04f64bda073c6290c5a000c1ff807d042e187c0dd81bf02a207cc46580d700324764091807301ce02f41fd91db11b2485c30f821700fa06fc0a881bb0382003c6a091c1241645ba46cc00f242e351a465c3ff0c3e085c03e81bf02a206ec0e0800323b2048c03988cb1c6639947068de3009e065416580cf01ce45c2465c00307fe18a4316807d042e187c0dd81bf02a207cc00c81c123b2048c039800f01ce23641fe80bd01aa232c6a348d98c4e18b417891d9024601cc44692171197003c6a08d3923fe482c02782cb22e12236315861d0c36189c30f8dd71cde11d427f8e6909ce30d45fc82a719e51b5601b84018ab201a21ffc00323b2048c039800f07fe35647198e51009e052c13d86d50f463944732800f1ab218b431586290c3e07bc6c081c5018a06a437287d30d4a02bc76083d707c22bb47588401077a2bac1c18ea28dab394413d8e650c5a18ac30e861b0c4e0bc46f182cb0daa214630e861f178a186c5e6862b0c4e3b1425b84fd178d1d0e7288e650c5a18a430f92768e3f07ac04b46a38d5202ba34cc62d0c52187c0f786fb04f61a6435184751bde2ba46c446a38c3a187c5e28aef059607146b646998c3a187c38f8e6e85ff003c30e861f1a86351c69c90e104f60bfa1ffc00307fe1a6470f827b0d461e8c7118e1f1c6e18b431586290c3e07bc1eb8d730766071457646a38d32387c13d80031c4618b4315861d0c36189c30f82f11ba20b2c5e284750daa38fa34cc00307fe1a643a186a30f4700dc87946a387fa187430d84db09ba12cc02791d90c5a18ac314861f03de0f5c3d1827b0d4639a46c281c515e22bbc3cdc38d15d91a8e027812300e60f7c3518d771b0e034c05786a70f821e6c8f846a387be09ec06d804f024601cc30f80c7076602bc57686a3038a07243e88dfd0e9e00ec20387bd86d6019a3d1d1d9024601cc7228d751caa395c06283df015e113c3538e4f0f821e6e17e837323291d0e115862d0c561874314861f03de0f5c3cd827b0e861e8c7348ecd038a11d457747438c5a18a40f7861d0c3e35dc6c484750e862bba3d1c61d0c3e0ecc5768be3038a11d4737479b8c5a18a40f7861d1c8a35d472c8e5508ea0ecc5888743a3f61d0601d90f28d33000c1ff91d90c5a18ac30e861b0c4e0bc434c86d501aa013c09180730df609ec0a587370d4a1f4c37281a9038246fa39bc7371cd2379476680cf1b291cde1ef80af01a603446eb46fb8c4e18ac27f861d1c8a375472c8e55059611d42738c348d33189c316800305e218ac30e861b0c520f5c36a861d0c3e1bec13d86990e3f11d44eb46fb8c4e18ac27f8e451aea375472c8e5507660b2c2738c2087ff47640918073001e35046ae8d431a8e013c06983df04f6052c05786a50fa61b940d481c1038a070c6978d3d00f201041ff80d701250ffe13d862b0c3a186c31383ff0dab0ff491c46d19d263a4431586291af60f5c1d98a148d67003c6b292b11ac10ec623a864707611aae32584e719e51a6630f8d891d9a0ecc4e943ff8c4e18ac27f800f0c3a187c8708d611aba34e4118c4e717f1) (q (ReplayFast.packedGroup 6 0x1ee43c945d98fca176239bc7e50f411c863f287988b131c842c444a38e42128a39ac7210f6d1cbe39087588e3f1c8439a471d8f021ed238dc7b30efd1c1e3d9876c8d931ecc36447018fa61cba366c7d30d9918963f086248df71f7c31246f58fae1892375c7dd0c491a063ed86248bb31eec2ec45898f5a1622251c7790945005634080148cf319e400a46e5809e231a237c11d08dd1b662fb922c8cb3186c32c46d180fa448a363c07d22410e8603f83a0813701e404d409780f2025a1d1c07f07450e9e03f83a6837f01f40df41b780fa06da0dcc07d037106ee03e81ba837b01f40de465f8c36197a32ec61b0cb90a5630f82948caf186c32b465b8c36196a220c5fd0881123630e848c891f187424744918c3a1242245c61d0915025603c8094812701e4049409980f20262299c5fb0a65111e2fe8446888717f4221443f8bfa10fa222c5fd08890a6e30f829a852f187c14b42938c3e0a4a08cc07b0231045e03d81168927187424940af871602ba35fc3e11d150436091810c8d77003c90246b9807643b2359c00f1ac91ab60078d608d57003c6ae46a9801e3562353c00f1aad1a960078d528d33003c6a3467d801e350a33dc00f1a8119d60078d3c8c93003c6994647801e34ba308c00f1a6915360078d4e8a73199432144c58b22190a237c07301c6043a1ffc4eb06fe1b1a1d8c70b0f721bd21d7c66f09f10e7e15081ea872f16540f542f3a38e1b92175c59507a10ab626d841d0921071e6c686be823718cc32082ec81cf0bcc31a82ea815f455c1c780dd015e01f41cb80e6815f0e3c30f8003041e186c0d682c7054a18ac314822b015e046c1eb84b30e0e1874308861b145e293c50a846f047626c42c391f5228e293208dc7070c3a046c51740af800618ac30e85e30c5202bc22785bd0a9e454c2b68e1f1c9e14dc516838d07ae284a057c62b000646443138629015e36ac6e28d6b07ae370427f84e70766283a057c0030c3e083c30d82c7015e18740e38475104d071e0e38e58815f000c8c88be7071e03741078077017a0f741cf8dd11bde37546b6804f03fe11d42b6915307f60ab46f28de1015e0ecc17e86ad07221c843a4439f80060e3c1cf81ad071e18b430e86290c3e391c4eb81a5135207c41d4c03b22350e9601c8064873f083c06e80bd07ba01dc23a838d1c7e39646c4804f03fe030c8f5802500c90e3e0d680e4838f08ec8c68804835b098c00141a98fa21ae2098c0150cfa1b62001d1570005039e30f922481cb003c6a5409f82d64352001c00312fa0394001809f026239840078d4f01b6497c7248e910c5a18ac314874100ca38140f58037007a070c6bd80e71d1904c600781311a9d039604f81c721fa027c0e380db035a09ec001925f01ca0e94091862d0c52187c164874100ca07ac01b838f25121c6c3e981a91cca47ec4cf41a98a7239c470e814703510e3e0e38003013e08c606d8065003208c20e3c1ad04f6039404f81c723910bfe0a78230838f000c118801924be071c06b80790c5a18a4118814f03d6024a118c21b0141071e0078d471ab218b4315861d0c52187c0f78d2f038a2bc457783d70f3506b604f800324be03940078d4301b63944722862d0c5618a43a0806503d600dc01e8d7523f63934073c3d907722692072c09f0006497c2de92bb01ce0394098c0df041a43cc00c81930ab201b2072c27b041a048c92f91c3001e187c6ac8d650c8e15b44448539250a1f4c6ab86a50f5e0bf433d800f1aba031c697861f1aca15b444483eb01be08340728241038206b42d186eb0a6a1e040c98747003249b41c940e7813e037c001925f001e350c8dd8003013e003c92f8d430e82037c106862d0c52039c001925f013e0b9c72340e783e20902072c00f05ce352a050c5490325027e0508e910006497c8e1809f239204c46ef811d1cc2033c92f83a501ce3a3c02880af0d521ecc3bf8e9325f60ff40728e988143189c316809f05e2000c92f800f0c36187c0508d591cca378c7288743059609ec01b80d5179a2f2c428839f1d8e16642008bc88143027c8e4800301ce086c04f86270c5a0bc4050812324be0e948e1862b0c524bec05c80b507fa1a6437d8231111a00dc39b86a50d4e1f4c3e086bb0dca1cec1c781c700d2064c1c3814f07a21c7a0e3d25f01ce08c409185350f7a071c1ac8ebb1d6a378423a80d3075d028692f800f1a8e0bfc1cf83fe813f027c748800324be39242de8e9b0ada003c6a780dd1bbe18ac31386291d261b4401b8069070e3a5c28183d11d1a13ac1d68ca8813f027c05084c5001e356406e80030b7a3b1c92f8e5102464aec10691c31d8219d41f280af07520ec2262c05125f90ec606e820d0d4a1aa43e987b30dca1c7492c854d1cbd0ea692f8e51001e35640a181470326383401d8400814316f4001925f23860ea41d884c50142037492f92bb041a45fc2b685390fa61ebc2d18535072e064a262d25f098a37521d8c00324be470c04f85bd0752037409192bb076209ec324867b07f213041c2854b0d23006c1b4467b8c3e478c0578051110a15b475e464984f6037410686a50d521f4c3d986e50e3a153412081c1035a49640a181470326100401d856d1c39153609182c925110ec692f92bb041a396c72a83eb0762393c33d854b03250ec606e805105fa02bc35387c10e76) (ReplayFast.packedGroup 6 0x448e150823b05e9377e2098ddf0d0144867188430a22f17c430387c50f1e1bd42e68520a22b1f3c30451018426055c0c950fd841a435a548caa715360c8454850f38c2616042cc915aa1db16040d287d50e2209fa875c62f0c4e439e0ae815f0bdd43862f7815f2225436603a81f7246d435e0a781929a5b0c0c69650cb81be0b9c12050b58a6e0d7284ac3a3243a12a46e14fd180ee0fa43954ed9851e045a768c6030c9d3b3606f80bc9d9742541bd909e9d8f3f4c1bd8fd09d8b082c0dc4ec384160754760c151036d1f8e3f187c29d7b434c3044ebb8a12149a75ac3b3075a3d6a758c321071a42d26b0cd6106ad3abe1fd86569d47035c7b04e9b804e0ecc0424e9988ea0e4274bc04501f13a4e10782409d231db437d4805806a20122d2c56d0b493a3e03e821501791abe1be842d00be1abc0784e8da3ee020a745c0491d0f14c40bf4e838092008a73fc1470392495a73cc6650cad39ce28a85ee9ce308e4150859505e7023c0f7422983ee08a417992569cdf14cc2c88593013539a60fb8147038606aa732c0bb016a064c00c80689c870fcc7214e63854a39860d1829283c7078c72dc0d9012d396689387269caf0ad472ac24b05253946863864c9c9f12ac2814e4d8a0e1482336c66d0c85392625586429c8f12ac21f4e45883210fa721c30b06d138fe3bb87a49c77095c2ea852686a3162c3214347868e006c1a84e378cd2190a719c04307920c141a44e318eb21bea717c4b7092e13ba715c4a708321102711c57d1b35387e3ae878f0a3e174c2184e1d88321112141c2a70505386619f84448aeb1f5439b85749c230cec706c4170885382e33984f89c0b19bc2814dfd8dd61d2c2bb4df9882e11026fac7370ddd37c619f85329bdf1c5489392309bcb0a9414a4de3862e10fa6f0c4b708f5377e3af84329bbb17fc3034dd7842a0b1a6eac7c50c0d37366e682549ba3144c28880229b9b172c3034dc58832122a6e1c41d0919370611a92e89b770a7c3214d85893236126dcc5b1017936de49782ce9b6b1be40e84dad850e190a6d5c74b0dd536a626a865a9b4b08ec2e14285848a0a126d0c1510371366e03b80751b0d36563038d8d8f8e1e926c5d23f0c0d36263b987c70c0d361e28485769b0b104c23e4d81809e1cfc8ef917b23c2002c0c44d7f80f2035c05e4d7b8c7e19041e84d77895212426bac043012935ce74f921d060a43c26b8c04502fd35b61ac822f00c135ae0fd82cb055d35962fd817e9ac308bc02f4d5d894a04626acc0370129355e2698501883a122a243c487023113ee280863309f5354e06e8d4f807a43aa6a5c41d094a131c2454d47818e00cc1de80869a8714642f74d4181be04ea69ec25f061b0c3c18685ee9a7349c41ab42e985d20b943214d35882e10fa699c5af0cad34be10780df05b6090202ec14500ba461c0c34d2d87020da2695c3e30e5534a633284cf0cb5349e92d80849a4b0dfc02f8cfd8d2a1cbc2064c35892e1a02607c211048102b61f280ac981b12bc3214c078496444a601c41722752fe6275840697db0be41ab4be78a6a0da2362c133010a47dc3624bd9860e0d325e6c2690bdd2f2e10e90fa978f1ac434d4bc5848a09fa577c3bd01092ba6257844094ab00840bf497d89d604ca46cd10302fd079e0f381e50c85232e32a85b6918f0604446c0210695221639592c70d1a49c4030887f800e0d5a428c72b231d201621680f08d3f1a7c041427d84fa1a2a3f2c275021d1f8688181808fbf481c03047dd87f60c0c1b447db807601920f6c2f906b107a60f6863f03d11f66181838106991f5e3a784068fa7010406b81e501251f4688385268f931dbc23b47c186060d323dfc6250e520b3a183c309060e17ba3dec1250e551eee33090ee8f73199426786568f6f126c37a47b58df61db427647b38e9a1bea3d6d1dd06b11ba6374919f055d0ffe02683fe80b301c402c47a7809e45d2328c6130ca101561f38054822b07e408a467f80a219fa3d0c67322611e7e066930c8f3b0f8c92e439580ee0e523cdc051241d1e6630991f48f27184c865479180e245f23c5c61924051e26309915e8f0318748804061809a018202fc04d00bd018e02680628af318542bc45758c2a15d22bbc6150aed15ce30a85728ae318542b8447b8c2e11ea23bc61708ed14962f985248a4f17cc293410f80e6043a0c3c04f030d021e0388086835701d40d5411180e604421acc05106b1020e0388082872701dc1c9435780a20d5a1afc05106bd0d76028835c822701cc089418d809e06320c4c04f0311062e027818a872301dc1c8408580e20212044c0710111095e2fb825684ab17dc12a42598bee096221ac5f5086910e62fa8438886f17d421b44338bea10ca129c5f704a518262f886088c9b184c326427f8c3209fa23ec61708f911e630b8478850b186414242838c320a0a140c619050118362f8860c886317d4218464f8c26193a329c6130ca514a62f985288a3f17cc28f45218be614823bfc7c90f7d1de63e4879c8eef1f243c846f58fb21bd2378c7d90de119e63e086788ed71f043b546cf8f821b3a358c7c10d611cae3e892a88e531cac394470f8e561c3a37cc72b0df11b8639586e08d6f1cac35b476d8f161e223b1c78b0eed1d663c587628e9b1e2c3a6474b8f721e9a3a4c7b90f3d1d0e3dc874a8e77))))) (q (q (q (ReplayFast.packedGroup 6 0x216c1d5809886b321340b6884483c7201c2c585f710b6163c30a83ab0af602740068001014e01cc03b807100ea0fd41d18e9f0042006c1828313061612240c08d9b1eda3fa47fc8ffb012e078c06a8fff1fea3bcc1b6819b00c21a348ce83590a1a37f26cdc07300e21b1c0dc80b3042e025c7b98f6f1ed6218e29b854f1065217e42d863d0af601cc03b80710b1e162c4328d9b0f521d343b183c508f60c5c19288631c8a217a9a2c58f10cd4d0e30986eaa68305b40e8533f888a37d607482589b571f1c30448af8bee36aa42dc58b10b61634455485b8b1a216a3d5cd9b02da36d43d5485b8b1e15ec038807510b605b445781d11bea366a99ec24b04dd4cee3bb8520a673131c27c53378832391a99ac2bd22694cce0b485851c9935863c786dc8e071c0c000800d1ac14cc630f829b02b2107408c532f852a0a6c14f86d0a65b00341ab4d6d819606266b68188a45f052c917532b883a1354228532989aa370a993c6650cb54c8e24c9322a64b0c9475d532389422832990c0d517954c7e1bf84eb08194c760a28205030d356606a8d58a63700e407a531983aa05f6298815102f94c5e20c848c80b3031c1f28058a62b17bc18393138a2e008a864c5ff21914c4633885c287230bec1d68390a61f151c92c46c782ae1b1a971d0e7037d4086810819925c54c3632b82c6a6174c2c986899d02d626b2986c16702d22712985c981132605b44c151b9a3720462984c01b01e54c1e2ee85e30bd205641068192a60b0764981c04301254c061bc83bd0066031c1f082f924da1ce48ef87010ea60c9c22b8406a5ff477c1ab52fd827a444409d52fb8b06147a904c6010a0e482430452f98a0e18243e2878f251e188428f52678a6e499a97bc4af08894bd624c841308614326864864c8d8b00bc36252f381d246fa978c6870c193a4674884f4a5df122408c50d982f214ca6f5d2571bd643627c7c07100ee3e3a976c6630c854bae0908132a5d338ac1a452e789520f5a972c2a725894b8e0cb902ca5c300bc0618084978f00bc0618bc6a5bf17a42224efb8b02362a77cc4af088d3bde77b8efb06da3be296bc07103f2031496352d58396021a969d2c70e5e102a968c145030d4b363878258a317462c00152cb86ea427a964c37f213147b60ff91ec80bb065c02e52c58fc648ea8e5c4171c8d19de33b867c815f02bc35451ad893246b280cd1cb2461405e80b837520314b0e2578d34a583172c12a52bf8a1215f429052b98b82190c1708272a56b141c28f506ba09a065c83552b38ce24812958d14104b14aae2578df8a5530dc484943518bf60d42953c4171c3312bc70c52a58bfe1932951c2a722954a862c0923ea53b0bf41c852998f8a4a5e8a08252a52b05ac36c51d1a3a218325e3c085178e03c2949d08f1e4d4a4624e84ee9adb004c0028d6ca3b316148ec4fd986ea0dec7ec4eed9dda0db4775508f86ea0dec847528d8d1a46741ab528b8b26190a82ac0ed08714086810819b20a93c8e0ca81971e454a268e182529ca31c0419347839ca21e0a943c2cd0e521fb2942c1d504814a0e15c9281853a0bc293fd197246149f6330860ea4f706640cb902aa30f18ec8c34d6b8d261cf41ba8357000e017a33fc11f1ad5062633f8188a4f317a42f68160a4ef092c93ac29f052949b617c836f06ad49ae0a29267840e0622930c4070fbf1f7c3a9522b806e48aa92ec01b003e008486184428e8b1cc43a2510ba2160da292cc3fb06d134ce3318d32919702d405988caa4970f24924c30507411d1e1c985a30e3a1d1a91ec12704124ae291cc0d7012548d620f83130bdd48ce00c80f2a45f07fc0c6522d89520e6c6ab522b81aa01a2376c1ab0dda1cd42d151bba376168a6dbcdb70c1948a691285eea44f04e427f522587ee0c4c1d1521f899e199427c521b8dd61d2c2b852178e961dd290acd7321f1484e39b87049caf0a7472b5211938a23d40768a1ea41f064c00e80bca4131f143c7851ea40b187c14e8642a40716a432b5201882e17ba888c673222147ee01c806a9c770c8c71d84350ba6175c29391c304a938ee3b087650e761c3c71d51f9864647d6284851ea35317242e591a8a31f0af48c751f38646387a8f8c497096e11da8f5c58502d208940e951e98086026a882c5f72209479e827905f0ada419a8f1c615111147761529134a3b305a429451d79d2213ba8e7c4ad239d47563e28608a3a71d6421848b18b0e22c28e8c7c5228248c28e7c58d2369473612a91cb8e1e1f3c30348698afe21a28e4c079002e01f400e817f03e1471e03c807d03de07a42c99170a38b14848e1c73b0e1545fe150807900fa08ec8bf51bf895637e28ddc71d246d46e6252813ca20b441436c48718f8a450436c48499092059c0b6884e909321240b48870a36b01fc03c83d6a367142429048b18b0222c28d8c457235b104c219519580fe01ec2539194a3571fc440480ed104146a6219919b84aa465e3878764a32b10642485193802e00740bc518f8cce196a8c6c5410bdd462633490eea30f35940f8517f8b1e07ba8bec6eb0e76147a8bac74b0ae545ce28785eea2e3005c00e817ea2d336ac2b9516780fe01ec20e84d50925458e30c86f4a1db18648765161882612dc86e515f899e13f28adc07f00f6454e20e8490a22b09543879114a263009c02f925b0f21) (ReplayFast.packedGroup 6 0x42d62af90790bf6084c88c83ab038206fc00c802102be054407d921d0a6602d41fb83c7079201a485a85c303ae08ec32182c70c921aac35991db253e1534323810d005e016283cd079037e085410b865ea0f3198c30d85fb0042057c0a8921d0a660fdc1e3931e9ef3068c1c590791ef14da60df8021243936266c48ba4a5ab4b543f4513da27a193a9b3c4551b153e5630387c522821d747ca53658bae10ca94cd2990c194d8e30991f8a6c317fc6d5cdab0f494d7e3e2860ca5831bd434087c5224e4b04304535d87ee4d6e91a921c9c6338c421b5357a1b62e9290bd21717493b1e7638ee8a6ab01941c4534d81da23f299ac5f90c3e092c91a507b8a1a37f25cccf8f2232068c1c5934d07ee41ec31984ad078e170c0ea93551a662e6499a85f726ae3e4450f85f71f2228d45228a2b225e290a9abca2326ae28e29acd2b10f894d5e5278baf945e104c8f887730f8e48ec5264b9997322ebc99ac53320df17a42284bafa40641bc99a8f9117422ee48978bb6974b104c8f84b9997322e945d78bbf178244be20991f10bfe44ba9aad11921de11442f6811904c649d283dc3f707324d5483d409f8a1217fc04f535583b20f6c0da911900fe008c08c8343067217049aa53218a124c8428f53558c3e0a7c71b86430bc217742b1927504da153a83dc29f036a01fc83d83db0122008a9a9c5990f114d4607688e8a0f70f2483d81f3269f01240bf534d9f1e44649a5d21d26930c442284ecb9d963cb27fac3db0c663fd271bc5f91c6d4d1e00d817ea68b19bc27f512fa25e182299fc6630cb54cd67c88baaa65f0fdc988532586c64caa336c5f90cd94c8671f85769f1f12a47c78dc2a4c3498498c47e38fc6181a98fc5c303ae190a98cc50d0b3215e2983c1510a654c1619c83daa5b70d0c96bc1770a654b563e3923a9fd3023c7f452618efe1e92901c5f10bea2e6a900c23b262147e637a91e38f8a48ea8d8c0ed11e537f630a8dfc8f170a9c3c551879b1a45328afc45308aa281a891c5ff21a942d631a85c120f714c40f950798bea27247c889c4a0eb10e48cb8258a0df2e545cc90258be63e42806c12d11c9084e0ab8213037d3fd62e182170aa216da7c7c1171f1e12a41cd839d00fe0a7c0da8f8b1fd3008c1ed8049047a07ca7c7c39b00fe023c7c74ded842e170a6f3cde709c613ac6f64f79972a2e645ae85f31ef13e4630a8f798afa3e4238acf790e293e5621985d704a93e462848dfc9f1f045c7c5c1b301793e2630985ff1b153e1691f860c9f0706d40114b5d8c3218545ae4de79bce139c7694f8180fe02f22bac6150ae93dfe229845517013dee309861517813de63e38ddc9263115422b89309eef0334930474787d61d1a1ffc0cd07fd3dce066931e8d8b030c3624f6f8c6e461a6b5c0cd1ad53a9e0648ea680ab033402a4115819604527b5c5eb265d3da62be93249e2b01e49904ebb80624b526f0c04f25ad371e24c91b09b7f15f48fc4dbd8bfa48026dac3ef21692bbe0638aee9b67083c7664daf8cca457a457c4971bc11e76068879c872b0f9c1ca479b84061e6a3c9c5f10f25228e024931887230f7c1c8486981b24c12431c6712245217e2be8eba8dab035436a44c181ba13023c8c0c10f211e06007878090b701cc30e80771b7e44646de80751b66497c6d792db1b8e178c431484d8cce4cd23d5c545260d1bbe2c388688cbb18648f143598cc6480a0e8c6612269062603880751072200c3d5882e812f1bbc04b807100ee163c2c58807031205ec7c141898b16163c1ac41819d3e0e8c20c83050889025e403858f0dde216c1d5807100ea162c04b80b503c60e8c010801b0301025e04b86ef00e201d4403858f0b1605ec0c44181830206261ac8f78812f201c2c7885b0756025c00c801b037202ec1d14097900e074404b857b0c2a01dc03a8401106622bc4264097900e163c42d83ab0312008404b83a3017606ea0c4c8070b1e1b1c2c586ef10b60eac04e80a7014a01c40dc81810176085c10583a306160d647c28f811f163b747bb8f7b06ea14dc0cc8188812f201c04b858f0d8e1bbc42d83ab0c6201cc038802102a20e8c1fb83f310be3e147c08f8b1dba3e247b48f7706ea0a3c29b865d1efe20cc32585591145217e2c58359100d213628685768def14dc0c446ef900e025c42686f701ae0354059858f10b60eac2c5809d000201dc03a91e90136006402081b920f6409483a8f1520f24034377837b0fbe1e72426c80710b60eac37b80b50746006c2c7809a8def216c1d5858f01310d661ac86ef82d6059c43241d190b618f42bd807700e201d49a2858b11a605b40e886f70e9a0f1418b83251a6a22ea142c07300ea0a120f1c0b3016a06e401083a2812f201c42d863d0af601cc03b807100ea12cc04b93450b16234c0b681d10de61bbc37b91270ede1d3423d83c5118a0c5c19288bb08324cfa04bc807096617dc2bd807100ea18540f1884d012e058c3128db510bd025e2df807500ee40940388f910b16216c2c783ab20de025c06a8f6a812f01c403a80771f22025c01b8f6b9e2a066c1ac484d83c6201c2c786c7109a02cc0dc801902a216fc2c5807700e23dbc7c78f6b1f053dbe42d83ab01352136403858f0d8e078c2c5884d0b7e05ec03880771f063e3c2c58f6b9f2a06541ac4ef387fa366e10b80bc909b)) (q (ReplayFast.packedGroup 6 0x289c4d38a23143e16040b685090aae1484a0c8a20a83b10bc51182f3085e26fc4d38581144e287c51293f382da4fca536c16914d9503e59093bf164550262fb8613281d4fae8e18258a7c7184c2ff93a2885f4eb425483af085d4f5e8bb93de9df7184c2c086eb27c615447c48a48885f10bc2ae8efa9d2304b47484efb9df60bcc217855f07164f5c9f58623093a27fc51d8a3908b217fc30387c522ee4f7c2a88a36a7d750249f5941588b2504622a89fea813184c2fa838b149a26cc2c086eb0e964f7c2a88a48a7d717fc7ca80ed0c264e8c9f5858111f14fae7ca80ed11c54f5e4da8a3d14a2293c24e86150b0215449f54efba75a10bc2548f7b139a0ebc179899d139216042fa838b1386127477d86eb0e964f7c2a989c69df70bcc4e189cb0bea11542ff899d1df627225e0cbb3178612747bd85f515ce2ecc5e0858108aa1a043e3914d0aa22ef2217d3ad09520ebc2175121a7be155c4e345278bea4482217c42f05e64f5c52089c91472293c4d88a4d093a184c0b685850a4e0c8c2b08a04a7af10bc179838b27ae0e2ca08940902da505424e8a3b147a506e284857d0aae148451b94198f1a505e39b93dea82b05b42fa938ea82703b447554098afa18542fa89b5135612749c486eb0b321cec6df9408a82315f430a85f51396270c24e86eb0e7615846df89baa7af18542fa8a35148629144d6849d0b021bac3a593d6885f4eb425482f3085e0ebc5208a39149e26c424e84550c2616149e1540d82da4e3aa04c9a30ab226ba217d409275a12a417983af085d4d9e3e2878f281910be9b3842f08ba1154479442f8afa18549e1849d147a26ac2ff816d0c0e1f143c7914110be10bc12c53678c2a17d451a8a45135a12749b3540f8bfe3beaa04d409139150369858520a8134eb417984a9138a0ebc4ce9409281712744e154098bea4e3c0b48982a80f1b1c99e540581ee364235bc7650d6e041aa01c57d258150062e58608a7ff17e495941058eca1adc08253fd978616645dd53c9a7922dca9fdcbb30b322eb29b3c5ff0b024d9a9fcc663275d486e2cb921aa7b712842bf93daa7ef195c2cb8570a7eb180430453f38a12448a9f8c21f27df165c2e145278bea1a043bb85270a0e155c52353ed949628f422a914ca7d717d45258a3d0c024d9a9ebd3df27ad4fa69668624a7cf16049f2c6eb27c71d2c9ef53a1816a4e829f0c5f527b54f4e2be93d2a1b3008400d90d8a72b02ec05a9394a7bf14342cc8570a7bb16042bf8ad6a7b70c94284861527b31a043bb92faa7af155c51f53d582da0c948844cb1853a092c15a8294962f32c42c28583162d32c65a1858719614f4e2c0857f16294e9e1058deca74319a405d939584824ee286cc313060a43627f4c5331f17157c1a442f3853e4e9c24a93a11f16198c99f8dbb0bbe123432b828f05e53e2e9d0839b073a4e9c24a861f053e38dc311807f1f164f4c5138a25144617fc9ca8dc11fd2287a9e9c4950c46127430f829f1c6e01fc1d78a39147628f49ca8dc10bfe28d47f4c1eb0a12058c86a4f8ba74e4e8403f8495053e0e740da8fe907363e2a9e8d3cf1416127c50e53cf8942127450753cd808202529d0d39d274e4e8424a8a0b093e4f1e1d78a1ca743128424e93a1141d095e3ca87970e1e1d649e38256a35311547cad1a91f294f2e2bf857d171147e630a85f517622ecc5c3857f23f14f262cc8b6ea78f175c21b4ca58afe15f465253c58afe15f465953c38bea3e129e0c57f0afa28429dfc59927114ef69dc83a2a77717fc9b353b987ee170a9dbc16b1c994ed615c933ea7671c3438787590c4a173c21b53b1942241ec51f53af8586196a9d6d39d2757107422853a98bee4d8a9d3c41d17324e969ce8450a74717dc6c5507b8afe41ea9d0c66f094a36ec9cfc5df08a14c864de89c5064a4c829cec30b07e60e8a9cdc3f70b6d0bce03f83f7043a0bca9ccc119180d4e4e2be86f497330a7c5cc9393180d4e5e2098ff4a7274e4c08c53959b824e2c0ba81eaa72701fc5cc839b053e0e746e082f3271607ac0a9939185820a4a9c7c6150a1215f49c6d1070a414e2e6e08023012207ba9c4c6150a1215f490d42f39b820bcc05e4dbb8c3e36ea9c3c61b0bdd4e1688c9383882e11429acd3590c0d45268a4860ca70312bc9bfc33f087d4df63098e90a6f74dec638846512cd4dee22f846312954de60ed83daa6ef01fc9b9843ea6eb0c1421f5373860a008a9b8c2a10cd94dbe3d2877723e94db62f885f3176d4dae330865aa6d306d42578f8b0046023c1a083daa63f006c07c530d81d2095294fc5ff0c1549862fc866b0c85460e68384590ab231c2305c0ed0c15361e2be8d869a3f17dc7c88d1e9f1f09cc6ff4f79862648726d2cdc10b852e667c78b991b4a3de27fac6150a1a180494791d48d131a245e24da58bee068c1c58ff523063e4450f8ff51b4a460c1c581a30bee3e445158413148a276c1229261147e155c52192112169498630a850d0c0649828c1ca231fea369451790790346460c5268a4f13be48044f9912d854e48ec8968bc4a307104c30b85f70aae15844cb8a051482293c4ef8a4702d60c8c12285070c06460c29250b5a462452491d4da5a0f2198c32f82151b4a4c3283cc3f7042e4da27bccb991f1e3de47fad079216a02ec105921d06260c1429981db1fe9) (q (ReplayFast.packedGroup 6 0x1e8604f8a4e8d0b2ebc51c409f813e19a4179807f1692157434293ad053a3da474f80bb07ee046489487a121dd1a161c58bbb0afa2f0434285090afa17d4985941b0a4212743c6942316691a162fa94290d092f064e189cd1382485c8904bbb8c2a17d451a8a45145626b424e8d1e9693027c33485f90bea0bcc1c5829f1b7612541e2855d0aae4e640d18f9127610f1624a8b98813f0bcc1e2866f013e17ec59990d9243a0e9c9ca84ad25652cce2fd866f053e36ec2568e9f074e4ee4189830527320754299409f85e60f1404f866f154e2cca59ac9a9281a28aa599ce9f074e02ec01081b90cde13e43209398953b12642508ca28d0b2914a0689b4813f0f1433782f30d0a2ccc553809e8d3f1ddc393457580920d3204fc1c10cde09d41c58e9f07ee4ee410f85750c4612642508b49153a027c64d4575a4020a7c59a869f0ae92d269e2916119f12cd69e093a896670bcc599849913812cce1798b99053e0e2c9e5939903464c82342c2f30d0a12645194685878a0bcc5cc866f1d3e0fdc9dc9201043e1a1430a85f50dea1c945998c2927c23112599c2d10eff04a427d469f83464e62342c57f0afa32d21e2c5f505e60e2c1e285fb0d0a154434f92b3092a157c3bf8b33136628ec8af8efa9667157c2fa8b33225e26ac4ff84591df52cce2fa8a291352115477d477f8c2a17d44da8a5125424fb234fd0d9243a15441c593950c6a1dfc34f8623093212746768cf10fd74d849ef469f871618542fa869f16661fac59e93e71a1d1fae30a85f5174a12dc3b187eb1a0a2d242c086fa9667185459993e719fd1a7e1c58b350c2a17d42ff8bbb1782182c34f85810dd61d2c9ef89688d3f17fc59c91e30a1a104c30a85f50ee245dc9478d850d3e4c625e0c61516564f9c6764bbba25e1154a0485ff165e14342cc86070f8a1f0c8bb90c70af2193c0d182a51ca92cd62fa942d166a2f045d284b7225e1d8c5dd87eb1a092f0630a8add27ce2eb259ac61515b64f9c5d1477fa1b248749ca86350aa22f0452894290efe116422a855f18ed1dfe1c5877f166a18542fa93a30df61f542e387630e6e15dc6038d84966b16044da477f8c2a2cd468085810d8318049d14685878a18542fa82f307161a14360877f194a33c424c8b99195615fc2a887d5282e343a652c5f505e60e2c24e8b991d3e0e9c1fb83050aa2157c6528413174a12dc3b187eb1a0a437465c4d058b32180c3264ca599fe32846368599063e101485c477f85e61dfc65282f322322e649a44c438afe4ea23bfc29f05e60e2c24e8455225e2e641d38313060a15442998163285e37743e29177193a4a642cc93190f26090c73146c18d0a0f14179838b285a2e6474f83a707ee0c142a8855f0d822e9c5d88b8f27fa2e0425b831f21751b06a1691f908aa44bc6ee8b8517461f142bf93d68d0b0f1430a82f3285227345cc855f0d0a33046448d051a2a15fc18f84530d17104c293468585e650a45cc83a7060a0c4c29981630abe18543458cad18ee15fc22c86848d172e64179861f08aa17ec1d3831106260c1429981630d151a162fa86848d174a6412185ee878b0f14179838b0d8236243bf84990c2a17d434592270afa1f543b78ba514751a2e20984990c2a17d42ff912f230615f42848c430d024f8c345842d0eee4eea8c1c6150bea2cdc2c087d527c61cdc9ef91828eff1dfc311849d19e22cac9f98cea8eff28c430a85f50bfe4d5c2be850918861a049f184250eee1dfc21693bb84a2217a9abcb2d19d6160422a93e29b1350b46c493c70c2a17d49dd935717614eee89789c29b1350b49e386150bea2e7c9dd8ba68d830e2c4e68d8914a2104ca1486150bea09d4522857d2712409462186810faa080c07587c70ede11dc6c283f1024a043c360871d27ea169a603c1090346301a6c4d4290c2a17d46798d0519f62cd422a857d02da1a12684c5cb04a5326624c849d14510f16179942b284e0f141798c991732329624c8a28993312745cc43c5838209d41c58c99194a4f146c48d09078a32aa6c4d3c5038218542fa8d8926ae45861e28ca09b1317d467c91611965329664c8d89194a4ea26c4c5ff08aa3624a18857d27c550c664d942f8afe4f8aa13c2f3284e2e64a16c499093a2e7a64cc4990942127464c542b85e6509c5cc9429893212746795427a2324d269a483a6a84b03b47ca53c388aa4f0aa11c76f17494eb69d093ad1d3d1a7e0d1869ea80743649ca921ca75b12b49d693449f8b3ebc7e285371f753da614e867100fe12b47b4934501764cbc16d811922514eb69d08e7fa43a39fc6b952278c2a17d46848b4519f2347e2c09356988718542fa94028aeb409430a85f5278a32cc68f8c4319f215d420990dd0c9642fa7b4d21d003612b46b99227012539fe00d9238954f12b427c469f8212090c889459d82ce2a9a21cd19b08710bce179858d27590f1619284a10c2a17d49c486eb1f22167439d87431ed20f141e0816f1cfe031c34f54218496395c15a82710d8e09baa0fc16b14d136366c68570850f0a1c32147218e421f0a143d329050e196a179d3f905e55076283860121a950663318656a78f15f42c08ade885f11545d642f3a75a12a4179842f2832157c4fd8a27134e288c2c0855d144a4f1c1c585ff08be181c3e2917727be15445105419885e0bcc1c589bf283a) (ReplayFast.packedGroup 6 0x62666e8d09050e188c04f81890832129c68f913b04ea0e2c6f288010f8a36ac306845f19f3118c47548018a12129c20c878f228245dc67c8d870ae205940b6816f040620044d192570dce47d418b831b088a19e4074824904a937962538de5083244ec500845f1bfa181c8a685ff147e0d645224dfd8c461f1498591772282129c20c85fd0c3e01fc1c5825904a603a42ea8243088a15c41a08597283229149ef9315147d36ae1d78cdd1a120a1c04f8419094e188c68f843f062e38ac074885f02da48241a085fd0c3e2ce49bb8517049e17ba67cc4a7083233e26c4c1671579347e25383af1986129c20c843f1c560c5c074930b10bf4fac42f4cf98f1e450442f8cf904b10a1e311809f0832129c2fe8d1f0b1a44ec4e289bb050e27346c4845f138a142431193671bb9362604f8419094e10fc1a083af0832129c21f83170a1217f430f807f07164ddc12791f50f1a1cdc2b8859728324c549fd4d1f875e2ca2684ccdd1a1236ac04f8de30832129c89d85f10c2a1a0489387c70eee347c5008d8908be37961d78a349bc715f42c089ac850f187c33182869b57027c66e8d09094e0ebc2f893d30c2a1a043bb87c7224e129c20c8d1f27a6185451a8d891b2b118c47a4d89a7c64e8c8608a450c020d648f24d1f887e0c5c8fa4d098be2337404f8419094e18549e389c50a121a043bb8de30a3d33e618b80e9088933868e2825899bb19b404f839b073a163c2fe829f0832187c03f93691b824e2c88181ea998f092c9c84cc5942e127c51d4cc3946a127c5084ca581d238aa646c9ed1867127c4f34c29947a127c50c4b299386127c4de466da73a19b404f4b23894e10643b9c049008a1112336c41908a111be25b87730fd222bc179d14b0212379204fc09f05e6288a1e2c58b21b10bce237855d078a30cc237809f18520bcc9da8557053a187c2c6866d092a0e2c2fb8b2316510bce1e28c3308de0bcc2c693a1266a4872645c225217d2c8ea07858116450f16619858d08de19a42fc83c51b75310e663849b19212c8e2fb861516524f942fb8cd7281a2c8a594c5f719ba50345944c3385e611bc99a83a6980f332c24d8c96974b17e430f824b0bdd2d265a481b89733162c74f83a707ee480486c446f88de0bcc599c11919611fae24d8a0a8f6f05b42ce47b18b1e4802237d3f908dd11f623e8a1a8d0f1a1c304446f85e611bc3d8858b0cde2e923d8c2f3013e30a423787b70b160e2c2a887b1199233a46698ce1092e12dc5cc8bc10b022c9a3d8c5f71666027c179838b0f62188c60384970fd6333a603c6230bfe330c6638bc127be137c6ca47b18b1617dc30a809f05e644641c58b99180e160437d87d50ec61cdc9ef8ccf0f62331a603cb1f16462c7425b8d050fce1dc43d84b338b16185404f82f31996335424b8b99165216042a88ce31523180492047b78b160e2c1d38313060a43642a8855f0a662ccc0b187b7199233a46698c9519c212dc2bf8bc08f6f17dc30a8a9124761f148a0877104a6175c603857f0f6e3292603cc8b23e23232548c6151996335464b8ce318ca125c2bf860108be4e8a237c09f144a30a460382f308de19bc04f8aa70afa19bc1c58c3318863314548849509f133166638c9109364ea2621c5ff0afa36ac9ef4c338afa17dc30a8ccb192e126c3408a910f8e4fd46714c07813e287a237c09f18520bcc621846f186630c461685ff180d32e63c38ddc980f027c1798c2b092e15f42fb8615248111be2be85f70c2a44641c5846f199233a466984970df61d8c3d8d1f1082211423d7c24b053511be50d838b180e11bc23ec497143911be284857d0bee18546fe93890d02080c3e3846f24763352237c5f70d021f1c13a923b0bee1bec3b186f50e4a1a048938535248217242378477096a169a237c7b1233e1ebc8d285c90b9611dc23e8255247a11bc1674c9b8afa3af48fa4c078afa17dc30a8c071936338c66785ff092e4e8c647c46312b9301e2be8cc31996331c60385991782137c9c44c4385e6027c6148c430b1a18546628cdd19b6333424b8c8f0bfe4e8c231895a991f16045cc8b2098870e2c621857d191e33246748cd3096e125c5e08a9119c1323e2be8c8f194a32e4548c5f70afa1854375873b0ab24e3c8fa816b152132e624d8497191932966458cc3194a332a647c57d0bee323c64d8ce31922333c652c49f2751326e2be86150c0218243e291770dea4f7c24b8cd4991f322c6618ccb198e127c9df4c43998a337466d8ccd191e125c6214ba596662e92614c09f137d301e2be918727bd2f069ef91791a092eee2c286f4975f474c3ca4ba58b16500a52bc16d02d6295a04fc2f3013e4464699934a966b441c8fa468582da442204fc2f3013e16341d38e9f0b1e02ec01081b90c7e4e6204fc6850aba0bcc04f8685175e50849d6409f8d0a1574179809f07162eec5278613166a17d451c8a2f136229045d2858521b52eee17986850cd217e488c8dbb078a4d22342c2f30d0a19bc5dd8b3321b248741d38f6927292eee04f868505e6293c5d78a2f0932184c4e48bbb1ed22c5c4d88a4127aa28525ddc66f177612b49a293951cfd2eee33793951d3d2ebe179809f149e28bc24c89c91732184c5208a15132e160c192816b22112d2628993068f431c3c684468585e6027c1c586850f412cd624c849d19dd)))) (q (q (ReplayFast.packedGroup 6 0x4234850864b214550869b38490a83f4ee474f541b952e2b042028aa2a4f750242f747478ada1d1a879c5f521e53a4624f8e9099133224781927b203d06760b3819ca833117c5e8541782ce1b62a07c0b3058d43ce15390f2977f16042934b5f96be06945df540d9a42069460a53978be24e5aa04c24d00454f2605980b50b6d3fd61228f1b8be23fd2644cc891e354e5610d8192a2a345440014c5ba822251c2318c5a9a1f09cc0724cff893e101427a4c2da0c640ec0cb8f2c929f30b44a7939519a52dc69e48b709913066c0ca8f0a97eb30145fa845317b92dee644940916f530c63298ed119fe12dc6874c19848a4a624b0c961183a30c42298c3e92c3258422c8455183132266448ce908a63452a04c45908aa31da83fd08d20fe0b2c80a5407854e09fa78dd05324f63c6a381c0510e05500e02380f8a7fb107c18a46898db20a9c34450f990e248ea603d2d525492a7654e8c0699c310841d14b0382da33821ccd0f91ae60e6487f49119606116422e891096072c0c2328914a7f74fec22c845d12994fee630846512bd4fe61918b34a29b05b48a645718a1215c29fbc2c30cb14fce1618d28a7db184c30a8ce698ab0c9462a53eb899e0d62536ca6d15b14ed69da81d298ab0c8c62a53e7864a0c8c62653e38ce20bc2654c49b19511dbe30a849b0edd44a68948520a62717bc28ac5152625231e02488c68d971cbc36542f38f8a1f0c3b890c705e611e23f1c5ff0fc54f8602487e0a7bb16341ed53d78de21c929eac5850afa2d329e9c0d308114f2e3319134a6df4dbc9dd4deb83ee37aa9e3c0d303fa45ba89bc663226d465e8cb84368f931f243c6536582da4d92731c16b1cc54d96a0f8ae68ebf115c076868122721d7c9b247838f0613ba9dfc58d1c6d4eee2848572a1c3187c8708f90966b185459a53b58df21e5a480c16912014ec60b691b3a51246ca9d6c6170c2a33da8bac6eb0a1245d29d4d143274b396412a53a38cc207441fe865a962f4f4c58b538f8be64e3a9d0c03f01f14c1e30f9306a72b118463153918b2e12cc8b04f898be23e229c5c3f51d3d4e1620f85eea6ff0e2c18b83d0a337185c30a8c9e9b8f03b48cd8dc69d231014748537784c20a4a326c6f50fce19329bac6130c2a34829b4c6f50fce194a9b3c3f507454d8630a86f4a6af12cc9fb46e781da371a33cc1470cf21b9c92b51d382a23b125c6c45d28492c96259865a8e87114c18f840508620f043a187608f0f1e1c3034b0f961e161c2bf8b24961f324c2c08b0e95c74f745c68ae2a2e70ad499e4f7f803200841a44cd58bf645ca63ac61523a52cee59d857f0b022c4a59dcca90b0e2cea616c94f08ae116c63a4b7b99aa117c632496192c230b25bbc225059925b64b68b811762114c5cd496d92da3dfc22f8b7692db2dec22c8b9292c3117c60b494f92da253c2298960a6974c841494b8d8b0e2e329a4c49f092e2e129a2c07b00fa0a5a99ac417270d4c861278022a61b144c0b051398bee44e2983c2930da217ba3b7c7d50ede4332976c5fb0b164bb2950c30507454a5e2ff91cca50f17ec30f824f0a2617ba920d2410afe160458d5241969e161c65f4e9188c23a4291ed23d0afe160458c523d969a161c65e51f98822175c8fc52278b1638da90bd2870c9d48260b38252a403144c287910a8d8f1b1c14b4e61849639828fcd30d088947968818178a3a7184c30b8d02a38b092c1618294a34b092c16182928d17185c34551879cae0ad4a035183893e28528bcc305074d45863308656a29b48ec89dd0d50f8a175494b51298b964a22890c6130bfe160c73f5107893e125c64f4df582d6265a0c4c09f03124e121d7c0e91bf1062604f84a7075e027c20c93a50312027c20c913b0aae441a684cdf51c5532ee2c78dba8313027c20c93a5013e129c20c848d0bfa163465d81888d0b470c72641898312027c20c913b07360e7430f807f0cda28e489083410792008c127912913920c5c20c85fd00fe293c3429315149a117c63d8c81161216149044685a1b2184c684914d1a362d342c28684a29b4f8c897ca410b0a26c2894c58d053e37049b481eea243391404f4d1f8c3e347a684c623148e29044d88a4d140a141c301816d1a1106260c4809f224244649a485fd0b1a12bc894921d06224dd2890c09f083244849d251298cd24acc6dd93a0a243027c0c48419094e12342fe86690c3e16343218289227639141a0912094bf05b40b58a5ea24310642fe807f262a1064883ce4308a139162538e4499e333c424d8497195533c6678849f1941436e25b8d04a1b3145c2f750d3895e10fa860c16d02d6299a85dca3b092e28c285ccb8709362e7a6d5c5e91b553e468898295042a06e27c2c5f11f093bee4e184971381328e77d8497093e328a7b4c5fd0b1a12bc9594efb995a126c6794ebd880a13b273fc5f12481342622f8d090a41398e0b68a5c9cab125c4c74dad947a125c5194189831236b26fec581165937964f5849713d936b688c9383013d36ae0c7854e9b1717c46c54d1f849636f2684d0d30c0d33762538419087e38ac18280470695217e2ff885e8cdb1064253937e8313027c20c84a70cda4dfc0c44cbb8c3e198c6d6865a90bf180452548018bfe180465d4189813e10642538cdd0312272c52189b302da10fc715831701d2217a143c12d11f5) (q (ReplayFast.packedGroup 6 0x18ec2fc85fd04a22494498892b125210b4212842b08b253c4491893329ea17fc25984c7124e1564496923b258a0f543e282f30ee2248413c847884a353dca7985fd120a05ac31c863704a20c5ca0e895d0ab2251c190837d06f2254c1ed86d51ab550762fe941d12bf15f44af42518bfa24140b594f912ba180412885d723f953e62fe8559128e117c4ac94f112c617fc64d895ea9e7116421694f729f253cc2ff8c9b129953e6a7b94f9084a10b4128855912d153e6215842529ee178431d94f129ea12cc26388e111fa23c4a68923b05e6239aa7bc5fb0bfa4842a7ac6390c5e13e2a79c5fd18b653c44a8422f845e3a9a70fc5851c3d53c631c921e84a3141c300860907aa1f14128878f0a49333e31c862f199e02f2a6bc5f908ba535aa77c37d06fe3a92a76d1f725c153ae04781f2a9d3467439654e787c243a68748ea6a9cb0f241a754e38a0e45f2a70c3811ce9537e0669472a9ab007ca6a4b358afa2cd2a6ec4d91a652fd65ea8bf4999f133427c4c8f991e333aa6dc5f90bfa28924b4c45508ba25a2a6cca2529af03b44e551ab8bfa46aaa6ac6390bf617f431b801700fe0f5c1a754d3868e3542a40c035290153460b590f8a99f0a442439306a99b0c44242921ca3bb165c8ee4e1f82da44a26eace1f1ba9099e2f782670a9d3c1e7838377208d223600c888ca99705ac894546787fa519aa64c41d251d531e254848a826b139c09a54c583ee1a8aa61c14f1ae145362ff8585229953062fe861d094e190aa5fc4b7254952f62fb89caa97718f432081ee8e8b0bec1c98745065152e6a138305000552de20b8df9296b528c21f47c98932104c284832525f60e343e454b3a37e12ac023843e831708140c546f787de1bdaa58c0c100c152be08f80d1258d52b610b81bea957199c15f865aa9532b1453b816d14cd2ede0b38169176d227e2b6889ea94f00ac02f415982b2064aa52c0270105528e02380f2a943439c0db549f87ea1224924549d87ea4922050c1570141526e2358118a93315142f74611a2ae1842a4bc02700bd5256136826501cd524e1f283ef1f4908a60a381c304511c7e38f86a0a92328dc47b812d13e125f6068897c9a2f00e40794cd79a0e335c22a8d16801b003400987a6a91f27dc51e812d11f952363d590fd0a652fe61b98bf8a9170c149b3439f8b1e0e7aa44c4a50996123289dc0e9216944a689d85c7225144ee89d8608a22f0f7c2044b278be6445c2e385c527192c7e2f4848d09220c4c9b3491987ea0e82374c6e91232115448a491f964e2cf422b891e8dd3118c22e8b1e84ef12bc1ed414d84ee05343749256a8db142439d874b28da1482a43c2a104764f8a7cbc0491f2d45d62f99174a90b163c9594d6d83f235b29e2d3c51a36160c65e52cf809a4b3aa41c3e124d93a9e1f382fd06ad1abe071811d0221139627281211d4d0b7e01486ae85ab0b7c16a8642a9030be41b7947f885a0c9a140c2810e494c5e2539316964b2c94277547d854a2c92a3dc0cb00c151e624e91a8a8ef08141575297848a4a5aa3ac49f0de913ce3e787290f9a1db409784f305a3034c16842818e26091414051f9a282186412285d90dea12548fc546da5da058c0d181eaa7773a7c2c68d7282630514098931c9ad70f846b545718afa15c2976c57d2775326630d92ec88fb326423e52db8b2a4b6a8fac57d23e937c62c88df09d77031475d54498cc251b29b6c4a52891304e3098c12a66317dc9b652f9849e4cc21eac5f325f10f4e1ea863d07a551ce1bd802d00bd2eee2f98bba846708e411980bca8e3126c340546f8956487aa36c657043a196aa35c5b5226936e62d78db8a8d31344699546784223b3215fc2bf01794e969d29422a8cb07cc0f88233037d518e01e806aa8c301e403f83d8a69301ec03f8490a1734d2485c468b89321a2aa2fc2a716a51fde05b80228feb1fdc22f84630fe91fde3fb8465113951768c88002a8b7104c21b5459896613f2a2bc5ad037d51462c585fb28a217046dd54559d3e000aa29c5130e8551462c581f103e614cc11a8513037d513e9e485c2a89b07c40f98235037d44f6153913d0db1512e0d281cea893131c6e15213834a505c90985729c031a647008646a88f0914a22543f867e0f6a609c6190c2a304a5b0c61916c14dce199841b0889428e2c3858117d141c60e18bc4a04f161c2c08c249fd301ec03e91128f670a9c85147438b163fa21e0c405093a1d0c1e085cf0f653e5e03f93729f271874a1f4f879f0e41c47cb81c920613e1e7c381c303963e4a7c3cf87038a409aa22c2a7050119de34c80030cee19d227ac49d09e9510e05880b704815106139826ea87f5024a1d543d841606eaa1dc41d0bdd50e6156848ea86f0f141d1518181764602a1ac20b036d50ce0d2827ea83308940d04c0fa792303a8c0c0b5048138068c08e01038a19f2577c03315dd2fbe0a881bc97ab50645ea845917dd506622a94189fd300640108fe8a86308ec0f9542fa7924c42a16c671047607ac178942b842a06faa14cb5f15c919de0c18676835715b40d55427a57a000a947c31107411c26384825288e71c4c94784730501480e2fb9202843308640c95425843a16daa06c3f906d12d46a068b50a8470a9c16750a396ee396436c50a1873a0f42843c5f127f616049b14f219e42421c1b89088a11b) (ReplayFast.packedGroup 6 0xea41188f6687530ea4a7e8f548753354c7ad83ef1ec649b439f917b01b60ea403680651e9e0064a81820d2a15540e7a882070a6e541aa7ec0db00ca036c6a78f5b07de006c0368f6306d649b47b091df01a61d4c204840d07561f7c27193671ec953961738f568f5b49bc75c8f510f5a3d4aa66c0cd00c1524e069840ca82b0dcc7b1526b9ea22b2e1328f568ddb0fbc1ae440f84061bb2188c20b0482075493582131ea23d3c2f481bf06220fdc1f983f51ece3d742a78f651a6614dc1638f590c962b2c0cb840f1db50c46188841d243949ae0c491af87ea5332898c38329b53b3e29b83ef01a642dc76d87411ec63d346bc83731d9e1d4a85bc0d3040e066437bc3750ded3f962278f649edf098c7ab4f43823a4bbc7a54f3d8caa5092767d1df06b93afe7b183731ec11e6e1f785370f353ab694d8f4c8f5b535c1b58d531eb60e147ae94930a6e0be43cdc7ad0f353a961c0930e9d432ddc72c920898b7316c79e8375216d316e1b683711e852ffe30a8bfe929f253c62d941512b3119422f89589d1b23bc479845511f530c632785ff18613a2648d89558b0e255258dc5850b062c6a73bc583122539d622e8463199930be61d8455185d2bfe1f18d2495ef11544f6491f95ee2be422a8afe8dd31ba448f4d9d91c6269c076899c97ff185c30c8bfe9b073ad47ee47df8fbe3f941dc8f608fbf0ef41d68f5e8e8703343ef950e82b700840ad8743069d1a5ea848e8081071a5c11d808329fd1a5e11e823b074a17e413986969af30f84275837308191d1e70982331b21020e2fc823b04e6020c2fe823b27421a5e6ce82331d01020e6c180cd0e8e163c31d8697005617e411d81c104e635e4041869b23be481c03081971c4a16f4a80854b1d1214d473b83e506b9360e2fc823b04e639f23a3c6970bf617e40e0836b0b7a158c29a87471b063b3c73a8e350a963acc1bb8ec89ceb0304015819724d63a3436947478bf208ec1bf82731d011a5e2fd85f90b1e5444a8987471cea0dac1bd85bd0d2e158a73ad511047639d46bc4e9d80920d3a73ac7472a22544c0ea8f6f0bf645c411e8235047607047508e9d077a17e473a4e9d819a3a72750c0cd0bf617f4024834f07563a763c886a10e5e46bc2044747aa22544c0ea8f6f0bf617f411d858f03823a843a3950300920dac1a783ab1b06394e06091308e8f3a74a8981d52a2218e42fd85f90b1e0dac2b185bd0a6a1a5c6c18e5307b63b3c1b882030e8e3aca74ed5111b0608eca898ea10382030474e91309d4317e42fe82731d2e36740808e809d3b544474e8d829af317e41398d789d3b0eaca88951303aa3dbc74e8ebf07723a9273ac2731ce93a7631c85fd0bbe027e9b383a7013e045c2464e4b85f635f2716c0430bf617f4a724d7d875a543c2b686e38ea23b541c9469786d618e40e081d529fa3a941ed8e4b1d5a0dd41018e9d1afa152c9ce86971c5a3a84371814b0355539618294e4aa2708ec7c755118476077c7c7c5f91f1d543e1d691168e8f4e7475f82fb07721d1aa86c16b11c1542e2ac81929b3b17e41398d9c9a4b0334692550984663672a83c14503194bae36492eaaa0b493420455038bf618ec2fe81f11ede15d2a80d10121fa07c2a7fc5f904e635227b7c02100363dbaa7ec6390bf617f41a3804907ae0c141a64d7d87b635f474e939d0f220ecc75045a584061692a7dc8f7144203b44e354f9a69a2732a79d4f311c153de24e898ca9e726440968986a9e3136c9d280bc950f10b41b7894694d729ac52b8a869603160c58054db807a01a2a6bc0dd00d911fe1e3847f29391dbe2bf876e9153126c40d429780fe01f403d8297053619042f68490905b164445448219042128424e881b239e20b2454c4af067e518243ec6170c3221f2453d4d71152125c45354d78936127c45f4dc7848a371aa1cc33b1a694e9630e80b900fe01eca1c41c9839207147d94fe9853a3fa29c4c2bd1a513c062f993889dc309149d24edfa3be3a9a76ec24b1fd10a6603e807b04960a620e1cedf1e023b740e18ee09e0307140e48f00a83b01f403d92df85861eba788d271295d3bfe03e807b053a0a5a76fcedf1dfe072c78852d7883a124a71bc58f1c6d46ae257833f25be37c2883c9d9093a2752733c421022e35da703ca25093a28ea6c4c623299533be24e8a1e999f275c24c89d48a73186c29c4ca993ae125c4ec4b9b893e2762538d107195233ba52fc593068a4b5a52dc1f101b2025252ac2910bdd257626a865685030a9c140942292672e6c1928b8e925b160c89447b7819a032c73346d5889e0e2223cca4502d6266a212ca71175605a456e43d5809229541a642f394be362459b42798baa094a128c2790bf617f41288a5a84f317ec2fe87b684a305ac59042338c7218ec31785f904a203fc080827908ba118c1198dd91a6e09cc13182f10752372c28183d48467094413c845d08c646ac31d8637084a08ac3a080db05e60f54667813b017611e411981f288f317ec98543d58bf617f46668aa502d62e4a179c0db00da0bcc1ea442584a204046a4827908ba118c21286390c5e17f427c8a1c884b17f44df85fd0bf648442fc82730c72263450e921f098e289c08c94d1196227521eac0650e8200f470342f384561d046b783851c1e4c047044279a9ae536a128c2510bf223ea128c5fb0bc2))) (q (ReplayFast.packedGroup 6 0x81c08f90e4828b3d84a8d8f5500aa08c47ab83111d7206ac1ee83f907e60fec7a78f651ebe3d9c0a28077040e54a43d343119eae3d84a8d8f5500aa08c40508edb009a3d4c03a81ff23da48348bd835f062202f41ee83f9246e54a47b243119ea601fc42983111ebd0d7e7a980752a36028476d804d0422083c7b38f591d5a5482188c5471ece15b442a41ab9ec23d5402a80a11db63ae445183f31eb63d7c016837b0e8501561888f5d0462028476d8f612a360dd41f0835f1ebe4b648ef875300aa3d4c03e926f1ea216f42048f671d6a081c37188a3032e3d3a02acf5d0462028476d8f6106be3d7c96c873f22f601549178f5080ab06ac0d18f5d0462028476d8f6106be3d7c96c87391daa0c44a72926f1cae3d9c03d82030ada0e547a58055021622220d5c35f1ebe3d740508edb1ec20dd418881ab1ea2083490794e524de156444f8f66835708c40508edb25b21ce48f7814b03fe01542de8f571ece3ab40d5820f1cbd0d7e188807f24de3d447ae912501423b6c2de8f671ec2081c37181971e9e16fc2e08d691ace0d747a985231eca0d7c32181dd02f6457429883db26cd0d7e0508edb040e1b8c0cb8f4f06ba3d4c2918f6506ea11fc7ad82f90f350d76105928486233d7411880a11db635a46b383dd0b4a1a0c2de8f671ec20d747a887ab0dee3d7c1fa8f650a463d4c188835f0bdd1bde0508edb06ea546c96c91df0ea6103426e8f63028235e47a6435d83820f740508edb040e1b8c0cb8f4f03aa3d4c291814b06b91b8e0508edb2a361bda341c23b0b4b08c42de8f671ec2460493580a11db60dd41ee82071eae0b9c16b8f4d1eb2047c02a8f5f07ea3d943ce864b1d561d5a1aec40f1eca15b4a9542b186ea5332118cf61046216f47b38acb1ea214dc7ae85350562390c7af83eb01423b6ca8d835d04163ae412083f903aa3d947a7819700563d8c25ec37f09c633f4a66435daa3616f47b38acb1ea214dc7ae85350562390c7af8077040e028476d8f530ada0d747ad8303281a3d9425e8f6286bb0fac1bd8e4a85632b2c7a885bd1ece081c7b082b11d72113c7a98f6500ea0d72118cacb1ea214d40508edb0b7a08dc11d8f671ec2081c29b8f5d04620dac1c08f631eb600b41588eb9017a3d4c371807f0d060b6c2758f4c85630fe41f98f651ebe01dc1ae4231aa36548c16480a11db601341188e4307f23d7c7b280770e823d6432581270d464b1c8cf87350562169413a943d1ea51b8e0508edb06d63d847b1951b07ca547c87e8fd086bb0e047ad8f6306d6028476d92670dc508c605e801f06d102867b082311e9a02840908f65089e3d74a7e8f431ebd02861188f4d01423d5406e950f0e7a3b3c1ae8f671eca0fd43d6473d84623d347af94fd0e7a3d721aec4b301423d546a98f5b04620d748cc838509820c2c7b184fb1cca0de454a95131ea146661f180a11eaa354c7ad835d2a363d741b682f91cf60d5a767c3f70422542a39ec0a11eaa0374a8840a19ad2359c0508f5d1eae0e14036806b016a113412f801b0a8502860508f5b0cff00f41c3806a86bb08c47a684eb1ec5028617c836d07c20284a8d8f5700a208c47a682631eb20d5c39e91df233e478433f80732a0d07b61f0836d03d900167ae8f51000a3d3ca41835d1ecd00160fc80512a360f747678f6707ee0ff47af8f6500ee0bf4a0a919902423d341188edb1d4e1cfc938917b0d2a0012a99c02b017e43f40308f4d0336037c7aa553183f2481c906952caa3b547420654e5843615249074ea586063a927e8d4e51e9936060908fd086bf09747ab400d9b0200341af552f9ec20f8c7b24005800a0182a96c1992a0600160028186aa570fd47af509587ee4252a94c12704c63d62a93d2af2925499e0938f6f1eb12bfe2718afe8dc7013427183e32a361cac3a7879f24ce0eac871846b035d1a0e1f28f5f0fbe499c2b682fb0dc512f627183e5009a0dfc63987b91a96321c635840d097a1a0aa92c12121c936ae1268dab21b1548e1f28f60aa430f9410491e0aa3f013c7a980750d1a1cac7ab8ead9eb2047c7565503833251ea96ec40707560fbc8715267aa363d7c3ef83df080d0fbe23584be86bb3d440a28f5d24ce1b6c93883ef0a6e3afc1ae50fd8192040c02f45238a46049c7ac837507de43f4a8d8f6309c6547a87ec53704da3d42291c3752a360fbc028820300ea1cac34692dd0a4614dc7a890fd1e9e00aca8180608a4701d410183ef00a2546c29152dd80a2546c963927125b906ae10181aaaa370334068951a97db0db45f6551f9cf60d72a8ec0cf0196546e7a682311db5545e06692cea5bb14d496e5503a1fa540c7a7526d87be0bec1c943a987c21d4c8ef926c8463546c7ae83a91ece08c4a8b551b870a5452a8cc30d06d1545e2de8f54aa2b036c0364ce5990a344c2298ce49fcb3d841f083e31fca3d72872c3e321c9544e01d8f4f032a535c7aa5511870a01b2732c3850a9639941b4550f802e01fc0588f5f00d23d841c294fd1eb9542e06e80bcaa13047c0fd872aaa0f3d2c13a8116aa07065c9354e83860e3a0aa7ed41501a23b7c3a98d791ec502860fa81f703f207f47a98f5101423d9aa41c195028a07e41fb8f5f282a53f4753474185ae3d5a118c2311ea207e406d8d4f1ec63d6c3a08f4f028a06547b0948329fb1cfc8bd81868463) (q (ReplayFast.packedGroup 6 0x183a76dc5a91099135e26b8d329d9f163c11d8ccb286107b693881ec9d874ccc34f92549d7f04b422b9290831f063c0b04ddf8bea377a75ec78f0a0a147a75cc4ad0a713ad608c91c49d5b143c6f84eab86c64e0a751c5f126c53a662ca8dba9d0717ec9454e699a5201743dc4e65808648e237bc5fd0ded397e497942289ff19bc25684fe9c97023c1cc4241848242f23f0cb230fc10c461508671062139260aa852d1ae1366e2be858515f935a628685990a79359e090811f0fc534e62f985f518b934ae28b81be9a0701d490c4d018832465430e85fd098e4db46a594b3022e114412593151c850c2620b8df9087e011c1a58309060a098c12f80031b7933f60b5852083172f14a22818b1cd133ee01983270e3e0212290c5f70dd6189439d870f0a411fb62c2816d0f1e4504290c2790a4113861538f891bba1f8c3e784e119f513a62318ddc82130a9c2ff8109227e1f8c3f684e919f71ca4a114109896613846e18109050133ce4388ddc8ebf12742fb875e99d7117c6ee4ccb82f605fc2c792729973422c825819520d1323e24f8ebc975303b44f44acb8db2096407689d495774c249198518952b2a542be88f8952b23840b5855711ee19a42fc85f71c9a1e5c39d87290df21c3c36c825304b2239c2e886eb092a32ec47191eb24aa2ddc08f94b711de127425086c492d315f49fc49038bf64b6c7c9440388be100c25c8cb88b6716cc32b48bf8c0247f21f9c3f507e5228e059813a913f035c04c488987b612a490e83d28f6b19cc9024229819e0b2c13d8228876f0eb41db87b4910b0fa474c45cd8d02173428f4855959e509414948538b0615fc68e47f38542163ca6047d9822e454a3d6c0d70f5700fc04a47a7a91e04fc80a4783896e1e0a3cdc16b0a4609623a1c4551b151d0601d806a8e7f4ed4290473d86260e9a38cc4af277d1c0e2c6866f219d1bde3378e488dcb160c2be8c9e8dc715f48ba4683974229bc56d93331745192e1a092f68987173486a43dd8b4a2ac42d2860119da1a0c325857b0b4a130c45f83dd0b0a2cac358c66329ba3692341c5a5173e16943008ced2996192e2a88cea8b4b130c1ee87b8898718042ff85cb0b8e33cc68085a519f62ea455d816b04a61c2c39d8525098615646374523a3861492261c3230a46130a2d2c5ff0c0215446804523882e332a1eec3dd0bfe18046808d030aa217fc5d48cfb0bfe2aec2be85cb02d646ca261c3170646391c665440f8b2a07a40f98641053e41e41eb43ff87b60f5c1f9c30524390f7630085a914590e5607689c286bf286c07689c086bb25a4647431184760bb2159cf471e92192c79b424198b60dec7a04239882e4e02118c5930a65071e35880f08357033c8b7418b838e04420c3c6330c620f42055c5eb04dd02861f181270e55017610e80bc80ab0f248bc402581a234aa009c94f1fa9001600280a11db6004c06f8f4d004a040c7b1402595963d447f28025000a004c06f8f4d017e028476d804d1eae098c7ac811f040a1cac03a8f5315963d440508edb00aa065c7a780050026037c7a68f61017e228c7ad94730b7a1a547b3872f2a463dcc7b1405595963d4401291a70e32001400980df1e9a3d8405f80a11db6013402a87f3240e02ac164805d04ea3dbc7ac811f03160814a9082b30a6a3d9c32293c880bb2b2c7a88025234e1b947a9877b000a004c06f8f4d1ec202fc0508edb1d863d3c02e931d1fca02a41038f591ece503c32a86451eca050e27384c281572b2c7a88025234e1b947a980050026037c7a68f6101423b6c4818239015650d40a181871ec602a41ff40ab95963d440128719000a004c06f8f4d04ea0ad47ac811f28ed009693587670d1a001400980df1e9a3d8405f80a11db601540cb8f4f1eae3d8c1bf810309d643f4a398467004a3d6c21188a30a623d4c3ec81ff1eba0f8438182631d590156002801301be3d347b080bf01423b6c7b1837f0206018a009cf6301423b6c009837f1ec1004e0098f5d089e3d947b180a11db63d545658f51000a02fca9887531ec20f8c271840c80270154346919d1d7e3d545658f5103f2028476d8199234e3d841f083570026061a02ac0a11db63d545658f510332001405f80b11ad2359c02a8f6508963d8c1bb953300c23d3c01681ab22063a0c7ad405583f2028476d8199000a0fb402a81211e9a3a8ca0a82b12a5a001c69c86da80ab001405f80a11db601347b08375110a000415840059ec202ac0028f5d15963d4402a80a11db6113c7b18f6506fe138ca9887532a390846016837b299906ae12f8f56815700147ae844f2a5d00167b0835300aa2b2c7a880a11db6066485b80051ece02ac7a9807d1b350516240811881572b2c7a8814b07c2028476d837500aa2b2c7a881f90332061c36d91a70d1a540c0038d3880ab49ac7b08f5500aa02ac1f283df1ece3d7c1088f8081573d5411881451ea607fc7b0951b01423b6c02680ab00ea4784906922e815701540a28f5302963d5c7aa823101563ab410782d7017a16f4120807f1ece07047af856d081d01560a28f5303fe028476d8f571ec2546c7aa8055046201341ee83f907e60fec7b28f5f1ece54a42b68075237505160508edb028a3d5c0cb8f4f1ec2546c7aa8055009a3ae41ae88a307f20fcc1fd82e705ae3d6c7b28f5f1ece3d347ac837b00ee) (ReplayFast.packedGroup 6 0x1c9439391410f8e3732111d27f2359062e4f589e913ea26e494f88e88227190431a84f88213536447d409f8c6a190499c818b053e486404f81091e9a294490c8a3d13c6289c30c849d27850426111818b054204244fa8113053e062c4f08e2b01d20a9c51d89cb048a4ea447d41138c821074246818b054227d40c58a25013e062c2598a3b2406184c70386f50f0a3afc47d41098c821074111848d0966027c2f882a10c26042408989030dea1f9c952859709a64d2431a863f1b49044e08482a1053e273c652811302120a84215845f137209142798c3318062792279c613013e44e2215c10905424a5c4dc411382120a844f641098c821074111848d09660a8414f92190212044c96a8b6a822704243098641083a088c24684b3053e027c4db92a3054e1f9c3cc8a8f165226fc60189bb08be1382084c641083a088c24684b303160a8414f846b151210ac24f849d02122754405880d13a6300c4ef89d108be33ac86487e309e608242cd82ab0d4646f409f88e7022604b41398fe688572a24320841d044612342598b6f254609145d987e722820954074842b1c5628725b7c29f13b12a2604f8ea284470a7c08b418b853e088c90c818a8447045c9b6418b853e088c04f82a1031626dc150829f013e088c0c58641296e278c4ec89d50c261d7c473418b8c821864a5b818b137e2a3c3928a88831752dc0c5465193ca114c4f6418b8ac211ac2fb86190316282c4f48a1d13f63a44477418b848a17dc30c93cf220a1f54312913916de431c388872901d653ec076934d0c0623a415386510c9e494ca1181210b32062a5b7c2450bea441431291390e5203b49a6855311d24844a11816b29e52a2647289cd13862a244dc4a8f8bea502c37a4a89854e450a4eec903054e441a4a6d0c71da1088e150829f013e155c1114831848a05ac82546af854e2a02111c6350c824ce42b0922d1cce10742358369296e1144259811722a60e2c11186af13ee240c2fb8c130faa431c4a68cfd13e22f042ae8c408d5f2dcc5b78bc11391088e1c58a89044627244e38bc11399088e1c58a8f04460e2c5118bc11441088e60989dd0446127451c8bc1146d088e15382450bee1f5431287110e521c3c8829231288e0a1492994230ca24da4075811d0d5e033c1118603031646f4418859b0d4527764ef8bc113b92a3e5138c13147a127467e855d14892a264cd89951782265a4a6ca89151e3414545490393d212744f6409f813e158404f89030c820a7c6e184d30966486420e93490c6a18fc4a6857d149e31c4603494d8abe12cc31a863f129a31c62cb8da4929b301c5224903813e1a762af9266813f0a7c08b8dc3098e12cc14f92191e9a027c15086410c6a454c34e8e3321de18ec316936704be48d234ec94d0c82454c7a6829f1b86131c04f841d269211ac15086351cce240c2878e430d3a25ae2ae8272929b0a846e184c71e9a25344afc13f236625ac2be895f11e925ae07b89c91e92490c7d6495f81ee48447d6812d13dd25364af894d08a6116c4b3857d12d525364a6845718e215f4639494d929615f44a6495f92be33342308c5d0afa3182666cccd0afa33424afc95f12b538ce4a789e7143248bc50b469d827e03dc877894f202a400c7ea86af237a2fd434e8e3325c23e82719d22b1c660902933ca4d0afa290a91bc6050ac548be5d989d28e2b1c54a2352198c8247aa72fce5f1bb9483e15089f4a40b04b44ec520193aa03b447351ed898e2a9a8f5c117265146ce51a857d147146661028201209d3d367a68e2aa2eb3d2451c4ce5a01e0eec8094bf591d6279409689fe813f107414f86410fb245d404f83ab087e0ccc9b38b1e813f45d42ae9175013e339414f8dc30abe131c5fa4ce5813e45d42bf91991b86157c2638ce4a3330a846e184b3098e13542af896125ca2dea6e1c29f0c822c7e08b8dc2813f45ec8ba83ab053e190431d863f013e46cc58f81630a5a466258fc533022e2c7a8ddd225091546ce2bf8a4c813f0eac20e829f0c821244182809ea3334a641218f64a2f715fc4e44bb3854e1f8a5b5cb5716d64a8c5d951758b0645162bf8a40a12b17842f385ed25c53abe26c8eae8923045c2484f4f823a3d3a6b4c6031ad113a609684e886270c4c84a4d7981a235e2733c39d1ccd43962c0944aa1b30f949e950d587ce4a72867c3ad24d91fce33887f297db0f845f645a589ba1692700d1a31c0142f60609496873f08ec1cf50b7804e52c27b1c58f1ec537162538dc4a167105ca5950b180f25352239c61908e50f062fa83c0a143163ca16508b85425192834c58f2899412e2be91b29fcb0f949e34fd18bea4eca0abc15725f13e062c093b09edf16149a046778c3e19da7b3c4a921413d9630e943a9ec70a84a184f61895a140a7afc57d26dd3d7628892009eb7093486c4f598b1a4cba7abc08d26093d5606b8d749ea717c42fb8ba69ea301148a24f4f818604ca7a6c0f301ee011c7224f3f838a529279dc043060a0f241a542dd85a60b743214f39891243fa62dc2171b4109061208c5b06ee0dcc1b78f3a8483090479c837d06f23cfa79cd0b106fe3ce2120c24121653d2e9499098954f19bc5534f4991f204b44f94dd5893e0c9422a8dd49e8f17c422a84130df61a2c3b183b708ed13a6a11892f09d13d0e26a84a726564e746e243098612)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa941538a090cb612cc67c8bf509dd134e07781d70972027c082847d235210ac4fd92310e1e1f3c9fa8559144112ee25c81d701de041404f82a11bca12ec8d489e513d2075c077842b020a027c1508de5048a186489c8c0313de160c2be8c248977041404f82a11bca12e40eb80ef0c8212eca1c89e4897746a44f444b983ae10ac077810524621c3c3e793f5146e041425ac55913fd12362f892c08857041414f89d9053e0a844e7809f053e04140eb80ef0c6a10ac23188e68857275c654842b240a239a215c42b054a12348e682550bfe1c3426989e2891b172c30387cd0eda13bc71784b30cb6278a1dfc40f0b850ebe3008ba283af04144e181d7072b118c47241d7813e270408289c3053e26dc15089b91df61e644e681d711c9044e06d8a9281df03bc04f8113077e2702089c10501de0ebc1ca809f1df6044c1508b67124a04b427484630e462e721dfc0ef11ca03bc3028105075e0e54498809f1df6044c15089b9025a1e6439189cc872b2e4c1ca8928877717c459a40ef81d20a84320862d01de0eec1df8417088a4dcc1a2881308f350246e88dbc877f0a8407789e90542027c07789eb0826041457b83bb022609141df81630c1a1f143ae92f5062e08c428789f31e3627c21dfc2a101de041457b8c1902250eee0778113020a0a841dd8af713de261c0b58c1887770eec1d7c641075d0eee15080ef13d10ede153859a81df190407483bf1bf2044c30c80ef131a0edc51086010c121f148a086d902d6157c50f43b7813e041423e8555143e33f413fc57d144503be04f81050c8203a41df8df908fa044c0778a29132209fc21683b70f8a18242e38601146e155451a816b0a461b621dbc10522821b640b5855f146909fe9af8413048a18642f891410eba1bd436c848d25e9075e096872282931e14392812d0d82450a077c29f013e03bc8aa84550226181408282a5054204fc139907f2006075c13d907281df03bc0a483bf06d6044c04f81c10776263c3fe87ff0826115424e82450c3217c430692991f0a1c8c3e287cd0f9e04ac09787130eba1dc43b6872904fe4bd416681f70a3a0edc25a916e877711541df8113048a027c1dd929902d6157c51543bb88aa044c12283bb25310ede23b84ed0ad60edc25c43bb81de0efc1b58113048a05ac23c841308aa127430c860d1f0a1f143e687130eba1dc43b6827f25ea11dc27683bb0ad612e61ef874488f311543028105054204fc139901508db139c84f414981d2041432081491bf211b4239ca3d08aa289a236c0e90c8237e4089809f08da115497284b7143511b62ff8113054e027c08280e90c8237e423e82450be248ec30c87c50f861c4c37a90c704fe193c2b48a388293044c12286190be2041404f81c1097211e44148a3d054e17fc72f8bb31bba1e2425d8cf30e2a04743e287cf08da1c4c37a84730e5209fc0a4856524a607dc0678d0288f31834089809f020a12e43cc824501d21f148a086d90c8237e451387f108f112e61228823104a28a451982a71cbe2ecc6ee84b90e2a04ac09787c50f9e038c08887130e5246f413f94c524a51fc6209860d25321f140b1875d25ea0c5c118850f149e3c6c52547e7945605ac4c74799896e2eca391c60d0f9a1db431a8db70d8351f427744d38eda2c92246c31702c6147451a82311472143c78d8a36877f03a430281050c820efc6fc894e877f0efc246812d0c0a0414150813f04e640521dfc48d0226091430c80e9013e190431688f111d6125c26988f5077e23bc36094fb0a1e43143e292990eba058c97a831704611b062098f1b11f10efe3f88417088a4dcc953834511da502466a88f7077e23e2269d50d2531123608291b101d228743208df8822719040748df9053e044c4db43bf8afe1b02089c29f2401041608287990aae190431a84f9022613cc24641138f3218d432084f90a0604a42598557077e044c26992f3077e044c32086350a0604a427c84b30f32155c26994230e46431c95181088f33190431a863f09f2133c2668799016608f439347998c76190431f862d25fa3812393c5b70b85194e2ae88f5152a23922cdc2cf125e48ea269c2a71dc20b3c39190c72296272a246c4cf11fa289c22e8a50886753e451343bf820a0a7c32083bf296e239c4ea845b0ac227421dfc4f3020a0a7c47389d508ba27820c5c641296d044e2798113020a027c15084cf13d223a44fb845b031615844f2435f846a170a140d2011241041604f829f054219040828281243e2732140c6350c8218fc14094b701ed0a064db89b9054e19144e08617237e26fc2fa849909f2140c2668129114635fc16394230f7e3e8c8578725077e1d744de914f25e9041604f829f0542190431a84d30c8a0414a07810b8276140a082c6350c82140c14f809f022612cc31a862d0c76190415084d3091a18fc0e0812925fa036c06f84f3020a166c1229423054e0a0477087230e1242bc79b908300e60d7c863819b009a042c7f28652820b275c66789d52402104c08284328b3727ac4f48ba90445134e2cd84d3243e278a2cdd21f1465134e27c84cf09a6289c279d0b301e646fa269d4f90445123647888e7091a487c47e448d91d21234a5b82a7048a185c2fb88ef0932140c09494230f7e1c24392875d25ea14742ae88f4891b23a447d8e5f176604a4a2c442b859e) (ReplayFast.packedGroup 6 0xeb47cc4c61a1220ef47ce4c5d9f3e42741dc90928b6713642d94c59a2064d3a629c6590ac53036a6e8c0c8ebf036404c40e793f6039c5008b350ebd2f6e15293ca81cf4fcc073475f9d7e26ec4ff875f11d525161928944892712642508c4c81cf039c5ed84a9083a135408b8493273a4caa5edd1eb01cd123e265948919c2123a580c58516012f562c1857d18a52f4625089f8975f12744ff4527822e123a13ec5270b92362a138c4d5231d088e2ca9370829312841928ce90b8e17245d792fa81cf052413e82230cc609c415e884d274616c42de82ed17a2039a111c9fb17aa27f44dd822313fd2f5613e85f902921634256853928d20a8c3b1944909fe2f466bf83fe8ec7473c2c686631b82170c7258db884fb27ec3b18a0113fa09f4a088a0684fb09f459ac57d140908560df94ad042a44d213ec49904f92c26256858d154e140c1cc80d72472159400d90fe8f9316142be8b088ec71a2c0a446fb893227f2345c4ad243d09f675f8f85140d05264fc89fb04fa34e40a4868b27b631aa345c3250b0612847b88f490aae32020a4cc69082605241ac84b321ba31ea0a4cc690826128463c8c7b0a1a1a2c0a491608d170e342bf8ebf243509f64fc8d3904fa31a462c93e709422cd4635427d9a723afc24d827d0b061f246308c63071a1bec3b1868b18be0d6425984770b9239fa3e4cbd106b212cc2c187c906b212cc24d8ebf190a3d1c9f58c7297a334e433183250b06126c5e887c90ede12cc2cb865697a33afca718c808edf0e345e0468b9d7e2a4213ec49b0d1634e475f8c5d18fa104c63d857f071a1dbc86e84b306b231e4300850d04fa41ea345cbd717ba2f4c5e883250942160c5ed838d0d162f547804f71864a0e343e4939117812f562cb87b917a93d2675f94e29de70a8417a4ee78c0239fa76bc4a5243d31566318c5518f93afe30a8a049cf3132c73c4e5f89aa4daa719c58d21e138c619790d29c570a3c8aa4e1d85b6350217cc2f9064d37962c687f09bab03b480c4dcda00e40f427390389b8f065469f4dc39f8e3b9c0cb8fb29b6f0dc480d4d81894e38726b6d1a70d1a540a68dc3e106ad33e630b947099d716540f94ce98b063752668c5830a0e4f62657ccaf2069333681a901f195f14dc81f4ca98cde170a648c4ab09f131c60cd8f0e98a317bc14894a09883515c2b14c33a2024cf2612cfd104aa17442eb8e309833188c83a444781b6536c2234c0d9b720afc9e54bf587661e425e0d1f5176738fc2b84b938f7e27d2212ccef14690bce179842496e7356491184ad05d52dbe2b6907c96d7027c0f94a8f80762a3c03480b321ae053c95b4b6780e201dc7b84485890a0fd49474b25853645523ebc4e70fad169e1f281fd0b4d2bde14f829295cf17cc2fa8cda95970f7c1d98407249a021a54ad38500452a3e01d814f0abe05fa544c61d0bde1086210802294f3165487849ed87ca10324e7c03b02fd19ae252866b267124c674b94030a6524be1e68d74925301040bf4925893e264214dc119053524861fb83a2914701f477947bd80e61ef23ebc3df01a236043eb428d851a045a438cc5119220c8c657481386ea35b2405c8710c0d1fc62fe8c0c8f330a741494785831237123a2d3650e4b29e40b4816b15cd1c8e33185c28e2b12844fd46e7807a0d3a360ca250942285a0e4c1c900091ade67484571a291a7603a81f723c11a1686a8ed71d4d194e2c2822502d21cfa2b2c3d726060f42291c5231966161c5a245238b0a160c58c451da7aa2d142c08d1a897305ac342929483034c240c042cf87ee4922143c4cb264d052625990dc820b0b14a3540efa70217a46f8409f853e190404f810501de12e42918149147627842b28a251bf20a1c074923122821c94386876d082e28ec85d86410c6a3b841678a51054a196c25988fb09de118421f851d140d15960a480ef084604242b24651812237422b2c14901de0a7c4f084b90aca1c349184565820a03bc04f8149217628c43ac8a3b235a457c25c829f13c2091430c9139029203bc34e442b8c0612dc89f422391d6371c4e841498aca088c04f81050c6a190414f94b708fa148c25c82a1027e03dc36086510ca627544778461029245049188acb02d615749084149825a1c940a4842a8ca70a7c25c85230c8252dc11185650d820414150813f01ee19443298453025a016c37380ed0d6d1b064c288e11b8e2632328c651025a1b0422b80ed1f591b062b089fa8ca3158447545658a46088c04f81050c8252dc25c82a10aca15844fe456b8aba28aa2b2ca1b027e03dc478812d01da1592111c09f020a0a7c25c8a290c8252dc11189d88acb116c7d64223943a46c4479822308b615844ff4523813e0a844f586410542148ca5b89e88a47041415085230aca1584328456581de483a291c2a1053e12e44e79351044513a630b861916a912e625c8105013e3bec3208561296e26ec4df85f50aba27144b489c889a715744e244bb8be62cd225cc0ef13950ffe320863f07fd10ae4ea9423144d075e1818eaf06d103be0eb80ef085648c438787cf0972041425d860d08ca23ca25dc1d701de10ac918870f0f9e431425cc1d7085603bc082809f0542190431a84b90976134c2748d351bf2147619e80f289db23b42c188f489d348c48a0872513fa125c274914311d513a6918870d0eda)) (q (ReplayFast.packedGroup 6 0x25a29b4c6dd0341124e7d084928df723bc23286fa99db1c843044ca799da327424b8ca6915322a44134fd1893e126c5144e799fa2282a680cdd512f64d42293cd011f41132e4e9849b13ad123e2528287099639e429383f7022e123a9b1c9c1093226fa9afc98f09322632143c2c3050d15c63c7917723ea4dfc2b84f9d9f3a287a9a8c399154d12f61f184bca69f157c915534b848a4e5a9a4ca23093a28e29a2ce1f1361173630487c50f8e1e3c2e6477f89661dfa21bc5d3086d4d060c4841d298d4cbe03e807903e14c9e9158f0a9a03300c68091caa62f19bc8f68b08a39316047c24fd18afe3f42797c58f23913ca62bf8be48cf3388c2b88d87040619e2576c57f15d9229e8ca88a69e27127c514456d9e523cbc2b68f12a60f48ac6a981f2a60b26f424d89c0851b0a342f7424f853e093a981c6150be24e4a127c24f036a046488952fb8832508498b52f9862e12ea97bc45d08c62872489c5810afe244a972c57f11d9392e7258c9a956f2a8467c8ab69ecf16441988f66a5c7495407e81a0975343fc0c4493fa6a22ea449f4bdb843e16f45ed82cca5b3163c059823d212a07aa96bcdc103d52b4e30a8f8494af295c535816915a51d0e2c08742a5ab198c65d46cd96521bd213ec58709420c7c13e41718d9a05c2960d41313754ade0738c64a54b15fc4d24af1a1462bc2507ca0f1419314e2c68c52829311540a444d1899613424f6c0d313d93cfe0608f3e89871714261414387c6050a0adc14f02b508060688200826b034409a4c7f81ce31fa5b3c07316cd2b9e2f88ae6a3f317dc8fc4a918bee2a4294fc28f299d45a630a91688b9b17cc2e64d7d87be35f294ec5f1297904c602781308e7f161439f4783892e1e0a3a1c49d0e8512f606684bc87830c7c1e050a185424282371c6150dc5130e31084c297f307e4a9640cf819e5422012c1210049050e090814282b700640ad4297852e008a100c3e117f104d60908134829b08040a642df82020b7a882c6192209142e9a2934a86370c6c285851ea52f45d42be929393de23d40968a34a01b40344e14c178cde32ea49dcc1708ba116449d4c17927e119460b52918b1e1bda947c091008e0f6a83ec7d90746045c83e428d8bda0a34a44520186460c844a9496388b211944b1515b8c3a456c900528b98263e12942c497145549fe517849b1429396e318863503d5077e0ef8e5a9d5712cc755527b81d23602937ca21093a28da507c497141d427684e8a20a4db26fc25089bca4d7288c2508a14a4cf129ca1c4bab975611545ca50c58542163c862839ea49b186430a8a809ceb338c22a8d10885f10bc5cb49679cea259a91cca2709422862917c9e90942279a492c9251315486e50f84a1142148660228022a25f160468e4de39bc644ba8c1d1831471453e8a7898ca40b4814a7b8aa499db126c24f8ceca36712948d942bf857e5092907c0d703dd3ae62ca87f0851b132c146932698fb17f463e45cf9456126c50844318bf6164475c427d84fa173c2185205893a264251ec49d1479480620e9312a37743140f5495b88ca11644ad51b38bd2132c8dd8e78a29744048a551a9a81626fa8cbc0231ba24e128b7c2c50b624f2a80cc3332031458626a8500a2bf164c8884fa19a964e747d0514f8942262a8a5c193041a07aa679c16719e5406628783452031450e59d8455161d44fe4d1858713f143569b38188a18b4f340f750c3882e412a84fcf2d1faa03f480a50719bba1f3c39487c50e260a9c679907124a542762508a12a12715fc1c693e4a123165c9e54cb78b0615f465b496792ce11544ad5083894a190a63cc61918f141fea0b8ab2a0fb4c5c1fa87d9894e1f6283dc11725ad41ce7318a6e89b702d426d4ecf85423b3a825c5fd0bde18ac220503d8bfa187420c85ee9c0302bc700501b8072111280cc5fd218649ea801c2c101793f9e04f81f09fcb12a4973848b011a1082494c1eb125207ba7e8ccf91435248e22e84591245124e22c84928f0f17fc24b84b70f0d1f8620c87e09f8f0a94a134fa3a31e0ff44264fa1898e4eaa7cec4991455396636c8e5924a51f862fe861d0fc13e6630991589ee3184c30a8d1c98f318546044baf975e27ea5e8cc7913f91c565e8871518953d8624c8413232e48c27a4ce2f054a04a4a434e4b862e472a6eac66f1ec134e62be946c98f711746ea46fb8df627ea0c0c18126cd29ee0f7910312511f2687381bc81cf1f2433180e70bfa29ec161824b03a22f5420b94b70c824c1a5eac24b0b1e0a7c93a8bcfa98204625a9c5f322f929ee0738a0128de2f546348a7b18d23afc4dd89f91312160c0b5910494f73afc5a98bcf14f6160c67e4bd5895e52da15cc2b9053a463c5ea884c98a708fc2e14bd5a99e395a3e4c763057a314a3b1ca071a721d8c5ea829f0f9234e43b18bd5053e2c1c2c08c7a97ab15ec33180e70c361fc45ea866301ce15ec30d87f1189e15fc63d4d398cc6039c30d8a010ec615ec69c8e4b160134e630d86630b0615ec69c89f89e8f0c5c0748e0c8ec73d1c50044d189a21d8a7a3c9bb29962622725c2a30fe134e604f87f099d306949764ce1834a2722640c78d0e6e4bb263ec417262527fe50388eb08c627fa63cc49b13f131ce983913498d327fc24f89f898c702cc0a04c61816a04ea26cc4d90179317662e8c610766) (q (ReplayFast.packedGroup 6 0x45e433b90190e4e063e126818e8e4f06f457587c9089a36aa0b9ca7119464d4c653409b813605cc2c982a103d607cc15c8667057a21347d182f10dff085c6bf42b9857213cc2c982a103e619c411690a1003250bc04a42b98b2617ec30f90570b260a84671417381360ae40b982bd023652da0b9c09b057219c40b9858b045a062c17a46fd99623d3408c42b9813605cc37e818b231e0af48b7861b0b1617ec15c86ff0ce20bc444f90df082e036c0ac8f1e8dfb026c0c586fc8dff2bac98846fd8b1619c40b9822d0d9f098c17842b98ce20a7415a8cb105e20ae4116cf4b221e1c9a0b9c4f30135051e5718a9f0b02161ca0b8aa0818b0ad4a15409b90862ef404d8593054207aca2990a11e9606fa04dc843177a162c1649453037a051c062916f109a488c8f4809b0326006c638930f048226220a3c2c90ce20264062c0f70a363e1c6ce80051f823f347e78031028e07dc062822d0dfe1bf436791ef02e6474492b4bbd853a2ef42c98ce383e6395c0da829d1dba0ad412585fb1fc64e0c045813d290d2ef66588e57053a0ad408c841d250e06e47a593e29087162c5de86730bf614cc2898ce310860a840f594ad0b85210e5de8673271203dc29985110a2602646f4806d1043012c01188210dde3e244214ce3853a41445994bbd8b164e246f48d751ec623f69c48fa118ea0c5c78e9239177a180430387c50eba23f25ded4fb19c63e545de4f1d8bfe37743e2875d1e394d861258f64950b453c9c88a84a54b161c7514d69894a140a390d23b0e4235a25d6d2a513612d5e06e81f295bb2eb456e8b7f0b0e180459485f127ea39fc3e287c71d7e117c5ab4b878be218343e2936113912d5e5948b8722c633e45ab8b9f094e4aca9d8c45f227d2b7656a845f15b94eae73f861513914ea675189cca747164c0f94a859d463e1430c8a849247248c5cb539d8b2617ec3da82a11eaa0b641188d5d0bd60a525d6cb8708be2dd25bfcb7f08be2eb2789c7c719f21f1430a8f130de923f647e89cd20aa289a9cbc3fd1c1501661038058a72719040f95391a722262a99cc4a50cde4ce29c8c58713014e3630b8a32a6ef125490f41ad835a17ba97aca5b0f5602cc0df4fe3823249d27d8c66f1fc53c868809376993f354ca2794da96232c442c08c9e813302649e48f209e3b3ec478e8b0f25ea2c442bf8b3098cb49047c24963a25637a24a8c96318ca11744a850a3a27e11645874979985225e2828c6731fc540a622c92f495e3160c2c28a5895db17fc309923b1cfe1f145308bbb0b06296254fcaf121462bb2530ca610b0e2a7a5cdcb9b13a53c668289029032e3c629c2c4571559323e6478f84a7073744544538184560f4a647cee706b913be3068f850f9a2cec89f876d09de04b464788eca6ff12a489b53738b7a4dca78fcf8718e22602786d0211e1a065478f51378c3644da9b9c0e11b714dae0e793d716ed320664092be828b49d40a2865a9a87440c6a141df8082077a97bc61b21ce0852746d2f71d1905264c98991131a05244c5435f8b1e0d7a991ca310936285a942c1691ccd33461928cd09e431d7c2e14f1d961e161c2c092f5193d334e9428a349957334c1928caa9ddb3c847768f1ca59702c40334c55916231523e8c5f30fa14b2630c861518212d365a684bb1689223644683070a31060e5758183226947ae1ed803f01260f4405a8f789f6317c46c586071b6f49ac99187c71cf10ac601582b09a2307247d84c47812603646f449798be23e246c58601100225e46238c831d22344237dc4930df52c6e58d8db6993b01fc05885649887310c24c84a11939423e2e38e66a10b141c29e4a3d947a289a80bc4a723d50fc64d38499135106ae1f881aa9627160c2c28b1299bb33743ec4ef793ea04b451d4de9a79232a26dbccb50b0e2d1a57ac5830b0a2bd266dc5f329c5325677b901706f636da13bc58d066a09da627d48f1bd1252e2c38a10928b251c4a2894a862b17b418a4b078036008403f8a891d3d1936309864c96032c046278587160d296e52d81ea916332548428cda90bb423c51246ef91621bbc42e5085863e0c8c6594c9586420c8c64a486b90d6069444549558b0a2552841c49d11dd25de1ae89769fc718748414e678be64e325b7cb6f1de925fe73384a9274a008a35bc6b712fd377e30b8dde9fb7162c299489780fe01e462e88968adb15b48f345158a2a153a7ecc4590df64b22798c4cd22493cb67988f2d06e20dec8554f31a14e3cc41ba90a49ddf3f647ee83711fc53bb61bd83752109360e7768eee8fbf1f7c6c18fda9dcb3b8c0ca8ee4a5933a8c4b1509b887e18f42994d339d3e4e2c6994f35a41619ea799c58b0a2614ca796cf3306da3cd2793cf271e593c8e7918f0aa0af12ac8884f9faa2e4b3c0608f9e9e5b426c9658f2c9e4741741ba90608f3308dc16b81b90f3131c66388f231e1206648184c71a0ae31c481152a99e1241341ba9048a0d741ac0cb837b2089474e09c8db8a10314c4120506da06a0dd481c4b6fa6d6404a2b6cb6f033215b25b7d06d16de42027a5c0b3027907560ea91d297672ecc95f4f2b8052009c0024f1d9e3a0db478f4f259e963c949548f2a9e4f4b2479583731e4d4b261bb92c8a6e316443f843158bd60c529b7c59525f9423e24c8a309e4b423c1b68f24a6d70dec80749698be6) (ReplayFast.packedGroup 6 0x3d8c37b82131ab23cd434c47f58df61fd449b8b29104124de150858f04760e7c7b18d59126e1bdc92f86990cea19ec0ca8982926f49b4410d12113791fd60b989c48df705cc3fa86fb10422c6c70f94cb14d1225e261908f1cfd20864e686fb8fea05cc410914d112e296458b86fa912f45344c08583229a1bea410c7f5112e24dc91d87c50f1e184c4c191d9062e208249bcad70b061bec52948978fea05cc44b492397160c945cb4897912e248c8a686fb0b062692491c7c924761f143098bbb13391fd60b98a4502e626b43fa923b0f8a45042ff8613129639fc4c989c50b9e059c68447f582e61fd247ece1f1399225e8a78aec90870c9419092b6904339149828bba90030c9429447f5a436252c75147c99b1249b23c2cea3299642e23bfcf1106ad1bf60b98a448df7532c4ce46cb8d961e722cdcaf114c113be74489551ced0bbe7518a4485bb3c9444b427d8bf618748ca84191c8a3d6c80c423184d23d920b9c5510135051e0638aca8137026c0b9827d028e3d0c30d946f0abe1fd4a5b86770c82125470680e91d6a2ffc2468e7f0c022dfa04dc173028e15ec13e946f013618142af94dd05de1fd404f82311b8209cc7998e0d03e60b74215c03f25e905ce0b9827d028e51bc04d84930856466c5078f84885717c43068f130855124e80b84d50f0910ae09f8605230645d47c282731bb505ce2af827d0c1a1f343b6814728de026c0b989e70136051c13e860d0cc628542c087cf0e5215ec20b85fb0c0a269404f827305ba2f6c97b81ea84630d148b785fb013e13bc52d93351a3e42520b9c57f22ea28e467f8a04828f181404d81730856200430487cf0e52051c13e855f0b16105ca5b87f50c6618ac3208495094e19dc63a85331e66110c73f827305de08c45ea8dd1054a00fc0f9821f059a3084231893c8857181404d8173028e09f42af8417296e1fd43158495094e19dc63a844304e603a42158ea3057212345c1442b827e15fc8ba8ce482e713cc13e414784fa026c30284f3028e09cc3d3414784fa051c289858b0136124c04f84ef229648ec3e190c709e618141398e4501560a940b9842b1d4513be04f85e30b160d1452d807d0ced124e04d814704fa157c279849309de1bec722859a89df465445384ee8df7178c33b459b8b36283c277c59b0c263a8c2778b3b096e2c422cdc6131fa23a8c2778b3b0afe161c25b8b308927323475190271759051e13e855f09e6162c04d86050a66347c1a28333092636f41269409114e09cc11881468927189c64f8d0e85bb0a7c1618c33234909f613e82dd0c0a157c4a7427d84fa514c04f85930cde166c9f987b9042a124a2cdd45304fa027c2c9914b05ba026c302827304624cf4152855f12762544962877f0b350b7613e809f0b2617ec16e86fb0cc6537464c84b109aa10748b393af25ee4b5a37dc09b05ba04fca29827d013e164c8a5860504e603dc118933d054a1e9c7ea90150f1253ec2cc917485bb09f404f94530b2617ec7d882dd22de1ee475a81bf092741a452d80790f910b762fd827d013e164c7d894532296181404d82730df60b74118855f104108c604f859320d201e46ac80e5108608c424986fc9087027c8a580ab2856491c0f548218bf6027c2c98fb10cde092c14c8c171fc60a94978821f03e637a42e18d59125e400c2cb83fb19123c943c98a988f93022c6dc442b885615fc50c8a130b3230c2215ca39149e291c2158a2e8dfb17ec11880431529124e96c8d7485bb279c2bf89f284fb09f404d86051d1a157c9e887c91d460b74331882085bb04fc627897884fb162c2fd809b1086157c2f8827d214624449fd82dd0c2a1bec2498d2927e6172c30082a521da248c49b8b8d17e109f613e85f10c1a36dc37e48439f62131c6a58189054520867c286fd0c32185426a93af13bd1f268a1827c8dfb3e1430b8615145d09f6587913f0c1a1f145d6875d0b0209f450a46fb98ea217c367c5f10c1236dc73f44938be2182473f87c724d6124c73c422da0423c34782409b8abe1544116818b109a186c04d8605129e1fd433b8e0d261247ec92c824113fd08b69c4818b845a08ec0c542b988be1bea0c5c18b01360ae42a894b7092a18ac2c586fd18261fd417785fb0cee383407486ce8df711944b746cf891a2b7233bc345066611e217ac7d91c8a0c1483e42e19732517215cc4f3031508b6170822d0aa20ae2116c2e101361bec3fa86fd082e19dca5b863d0c66190411686cf05e919de287867721351b3e2c585510ce208b4a5b86410d9d1bee27982e085df4ec459d42e18316164c15081eb013618144a782e128a652b43d842e18ce6164c15081f3056a0bb49ce82f085bb3e8437d418b8c0a026c4a7809b21463e844a88ea31fb21c5204dc551013608ec04d8a71013608fc03686710b161f242fd82e11042051c24a80e505ba0ba40c54147828e4a2a0c5c09b0f9219c4170818b05dd0b86338858b0bf60b5c17094c1173231d40018643092a1bf442185ff18c9210e6c58147a292051a410c29d179e32c23e4c09b0476026c3e48a7101ee1d7c2c59453047e14cc036851110411f2647e809b14e21f244214a718b7a21320a3c1471759210e60993d1191e2a145718bad153e33cc92047c98136395c76287279efe3cca04dc551013519dea3183450666143c2fd9409207a)))) (q (q (ReplayFast.packedGroup 6 0x399c2838870948f3bbc6c14a19a46a0e9a508c1ef03e6054406249ff8be6128466849f795d20d2c22149bd8b0a26f24e9cd7f03dd26f60b68e6690e3146c4388325148d26962c680bd1eb215924acd0e714b5255625783d092770c843b7490182da240249bc49d134d1c964ff8724924f092c98949238a36295a17cd4e905f120a6048833914f104566988d93022a365a3e4c38b062e2f023c6d38f13911d8e161933c8e6f068c7af46cf9ea21a1e01093468cf305ec0a446738b0a4a12332c45912b1173628d930a8b93165c2b84527854219cc8688e4689970a842ca823b126d13269a289c8891f473c256858d12de4c442b2839b2249123672a8990885726a424b89aa876b0c8c814431d9c9a25343c642f5834e058c49641a782e6069c50881ab834e05cc0d5831d05ea10ac6618ea3148a069c0b98cc31e860ed2215c1a702e646fc29380e913490ed651a8a2b0c2e36547c2431d82e6069c4e241ab8356069c0b9921b063a0ed4908848c876b27245d58ad2863b069c0b988208357069c0b9921b0be20bd47518fa1275a1b3c3ea87370b8e069c0b98a410356291217ac1a702e64512146c09f05450a1e215944c834f0a1c17a81a7076a0c720d3c1a705190ed6a65892514c10c760d389bc85eb0bd414381a728de286217ac287034e17fc7258a14850f069c14393d1137a285430a857d09763e14a65848d085a2a6a143c2f5050e4ddc91c428785ea069c14393f314310a1e0d38a150afa0a1c25d42f5834e0bd4311895524d90bd6751828d8afa2852143c9d3137a282c30c848d085a3e120d3c287034e0bd4161861f0b060c7424f828d1652532c4c8428d8936127c2c18665051a169489a927f0cf218242cb8509076a363218ec2f50b06173418b8287034e0516161824b1a6a0c743198144863b17f4161824b082e34d4319864118e50a1e0d382f5063a126c25093d1050e286a18ec4cb24da069c17a82c30b0617344e486151cfe180432c892285eb069c125858305ea127c24d848f09920c7433c85c90a4e326c2ff8c288cf349fc1ee8c9a8b93293c91d87c51d7a40f218ec583225205bc70f849b093e09d418b831d076a17243438c291fa2460c41485ff247636043e280e922ee445412486788d0f17f424a8c168b9326a499b89aa8993160c4e68b29260a48ec20c87c50f1e132428f85052079132618b8e46891f1f248a742f585ea1a1c2c193a885eb24ec2c18ea3299617341928aae834f160c3b181a70c361724493849b14fa123c17a8fd0891f123c2d2927f0c12326c28484c8924f17243b186878b0629822e4c1a70b92126c25093d1091e286a2e4c7630997160ca6585cd064a26320d5c5c90be21374332848f07ba0e349ab90dc834f1d8c0a481a714e2127c24d81ab14ea132c64d85ff07ba149c61444cba306149c93f41ab85ea132a0d3c583124e532c5388e1f094249ac91c89d5103a207c2ff912d054e0edc0d392c50f261a1c09081aa924f160c9178ea313ed1d8e0a4817313922d745428a910ec62ca424793048ec7160c30285f1097639fc7c28317064217243b18e4528de29a454c8b9f08c6249a54cceab21b92a4693684bb064a26fa542c58312764ea417a9304851b17f41464a7d8bfa132c5cd828d883246cc1464a75862e472c6148fd124f642d2538c58329961734246831701d238342c185cd064a3a8c5574a698c02271a530c5cd1e8e123249dc58324da3a8c49d85cd8be217342e385c522f91c967c48725164d29668bd8b88948f0c8462f4a0f9d4610cc24649ff9f124d9459349e79ab235d41c44945a40225124d2c5cf091b12342e285d12229210e28d884292f33f445074517894e4bea223c199088d063e28b818e92df19c4629441b883638c24afc42312bd259e30a909283030fd40c0494b8c6a2c2249ec0b11fc9225e8ab8c5090270344a9247f585f635f23c2c23b21891bf601f80f2888f0f8440941e3a21a111a0a4c1e302921bee7b182bd1f4645bc6bf948689db17f499a41e3829205cc37d84ed1db62c5c0f186fd124a49343c28e1f1522298a3c2cee714e91bf658b8edb29962ca45ae86fd1dce2b820f1d18f109a0a7476e8e57196236e494f81e3023218e48b046fd82d2225a37dc14902e613b437d8edb1326330c58b86fd18f217c473f86250b961804387920916811bf69d5860117691bee8c7884d053a395c658929f0bfa259c07b92111b4513b69c4814889931f143e1831723f105260a484c90fea28644cd85832995132637e814989921fd437d8173073e3d8c0d1897909da05243f9894b0f0905264b7814889db48ec3e6876d0f8a1c4c661893d0fe63a8c51a84ed13b628ac2318f49178925e60d982b5290e443c6bf47859d461e14492494b8afa160c4c594d117d105260a494d113a520869e08a4089931fd437d839f1ec613244a58979134a20844c549a58bfe23b44d2845d01da31ec9ac816b14f926965f094d1153525e64a586fb0fea0e7c7b184c91ab208ec2c7867324761f1c15085f10b0625bc37b87f31042507c55b86a9071a263a4b7c58312ab532c8a78ea292971bec3fa839f1ec613240b9893d1042264a49ed211216a276a264c23b0b1e19cc0d982b51962521c6bf8d5d2772046460b84c90bbe122a49dc32517391fd63fa89cc926f1ec42cb8d3890430a842c7823b073e) (q (ReplayFast.packedGroup 6 0x17941d5859303821bfc19b8331260e184433a867b009e052c0f98647015e00c483c87810d561acc09280588297187c109867b009e01f430e83ab00aa023c0ec80030d521aac34c83df01a607e49f786b3261e2f2c35386ad05fa2214092830080bb178c96d862d0c3a164c02e81f11cde0e5c02a8d53000609b4057405d8c56164c29883db011e24e42c9862b0a6251840e083d1116615bc9a7861d2232476c1c586110cfa1a6435586bb238219ec35983e102960fdc02e854d04f6048c6f548b38b2622ca2b7c56f151e1aca459c93927dd17d62fa8c24913f515432144378eb210da40bc67122de3e8c10a818302a2521c6bf8f628edf0a9c56b47658bee458a37fc5fb0a6618a42f744f981da306471d43ed86d614cc1208511261d0c7e2f8855f0aa22db489f923e81970c7c3378005154e032c0d38c910dfe2a9c3378c91000a13ec27c863d0196069c08983ed15f6181425286410c5653d4120930f21c6008400d876f102e04e43b2846512a634f462e481789f62a9c33784f90c7a19040658005034e044c64883ed04824c3c010801b0a8e0fec40b476f8482151c1fd81a70c0a11643b788179cd216f40bc8acf15311dbe09c876584e63b2a1f6c017003e0d249878240863f001440b85970cde13e4252800501962a9c0d3816313f213ec502831f0afe18141f685b10b5e474c6bf8e9f04e614c462e43ed892a2d8a18fc57f01ce28042848bb3071a448c63740cb800a19bc27c86410c5618f46488aa709f653d42cb80cb02c60c7c08983ed0aba16f40bd8a99034628046408a0487db0fb437fc531068d0fb61f68240863f272c3378c91021219bc6488a25000a281c553866f192213e425280050ede227c065831f0dfe1d948d6845b12ad227e6648ca1063e31b23b7c66f09f21294518866f1922032c27c8109092a1bfc3b2945b14491bfe0b192cc8197032c37f8a43154e19bc64884f9000a032c37f8c55094a165c44f8ba7171e1dbc4e4489f954e19bc648800501961bfc62a8347113e26640b582732065227e3378c9109f604e407b810900da3ee47f08fdd1fbe3bac0b5816f09791bfe2ab80050cde13e425284950c8218ac31e8c91154e13ec09494f50b7a0fb437f845121de17b408c8263228e0a5409d80d703e62c0444f89891d7e29a452b489fa4222f5c5be8c7f1dc2306a37fd4f509f619bc27c862b000a0fb45538c91068e545412043eda61e34f487740cb8aba2a9c3378551000a13e4320863d09f616f450380cb1eaa1f745c581f313960e864cc8bb502ce26ca167caa3171e059c58c40cb8cde13e431e80050a661444987906e800b13ec553866f192213e45f482cf13ce190431e80050b7a07cc37f8a98800b19bc27c84a5154e13ec6488be9059e0e8487185bd113e157c07b81a709ba15841c2810915ca00143ef8fb51f663efc7e18ee31f7a3ee4038899911662c6413982d901962b741108fb701421d3a1d0c9e70abe03dc0d386410c7a15841c4810901b6356403285bd003607cc8dc83a115ca3e9c3ef8fc307da3ef24f3c55f01ee069c2cb80b507f60fdc630856113ce3d8c08485bd0fbe00145728cb3163232f47d981c519010fb623a8ca0859f2a9c33784f9094a0b3c27d8f55192203dc5f481a706d6190431e84dd0b7a157c0f985610cfe3a940848ae51f763ecc7df8fc31dc63ef41f680cb1cf63a9a5f4c5bd0cde13e4320863d19222a9c27d855f0d0e05ec2ac8e9d153205440bf803b07120feca5693f3159d2f860148d24976f122448c41c9839234425a2c0f7211a10cc7ea4ae5a9522d145db90c115c92d165628bb716892f567b892c51f0a44bc5a34bcf8bf6465a3d0c6250f4239fa5e2c16321f12f062c09212876308941d84bbd84962bda1d8c16721ca0ec4a0b4b3b86ea2cea5ddc5f30bee2df25dad2a917573c1c1bf83731e092e7e816837720612e7600b92ca972b15fc9ef4b8b81b6353a4a8d1cb12a12db6304923b16d92dfe1208a0696db18046414b639d4628225aecc8913312d5ea2f8b62968305dc0ba802296773cac02f46b788e61ada593d1031f2d2c86301864c96371ae42e14b11a67e13549c54b09a90e0a8454c4afb81ae4f32578c1f9032a4b42535c3071ea1248e4918a6b16da059c57d459d964216745ca4aed8092010ca2645b98b7616e2493c61f1dba249a575c5ab0a9d2ba62ff8e7e92cf126c4b34ae18bee059c9f445c98cde12b42c685c90b852a962fb93e892134e145604905920a118c22e8aa4920b241422a890895bb0f7c1d6879e95af08949b54ad18b1e08ac5ab806c959304647c8409ba356026a546c0671a9e406a435c86b11b5299e5568a8d15a22a0c5648a6721e62b320ffc14b03fe340a10cc219272a0742569c5932202064ca4680b323752b2e2c9801902ee02448454ab78b26144c0ba853295374c2492e4a99a41e46ea548d22b07a5088e30e84a904450ba61258a9482b7162ca46815b03250b862c585fb05d2187417047638ec60a8a542d48b071129f62c0850d22d129e620c861d0bfa2c8c8f24a7586620d0ca044529853e471212bc2570a5129c6922864894d305ac0b48ad494cb039c60f4a6182d64e3a52dc08f01c124de49b89aa920327240b58900921b41cc731816915b524064e4816d14c9072600281c903963f2a47fc90111fe05ac4864a57a212) (ReplayFast.packedGroup 6 0x522c82f43efa0c20f8406d900b20c6184410087530ea2477c8fb887f072303547c6830b817e0212158c0db201603547c69061077a0ea41004221a0a6407c158925b1d7507de7f8817da93e417a0a3c0d51e16417430880bf005a017c3469061028746745f64025a0c24194012812989c6418a044c1c10396071480f904f009205f2012d06120ca0f8c308830b20ba00947c680892016036c06f8f0b20a6009c050905f076606bc0a382211eed028606d8f0b004e037c82980a120c20f8c30880bf0252101c7bb8751191247dc3c881c1038a11f2094d061016a0eac1de92a120b50226038805120c2184440980a120c20f8c30881431e16037482981f7209e04a43a9875123be47dc0448ea720bd022683080bf0166084475d901f1b420704044421187560ef4490830520b5050e090906107c6184405f80b502861d4c3be840707560ecc1de905f20b60fbc9244143804e184490384748143419c050905301be402c028861120c208443ce87530e9e0e443bd85a102850e4630891df0dd90846805807120c2184440940a180e2014483083e30c2202fc05a8e251c4e087c0fe89ed10261d4c3a8874f2016481c8fb80a10f7a036c15890591fe23c2c0d7802720be10941d583bd20b6532459340258616417402890650c22418406c80d720a6402c012905f00ee084483381fd1025084682f82fd01ae402c06c905301aa3c2c028906120ca18442cb83910422416a1c8c3e3005a2b741d68f770ea61d443eb819b0e623b540fb83291902433a108d05f05fa035c805812101b2414c028906107c6184405f8211209e4bfc34e42118086417c06c80d520c2084415881db02f90ac67858c890562407a108c2fd20c20f8c308928c804b0364829906107c6184405f80250d1a1a548ce872f0422101c4f682f7075624848334025a0c20f8c30880bf004a1032108c61120c20f8c1ab402581ae402c028906107c618443a9874f23be084499680248423036482980b51c4a07f4833821107464894583421181b2414c0fb904f03fa419c06a8f0b04224182185d06120ca0f8c226839120be0c2c2b98f8d01aa0364785905303fa07dc0949067209e1d4c49092070423023c1e48c5b20b632241084573a0ca41841f185730d421cbc0944573a0ca11341c8905f061602c42b98f0b01ba036c829900b03fa07dc833904f12420eac75d92e1203e3f240a892188ae70e4482f906107c61a7c82980df0ae51a7e185861103fa04a483387531242481c1d590b704421e422b9c39120be02a483083e30c2202fc2b9868d0d2a1dec39792dc8ae7402c013861108e90e4683083e30c221a7c3a98751240e3b541c8905301b2037c06e8f8d20163c2c0138475a1fa418a1c8d06103f607f40fb905920ce413c2b9839108d611d47158ff08d3f184483080bf080e0ecc7c680d92926414a226d06120ca0f8c0308f8d01aa035c0948f0b2016418430880bf089a18b60819062889b01343a9874f240e0094000805e8253184483080bf08190186038906120ca0f8c30880bf016a02cc05881292016036c7668f0b20a6013401381af20be0c2c34f87bd01423fc482c844d2a4e0182226cf0b004e414c3089061017e02c4644844d217a1a3c34a91f70e5e18b4212444d9c4a389c22690631ea204047e4469f8c22418405f874f080e18b64f683bd20ce15ce752905a835f3c2c013804d20a601c483083e30c2202fc05983b3028e101c7bb81c1038a1d3c644904f0f7a02847608ff1051e4162094d065024201c483083e30c2202fc094872b035e1d3c235840707560ecc2b94129825218440268f0b070a13ec44d4611a0c202d47128e2706d6418c1bc837320b641741818611089a150a308d06120c60de482d837f1e1600f41b9905d060602c4a044573a1c6417a2b7cea520b9143e227905c896b394c75d81c1038a407c23ecc5b209d109604381c51db2413a210c74f1ee50e5e34f9332866f059c3d941d3844a059c31187c50f9e1bc48a0833703a50cc650882ec86034c944a7426da2de02f2114d3d108fa0c04212861d092a08a49df8e0704da46a2180d34906021544937430188fa18749e8849504524efc7038c99147a48ec3e2917706a219c4311850d0b321e4c2b982a51cc22772136cd89240908a68d4826d066208a493793d10756481411281670602109428393330e7e1e5c3878337a41209641248336860308a493783970f8a0c021cbc22924de481419893d102ce08941d586230de245040e9920904b2092419b87cf06034fd41804337844a1ca43708b7724aa068407e811f178e127436243318452240c150829d2352441c9028245126e49bc904870b0e1e1cec3e7933327ea1094180c55d1c0d08a6114890305420a748d483011db628f2180d107126e0c0421285531c0e43e40b392048603441c12289371f024d22114c22904db027c49b4229a40a09b42128229093a46a40b382250fda1b740d088f300b612d2114c1c1059208a4151426d83820b24151824b0c7611f42878f64845346a40b3824b038228748d482c90c7611f43118f650a1e10940bd94cb144a156c09f9083175e1184096900883e34b044fd414b9aee49e4210405d9fae3ea47e08fad1f9e08a47e640598006380413080e4806318ac2c9805d006214c49bc40318c3e0174109915710b618b430e85e70bc6))) (q (ReplayFast.packedGroup 6 0x1374030806307560ecc82f90e31a4a0f8c263906480c70184831837f217a1a5439786930d921a3c8fb80c10066137420383e307ca0f7c832906720be4bbc03f84b51fe2414c7a780892015001e8318061004a45ac3d583c90756418482f83df04423c2c066837f03ee1d4c3a892071daa529c02f8063203e001c49c81db07263a942b64221808e0094108c38300d107de83080250f56418c01984dd019a0dfc0d741c586fe41820dbd1311e1506be1d583c907de101a094c0c100c242f4094869325d641920bfd04f1e7e414a0bed0611e160dfc8314153a17a0304693414787560ee46ac8f8c82870e0482e412981a2018401390bd0d1e1a4c8fb86c9010a3a6c7a783ab03ed00ce019812920b500ce831906100c20094019906509c60f8c1d28f0b29be1a5439781370f3d00ce18b8033004a0e9436a4137804a0eac1de87ab1f1904d644c88a108aa2272019d063006646244a741298066500a08bd0bd02034e847c640a987c20ddc100875323be481c1ab800721f900ce019906320c20094054837906fe416c785843b087a2a32054d06320c202a482e803300c2113c83284e3129102a68319061004a0404831906106e600cc0308948806702a482e8c0306d6418c830842300c200943d58f8d0066416c1c38f0b1ad61c1c233810189d604f4805403397da00cc1de82f88153300c1b5906108460184012838507023c2c82d8e45005a537c87187ab0d1e417c62e8701015103d6a6f83ad05f6394434740a985f60c9a030c06120c102866ac936f24450186050822b0142018480580a91f92488401f87ad1e160404012897b01ea149c09e40a981523c2a080c0a100c2402c0128e251c4e04040548fc882031eb491083cd079e4bf207fc3b321d103568b886ce81430094050905b1a9e3c2c831810129463f22067c0c72a0a0212050c02501420dac1bd806d1e1502867c683bd062e018480580a101aa38740678d4081ab01848058089077a031c204875123ee2bba067d05900f601f403f8eff1fe2413c1e9827b10f502860508f0b20a63e3406783bd0d361d4c3c88ebb21b207040e2901f08fa419a067cf0b240e42dc64480a91a463f22050c0a11f1902fe0a1872c81430094036838520c64c0482e408987ca0f8c833946720c9021e1de8cfa80c318b4785802520c603fc1d28fc8804b009408b900a804b02248328025016a02cc6bf80df1f1a414c0508fc901aa1af403081c1038a033c8278ff1024a05740db80e30fc9018606a869b016602d46bf8f8d01b63c2c013806120c202fc6a38bf5010e416c82f83ab249103560508fc9016602d46bf8f8d01b63c2c3089207217a02a60809062814302cc05a8d7f1f1a036c785802700c2022483280250bda184483080b11c4a389c08c8ff1024a028405481531ea20bdc0bf81790a3614c40e0905b077a351c38f8328815302cc05a8d7f1f1a01c406d8f0b004e037c8299061011241941f18611017e322480f90b71f3e072c34781fd23ee419c5fa80870422417a050c0df20a602cc05a8d7f1f1a036c785861120c201140238c89203e416c85b81cb24b6351a030c46b20c202248328129022e402c06f80db01aa3e340449065026a02a403081af20ba028482f4135817e4184308808920ca0f8c25f871b0eaa103208bc025022e09a482c4117811241948308117026a0b2c82980dd1e16139483141178112419483086110d950356830808920ca0f8c01280d901ae414c80584e7024209a482c82cb026a1b0c3bd84be819f00942f585ed016638940e081c5022d022683080cf20b6022406a8f0b29be1a348ce8bed0a1d035628780cf20b603547c6803320c20ef45f6873923ee0e42044c0cf20b60094830844f20ba0f848318269260241640448f8c819f418406783e507c215bc8334117912e413a067c0cf04d20092067c025016a02cc058905901123e34067900b01b63b3482981fb026e048c7f8824b022d04de785802700e2009430880bf259e32240a98e8a819f41640678f0b007a033c78580dd20a607ec0448f8d00e2009430890610162113c82e940900a20bdc3bf40cf823e02247c68071004a184483080bf009a009c83184eb020643f434686930e561b248cc8f4f1fe20a4408b40898c22418405f80d501b2035c785905320160b2c08f906301120004067408989d6040c09b90fc804b418401280891f1a051c82d817d1c4a389c1f283e107be419c82e905f08920f24914417d81123e3483182b11e16035c805810320c213ac692814720b60ac4785802501623894713802900563f2480f844b14d5033e02680cf0841051e83182b11e1602247c680d72016040c012844f028d0226831802520c2022482d817d2602143a0bec30b016202d4059817d20163b3482982b11e16184472981c10396071480f8da1209d022618580b1016a02cc0be900b1d9a414c1588f0b0c2208840448e5287df0f7c82f4221861602c405a8025016605f48058ecd05623c2c83190611c4a389c0808fc9089e112c1838f5104424172185c02520c20eac1d983bd20be522c82d417d85623c2c0139063004a184483084eb21fa040c347869323ee1b247a78ff107de416c18583ab076605f21f7c2b11e16418c013861121fa1a3c8fb8aef20c10ac6158905d089e0092158c0d51f1a418c01290610562416c1f783ab0766) (q (ReplayFast.packedGroup 6 0x33402f86950e5e00dc88b905e8103418c019836b000e3f240178f0b005200dc82f8061085a03d48304033805e3c2c019905b01020df4831408180c2001c0198e0d1f92416c831842d128d00ce830803720be0094752906707d600bc785906306fe020483284e3006502062278024805f00940428025070a001c7e4905b006e417c83083ad20c610b41bc802f1522312a017c0071c19009682e8009201600dc82f80071f920184830802521ea3c2c7918029019a00ba012d0610012402c82e803720be00947128e2709ba021c0448f8d018e0ecca73836b010102266ac80a1079a2dca043d061006e417c82e83e71e163c8c019c009201600dc82f80071f92018401480cd0066017c82d86950e5e101c1d5806387663d547c6405187fa3cf2008c28f2855002601280111f1a018c82d8009075635d2004c0111f1a0144004804d264d0026004906109ce034401b905f07d2048403b806110a200447c6806320b6021c0448ea520ce07f4101905310d2413a044d06120ba02241b99062811300dc82f82fd23be346c83040878012418427380d1006e417c3a990f680c701440088f8d00124184273803720be0184019932680a3002483084e701a200dc82f83e9000e3f241b5805120b600d417d83ad080e1d4c398947f20c501460a1836b00223e34004906109ce034401b905f004a0bf4031905b1a36477c0284063806e417c17e800920c2139c06883e9075a101c3a991df1a3501463a98086801300dc82f800907be4182004d0650012419c012806320b20324028808911464662028d06500a2143a044c06320b2418c08f803720be01dc39586c300c225f48304009801200447c64009a0c600240e280bf1e150026004905b00c64164104906320ca113c82e805120c200dc82f8077004a034427594af0e5e021e0d78d748013018c82c8209023e418c01b905f00ee001c7e48061085a022478580c10012030c7c680bf010e00dc82f82fb000e3f2401a8061064e1ccc1ad80f081870ee45e340c1806e417c03b906300c6416408f820901123c2c0038fc9018202fc7c680c3077253b493240c1a0c6018c82c80c10193034483040c1806e417c03b811f0412022478582fb000e3f24216803523c21cc40a38326811301341be80c922da0222043c3ab1ab1018e83180071f92018483084eb00c62f84785406380223e34831906109d60344832803720be001c7e480bf010e4174031905b075a03040674063870e018a067c3ad2901018e0088062810f009403c8bcb20ce00dc82f83f9010e02f474781f5041e413c82989ed0eae1fd438e905b0b460c0c1c18be6817f0dac9154087806e009478a8e8f23cd018e9158f8c806f00447c68063006e02fc83280871fe2418c0038fc900c2009404a83c920c2416c1bc84e3085a119c0038fc901c601843b491851009018e05f806320c902fe0038fc9010e3fc407180111f1a418c06783c920c2416c05f8f0b019a0b7a05fc0cf00223e341e4905b20c20eac83180071f9203fc05f905c81ff033c0088f8d000e3f2483183c920b610b483083791df20e144fd40cf819e006c9b340cf80223e340128094817f02fca404087810e4bbc83240c18e621d4c100408780223e34830806320c6138c25980071f9235641e4905b1df210b45538a1c810b00948984081a0c6001c7e48061004a019c01e905b1c1a2a1a031d063000e3f24785802900c22bfc830402f845e017a008d061018e001c7e4802f00c2418c031905b06f210b457780870d3600440e34063a0c6418406380071f9200bc01280810606018c82f83b307be021406786a106d60dfc3978f0b081600f420084e3281a4192031c0810606418c83080071f9200bc03080c100c6419427183e3019e34941d58f0b21c600f41c192e880c70204060906320c20094031900b09d604a40db4063810203041818025036e01fc0038fc9005e018485e81530756438c5db846b00c63fc2040d06320c2031c0038fc9005e0204030905d06e60f8406783ab0766417c03f830501fe402c080847f176e1214a4e8ff1088211ac0888f0b00c62cea088c305007a3e2c3734101a0c241741f0906300c2009483284e31a4a353c78540ff87c2001c7e4802f06e6033c1d9905f0756031c03084eb1af21d5436481331e9e04847f88bb720c903061b5802529b605f2031c0071f92038c346868f035247dc0888025024a048c832905907ea3a3c6d9817e8067537c9578adc800f001c01980632396001c82d906326363c2c1be80c080c7001c82d90630066137403086930e0e472c98d8f0b06fa11a4003803300c641748e5844f1d2e2a9c0d340c180c2045a044c02d21f9018e0198063000e472a031c10120c2418c003905b06de00cc26e83e1026e031c1d48406800f4184003905d20c60184012837300c61d4c903808920be03047c690bd074a3c2a060c3c90f55018e003905d00c64c7c831837307c2011c01984dd00c2030478580cd03ee101c7c683ab217a0d3c34987070a62069c23440c1804a0e92044d06306e63b7a031d05d20c60dcc1f0803309ba009403183050836417c6ba8f8d018e03fa031c43b08464174831837307c200cc26e806108ce1d9c3b5919d0ea63a9c82f8451098e0fd448c924b07563e340638406800f011c012800704223c2a003d061000e3e3401390630066) (ReplayFast.packedGroup 6 0x153433e86470cf64e2c1de86bf021a01d4063804f25a5052e4618873115a220c24d910481571574055413b85460d4208bcb8f1786045c5d341298b321434301857f12ce45648b482a5054e068c3d78c00815704a4931812901be04ec2af80ab0252037c6a782e50b1617ec33780e50c861bdc03194030212281c7ea8fd306fe3ba2055c12905b6162c2a88533291a02aa094c58b0bf619bc2af814b027204a4036815902e6018c8e785c3030e0c440bf89a50a66086c055418781ca0b520bfc14b025219bc0ac817300c6473c09c82ed0622269473280bb23da0ffa094c58b0bf619bc16c82e31f62170c09483510bc6000c299917907924ee46b941598b1619bc2e1814b0abe04e4036815904362d720acc14b0aa24e2409493970b6d02e605b80b90b6d05562c58ca8829719bc2c585c30aa2052c094921e8297162c6f4813a826f161c340412989ee032a06bc163034d02a609480a90c6a052c00c824b1f2204dc25480d70b1a0f420a5c0d70152052c0c340d7895202a43378663274a035c1a0832f067e0cd499086690c5e456c2b1414b815219bc33186350c5e04a40d440d781ae02a42c6817f25ce010c31a81590a160a5c20e90ea81af04a4054858d0cde12a40bf856525ce010c06b815504520c5c33193a50ce219a4317846b07560a940c484b302b23e4c2958ae7069a052c1b592c50d0a523c35b901c831312a4280817f815216ec0aa83530cde04a433186690c6a18bc30e839d035200641a183390ac6062479c91af1f2217ac2a782670d8d055605481290c6a163425481550032006c02183d703123ce41258f9082ab05540c484a90a0205560bf80a90b8204a433786630ce219a42c6815502b302a431a862f083a19a47b3832b124e158a0aac4a90c6a18bc0c7861d083a12cc9d2932100464c4c0aa90eb0a1505562548565016a34b420e80b304520c5c30e82a51eca05642898155045a2b9c0a592c504e624143d3417f815204a433784a90cc64e9431a862f0b1a488c1eb817f031106a60c4818f89524e940bfc41d073a3ce499090e0829714745a6937513ea322c4cc40a9815204a40bd85fb0a5a4d820a3c58d0a6215449ee8041188d050e80187ae815302a40a1824b0bf614ac7b2414381523d9c2c684a9236a18741a88551025235ec2998f3327ba0e6c0c48f39028602cc0a981b925bd050e80180bd1ed62f7c3d7413383e2004a054c61d0266052c1ce81891e7246bc0a180a904961ebc160949902b102a6094930b015104463a28ac7168e059c5dc40a98952063c094858d026605fc0a58189073a3ce43d782c127ba0e6c80182c302864acc8d781110152156413b8f570702232c0a3940304e6333401740a9895218742c681330252052c1cd839d03123ce48d781430f5e063c9ee811104960eac2a18563231a170c6a98d2f04c6401c81c90351e0602a481d4111849618742b08ba50aae146400c8110831f052c2c6813303120e7479c8143073604a40bf824b0f5e0b0c8018153011a03640c78a890a82170a0a5c129029605fe2c684a91939020647f8080829712a48b0858d09520f5c09481330aca03642e1817d0a92052c24592791279052e2c684a907ae0f4402181330252159406c85c302fa15240a585351d4a488c30e848702fe190c9858e0f1a7637ec70484471be505fe31d8289262905f62c683d70aca054e06c944e828718ec2f09112826716340a1863b026606248d78129274e187487381b8828704cc2548137265218746f284a90b1a04cc09481370c8606241cd93bf07164db40a14147869a15644b185028287178414a8e8f054a12cc114814712de050c96282630d6e1e9a0a3c597159e156411485e1052a0a940a1879316f62f543928f010b0a2d3a0a1d3750a3a2b940308a42826f12240c441338b1a12a430e81330c860a2c8a941338252163425485fd02660f64a01930b0e8d04ce2ef81290952122c2c6856507a202cc05a80d9011a16342e185fd037200841a6855909aa2b3a094c58d0952187414f93410266190c041812903e607ac04788a30b8504a6094858d09520a7c30e81330c860d449a0813703b64b9a09bc0830bc20a7c797858d03de2bdc0478bcb0b8504ce254829f0cde198c09b81290266023c9a08143198e53c20a1c4a90252355a09bc1290952198c33793a50266023c0d98d57017904a69a0829f0b1a12a430e8489073604a409b864282530a7c2f0808324ea444c747808f025104de1cd807f1b820e749a0848900fe12a414f858d026e44740118f9701224f7209bc29f03e6396c0488f82826716349734129853e16340f781f327ba06d47cb412582c63202091c12f05a213d2090c5fb22bd045e4b389c8822352dc5ec41018586092c14d40ff8cc603d62c685c281e317a42978444819f1804676853c81930c3422840c3895a4982060d13d048a1a243c58e59054e16642cf8709023a089c0ff40bf854e1e4a050c23b0b1e0a8415e8fa322de521c40b89d28113141c33940879c9a1e5c38782530ba21482042c37f205d020648d892b02ce242a031c4ad034d0186290878c80bf2b0461f8d13167a30141d88bb0806f04243ef81c9163100ce04f93a2805f2924a7d835d1fa900261408258800f002480580070756020482d9061006e018c82f400780c200bc785803306d6001c7e4802920c2))))) (q (q (q (ReplayFast.packedGroup 6 0x4fc91d87c3218e03dc2a8855f129e00bc80a846d1a090026470803111ca1814150867126e20a6c0b190f900110a6e15080310ce24dc411d855f073e2b444a7821318e1099e472891b121e1b6485a816301d2099c6ce42978ace11ba108c29701520a2c2be857b23c6056c3ae860509ba084448d88f1053624543748d9d23590a6e20d833f02fa2552108c28b0afa23d42a8923b0f86431c47082970536239405491e3228208440b1825929f61664a5f88f084230a7c30284dd0abe2b444a782b104e6084411d8c708563181407b84dd185a00bc0c28720853712bc20d833f02fa0baa14bd2e505150a3e5e288e485170a5c91d87c323c61e3c95f81630a12147c18b8615034e17fc26e88e505160a3a14bd1e30be2185414b947511d90a5e8f184dd0c2a23941478765045223d4148c8e522764a9a147c5f10dea125c14788e685171d948fc822882b70a4426e8275038248ec3e190c70516341447b855102b623d2148c8e70be2160430a86f5093e125c476828f815223c2145c4b711e217fc8ea84b322ee0a2c14785ff0c2a39fc11488e311ce23dc6e281a5071615446c388f4851f15f42c0891b0aa22472145c4b30516244c2548b1e851717fc30a93df1cfe0e2c6e2822885130e5c5bb428182d609643cd84370e19044e2c0811284f715f457440ef81de05ca13bc583093e33f2134c98d01da260a133d1ab02e505f60be90d484bb19fc9c0422f914e08a2032c0650c364f242ac806a845b061483542278b1a3402110c5f327b5087610e835e84370e1c983421184ba3c82101c58d26a108062f887a083ff009450040318c4e00c20fbc02b1ada2bc20fac599227907c6298892f1ec507963a08ad083bf0a945de41dda0da3c0a0e3c60502e6157c077896c838b160c2fa41b78c6a18cc3188047007e51440f941b5890e29520d7cce923ba50ca0d5c0d7225106a60219068831f05ac11287ed26d1062e49f89b8831337c40b94187875606aa0bec0a91751056e3f688e482ab185c7c241478cce4a0a094c4ab061102ae2568e98804b0094055866f1ad1045ea1591ba821b154417f94532729009601280ab09f5026629883151681024e1258fe2804b04a40128f310aa2024c055858b0cde190417880510b85024e0558e04804b12cc01284cd099e04a40a3866f0aa2157404c8c0f02fa04340558e4f0abe480c28180930a6245741b48b7e81271904049855d247a4c8c5248c0f0312514c762939914ce3c645908b50821b157ca6b40998b161544267855f1bd201b433780ab1c9e15740948147099e024c2a8809902e629242af9203022e281c04981730cde162c2e1855d0abe04343ee83a0821b162c1f64099899e13340498129028e1544337858b0b8650942ae80990abe31d40558531239645740868369192a3cb47768155059627d20a3c4cf099a162c6e081470aa237a20a3c4cd1b82027c049858b0cde02f46f691ba82530094049938b0966162c00e8017003e01e4058855d099e157c0348129013e016437b83490aa220fc8858c0704822292094c0930aba133c2af81471152005c63a801d00f615440bc817311ae237c45a88db10ea22542fb8128828f02c403e8785002e00740bc818b107d0096012859701264e2c2c5866f0b8615442ae855f099e005c00e8093028e05cc927827300f2007c00b84f30692317440d414791ae237c2cc88da804b165c0a3817d0aba13346e081870aa22924049938b02b6113c01285372132063c84b415b8aa2024c10684f302b5063e3af8f9b0766285a0c3c18712d50626106815a830f3cc40a3417f8d7242020bec55f02fa13346e0417d812605cc35c81df1e621544298915d281a1ee40aac0930c0a4e2c139818e828f165c0aa41218b322932049c0ab095a36bc04940c7878a43fa049c0ab09fe12b42c585fb0cde031c2a880931f62190c2f285e30bce00c437f83f302f9024e05584ff0aa219bc256809f02fa162c090815307ea024c00d8d6924390486055866f09fe162c6b48398818f031c2988e32818f031c25681e5028d031e256858b0bf619bc09086428157162c2fd866f015614c406384ad1c661f4c3218431024300c40a34113834a1dba063c0c70cde162c27b80cb0b86350433780c70b1613dc06585c3015612ac2af81130a6215743d882db05ce03dc32f8b450242281c0848ec6824312ac24a8951210e2442063c0c7271219bc2c580c70abe0b84055811302724f340c3812122ba4ef41a882e30a6215440bf818906d2352c0c7cc5d1e4a44fc5e88ea318ad0626063866f0b160b849cb85c2830f18745cc805882ff02ac2af80c722ba15742a88a4905c217ec2c592b3022614c43378e0b0b8650342cb824102b32f746428b0b17022a5c0a1c50d1781031e05585510b1617ec33780c70b86050c65d8175295a05646f4809f237505660a185fb0b16027c29c4143815619bc2c580c70b860bfc2ae85fb028614e41398762828719bc2c580c70b8602ac2af81130a6215748ae930f04823afc503810d063e39145e8410d8abe043450340c782b202ac33784dd0a62157c08981d50b7a162c2a8948d03be031c1a881dd01be0a8c1a881dd2302510c08c814282b3352c055866f09ba14c42af811303aa16f42c58551291a077c063835103ba4604a1b410d8e2a0c7a063c61d28ba464495d86a50d56) (ReplayFast.packedGroup 6 0x4d609a824d027601e401185e70cee1a1c197824b013e4b6404a413b813e04d4126824b1d0e41a209ac24d0496027c02481a882670934011836504d61452021c0431c19046e1968e0c821b40344dc4007834e04fc13980e1000e403c8038ef520223dd40cb83b9154503ee0848faa81c33bdc47d40cf88c2475a058c28f1385017e26a907a803b0174a6e8663006e4a8400e84d5275e41ea00ec03700ba0074331861b00be027c74186770961017e02e801d006e14c40b983170b1645bc331861b00be170c2ae867728a604340dc81010cfe500c08482d5019d017e02e801d006e5374331861b224a16f489a82c30cee198c30d84b1027500de058805d01c22c4402f933f09aa4f2c2af801d22de157401b858b0cc6186c296814f02322d04020803b008a2d249b987af1c1a12c41a882a305c63c9409940e1806e0174331861b0bf60af4161828d06a214b411884b1082e2f3202fc51127f900de2af801d00ba02c48b7855101c2162c299855d01f600dc15e86631e660854a6e8511074605cc017828d1492098c09f800700be170c6578dc101b23174167405f8b2e16f402881eb00be05646e68f25059e08ac62e40378cc63ccc10a94dd0b1614cc28883a30bd615740b9916f0aa203849e594410b2e16f405081591ba2090401c822b056200da07dc5eb05864f2c13381191ed503860c990d71e65031e5a4861b00662adc0bb821504962f3a058c6630aa2157ca6e83690a2217ec20f844f0c362f3432d405d803a00bc2a8858b29ba198c2af805d03ae0da47218021003614441e98533011e05e202ec55d01c2017409a899880bb03848b7801d005e02c406c8663011e17ec2a8855d29ba35fc2c585c30236060c07d855f057a463c13882f122aa031c47080f7129e35ec134853100b903862fd801d0aa2157401780b101b253748b78d7f0cc6162c2e1811b01f6165c047855f2456038409a82bd231e09c417880c7129e35ec298949518e104d62fd801d0aa2157401780b101b253748b78d7f0cc6162c2e1811b011a186c146835105820f2c09a8315281104d68b7801d0aa2198c2c5802f016203642e185fb0aba53746bf811b051a0b040a1855f245651040288451082204d41398f248287435c79993948237092c16181472882055c9ca40fba9ba447c249841b2439038652489b3240608a407089c916be29f2070c9e102862932067cab9155a2a0c7b08a76816315740588999003a154406780b10bf653740708a750a564e1c2088997130a26547fa898281c3162c0a540b1803a162ca6e814b0aba007406780b12592046ca6e85fb062e0d0c19f85310a5629d4114938701f610440bf89b301c2449402f8a25149a114c5df40e18cc6060c08481c8819f5374331861b0bf6092c9d780a926b60ffc1e991c5234a14ac0da40b1823600748b794dd0cc6186c2fd80b12a1637042de943d226a257432b80c707a60d0c298852b14ea2a5498682611e4d02c608d801d005e15442c594dd0cc6186c2fd85c30162165c1a1833f0a6214ac53a80331eca4d6c54a818317fe4c34067825d01c1033e0c280330452036c0678bb502ce27240e391c8819f26c406789ae8237157400e802f0aa2162ca6e86630abe17ec08d80df0b8602c42cb85310a5629d40198f65270e04641ff8411238a04d40acc1591491046e2ae855f0236281a0bfcdc10065046e00e858b29ba046c0a5c88907a602c46e083c4823717ec2af801d0aa2046c2958a75270e104409ac9bb140627447fa8a048237537430d824b058602a49ad93cb07a6518c9b940b18b1645bc30d85fb11120f6c1e98641246a0f14125909503dd007609a9167016201e42c594dd0cc6186c2fd801d057a21348c785bd236a0ffc08d830305e1007641d9167104e04d40a58551105a0074448889305ee4d2c436401da83a04d40a58551105a162c2af8809101e01e400e817f143a22e442588990c020ec422f880b10c2058c04f944c82ff09142098f1b1069052e2ae883e826b507432e91670abe04d42ae855102fe052c44a887511a222d445085f71d221fe20bfd16f003a15440c9855d00fe21348bf85bd232605cc46888c911b622d44508857071a101465c41358aba1bbc04f91c7043e02c400b855f00d201e4a0e858b003a51348bf801f0cc614b42a885310b7a442c89a82a505ba096c0bf88a1111e4bc42768134829708bc43e817302c639fc300814a8663189489c870f048a0964541816715e5053e30d85fb2812008c2f7814f2882112c8c74329810248446ce816904d10c9e77c833528c50c7e8e192b4861b12744b4430b868e0d340218cea86134124822836d20990c1611d817a86070b8c86f4047a466011c01142fd80da01ac05a869085f708ac3ed81f285f3391411442f7a83a21e2067c50d019d0bae2c786710476218c19892510f5a03943f842e584961e648c342e18c4644a216fd23113b10b6e6dc80bd226a083c2e142d59b863b940cd81991f5d0b4675795188597133c06587b885830f3489b42b18cfe47ec706429b864613e213cc6250fa21c3c13c429181da17d2147c6d913b10a2e95f89c884cf397c13894408423141c4de415b89421bd2017d4dd04d90026145857f042200240d3828f12690026145857d11ea0844004829111cd002610891e32282056c145857d04ce181426e800904e6)) (q (ReplayFast.packedGroup 6 0x487c9f9915500c646840d44159839a025c0fc81591022055c91d81c911b907e60ac8811012e48ec0e681f9039221da0e6c09702b248ec0e6881111aa072676d81c883f3058c0b5816d012e056491d881110b21bec42241cd82b2073404b41d58aa220ca0e6c55103934fd4419415990221f140ac9177105e388c41c41c790de0a1444041b39bca069a0acc1b302b1054e2a88152836f0f140be41b39962025c0378671004a031c0d68173015204620d6ce5703aa04d46d040c7804a0ad42c586711cae092c14e823b0366521c8878d7f26223d8c2a88531018e21520acc80d0f8a1c4c0ac417993920a144434157a57e38fc7114097812e01c403a880302f2207c40381570ffe059c0e686f3224e06dc12c415782ae204404b8803044a1ffa0bcc80702f2025c401883d00e201d40128557105e20cc2c28f6f02da141c99d86f282f305e47a6882482f320ac41e80971006125c30b855710661574108882e82b30a14403409782b220ac04b87750e9620e47118025105d025e04b882500e601dc6c28011103d056641c8097104a01dc24b883d00ea40942ae882e812f05e40d6883d0bf221044068ed70cc20a7c41581590452025c6dd81b5a38a12049d7415982fe530475c8159012d05e64038179036a207c0dbc0ed0fdd06d64038ca502f106b60d6883d00ee01d441c81b50e2e1d2c7119319105e154c41941b582ae01cc03a880d050620420d6c1ad10720a7c0da883d02fe38dc252882a836b20f4334829f036a15fc40c41b5907a056403b8075036a388c98c88330ab6025ca608553115628041e088b6836b056441e807700e21ea43a685611032205420283c2835b0a7c41e817f09524efa0d4c07300ea098c7fb41838e964d0a0bfd15710b505e66f7828482b3127c40c4157a28e20f20aac27509ba05144d789f10142292a0a2c14b028a23f20a5d23b0f8a1e3c8a681c10a36052a0a7c4e109be4a8a0a5d30b0515051670f814b028a16140a78b87038212541148b290bfa02a41519136829f3bec0aa89c082970e5409d41458276387c426859713920e5430687c522ee4bb467481a31cae26da09dce1f138504d615b8f4b2501046e2fe894f1d01035615d80bc81930b7c4e140c5813e4a42045ca7b03d5019e2fe84af226d011e93981f2808b163c11d8b088023105c06a8011008a178c691904a808b00442fe8007008a105c62c40459a463832019c007029600440198043809201147064033882e17f4019800711b20042019c0110066010c00884170c56001c3a080e5008e530c13094b90889011e00884170c5600cc06a8007008e1d0401085e30c52187c04f854f0b7a52b46b881ef088a3cec1c74047882e18ac3b985e30bfa010ca1392bd00cd010e2f180b5152603941328aea806718ac20b8365087e105c008862b0ee618a4003834b236a105c2f180d5008e412a008c0110066105ca5a80110066300c00380d5013e105c2fe863d0c5612ac253843d1b7a022c0a2824f0086146400d830f0192136c9aa404386c6345c1c440339806001c06a809f082e17f46fc811b1c1a430c31e862b067a4cbc63e814e802300cc0038135013e105c00886290c56111402180c503e6354c68740c5808648ac68740438c520704164823b03d607cc92f922b1e7619ec33a80e50d32000c57881f905b2482c8ff91b68023163c04f803300223f9c0f580d90086027c2e08eb8808735d47064011813e4cbc0ab80d51b7a151420b85fd1eb639cc003813500664cc48df8c7d0086192c0ec944d02760a9406280110586145c63a81a712f24f140708b92827709bc94d813a8087027c019804303e5055e003814b826a158a0a3c5fd111a36f2019c58f294600ca045c14b050d00ce8e5809f000e04d4722811901e6006401f8039266251340f992770a5232c495682a504c631d401981a7278a25e407087bf16de3072019c4af251d001e09a80d5013e17f42c981471b7a144c288800702ae4cbc1318479011600fca2680330126129c95c408b81aa051c6de81570b26027c99786770a2211e4859800704c6144c09a8d8101265134045813d0275055e06a81471b7a001c288813504e645fc5a0400781aa051c6de8513082e33542c98135013e055c6018e110676391c933873d1a2e03cc2968ad3007e0a1c8b9800682af03540a38dbd0a22144c20b8cd50b2604d404f8157095612bc253873d02b2008c33b8b41229607940bc803f05d6001a0bcc09f01aa051c6de8157095e056433b8e0c82b3164c00b8b9d265e3d7429782dc82af035420b81471b7a164c04f8159088a03c40ab4159828e027c74180f3008a06da0a3c62b2872178c52f80310c3a035420b843f22f2051a033c1ad00cd051e00184170bfa051c033c0e522ca019a0a3c5e3035904d606a84170bfa051c09a833f02b2189c2f1861d0c1e45e40d64159826a164c0a380d5013e36f42978157a65e19da09ad4b7028e035404f84170bfa18f4319862b095e129c21e860f1b7a0c1c0a78f5b0ab604d457689f6829f14646a1814b803225620a3c0d5013e105c69a90d31c1a391431e86330c56183c6de92331c920a1c09ac263012504ce74f83f70265035606a81350bd6297c0798e0c82870934125809f005e085411e89288277521c13940d5826a093412585e7013e105c2fe92c31c1a10fc06a863d050d) (q (ReplayFast.packedGroup 6 0x6ca051c01d0c36183491d80a3082e00440bf818d187604ec57c418d88be29940aacc03034d028e00e860d0c12180491d860512c230bc0a2891f014615645e48155187904e68e791ed154e3754798813901ea2f2c4a582ec82ff17f488193e12266110a0bcc591287d05c65918478801b449c3e3800c815b08042e285d123f9000600080ac82630004098415b800238520acc001259d0056000801481f7000496340d780021a8a042c7f7032501be28d806f02f6155c48680d7156a01bc06b8a5d0b0a021407d821f1c9a1e5c37c870f039e1b640d1810114fd035e0428645228e01bca21918100ee035c33085bf05b603745da40d7810a01bc8a391810c8a01dc06b836b0cc2075c1b48021003608642609023045a3c2207dc085043e01bc322807717462b6c2c28e4d0f2e1b8453781a100b6239206bc085228e01bc322807706d6198428d87bb0aae16f42df817b288646040e882db01ba2eac12d8156810b451c037864500ee146c2ab80d716d22b6c0bd890d0d0629bc3cb82250dc202140d040d782b6191403b836b0aae01bc48680fb02b2161472687970e1e094c121815704b203a428d817b228e0b2c06b8171044a2e7c0c74171920e1184558415b8aae01bc48680fb02b2161472687970e1e094c121825901d2146c0bd91472062035c112898e81af191403b836b0c36146c06b8c2b1c1a4aac0a341598c8a01bc0ac8a5d121a146c0bd807706d6245c02d829b1e120ac458e41598c8a01dc48b846105962caa0abc6610c3617e416840fb8aae2e8c8a3806f0c8a01dc28d8c39165e05b40bd8ab5031e0894042c085206101be07d806f0aae186c4e08a2d145e055c2be8719053e275c25c898e82af191403b8a29145e0c3450d413380de198409981570b1e198405982da82af37042c780bd14b6170c047840f07fe00ec66541339b82163c30d8c631afe0ffc6f281f30d0e15d4444406fa8d2134403791cf289202f207dc2cb0022186c04f84b11c6d035e4a0845b053501de5198077014b27f42b08a3080ef01dc4fe4093818e028203bc0770abe029451582bd01ae024c05040d7828a10ac56d8a5d14c22cc2052c02501ce00163dc84cf000901de052807701ae2de40738bd3189a05cc012816318ce127c882857f18d5035e07d80d70abe2e8206bc0fb01ae157c5fd40d781ae1b6438787cf02660f74304413381f6091494c84630abe259207dc0fb16aa0bd45f140fb8c3203ec07fc6e5035503ee5c2858301f616949828e7e81f72e142c190b91cfe15641d74077814a03ec073858d00ee2da45d084e90ab22e8c30093f50f8a1f3c39489c90afa39fc24a85710b2e2f6c07f407782662fec2ac8bfd0c0201dc04b4133848a28ac4c7855902d622fc51640a581f6029407386050145029605283ab01f60b0c32c8133121a4fcc0a28adb05c2387c9c78b3082672e845968c3719ea33dc9d68ab30c0216049fa81d31cfd03ee2af89fc814b029407d8ebf16f2039c5828c4d004a05cc2c38c6702c6127c10040fb8abe029e0bd81a6814b181404e80a3853e469412582c30ab24404a20409d8016039a04bc6090f8a450436c89d680ef05ac53f4075808e273a039c4a9098901c60968a1c80df163c047921480ab157c012894e808309cc07b813f01c203ea006d40104a5000641c800d0002025c06b8156801b000404b800d1c461e943e38777247618348fa8317258601040d488bd08ba1fea020c07700ea08a4812400d8002025c020814510ce003404b80010082051443388cf00aa18343e287710e2601cc03b8d85118a02a40bc4055812e11540064041812e01043e2923b03522372020c7710e2612b4000809700e601dc4e481791c3e02a443388c5182e36142fe88ba801b004445d40019072000404b800d0f4a1f1c91d860911aa18040ea400d812e0564000800d106618542f8807300ee01d4020855111aa22ac91d857f0f8a15dc38987710a0a174c14190cd11022304125903d02b622da020c0970002003441980410a0a171c2ea86090f8a1c4c3b8855102b201cc03b807511aa501c44080a91182361468f88b68083025c000800d106601dc03a85770b02154446a886523c605fc2c6815900e601dc03a87130ee20a0c440829f015223046c288af116e1bdc466400d80ee01d498c884080030004005c02500390006005883300021f148bb871300ee01d446981c70a1a0b0c848857880174fdc00087c50e2615440e34001812e18243068601106606a400593f70001002e3029325060209f49bd400180e601d4000800b22aa09947fb400b812e1824300915500160294039807700e201d47b68ffd1fde015488c818d1ff23fec7ff81ed0db500068aa82130082025c3048601106600340dd8d2b0002446483c854e800307040058001014a01cc03b8b671fda3fcc0ec818d20021b4c0ca8170801b025c30486011066027405380a3014a01cc03b80bb058a082c2da865f020a3fb48008ff3032a003422790048083025c304860110660104037815104262fbc6c794ad03b602ec8aa8b67020b44647bc854e80df198c04b86090c0220cc30d807300ee01c403a85b322aa36c47b68ffd03ce457490e4041812e182430088330c6604146c791550c72025c30486011066186c037807300ee01c403a8f6d1ffa01041e58133143106a604b8ed71a52) (ReplayFast.packedGroup 6 0x3f8a0aac00b016e287c51a89c5242251e20a0c00d0f8a08a4090c5f10dea045e3108615015a2722086c3f126c6387c7ce40b78d1602da063d36309d21bd205bced7018e4d8c0d38163016e00343e293f315c60302063d377034e058c05b8025162e02b2060c5f10dea02b427440b780ba009405b8f2f283a0a3205bc58f28d237046548d290caa032a05ac26911c10176005805c8137160490489c8813316447568189095e026c19f91ea80bb026404982710c8a01741b580770c2e17c400680a10f8a450405784971bc61bd2057c2f301610266002805c812709c459940858aea0c2a02ecedb246d01564ef8581133d01064e48581133900de1148d9d23924912018d1410c321b6436640098026009402a8008802700c401280690aba004c004852d02ea05dc0b1855100ba00dc1c580851492272c6628c130bee024c385870f0e96189404c8041198215fc6904041949a2e540208c268133304460a8b9517d5024e2fb86d9182230545f58b950afe060a042c38b02c617ec05187c522821dc4058808504a61b642eb82430b963d9404b91f113c502162f88c13165227244db80930de9017600f80b7045e0214163805d0be202bc121944080bb292444588df11b621d40208894806f00c401280690aba004c00481630aa207040088229240600dc121809906a602bc5288a49240608a460989cb04a61c2c38787490c4a02d4090805c815f304c05187c522821bd412989c9136e024e2bf8a1317222d94039c599017d0176301853b0a7e143402789c91892030460840378aa2004c004853102ea027c56980310a5a05dc2af855d00d2164c2fd8a952882189c8a88037163602ba01bd40f022d00c6004861f00b9004e0048531004a00dc009802500d200240b180c7006214c4296817502ee15442fd8011045225fc00e80730126090c54a807900fe0f4a049c00d0f8a1c4c8a082531392024c5b885990ad2501c5ad40c78062002402ec52d02ea05dc2fd805c802700c4004852d02ea05dc2fd801300bb0a6417440138aba004c4e540558a6200da009c55d13c2157403489f50aba00240b18551149214c401280131a26010401b8d148083180c0fa40138aba00240b186d90e0a431c2a88a4902ea05dc012805d12fe294452690db146100260048fdb0b26057414f932f018e14440be865107a500262c980c70a560cfc0aa893102ba164c14f80c704360cfc2ae80690322157c012814104e6010402a87a70026491480a909f11de043400491b0832308f4a75415d818e06ac2c9855102aa06a40d8809f1fce0574a8080690aba06420d8c1f303d218d432081b10b864e6c1eb41ab8352027c83441a98352031c04880791ba23f6a0d4c09f018e0f3403c8a7500d215740aa80310aa20d442e08e5b220206466eb9440831b023c16d4155818e009402e40d58cc63692063c1730aba01a40128011008102d6551857f1599024e60389c3096e2da405f8b5480e700343e29141139a1b644f14069804a164c2fd917f054219c40398069016a024c06a80c7113d024e2c9823b2622024c2a893c8818f004425840b58b2608ec988917f018e01cc05a8e71011e41e47b1853107a502d68bf8069004a0354a438f4b017901a62c9823b2622165c8bf855f018e024c2ae8671054200942fd80b507f602540188acb0c8601a40f88155221e098ca43415586223c941528a070f26282204ad1bb295a006404a804682a748ac7b14145842e4ee42db40738abe19c42c985fb054218743218073012608ec0a294bb02a61e120a2c6710bf60a8430e8155043a01cc3f9917f018e05120aac59304760094a4393110aa2024c9e4813c812745fc0494145a856363c393413b847619c415085930bf60e7c0d38f630062190c1e68ab7295a4c4209bc617186904ce24a822924c21b02082d4dd0bf2027c9bf8132814f02a4053401d801a1f142f886f51d464e32006c00d0cde04dc00e84ad0b1a2a9c8f682031baa13346bf85ad0322170c08282351cca0f4200ec13b028a007491d800d004a18347d08155153a063462b8c8704424ada0c6c459192e339c42183ba82ab009400891cb118e069a0a2c01d001a0094306923b140211944b9413b8ab204de00e80a390be182200ec00d004a183430486010b8a171c76b93eb000a133ca3780e7154e256c2328c43128a32dc5a9400d8c1a1824300800d01463b6c00e8a3708c60e5430486010b961834302897712ea25c40088f811239028e306923b01460ae4475846318ed028e0a286090c0248ec1b5855902a9003630686090b8a48ec2f880a3027600440a2823901de058c0c6845f13862cfc6568c29001a04da0c6c0a3028a1824300923b02aa028c09d814501de058c11c80110c12171491d85f10aaa09f462b8b831b5a003409b8b0c82ab157c64141458276004430686090c0248ec0aa845f031a15645a581451a3106365008145161905566858145167d04ee30686090c0248ec3028b7b0ab239d2051c60d0c12180400e80a3045204ec4e18a1d08b2039c2ac8d071a1a298455f413b8452007430686090c0248ec302845508be4adc2ac8cd7085e2aa45308cde8147007430d860d082e00440bf80a308be055407340a38022007430d8609082e05fc05186010b96270c09d8b371a0e19641528ea1157904ee331861b028a2ce432c82c30546)))) (q (q (ReplayFast.packedGroup 6 0x18ec2fc85fd016e195490e82950d0e41e404e81eb158a2b345728bb281a7009c977802d01a6037431c85fb0bfa18dc07e8081013a0c5c06e81a3005a156401380010c5e17f431b85c30b2e0ff407c80b7159d03f6343926907ae3a7207cc5fb0bf22b347af8ac481bb009c01685590c72178431d85df019a014414980dc80af000402b8e6a81bb124459240d3809e0e22066c0010c5e18dc2e14081805a009c25980010c7618bc31b85c30ab20bfc2cb910103d602041328dfe810317ec2fc85fd15ca02dc6038110809f113c013402d810200b4022804f06ee0dfc7594081805a011402780010c5e18dc2e18ea529dd013e0168045000218bc31b85c31ab60dcc1bc8d551d4a3542016cd5f004e113c75b804506ea3b22013c02d004e357a016c027000218bc31b85c30bbe1edc764804f000201149cf83811cd63b4c7408ea907c6099401682631c723a5409381fb03320562027c37b1d523a94228402b800236446cc81f71b2500a62a38562804f000401480270f6e034c6a24029805208cc6cf40298bfa500c00086390bf618ec2fc85fd0c6e3a5c9d08e7d1c1e4f740f9827302922b92013c5fd004e08cc07b8d30804f00ac0148753240e48341bf8045000217f42ef84510466009c72e869729c23a5c01680811bfd009e000837f04ca009c0278d9917f2364a013c09d004e12f2015c00106fe17f47368e85046609946d38e3d1d2e07dc70b402989c60f8c2fd85fd081a102c1b5837f06f20eaca6940278052009c0158d910dfa35ba04ec09d019a34ec0cc8df2819b066c6e3409d800235146fd81971c4102060cd947a80af08cc6cc404f8bfa3a5a000c0570002177404080cd009e178402b809d04de0b9c00086390bf618bc2fc85fd06ce0d8c2278045047613f40bd9125129e384c4248847216208b471c40cd809e178402b809d04de0b9c00086390c5e17e42fe80cd06c6113ca6b84fd129e357a066c05700021774040409d809e0b5c041c5fd01ee1a5a040c5bd0a9d015e02785fb04ca015c1828dfe80af099402785fb0c5e17e402b823b02362b9409c867880af1564000404f8bc217e4027820f041a5102027c083230244aca21950b0bf605ec2fc827329fe3e3c6ec804f0101000600080dd013a020c31c85fb0bf217f46a985bd0ac605ec1c283a50d2e08ac13993dd0cf2292457281091f8901365728d908003027400085f9010617ec0bd8f8f29fe09cc040804d01be3764027c1031d0101362f08e9304dd000604185fb0bc217e411f817b000201746068ae500fa3fa44358df6800317e42fd808302f608dc2fe800111f62b9469d8dff2196372c07e94048003020c04e85f90bf605ec11b86790756000469d8df31c1e37fc02685bd0ac6033486582d71c360dac6e58e03040e04a2000c0830bf617f4088804f000209445364001809e020c2fd8081013a117400080830bf6020422e809d1c72020c2fd808108ba17fc33c82c9032e015c6038789024e081498e86d70296467c5298c7b055d015e0cb802b040e4b4436d91a724e21a3431c85fb0bf218dc2b191b506d644946da94cd06c23aca000c5fb010619e41d582370bf20002027c0830bf6020433c83ab0bf208dc04e85fd0b3a117402b80019a7e352402790cb05ae16f42b18d371a9a356c6b1836b01a2359c102800080af020c2fd80810bfa167422e85ff0cf20eac11b809d009a3a0486582d701f2016c02b81970b7a38a46e78e411c6a0824094c11f000103e62fd80830cf2213c53991250c1648b4559409d841a064c00c82650bfa03e434b404582aa155c50181551d7e04a40be81c1013a180c0ae82c9140a14342cc8183008a088c5bc817714022eec2be86e31e021f543268f9908e21764093814c808b05542ae8a0502ba060c5ba857f013a16640be8603025228045dd86e31f32068c152804483072814094898902ee2984500415d813a180c0be812902aa15745008bbb0a0e060c0c489c90afa45a40ae8f990346077a0c4c155131215745008a611409060e04e8599140905765ab8f98813b05540ae809d170617dc64381291d7e15f4375873b276e26220bec98902ee28040be8ad502523afc044417d82aa15740948ebf140208444d141778aba0552094c129137505d63118ed1063a485c3f481950ef24212094c12913a205542ae8a01048a262431193b702d64a22094c129092a05542fc86691976268a094c9bb02aa1574500898926661e5c387941713a205542ae8a0126661e5c387816904b2125409493ff13ca063c76180fd11d505762ae8a00825326ec31f863d0c5205540ae81290c7a18a40aa863f277e27e2094c129131215ec75f8cfc8253146c1d5863102aa31a4094871482bb489c5004155940e05540ae81ff0be23afc00687c5166a1bd20aec9bb140e05d40ae8a0082eb00940aac177045200440ba8a0102ee08a4503800d0f8a45044dd8c6913464a9c074815504b105de50381770be23afc00687c50dea28142c089a282ef05d40048a0082eb281c2f88ebf001a1f1c0ba8b350d0105d650389bb02bb36244c4415582ce2622073ca230a3605540738229064627244cb92430501055605b8561149902de05b81550452057430a81171bea27220aec0b702aa146c00687c5228208a42f886f50afa160c6f18a151392265c0b5929504a6277c12182c30152) (q (ReplayFast.packedGroup 6 0x265a0acc067001a1f148a081550db205ac0a6935e82ab0544008800d0f8a1d74032804500760ed45ff80b717e62fdc2be8ccf15d105360088150818f16540f98635077d01be03788e680cb300c033800d0f8a1e3c3e581510c0a031c256882901ba0194139814d23ea172418b911b02b2039607280aa829b450492292b1246205ac54040659052300c07b8595012e08ec98884cb00ca29c2063cc03016e019c00687c522821f2c0a88595018e08ec98884cb0ab24f24922813d256248c4a43816b056a2a02063cc030c0a02dc114806704e6283c09f80f70a3615f494b92451f5502fe00687cf0e52494c9f880be80cf05740638067016d031e063800d0f8a1e3c4e4857d23ea0c5c0aa80a905f205320aac00d0f8e055401d40c782ba27242be81510b2a12b407f80dd018d057604f815082b338cc0f085c8818f00343e285f10022031a0aac5f1026e270a0a8c4c9001a1f143c785cd257d05362f886f51d462d820a5d26d0de905262c18800828b001409dc2a301f504e6054803a825f13dc06587b0812f16542568096825719ac01d41299f4a42240e59046824f12643f5411b8612046c821836f208d046e1b98379208104561208389008904464bd8502821b18f49c9408b9dae00ea000c0010115040e00085b88203000411840ff80023ec207ec00120a103ee000913681f3000496a40dd8002305a06dc0011799034e0008e98819b000469e40ab80021c0a052c0010f69028e0009484813b000465d4099800236ea04bc0012221023600090e68107000418340778002190a037c9d501da26da028c01900361462027c00104be17ba026c4a9007501262f88b8914b233e2023c461008900f61918044807723c401e804d007500f64e08047007a01140248c0301fd01260008047007a01dc8a689a9007613741ee8a1b171a31ec24a8c17199d011e052803d807a00ec26e89c114620f7423286070f8a1d740248047143647342eb8435064601360128a2a809313cc01d403d8aba28ac01d89c1131e13cc50d845b007900ee4e0806f00921574515898f02d600ec5198613009a0144552404d9452013c478812d0092263c2ae8a2b007628cc309804d027e03a40238561008a118402d82771dfa0c9c506403b80760122037c495296e08a2027c04d13d5012602689eb145228c40278f53001a1f14024858b13ae00240db800b18ea01bc37a8a2f0b0226a2040c009036e447a037c22912f20cfc4aa4049809e275c4e0800500de188c024406f98ea00343e28f530dea28ac028c57d145d013e4e0804f02c60142027c04f00a31b6438787cf001a28c2027ca31030e1f9c28d80ef0abe154411480b7008a028c519845f08061f3c15383b709c241c43c48729104628b4166812b025e16640fe858901f501360268a29004a020c03789c1009e451c518805d146617fc028801d021a472c18b8c9b01022cb2041c0010106187c14e8702810727040279147146200343e2914100ba28cc2ff81a702c6094c04b8243053a395c0a88ac880df2704027914714620174519802500dd020600687c52282453483f8bfa80df2cc48a68cf680af0004055404f9666451c518805d1466013c02b9147146200343e2806904762e8403785c9139101be8a38a3100ba4c145c285830039015e0268a28809f17fc04b816302761f9a026c9c109ba451c518805d1466013400e822912f200447b4842b009e453466940518c46184c13d8dfc809f451c518805d146617fc04b81630132069a026c623228e28c402e8a330c2628bc13d8581145601a44d440499456532c246404781da286a01ec16b053500ee037856a805b1ec411d80650d3100ae0b494188047214c65a92bf197d001605b866305864f2c00281a70046347c00886d10201008e00084a719761f82002c001058650749e58db90b5e092c331861f0b1a02a43f883ff26ba02346bd832f283a347c080815f0045000606680050c6e18ec01585fb02f600ec6b280010456011a015c02d046600ac00280010bf618ec2fc86371c262b9411581f2805b00ac00280010bf618ec2fc85fd0c6e08ac07b81f3009900ae04180050056036c00086390bf618ec2fc863705f608ac6a7827307b619e2015c5fd016e165c01584b3005a301c219402d805612cc2fe80b70b2e18e4317802d1b46301c2818472805700ac00285df070a1142016c5fd01ed00ae01585fd000a17ec2ef80450cca00b4754803d0f821142016c5fd0cca17ec7648de7143a0c8c51a402b8c7218bc27e402786f20112002c0010c5e18dc2e18027000a00b42ac8050800b1784069863b052a00b401380010c7218bc31b802b29ba135400293cb0b62037404e82f11afe0f5c05080fc805700b431d804f000217ec2fe80f9071200ac3438e9d0092332c9d0926900ae000431786370b86165c99c8027096617e42fe822705920204119843321920422040c081022902762f080810bf25102015c081013a2384016836b0bfa03dc134802b1a6103e601680d3009e17740408559004e000431c85fb0bc218ec2ed862f0c6e03e41c491b506720cac2e1802307fa0ab471681451996058207ec0810bf617e42fe817b0cf22b9404e88fb1212384a07cc0010c5e18dc2e180d3009e00b401386390bb60ff454282ac81bb0e2c01380010c5e18dc2e183fd0b2e034c04085fb0bc2) (ReplayFast.packedGroup 6 0x24c05040bb8622521c338858f04761564150814101764ee48c58077025e04f20a0c23b0b1e0a8404a91bb01262b3a09dc025000b00145214133800a04ca09cc00511f504de002833081c300140704123800a2922090c00515c9047e002941a822f0014a14410f800a24ca084c005195503e60028c5481e3001442e40ef800a22c2075c0050d81038e002852281af001408440d1800a2d42064c00526e90316002923c8183001467840bf800a42ea05bc005198902c600288b4815f001443a40ad800a2342055c0051631029e0028b8e813700146134091800a2662040c005142d01d60028a3a80e700144d94067800a215a031c00517d50156002888a809300144fa4041800a278201bc00514a100d60028aa2806300144e5402d800a29da011c005155900760028a24802b0b0c331824b053e49d407c81b50231004e0028a4c801f0014005851c801b32d45f28b1517120cdc6114007a4561ae403a4005801e154400a800f000e0054002800f01de00548ca861d001e45740b84005807600343e190c7005a0014033801d0062004c00687c522821f1c2f880230b0204dc05881671385004e5998012803b004c034800e802b004c007800d0f8a4504016822900ce005400e8167022e0964034855f008a199401b401d802a003c0098069001a1f0c86387cb0e921f140168229000a00744d88615008200d41228551136a26bc2ff850d1a0a166478d853b096610441a984508083003c002801300d200343e190c7005a02a42a88031007500d62f880550de900763388069001a1f148a085f102e6058c0d686d918262a7c37a40158026003c034800d0f8a00b411480050be23dec02086f4802700140078015003a004c020401d800a003c00a801d00ce004c00687c522820154a0b89b10aa226844da8073135d007600a802d001e00140338009003a00d45d685810b0e285201ac0090c4600343e787290f9a1db43e190c70f8a1d748a0855f0152011401d8459205246b401a83190aa2010407580310b02026c4f98837149e28e4123812316ee100c15482ab02b500c64d889b51356436c4d7401d801e002400a801d0102269c2c08a22803b092c00780090c3e005400687c5228205cc5718b0f02c609640748dbd0a2603c453c86411591005600687c5000a00b400785f1002600540b9816323260504018801d173625e430f86771c89007600681210f890056002800d0f8a17c400a801d0dea02a46094015801e00b400687c522821f1c2f88229254e020407480c9026e005401d402d804a003a011c9b11392505c4ef40158cda003e00a800f000a29146f18ea3004600b42e7931719a500b600a87e1034e02a44ed89c5261643e2011c005002a008c1778005004600b400a921b23da3e72016c229002a0bba011c00f002a26b42c08a40801f001400780151489003e00780151481003e04f80490b1e029c00280230476003c65485590b2e37a46038095096612b4705400f8b1e03fc03381e5001e069c1cf8f630156084c0488f350059008e2c780a7009200544ed866f002a02fc4f7400f82c619bc91d87cb0dbe001403386050d0e008c055800f0ac6068410f80f50b2e16ac7e38792804748ec3e2878f002a173c01180c08093029c337858f24761f1c00a829f01ba015c07f849500c600ec0b18049278202b2053c015146a48ec3e190c70f8e005405393c1015e276c14f824b015200ec14b94be815f48ec3e29141002a271491880112421029e00a923b0f86431c05389db1d4600546778cd3029e1fcc4f740a7802a3a8c66180a919a5017668e8b47181601746224023802a296401190f91e52302202ec3b11771001600580b700ba186c00280a7095602bc0d380c502f502bea348ed70cc6163407d91cf07fe063415140a780160014053800d0f8a450405b8011015d029e05b8011001a1f1c2f880a7007604dc00580b700ba2c5c2578144814f02dc02e84a714f2069c00580a70275019e071800b1336038c0048149029604e40a58067029a034422f804518062632068c14d00ce12dc24b814b01c6052413a8ddd0f0e1f8c86487c50f9a0f9410487710eda38bc068811f02a20e2c23b847b082a043c8de87fd01ad054688f898c829b019c2ff8613132e1d0c4c0414b80ce13744928981254a262a0a4c0151326260c0a4800d0f8a45044c286d902c603ba0a4c14900ce137405b822902963e244cb8581002626020a5c0b713350526033845f0abe0112033c06701c700544c94067804a2642032c4b100ed00560a68067001a1f143c7806502c64afc00a8c93098600343e280150be2160c496814a80cf019400687c50f1e058c0a492bf002a2852032c1a7002b05442f8800d0f8a1d740328045002a187c14f8067029a02dc05580a90cca00ec1da827f23e64fb437a406782a200440a88015092a0374114401582a2004400a815d001a1f143c78065008a36fc4ea401582ba00343e281590c46054403391290f1e47d418b8065008a36fc0b2816f0636055430e846b0e2645041d5923101d2360405b8229012e27a440e80152462038ca238a26802b08a426e84a3002905660ac815d80ce00343e2914113be37d436c4159801a4c0c3e24155829a00343e2914100ce055436c816b0eba0194022803b076a02dc557800d0f8a019c0aa914102b21b640b58bff04f6))) (q (ReplayFast.packedGroup 6 0x2c5c949813f0c2e06f44c98033001a017401484b709e217dc6e98adf19c22d6203cc08315350086031841700320084919807880ff395c17281350371018ea5b84af0022038c002803100e605b40178617092a2a947a3806280f315844fb4077929a1c12034c023014a15ec04580650192002c048807315c200c2032d2f3228e035a031c5f304f1017e002816b006101161aa804480b70db4022405586e60112029c3710089014602d8044809f116c022403b86de011201ac46b074d00be253803a8047129401d401f883a00ea00bc61d007500562578178801f17dc09b400b801e13cc005400f8122002c09d8013001e05a403980eb01e2002c2ca809f01fd003e00780eb01e2002c284858d01fe02a4020809f00e6044c024848f0b2e2f04018400f801603c476b80368017003c05f80b70452004c20c8e1901d2002c31180a90aa201043ec812307164f7c3d29127246200c2007c0b7017e02a40028041012200c441880128017000c01b400786420112001c0070016003c00191470ac5000e00a861b003e040c00780030016001c15185630496003c001800b000e055c00b401f801e0054001800b0596198c89a884d0cae0b0c15180fb162e007c0118a4101ce240402a8bff00c1008e16580030016003c3318657226a0b0c00a884d054603ec00f8b1709660a94011930b0c2a05ec022813f252637243df8c3b0c2a01a494980ce80470b2c001800b001e198c89a82c3002a213415180fb003e4c2c9c7401f845233744bc400f8006002c00386630ac2048c002800f226a2134152807300920a24048400f8006002c2b08121000a004c00a86630c36165c0818c810346003c15182c30f5e36a408c400f8ac2004c001800b000a04842cb8c81002a186c08180070246003c72687970e1e0a7400f8116802b000c0058495002a158403b401f8db2010200bc04502f6005c33f801e802f05ec01a4015802a001ca6e83690016186c3318563019a43ba00ac0150046014c02240158006190430d80070016198c011802f0232471401d8045059612c420b805f226a165c00a8017009e49f200bc013000a24ec00b40158c3617ac02881470029017e3318023005e0b2c258861b000e002c02f85eb1576051c706405f882e186c06d40538006002c0bd825d006b4c2c5da402f8c8206d402f40238cc6008c6d484d512ba120c18981008047001c72194dd1a6648741e3801b002b01ac08a40038012001c165801500f2185403f8123000a15f401784d7000602dc0318e45006a336c084810f064a09dc01140038012001400a80030952163c02980d5011e165c9ee87c907ad018e18b8cda805f002403182cb00fe001403c80bf271e058c03285bd018e023c017406580fe002400a858f00061ac2031c2cb0b1e198c30d8011013e019201ac063006a12e4053407f8ac2005405080090b1e001c16586630c36004404f8e371e5e050c0828157265612c203cc0090596290400880e680d3239447388e112360ec44a140178156018c00b80a6805f027c797802e80ab129c20c81810921014e26b826c800701540098005000602ba019c9c313b20bcc882401fa616046a00bc16d0db21c2c382874b0e2209140d740078cb20af433185a9000e154400b858f0b85005e2ac80170aae05ec0038121205616a481f800500660d6429a82cb0cc61914022801f00a648ac7be85c32072004c31e83e5023e169c95f87350f2e1b840cf8de100d22e2c0f180ef206501a69158f7d200e04747f5808125de0ecc81b401f8aae0484019817b000e0b2c02285572072077408f854b1911005e2ab8272800f15642d4866312ba537400b85510aae4cc400280330596030432c803b0c2e011410f82a51b824494071812122120c840034017808a00cc1658017003e01fc8b3803b0aae15440568013016200141a584051d6100ce32c8069041e00cc2c683590596198c30d855700f208f404f87f1045215440028f2f017a0fd41e992f9002501e632c8069006616a4331807905a646044ae83fe80f3155c165861b0cc616343f882290aa201de0028121271e004a034c58d0b521c8a019c58d0b52198c2e180790cb20d6410780d909b100a62028044800f42fc04d40039062019a000c671047645fc0008007012e03d400191a3011e2f2c06540038002001c04b858f054203f4019823b0ce2521c00193b92776035c07b87a30c91001e034809300660d1c07c858f0542011411d86710b86001c1cf81ef0ac635642a38e9701ae291a003c23b0ce2163c2e1859700d200140d18f5f002500060498007006601a400282a1047619c42c7802901f20d1c35280770962170c2cb841d00261cdc00040298126001c11d80690ce2163c014803301260a8411d80690ce2163c042802100361a1c4948ecf032224bc2e180a31881001e15080690b1e001c0a940298b8600a408a40338066024e0098069000a0a8411d86710b1e024c2e18597012a39c405d8190812b19c411d8093024a3d6404a80e504c63bca072c093024a08ec2c78f59012a0b64150910f05f6039204ad48700060252092c23b0ce2163c2e1855922fe049410b8acf21f652aa092c0690ab2024c11d86710b1e170c8bf82bf290e0e7c3439427012b025c09e40938f621564150823b0b1e024c15e93c9056a025205dc1a30249024e2ac80bb2792) (q (ReplayFast.packedGroup 6 0x28fa001c017000600341148001144200f400794fb01ee008c02482811f5a013c4704003807200340008017144200f42c6800f095a375401083d5003a1264a7d8047009600d414080df16d6298a000c0030002006c0194003801a000c004801b0002484407b8023146a287c02184571f59000e00680090036000c00780070002484450f8a45000a009c00889db054e01dc9184011807200342c78a1f0c3e0a7c00a8057026620846ef40098036000447a40078002006c4d6800d0069000600680010022003c004816b000e184c505858319fa004c093801c80130034000898c800f0034000898d001a000401b8011000a180c007816b227a001c01c800d13aa23bc0698057009a2874004878300160092003c001000d004600080108027003411480868023000c00c4001801e007c001934d001a00143018613001e007c076801302d600c4008913d13fe01bc476861f053e16540008229271e490a00fc00f0026002c283803d0f35004e00788e101da009c0098623001600f495a87950eb2007c2eb8434804f002c0274013801e2384001899b001603b400286030a0e00f402790550ec21d6c39d8749218e149429d853d02de011421c80130c9d007e01e843500a610e2007c983001e007c00189cc803f0034005801700522394028801f00562b645cb8027266500ae00f800b11ca0144014803d133a4764013cd610055007e00b89c7001a002c00f89bf007a12ec4e4401f800a180c014801f054e05d200fc039092a02744db4019801a289a008c00d006a3672003c00d006a269a002c00b0b32265c00d80070b32272400280190a0e004401f802d160603b4013401982f627240068040802301444e4818f1361001e2cc88f8800b166447c8599132e001401d85990021001600c8599007200140288007003d0016309802f000a1aba00cc03900d601b4115874129ae006405981e9021a02740df401f80aa14dc00f8f0e80ab00ec2cc85350b2e007c1598f41281a003498f92451de1007e006804f0b32288a008c535001a004400f8a228023518c17e80108083014466c8b43009e03b40b38fc123f63c22002c01b15862724470858f01321254006800515562a8401e804f0522015c020401f80a2007a029c6230852109c18f8254800f0994003403b84c6001a01ac0530076070407b801b001600d44c6804f02f64c2c7e040358382006c0bd800b00a600d401d80f7044a01449858fb329ae3b8a029c00b11de2384472803b0036059c12c870b0e7623d401e91d8806b00c401b803b0052014c114803502ce096438686b500160144012810720ea00f400d804280a700d401d802902ce002c12c870d0eb200dc02791ad003900ee029801729f6006c01d80b5044a0704908832926661e5c39486e125c500ee05a8003003610cc908861305123b0c044850711de0aac841865313fe1b12013c00d006d004600890ad215e016c8544011802242ac01d90a68023009c02a90a48013004400440538022062a025c0110221012600894908003030c00040478022042a021c01125250106008895e807f00446cd40398cd2000201bc01113d100d60088986806700444f74031802223a2017c011151500b60088afc805300444dc4025809e011c50e4023802204fa010c4ad21e20f449158e430229007e0278f36803b04ac000401b8aba000200bc557000100468a38000801f134c000400b8ac20002004c9e900e223ba003d189000100162c18004800300340004005800e336a000c03101220044000800502ce01ca002c0050022000400782290012441402040058122009402f801d0062002401280050022019412c870b0e764edc0918559001600f412b4013849204c2008c049002200c40398003006e003c00d40118006005a004c009000a15f400940098012004200dc041066e024200bc0090192002c00280130afa00c467e8090802b008c06e400f8c3e003c6588e572936007c034808d0ce201fa008c0130b0201ca007c24b006201cc0248091000600dc00782a52882061411285f70016004c2c093430dbe0672007c6130bee002c645858100250036006855d004200340088139001e0cec19f833328c613cc8f4801b002a005c01a80588037000c03d807d0aa202b40588067017232c4091802900a200b200ac6770019003e70680f3001a157c859800d068a00640108011000619c4064807f0086003c01f8e0c801f0d1400c81bd005e1544091858b0006002c00d8139002a0314019804b007216f401680e900a2003a016c0131e8a3c5c2cc80d0801f003c0164039806606f4009931124b201cc02081c30252069402990768067000c019402f802a00ba019d4d7285e01b2010c00d006642cc09c805d007200fc09f80e10042018400a8273023e014477a406181c204fc139901280bb00cc00683451c1900ce00680f3254e46fc09c80210022002c0708003005e01cc0408075006e161c023929d26f900be040802900e900862af800d8022105ca5b862b092a12ac01784af0c2e018c8a3817f027e0034001856105620174010803313860bcc589852080432bd4491802080bb239447f84ef0a4100ce2f98617008e04b48048efd0e8a014425b859b23ad008630b8060801b008403194b7228e12bc01784ab092a18ac00884170006155c2b0800d174a092c03c8518801b) (ReplayFast.packedGroup 1 0xb003600340028003001e000400b8a21213a21c450994fb038900160008004800700040018005802e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39256 : (runProg 6 (evenMask 217) (s39256,get4 s39256 0) p39256).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4101 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [57] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 20] [57] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h75 h78 h84 h90 h91 h104 h107 h108 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s39256 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4053 u14 14) u78 78),Z7347,(R u1 Z4 1)⟩,⟨(R u7 Z1143 7),(R (R Z4996 u14 14) u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2031,Z5564,Z2031,Z2031⟩,⟨(R u57 Z3020 57),(R Z6364 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z247,Z4399,(R Z7696 u28 28),Z247⟩,⟨(R Z1470 u30 30),(R (R Z5111 u84 84) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2325,(R Z5698 u117 117),Z2325,Z2325⟩,⟨Z3327,(R (R Z6554 u28 28) u108 108),Z3327,Z3327⟩⟩,⟨⟨Z561,(R (R (R Z4752 u76 76) u84 84) u90 90),Z561,Z561⟩,⟨(R u1 Z1678 1),Z5247,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2505 u104 104) u108 108),Z5831,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3550,Z6795,Z3550,Z3550⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z4904 u14 14) u78 78) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u116 Z1847 116),(R Z5361 u90 90),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u62 Z2781 62),Z6080,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3756,Z6952,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4084 u14 14) u78 78),Z7494,(R u65 Z33 65)⟩,⟨Z1183,(R (R Z5016 u14 14) u78 78),Z1183,Z1183⟩,⟨(R u121 Z2126 121),Z5601,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3181 62),Z6406,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4508,(R (R Z7763 u28 28) u108 108),(R u7 Z306 7)⟩,⟨(R u126 Z1541 126),(R (R Z5144 u84 84) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2365 62),Z5730,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3380,Z6606,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4785 u76 76) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1724,Z5271,Z1724,Z1724⟩,⟨(R Z2582 u52 52),(R Z5871 u117 117),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3613,(R Z6834 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R (R Z4924 u14 14) u78 78),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1919,(R Z5391 u90 90),Z1919,Z1919⟩,⟨Z2843,(R Z6152 u104 104),Z2843,Z2843⟩,⟨Z3801,(R (R Z6997 u28 28) u108 108),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4119 u14 14) u78 78),Z7539,(R u65 Z67 65)⟩,⟨(R Z1229 u84 84),(R (R (R Z5043 u14 14) u78 78) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2185 u108 108),(R Z5639 u117 117),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3209 126),Z6446,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4627,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1590 91),(R Z5176 u84 84),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2425,Z5752,Z2425,Z2425⟩,⟨Z3447,(R Z6656 u104 104),Z3447,Z3447⟩⟩,⟨⟨(R (R Z808 u78 78) u79 79),(R Z4830 u76 76),(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨Z1756,Z5298,Z1756,Z1756⟩,⟨(R u116 Z2640 116),Z5980,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3651,(R Z6865 u108 108),Z3651,Z3651⟩⟩,⟨⟨Z1076,(R (R (R Z4944 u14 14) u78 78) u90 90),Z1076,Z1076⟩,⟨Z1945,(R (R Z5414 u90 90) u117 117),Z1945,Z1945⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6276 u104 104),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,⟨Z3854,(R Z7091 u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z164,Z4216,(R (R Z7592 u28 28) u104 104),Z164⟩,⟨(R u91 Z1372 91),(R Z5067 u84 84),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2260,(R Z5668 u117 117),Z2260,Z2260⟩,⟨(R u126 Z3291 126),Z6500,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z386 u104 104),(R (R (R (R Z4733 u14 14) u76 76) u78 78) u84 84),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1643,(R Z5203 u90 90),Z1643,Z1643⟩,⟨Z2458,Z5781,Z2458,Z2458⟩,⟨Z3515,Z6720,Z3515,Z3515⟩⟩,⟨⟨Z859,(R Z4866 u76 76),Z859,Z859⟩,⟨(R u107 Z1796 107),(R Z5339 u90 90),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6020,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3712,(R Z6896 u104 104),Z3712,Z3712⟩⟩,⟨⟨Z1116,(R (R Z4977 u14 14) u78 78),Z1116,Z1116⟩,⟨(R u7 Z1984 7),Z5532,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2953 121),Z6324,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3879,Z7149,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4060 u14 14) u78 78) u90 90),(R Z7407 u108 108),(R u1 Z9 1)⟩,⟨(R u7 Z1149 7),(R (R Z5001 u14 14) u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2053 u56 56),(R Z5573 u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6374,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4408 u117 117),(R Z7713 u104 104),(R Z271 u14 14)⟩,⟨Z1479,(R Z5122 u84 84),Z1479,Z1479⟩,⟨Z2336,Z5707,Z2336,Z2336⟩,⟨Z3337,(R Z6566 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z599,(R (R Z4761 u76 76) u84 84),Z599,Z599⟩,⟨(R u65 Z1695 65),(R Z5254 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2512 57),Z5841,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3566,(R Z6802 u108 108),Z3566,Z3566⟩⟩,⟨⟨Z940,(R (R (R Z4909 u14 14) u78 78) u84 84),Z940,Z940⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5367 u90 90),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R Z2795 u56 56),Z6092,(R Z2795 u56 56),(R Z2795 u56 56)⟩,⟨Z3762,Z6956,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4093 u14 14) u78 78),Z7511,(R u1 Z37 1)⟩,⟨Z1203,(R (R Z5029 u14 14) u78 78),Z1203,Z1203⟩,⟨Z2143,Z5607,Z2143,Z2143⟩,⟨(R u126 Z3197 126),Z6414,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4528,(R Z7772 u108 108),(R u7 Z314 7)⟩,⟨Z1562,(R Z5152 u84 84),Z1562,Z1562⟩,⟨(R u126 Z2382 126),(R Z5734 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3386,(R Z6614 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z758,(R (R Z4792 u76 76) u90 90),Z758,Z758⟩,⟨Z1735,Z5276,Z1735,Z1735⟩,⟨(R Z2586 u52 52),Z5918,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3619,(R Z6842 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z1044,(R (R Z4929 u14 14) u78 78),Z1044,Z1044⟩,⟨(R Z1923 u117 117),(R Z5396 u90 90),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 Z2856 120),Z6168,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3808,(R Z7064 u108 108),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4128 u84 84) u90 90),(R Z7548 u108 108),(R u65 Z71 65)⟩,⟨(R u57 Z1245 57),(R (R Z5049 u14 14) u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2226 107),(R Z5648 u117 117),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3230,Z6460,Z3230,Z3230⟩⟩,⟨⟨(R u7 Z339 7),Z4644,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1606,(R Z5185 u84 84),Z1606,Z1606⟩,⟨Z2429,Z5766,Z2429,Z2429⟩,⟨Z3472,(R (R Z6674 u104 104) u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z821 1),(R Z4842 u76 76),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1760,Z5305,Z1760,Z1760⟩,⟨(R u116 Z2646 116),(R Z5990 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3670,(R Z6880 u108 108),Z3670,Z3670⟩⟩,⟨⟨Z1082,(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),Z1082,Z1082⟩,⟨Z1957,Z5516,Z1957,Z1957⟩,⟨(R u57 Z2940 57),Z6293,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3861,(R Z7097 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4240 u117 117),(R Z7618 u104 104),(R (R Z190 u67 67) u84 84)⟩,⟨(R u91 (R u75 Z1379 75) 91),(R Z5072 u84 84),(R u91 (R u75 Z1379 75) 91),(R u91 (R u75 Z1379 75) 91)⟩,⟨(R Z2267 u43 43),Z5681,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6516 u104 104),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z440,(R (R (R Z4738 u14 14) u76 76) u78 78),Z440,Z440⟩,⟨Z1652,Z5222,Z1652,Z1652⟩,⟨Z2467,Z5788,Z2467,Z2467⟩,⟨Z3522,(R Z6738 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z877,(R Z4884 u76 76),Z877,Z877⟩,⟨(R Z1814 u67 67),(R Z5344 u90 90),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2723,Z6032,Z2723,Z2723⟩,⟨Z3726,Z6918,Z3726,Z3726⟩⟩,⟨⟨Z1123,(R (R Z4981 u14 14) u78 78),Z1123,Z1123⟩,⟨(R u7 Z1992 7),(R Z5538 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),(R Z6335 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z3883,Z7308,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4071 u14 14) u78 78),(R Z7447 u28 28),(R u1 Z16 1)⟩,⟨(R u71 Z1165 71),(R (R Z5006 u14 14) u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,(R Z5582 u117 117),Z2083,Z2083⟩,⟨Z3124,(R Z6384 u104 104),Z3124,Z3124⟩⟩,⟨⟨Z292,Z4432,(R Z7742 u28 28),Z292⟩,⟨Z1490,(R Z5128 u84 84),Z1490,Z1490⟩,⟨Z2346,Z5712,Z2346,Z2346⟩,⟨Z3353,Z6580,Z3353,Z3353⟩⟩,⟨⟨(R Z621 u14 14),(R Z4772 u76 76),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1703 65),Z5260,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),Z5846,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3589,Z6818,Z3589,Z3589⟩⟩,⟨⟨(R u91 Z961 91),(R (R (R Z4914 u14 14) u78 78) u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1893,(R Z5372 u90 90),Z1893,Z1893⟩,⟨(R u126 Z2815 126),Z6114,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3778,Z6976,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4101 u14 14) u78 78),(R Z7518 u108 108),(R u1 Z41 1)⟩,⟨(R Z1208 u56 56),(R (R Z5034 u14 14) u78 78),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2157,Z5615,Z2157,Z2157⟩,⟨(R u126 Z3201 126),Z6424,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4540 u117 117),(R Z7798 u104 104),(R u71 Z318 71)⟩,⟨Z1577,(R Z5165 u84 84),Z1577,Z1577⟩,⟨(R Z2396 u78 78),(R Z5739 u117 117),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3415,Z6632,Z3415,Z3415⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4797 u76 76) u90 90),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1744,(R Z5288 u117 117),Z1744,Z1744⟩,⟨(R u116 Z2602 116),Z5958,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3635,Z6848,Z3635,Z3635⟩⟩,⟨⟨Z1050,(R (R (R Z4933 u14 14) u78 78) u117 117),Z1050,Z1050⟩,⟨Z1927,(R Z5401 u90 90),Z1927,Z1927⟩,⟨(R u120 Z2860 120),Z6246,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3822,Z7083,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4171 u84 84),Z7577,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1296,(R (R Z5056 u14 14) u78 78),Z1296,Z1296⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z5658,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨(R Z3234 u64 64),Z6472,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4668,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5192 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2435,(R Z5770 u117 117),Z2435,Z2435⟩,⟨Z3498,(R Z6688 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z843 65),(R Z4848 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1764,Z5312,Z1764,Z1764⟩,⟨(R u120 (R u116 Z2693 116) 120),Z5998,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3690,Z6888,Z3690,Z3690⟩⟩,⟨⟨(R Z1101 u30 30),(R (R Z4967 u14 14) u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1971 u104 104),Z5522,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2944 57),Z6300,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3866,(R Z7129 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4292 u90 90),(R Z7639 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u91 Z1427 91),(R (R Z5081 u84 84) u90 90),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2306,Z5687,Z2306,Z2306⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6532,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4743 u14 14) u76 76) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1656,(R Z5231 u117 117),Z1656,Z1656⟩,⟨(R Z2478 u64 64),Z5821,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3528,(R Z6744 u108 108),Z3528,Z3528⟩⟩,⟨⟨Z887,(R Z4889 u76 76),Z887,Z887⟩,⟨Z1822,(R (R Z5348 u90 90) u117 117),Z1822,Z1822⟩,⟨Z2740,Z6048,Z2740,Z2740⟩,⟨Z3735,Z6926,Z3735,Z3735⟩⟩,⟨⟨Z1127,(R (R Z4986 u14 14) u78 78),Z1127,Z1127⟩,⟨(R u7 Z1997 7),Z5546,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6348,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R (R Z3976 u14 14) u76 76) u78 78),(R Z7322 u28 28),(R (R (R Z3976 u14 14) u76 76) u78 78),(R (R (R Z3976 u14 14) u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4079 u14 14) u78 78),(R Z7463 u104 104),(R u65 Z22 65)⟩,⟨(R u71 Z1172 71),(R (R Z5011 u14 14) u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),Z5591,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6392,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z297 u78 78),Z4476,(R (R Z7749 u28 28) u104 104),(R Z297 u78 78)⟩,⟨Z1498,(R Z5137 u84 84),Z1498,Z1498⟩,⟨(R u62 Z2354 62),Z5725,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3373,Z6592,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z647 u73 73) u78 78) u79 79),(R Z4777 u76 76),(R (R (R Z647 u73 73) u78 78) u79 79),(R (R (R Z647 u73 73) u78 78) u79 79)⟩,⟨Z1714,Z5266,Z1714,Z1714⟩,⟨(R Z2556 u117 117),Z5856,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3606,Z6828,Z3606,Z3606⟩⟩,⟨⟨Z976,(R (R (R Z4919 u14 14) u78 78) u84 84),Z976,Z976⟩,⟨Z1898,(R (R Z5378 u90 90) u117 117),Z1898,Z1898⟩,⟨Z2836,Z6126,Z2836,Z2836⟩,⟨Z3784,(R Z6993 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4107 u14 14) u78 78) u117 117),(R (R Z7526 u28 28) u104 104),(R u65 Z63 65)⟩,⟨Z1222,(R (R (R Z5038 u14 14) u78 78) u117 117),Z1222,Z1222⟩,⟨Z2162,Z5627,Z2162,Z2162⟩,⟨(R u126 Z3205 126),(R Z6434 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4572,(R Z7811 u104 104),(R u71 Z326 71)⟩,⟨Z1583,(R Z5170 u84 84),Z1583,Z1583⟩,⟨Z2409,Z5745,Z2409,Z2409⟩,⟨Z3441,(R Z6640 u108 108),Z3441,Z3441⟩⟩,⟨⟨Z804,(R (R Z4822 u76 76) u117 117),Z804,Z804⟩,⟨Z1751,Z5293,Z1751,Z1751⟩,⟨Z2633,Z5972,Z2633,Z2633⟩,⟨Z3644,Z6856,Z3644,Z3644⟩⟩,⟨⟨(R Z1072 u117 117),(R (R (R Z4939 u14 14) u78 78) u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1931,(R Z5407 u90 90),Z1931,Z1931⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6260,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨Z3830,Z7087,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z160,(R Z4187 u84 84),(R Z7588 u28 28),Z160⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5062 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2256,Z5664,Z2256,Z2256⟩,⟨(R Z3259 u123 123),Z6484,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u71 Z363 71),Z4707,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1638,(R Z5198 u90 90),Z1638,Z1638⟩,⟨(R u107 Z2444 107),(R Z5775 u117 117),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3505,Z6708,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z851 65),(R Z4861 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,(R Z5334 u90 90),Z1788,Z1788⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6008,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3696,Z6892,Z3696,Z3696⟩⟩,⟨⟨Z1105,(R (R Z4972 u14 14) u78 78),Z1105,Z1105⟩,⟨Z1975,Z5527,Z1975,Z1975⟩,⟨(R u57 Z2948 57),(R Z6310 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3875,Z7145,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4372,(R Z7673 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1459,(R (R Z5087 u84 84) u90 90),Z1459,Z1459⟩,⟨Z2318,Z5693,Z2318,Z2318⟩,⟨Z3321,(R Z6544 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z490 u73 73) u76 76) u90 90),(R (R (R (R Z4747 u14 14) u76 76) u78 78) u117 117),(R (R (R Z490 u73 73) u76 76) u90 90),(R (R (R Z490 u73 73) u76 76) u90 90)⟩,⟨(R u1 Z1663 1),Z5240,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2501 u104 104) u108 108),Z5826,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3534,Z6786,Z3534,Z3534⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4897 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1829,(R Z5355 u90 90),Z1829,Z1829⟩,⟨Z2745,(R Z6062 u28 28),Z2745,Z2745⟩,⟨Z3749,Z6947,Z3749,Z3749⟩⟩,⟨⟨(R u7 Z1135 7),(R (R Z4991 u14 14) u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2021 71),Z5559,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6356,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4044 u76 76),Z7335,(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4055 u14 14) u78 78),(R (R Z7358 u28 28) u108 108),(R u1 Z5 1)⟩,⟨(R u7 Z1145 7),(R (R Z4997 u14 14) u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2035,Z5565,Z2035,Z2035⟩,⟨(R u57 Z3029 57),Z6366,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z268 u14 14),Z4404,(R Z7701 u108 108),(R Z268 u14 14)⟩,⟨(R Z1471 u30 30),(R Z5113 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2330,Z5701,Z2330,Z2330⟩,⟨Z3328,(R (R Z6556 u28 28) u108 108),Z3328,Z3328⟩⟩,⟨⟨Z564,(R (R Z4755 u76 76) u84 84),Z564,Z564⟩,⟨(R u65 Z1689 65),Z5248,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2506 u104 104) u108 108),(R Z5834 u117 117),(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩,⟨Z3551,(R Z6796 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1848,(R Z5362 u90 90),Z1848,Z1848⟩,⟨(R u62 Z2789 62),(R Z6082 u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3758,Z6953,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),(R (R Z4089 u14 14) u78 78),(R Z7497 u108 108),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨Z1187,(R (R (R Z5017 u14 14) u78 78) u117 117),Z1187,Z1187⟩,⟨Z2136,Z5602,Z2136,Z2136⟩,⟨(R u62 Z3191 62),Z6408,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z308 7),Z4511,(R (R Z7765 u28 28) u108 108),(R u7 Z308 7)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5146 u84 84),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R Z2370 u14 14),Z5731,(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3382,Z6608,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4787 u76 76) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1726,Z5272,Z1726,Z1726⟩,⟨(R Z2583 u52 52),Z5890,(R Z2583 u52 52),(R Z2583 u52 52)⟩,⟨Z3614,(R Z6835 u108 108),Z3614,Z3614⟩⟩,⟨⟨Z1023,(R (R Z4925 u14 14) u78 78),Z1023,Z1023⟩,⟨(R Z1920 u117 117),(R Z5392 u90 90),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2848 u56 56),(R Z6154 u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3803,(R Z7005 u108 108),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4120 u14 14) u78 78),(R Z7541 u104 104),(R u65 Z68 65)⟩,⟨Z1235,(R (R Z5045 u14 14) u78 78),Z1235,Z1235⟩,⟨(R Z2186 u108 108),Z5641,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3210 126),Z6448,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4632,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1592 91),(R (R Z5179 u84 84) u117 117),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2426 u43 43),Z5761,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3469,(R Z6660 u108 108),Z3469,Z3469⟩⟩,⟨⟨Z811,(R Z4832 u76 76),Z811,Z811⟩,⟨Z1757,(R Z5299 u117 117),Z1757,Z1757⟩,⟨(R u116 Z2642 116),Z5984,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3663,(R (R Z6874 u104 104) u108 108),Z3663,Z3663⟩⟩,⟨⟨Z1077,(R (R (R Z4945 u14 14) u78 78) u90 90),Z1077,Z1077⟩,⟨Z1948,(R Z5417 u90 90),Z1948,Z1948⟩,⟨(R u120 (R Z2928 u104 104) 120),(R Z6280 u108 108),(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩,⟨Z3858,Z7092,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z166,Z4223,(R (R Z7593 u28 28) u108 108),Z166⟩,⟨(R u91 (R u75 Z1373 75) 91),(R Z5068 u84 84),(R u91 (R u75 Z1373 75) 91),(R u91 (R u75 Z1373 75) 91)⟩,⟨Z2261,Z5670,Z2261,Z2261⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6508,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4734 u14 14) u76 76) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1644,(R (R Z5204 u90 90) u117 117),Z1644,Z1644⟩,⟨Z2459,Z5782,Z2459,Z2459⟩,⟨Z3517,Z6734,Z3517,Z3517⟩⟩,⟨⟨Z864,(R Z4867 u76 76),Z864,Z864⟩,⟨(R u107 Z1799 107),(R Z5340 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6026,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3713,(R Z6897 u108 108),Z3713,Z3713⟩⟩,⟨⟨Z1118,(R (R Z4978 u14 14) u78 78),Z1118,Z1118⟩,⟨(R u7 Z1986 7),Z5534,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2958 121),Z6328,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z3880,(R Z7153 u104 104),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4065 u14 14) u78 78),(R Z7413 u28 28),(R u1 Z13 1)⟩,⟨(R u71 Z1158 71),(R (R Z5002 u14 14) u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2054 u56 56),Z5576,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6376,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z285,Z4416,(R Z7718 u104 104),Z285⟩,⟨Z1481,(R (R Z5123 u84 84) u117 117),Z1481,Z1481⟩,⟨Z2342,Z5709,Z2342,Z2342⟩,⟨Z3341,(R Z6568 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z615,(R (R Z4762 u76 76) u84 84),Z615,Z615⟩,⟨(R u65 Z1698 65),Z5256,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2515 57),Z5842,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3568,(R Z6808 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R Z942 u27 27),(R (R (R Z4910 u14 14) u78 78) u84 84),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1871,(R Z5368 u90 90),Z1871,Z1871⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6100,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3763,Z6958,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4095 u14 14) u78 78),(R Z7512 u28 28),(R u1 Z38 1)⟩,⟨(R Z1205 u56 56),(R (R Z5030 u14 14) u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2149,Z5609,Z2149,Z2149⟩,⟨(R u126 Z3198 126),Z6416,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4531,(R Z7777 u104 104),(R u7 Z315 7)⟩,⟨Z1563,(R (R Z5153 u84 84) u117 117),Z1563,Z1563⟩,⟨(R u126 Z2386 126),Z5736,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3388,Z6620,Z3388,Z3388⟩⟩,⟨⟨Z768,(R (R Z4793 u76 76) u90 90),Z768,Z768⟩,⟨Z1739,Z5285,Z1739,Z1739⟩,⟨(R u116 Z2589 116),Z5922,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3620,(R (R Z6843 u28 28) u104 104),Z3620,Z3620⟩⟩,⟨⟨Z1046,(R (R Z4930 u14 14) u78 78),Z1046,Z1046⟩,⟨Z1924,(R Z5397 u90 90),Z1924,Z1924⟩,⟨(R u120 Z2857 120),Z6236,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3809,(R Z7072 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z87,(R Z4152 u84 84),(R Z7552 u104 104),Z87⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5050 u14 14) u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u107 (R u75 Z2228 75) 107),Z5653,(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,⟨Z3231,Z6462,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z340 7),Z4648,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1614,(R Z5186 u84 84),Z1614,Z1614⟩,⟨Z2430,Z5767,Z2430,Z2430⟩,⟨Z3475,(R (R Z6676 u104 104) u108 108),Z3475,Z3475⟩⟩,⟨⟨(R u1 Z823 1),(R Z4843 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1761,Z5306,Z1761,Z1761⟩,⟨(R u116 Z2649 116),(R Z5992 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3675,Z6885,Z3675,Z3675⟩⟩,⟨⟨Z1088,(R (R (R Z4950 u14 14) u78 78) u90 90),Z1088,Z1088⟩,⟨Z1959,(R Z5517 u117 117),Z1959,Z1959⟩,⟨(R u57 Z2941 57),Z6294,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3862,Z7107,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z4248,(R (R Z7623 u104 104) u108 108),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u91 (R u75 Z1381 75) 91),(R (R Z5075 u84 84) u90 90),(R u91 (R u75 Z1381 75) 91),(R u91 (R u75 Z1381 75) 91)⟩,⟨Z2295,(R Z5683 u117 117),Z2295,Z2295⟩,⟨(R u126 Z3302 126),(R Z6518 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z450,(R (R (R Z4739 u14 14) u76 76) u78 78),Z450,Z450⟩,⟨Z1653,Z5223,Z1653,Z1653⟩,⟨Z2472,Z5817,Z2472,Z2472⟩,⟨Z3524,Z6740,Z3524,Z3524⟩⟩,⟨⟨Z879,(R (R Z4885 u76 76) u117 117),Z879,Z879⟩,⟨Z1818,(R Z5345 u90 90),Z1818,Z1818⟩,⟨Z2729,Z6040,Z2729,Z2729⟩,⟨Z3727,Z6919,Z3727,Z3727⟩⟩,⟨⟨Z1124,(R (R Z4983 u14 14) u78 78),Z1124,Z1124⟩,⟨(R u7 Z1993 7),Z5540,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),(R Z6336 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z3885,(R Z7310 u28 28),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4072 u14 14) u78 78),(R (R Z7448 u28 28) u104 104),(R u1 Z17 1)⟩,⟨(R u71 Z1167 71),(R (R Z5007 u14 14) u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),(R Z5583 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6386 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z294 u78 78),Z4452,(R (R Z7743 u28 28) u104 104),(R Z294 u78 78)⟩,⟨Z1495,(R Z5130 u84 84),Z1495,Z1495⟩,⟨Z2347,(R Z5713 u117 117),Z2347,Z2347⟩,⟨Z3355,(R Z6584 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R Z623 u14 14),(R Z4773 u76 76),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u65 Z1704 65),Z5261,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),(R Z5848 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3591,(R Z6819 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R (R Z4915 u14 14) u78 78) u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1894,(R Z5375 u90 90),Z1894,Z1894⟩,⟨(R u126 Z2816 126),Z6118,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3780,(R Z6978 u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4103 u14 14) u78 78),(R Z7523 u28 28),(R u1 Z42 1)⟩,⟨Z1210,(R (R Z5035 u14 14) u78 78),Z1210,Z1210⟩,⟨Z2159,Z5616,Z2159,Z2159⟩,⟨(R u126 Z3202 126),Z6428,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4545,(R Z7799 u108 108),(R u71 Z321 71)⟩,⟨(R Z1579 u27 27),(R Z5166 u84 84),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2401,Z5741,Z2401,Z2401⟩,⟨Z3417,(R Z6634 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4798 u76 76) u90 90),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1746,Z5290,Z1746,Z1746⟩,⟨Z2611,Z5960,Z2611,Z2611⟩,⟨Z3637,Z6849,Z3637,Z3637⟩⟩,⟨⟨Z1051,(R (R Z4935 u14 14) u78 78),Z1051,Z1051⟩,⟨Z1928,(R Z5402 u90 90),Z1928,Z1928⟩,⟨Z2868,Z6248,Z2868,Z2868⟩,⟨Z3823,Z7084,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z141,(R Z4172 u84 84),(R Z7578 u28 28),Z141⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5057 u84 84) u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2253,(R Z5659 u117 117),Z2253,Z2253⟩,⟨(R Z3235 u64 64),(R Z6474 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4679 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1634,(R Z5195 u90 90),Z1634,Z1634⟩,⟨(R u107 Z2438 107),Z5772,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3500,(R Z6690 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z845 65),(R Z4849 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,(R Z5328 u90 90),Z1765,Z1765⟩,⟨(R u116 Z2694 116),Z6000,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3691,Z6889,Z3691,Z3691⟩⟩,⟨⟨(R Z1102 u30 30),(R (R Z4968 u14 14) u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1972 u104 104),Z5524,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2945 57),Z6301,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3868,(R (R Z7132 u28 28) u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4296 u90 90),(R (R Z7648 u28 28) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5082 u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2308,(R Z5689 u117 117),Z2308,Z2308⟩,⟨(R u126 Z3306 126),(R Z6536 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R (R (R Z487 u73 73) u76 76) u78 78) u90 90),(R (R (R Z4744 u14 14) u76 76) u78 78),(R (R (R (R Z487 u73 73) u76 76) u78 78) u90 90),(R (R (R (R Z487 u73 73) u76 76) u78 78) u90 90)⟩,⟨Z1657,Z5233,Z1657,Z1657⟩,⟨(R Z2479 u64 64),Z5822,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3530,Z6767,Z3530,Z3530⟩⟩,⟨⟨Z889,(R Z4893 u76 76),Z889,Z889⟩,⟨Z1823,(R Z5351 u90 90),Z1823,Z1823⟩,⟨Z2741,Z6052,Z2741,Z2741⟩,⟨Z3737,Z6931,Z3737,Z3737⟩⟩,⟨⟨Z1128,(R (R (R Z4987 u14 14) u78 78) u117 117),Z1128,Z1128⟩,⟨(R u71 Z2016 71),(R Z5547 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6350,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R Z3979 u76 76) u84 84),Z7326,(R (R Z3979 u76 76) u84 84),(R (R Z3979 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4080 u14 14) u78 78),(R Z7469 u104 104),(R u65 Z23 65)⟩,⟨(R u71 Z1174 71),(R (R Z5013 u14 14) u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),Z5592,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6398,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z298 u78 78),Z4485,(R (R Z7750 u28 28) u108 108),(R Z298 u78 78)⟩,⟨Z1499,(R Z5138 u84 84),Z1499,Z1499⟩,⟨(R u62 Z2356 62),Z5726,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3375,Z6600,Z3375,Z3375⟩⟩,⟨⟨(R (R Z651 u73 73) u79 79),(R Z4778 u76 76),(R (R Z651 u73 73) u79 79),(R (R Z651 u73 73) u79 79)⟩,⟨Z1715,Z5267,Z1715,Z1715⟩,⟨Z2560,(R Z5858 u117 117),Z2560,Z2560⟩,⟨Z3608,(R Z6829 u28 28),Z3608,Z3608⟩⟩,⟨⟨Z982,(R (R (R Z4920 u14 14) u78 78) u84 84),Z982,Z982⟩,⟨Z1899,(R Z5380 u90 90),Z1899,Z1899⟩,⟨Z2839,Z6128,Z2839,Z2839⟩,⟨Z3786,(R Z6994 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4108 u14 14) u78 78) u117 117),(R (R Z7527 u28 28) u108 108),(R u65 Z64 65)⟩,⟨(R u120 Z1223 120),(R (R Z5040 u14 14) u78 78),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2171,Z5632,Z2171,Z2171⟩,⟨(R u126 Z3206 126),(R Z6436 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4575 u117 117),Z7816,(R u71 Z332 71)⟩,⟨(R u91 Z1584 91),(R Z5171 u84 84),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2415,Z5746,Z2415,Z2415⟩,⟨Z3443,Z6644,Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u79 79),(R Z4826 u76 76),(R (R (R Z805 u76 76) u78 78) u79 79),(R (R (R Z805 u76 76) u78 78) u79 79)⟩,⟨Z1752,(R Z5294 u117 117),Z1752,Z1752⟩,⟨(R Z2634 u52 52),Z5974,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3645,(R Z6858 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R Z1073 u117 117),(R (R (R Z4940 u14 14) u78 78) u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1936,(R Z5410 u90 90),Z1936,Z1936⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6264,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,⟨Z3833,Z7088,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z161,Z4211,(R Z7589 u28 28),Z161⟩,⟨(R u91 Z1368 91),(R Z5063 u84 84),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2257,Z5665,Z2257,Z2257⟩,⟨(R Z3260 u123 123),Z6492,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4716 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1640,(R Z5200 u90 90),Z1640,Z1640⟩,⟨(R Z2451 u79 79),Z5777,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3506,Z6713,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z853 65),(R Z4862 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1789 u43 43),(R Z5335 u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u116 Z2700 116),(R Z6010 u104 104),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3707,Z6893,Z3707,Z3707⟩⟩,⟨⟨Z1108,(R (R Z4973 u14 14) u78 78),Z1108,Z1108⟩,⟨(R Z1976 u104 104),(R Z5528 u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2950 121),(R Z6311 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3876,Z7146,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4380,Z7675,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1461,(R Z5103 u84 84),Z1461,Z1461⟩,⟨Z2319,(R Z5694 u117 117),Z2319,Z2319⟩,⟨Z3322,(R Z6548 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z491 u73 73) u78 78) u90 90),(R (R (R Z4749 u14 14) u76 76) u78 78),(R (R (R Z491 u73 73) u78 78) u90 90),(R (R (R Z491 u73 73) u78 78) u90 90)⟩,⟨(R u1 Z1666 1),Z5241,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2502 u104 104) u108 108),Z5827,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3545,(R Z6788 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4899 u76 76) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1831,(R Z5356 u90 90),Z1831,Z1831⟩,⟨Z2772,Z6068,Z2772,Z2772⟩,⟨Z3750,Z6948,Z3750,Z3750⟩⟩,⟨⟨(R u7 Z1137 7),(R (R Z4992 u14 14) u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2022 71),Z5560,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6358,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4047 u76 76),Z7336,(R Z4047 u76 76),(R Z4047 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4056 u14 14) u78 78),Z7377,(R u1 Z6 1)⟩,⟨(R u7 Z1146 7),(R (R (R Z4998 u14 14) u78 78) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2041,Z5570,Z2041,Z2041⟩,⟨Z3071,Z6368,Z3071,Z3071⟩⟩,⟨⟨(R Z269 u14 14),(R Z4405 u117 117),Z7705,(R Z269 u14 14)⟩,⟨(R Z1472 u30 30),(R Z5114 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2332,(R Z5703 u117 117),Z2332,Z2332⟩,⟨Z3331,(R Z6558 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R (R Z569 u11 11) u28 28),(R (R Z4758 u76 76) u84 84),(R (R Z569 u11 11) u28 28),(R (R Z569 u11 11) u28 28)⟩,⟨(R u65 Z1692 65),Z5250,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,Z5837,Z2507,Z2507⟩,⟨Z3563,Z6799,Z3563,Z3563⟩⟩,⟨⟨Z917,(R (R (R Z4907 u14 14) u78 78) u84 84),Z917,Z917⟩,⟨(R u116 Z1854 116),(R Z5365 u90 90),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u62 Z2790 62),(R Z6084 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3759,(R Z6954 u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4091 u14 14) u78 78),Z7506,Z35⟩,⟨Z1193,(R (R Z5019 u14 14) u78 78),Z1193,Z1193⟩,⟨Z2140,(R Z5604 u117 117),Z2140,Z2140⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6410 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),Z4512,Z7769,(R u7 Z309 7)⟩,⟨Z1553,(R Z5150 u84 84),Z1553,Z1553⟩,⟨(R u126 Z2377 126),Z5732,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3384,(R Z6610 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4789 u76 76) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1729,(R Z5273 u117 117),Z1729,Z1729⟩,⟨(R Z2584 u52 52),Z5898,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3615,(R Z6840 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z1032,(R (R Z4926 u14 14) u78 78),Z1032,Z1032⟩,⟨(R Z1921 u117 117),(R (R Z5393 u90 90) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2849 u56 56),(R Z6156 u108 108),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3805,(R Z7017 u104 104),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4123 u84 84),(R Z7542 u108 108),(R u65 Z69 65)⟩,⟨(R u57 Z1242 57),(R (R Z5046 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2187,Z5642,Z2187,Z2187⟩,⟨Z3211,Z6452,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z337 7),(R Z4635 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1597 91),(R Z5181 u84 84),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2427 u43 43),Z5762,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3470,Z6664,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z814 1),(R Z4838 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1758,Z5301,Z1758,Z1758⟩,⟨(R u116 Z2643 116),Z5986,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3665,(R Z6877 u104 104),Z3665,Z3665⟩⟩,⟨⟨Z1079,(R (R (R Z4946 u14 14) u78 78) u90 90),Z1079,Z1079⟩,⟨Z1949,Z5513,Z1949,Z1949⟩,⟨(R u57 Z2938 57),Z6284,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3859,Z7094,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z4231,(R Z7594 u28 28),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u91 (R u75 Z1375 75) 91),(R (R Z5069 u84 84) u117 117),(R u91 (R u75 Z1375 75) 91),(R u91 (R u75 Z1375 75) 91)⟩,⟨Z2262,Z5671,Z2262,Z2262⟩,⟨(R u126 Z3293 126),Z6512,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R (R Z4735 u14 14) u76 76) u78 78) u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1646,(R Z5206 u90 90),Z1646,Z1646⟩,⟨Z2461,(R Z5784 u117 117),Z2461,Z2461⟩,⟨Z3519,Z6735,Z3519,Z3519⟩⟩,⟨⟨Z873,(R Z4877 u76 76),Z873,Z873⟩,⟨(R u107 Z1805 107),(R Z5341 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2720,Z6028,Z2720,Z2720⟩,⟨Z3715,Z6898,Z3715,Z3715⟩⟩,⟨⟨Z1119,(R (R Z4979 u14 14) u78 78),Z1119,Z1119⟩,⟨(R u7 Z1987 7),Z5536,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2959 121),(R Z6332 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z3881,(R Z7158 u104 104),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4067 u14 14) u78 78),Z7428,(R u1 Z14 1)⟩,⟨(R u71 Z1161 71),(R (R Z5004 u14 14) u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2055 u56 56),(R Z5577 u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6380,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z286,Z4420,(R (R Z7737 u28 28) u108 108),Z286⟩,⟨Z1485,(R Z5125 u84 84),Z1485,Z1485⟩,⟨Z2344,Z5710,Z2344,Z2344⟩,⟨Z3351,Z6572,Z3351,Z3351⟩⟩,⟨⟨Z618,(R (R Z4768 u76 76) u90 90),Z618,Z618⟩,⟨(R u65 Z1700 65),Z5257,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2518 57),(R Z5843 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3569,Z6811,Z3569,Z3569⟩⟩,⟨⟨(R Z943 u27 27),(R (R (R Z4911 u14 14) u78 78) u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1879,(R (R Z5369 u90 90) u117 117),Z1879,Z1879⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6108,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3775,(R Z6961 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4096 u14 14) u78 78),Z7515,(R u1 Z39 1)⟩,⟨(R Z1206 u56 56),(R (R Z5031 u14 14) u78 78),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2151,Z5610,Z2151,Z2151⟩,⟨(R u126 Z3199 126),Z6418,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4536,(R Z7778 u108 108),(R u7 Z316 7)⟩,⟨Z1568,(R Z5155 u84 84),Z1568,Z1568⟩,⟨(R u126 Z2388 126),Z5737,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3390,Z6626,Z3390,Z3390⟩⟩,⟨⟨Z777,(R (R Z4794 u76 76) u90 90),Z777,Z777⟩,⟨Z1740,Z5286,Z1740,Z1740⟩,⟨(R u116 Z2590 116),Z5926,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3632,(R (R Z6844 u28 28) u108 108),Z3632,Z3632⟩⟩,⟨⟨Z1047,(R (R Z4931 u14 14) u78 78),Z1047,Z1047⟩,⟨Z1925,(R Z5398 u90 90),Z1925,Z1925⟩,⟨(R u120 Z2858 120),Z6240,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3817,(R Z7078 u108 108),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4167 u84 84),(R (R Z7557 u104 104) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5052 u14 14) u78 78) u117 117),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u107 (R u75 Z2230 75) 107),Z5655,(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,⟨(R Z3232 u64 64),Z6464,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4651,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5188 u84 84) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2432 107),Z5768,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3489,(R Z6680 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4845 u76 76) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1762,(R Z5308 u117 117),Z1762,Z1762⟩,⟨Z2658,Z5994,Z2658,Z2658⟩,⟨Z3677,Z6886,Z3677,Z3677⟩⟩,⟨⟨(R Z1097 u30 30),(R (R (R Z4951 u14 14) u78 78) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1968,Z5520,Z1968,Z1968⟩,⟨(R u57 Z2942 57),Z6296,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3863,(R Z7114 u108 108),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z4264 u90 90),(R Z7633 u28 28),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u91 (R u75 Z1384 75) 91),(R (R Z5078 u84 84) u90 90),(R u91 (R u75 Z1384 75) 91),(R u91 (R u75 Z1384 75) 91)⟩,⟨Z2299,Z5685,Z2299,Z2299⟩,⟨(R u126 Z3303 126),Z6522,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z456,(R (R (R Z4740 u14 14) u76 76) u78 78),Z456,Z456⟩,⟨Z1654,Z5224,Z1654,Z1654⟩,⟨(R Z2475 u64 64),Z5818,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3525,Z6741,Z3525,Z3525⟩⟩,⟨⟨Z882,(R Z4887 u76 76),Z882,Z882⟩,⟨Z1819,(R Z5346 u90 90),Z1819,Z1819⟩,⟨Z2735,Z6044,Z2735,Z2735⟩,⟨Z3729,Z6920,Z3729,Z3729⟩⟩,⟨⟨Z1125,(R (R Z4984 u14 14) u78 78),Z1125,Z1125⟩,⟨(R u7 Z1995 7),Z5541,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),Z6338,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z3886,Z7314,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4075 u14 14) u78 78),(R (R Z7449 u28 28) u108 108),(R u1 Z18 1)⟩,⟨(R u71 Z1169 71),(R (R (R Z5008 u14 14) u78 78) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2102 57),Z5586,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6388 u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z295 u78 78),Z4464,(R (R Z7744 u28 28) u108 108),(R Z295 u78 78)⟩,⟨Z1496,(R Z5131 u84 84),Z1496,Z1496⟩,⟨Z2348,Z5715,Z2348,Z2348⟩,⟨Z3359,(R Z6586 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z625,(R Z4774 u76 76),Z625,Z625⟩,⟨Z1706,Z5262,Z1706,Z1706⟩,⟨(R u121 Z2547 121),Z5852,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3593,Z6823,Z3593,Z3593⟩⟩,⟨⟨Z971,(R (R (R Z4916 u14 14) u78 78) u84 84),Z971,Z971⟩,⟨Z1895,(R Z5376 u90 90),Z1895,Z1895⟩,⟨(R u126 Z2818 126),Z6120,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3782,Z6986,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4104 u14 14) u78 78),(R Z7524 u28 28),(R u1 Z44 1)⟩,⟨(R u120 Z1212 120),(R (R Z5036 u14 14) u78 78),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2160,Z5625,Z2160,Z2160⟩,⟨(R u126 Z3203 126),(R Z6430 u104 104),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4548,(R Z7803 u104 104),(R u71 Z322 71)⟩,⟨(R u91 Z1580 91),(R Z5167 u84 84),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2403,Z5742,Z2403,Z2403⟩,⟨Z3437,(R Z6636 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R Z782 u14 14),(R Z4815 u76 76),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1749,Z5291,Z1749,Z1749⟩,⟨Z2613,Z5968,Z2613,Z2613⟩,⟨Z3641,(R Z6851 u104 104),Z3641,Z3641⟩⟩,⟨⟨Z1054,(R (R Z4936 u14 14) u78 78),Z1054,Z1054⟩,⟨Z1929,(R Z5403 u90 90),Z1929,Z1929⟩,⟨Z2869,Z6252,Z2869,Z2869⟩,⟨Z3824,(R Z7085 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z155,(R (R Z4176 u84 84) u117 117),Z7581,Z155⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5059 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2254,Z5661,Z2254,Z2254⟩,⟨Z3257,(R Z6476 u104 104),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z361 71),Z4691,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1635,(R Z5196 u90 90),Z1635,Z1635⟩,⟨(R u107 Z2439 107),Z5773,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3501,(R Z6692 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z847 65),(R Z4853 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1768,(R Z5332 u90 90),Z1768,Z1768⟩,⟨(R u116 Z2695 116),Z6002,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3692,Z6890,Z3692,Z3692⟩⟩,⟨⟨Z1103,(R (R Z4969 u14 14) u78 78),Z1103,Z1103⟩,⟨(R Z1973 u104 104),Z5525,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2946 57),Z6304,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3873,(R (R Z7133 u28 28) u108 108),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4308 u90 90),Z7661,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1447,(R (R Z5083 u84 84) u90 90),Z1447,Z1447⟩,⟨Z2310,Z5691,Z2310,Z2310⟩,⟨Z3318,(R Z6538 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z488 u73 73) u76 76) u78 78),(R (R (R Z4745 u14 14) u76 76) u78 78),(R (R (R Z488 u73 73) u76 76) u78 78),(R (R (R Z488 u73 73) u76 76) u78 78)⟩,⟨Z1658,Z5236,Z1658,Z1658⟩,⟨(R Z2480 u64 64),Z5823,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3531,(R Z6783 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z897,(R (R Z4894 u76 76) u117 117),Z897,Z897⟩,⟨Z1825,(R Z5352 u90 90),Z1825,Z1825⟩,⟨Z2743,Z6056,Z2743,Z2743⟩,⟨Z3738,(R Z6936 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z1129,(R (R Z4989 u14 14) u78 78),Z1129,Z1129⟩,⟨(R u71 Z2018 71),Z5549,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6352,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z4004 u76 76),Z7332,(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4081 u14 14) u78 78),(R Z7475 u108 108),(R u65 Z29 65)⟩,⟨(R u71 Z1175 71),(R (R Z5014 u14 14) u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5596,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6400,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4488,(R (R Z7754 u28 28) u104 104),(R u7 Z302 7)⟩,⟨(R u126 Z1530 126),(R Z5140 u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2360 62),Z5727,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3376,Z6602,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z707 7),(R Z4779 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1718,Z5269,Z1718,Z1718⟩,⟨Z2579,(R Z5859 u117 117),Z2579,Z2579⟩,⟨Z3610,Z6831,Z3610,Z3610⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R (R Z4921 u14 14) u78 78) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1902,(R Z5381 u90 90),Z1902,Z1902⟩,⟨Z2840,(R Z6130 u28 28),Z2840,Z2840⟩,⟨Z3787,(R Z6995 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4115 u14 14) u78 78),(R Z7528 u28 28),(R u65 Z65 65)⟩,⟨(R u120 Z1224 120),(R (R Z5041 u14 14) u78 78),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2180,Z5633,Z2180,Z2180⟩,⟨(R u126 Z3207 126),Z6438,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),Z4587,(R (R Z7823 u104 104) u108 108),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u91 Z1586 91),(R Z5172 u84 84),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2417,(R Z5748 u117 117),Z2417,Z2417⟩,⟨Z3445,Z6652,Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u79 79),(R Z4827 u76 76),(R (R (R Z806 u76 76) u78 78) u79 79),(R (R (R Z806 u76 76) u78 78) u79 79)⟩,⟨Z1753,Z5296,Z1753,Z1753⟩,⟨(R Z2635 u52 52),Z5976,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3647,(R Z6859 u108 108),Z3647,Z3647⟩⟩,⟨⟨(R Z1074 u117 117),(R (R (R Z4941 u14 14) u78 78) u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1937,(R Z5411 u90 90),Z1937,Z1937⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6268,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3835,Z7089,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z162,Z4212,(R Z7590 u28 28),Z162⟩,⟨(R u91 Z1369 91),(R Z5065 u84 84),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2258,Z5666,Z2258,Z2258⟩,⟨Z3261,(R Z6494 u28 28),Z3261,Z3261⟩⟩,⟨⟨(R u71 Z366 71),(R Z4719 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1641,(R Z5201 u90 90),Z1641,Z1641⟩,⟨Z2454,Z5778,Z2454,Z2454⟩,⟨Z3509,Z6717,Z3509,Z3509⟩⟩,⟨⟨(R u65 Z854 65),(R Z4863 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1790 u43 43),(R (R Z5336 u90 90) u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6012 u104 104),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3708,Z6894,Z3708,Z3708⟩⟩,⟨⟨Z1113,(R (R Z4974 u14 14) u78 78),Z1113,Z1113⟩,⟨Z1977,Z5530,Z1977,Z1977⟩,⟨(R u121 Z2951 121),(R Z6312 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3877,(R Z7147 u104 104),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4392,(R Z7691 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1464,(R Z5104 u84 84),Z1464,Z1464⟩,⟨Z2320,Z5696,Z2320,Z2320⟩,⟨Z3325,(R (R Z6550 u28 28) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z557,(R (R (R Z4750 u14 14) u76 76) u78 78),Z557,Z557⟩,⟨(R u1 Z1672 1),(R Z5243 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2503 u108 108),(R Z5828 u117 117),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3546,(R Z6789 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4900 u76 76) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1833,(R Z5357 u90 90),Z1833,Z1833⟩,⟨(R u62 Z2777 62),Z6070,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3753,(R Z6949 u28 28),Z3753,Z3753⟩⟩,⟨⟨(R u7 Z1139 7),(R (R Z4994 u14 14) u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),Z5561,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6360,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R (R Z4049 u14 14) u78 78) u84 84),Z7337,(R (R (R Z4049 u14 14) u78 78) u84 84),(R (R (R Z4049 u14 14) u78 78) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4059 u14 14) u78 78) u90 90),(R Z7401 u28 28),(R u1 Z7 1)⟩,⟨(R u7 Z1148 7),(R (R Z5000 u14 14) u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2052,Z5571,Z2052,Z2052⟩,⟨(R (R Z3092 u52 52) u64 64),Z6370,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z270,(R Z4407 u117 117),(R Z7707 u104 104),Z270⟩,⟨Z1476,(R Z5121 u84 84),Z1476,Z1476⟩,⟨Z2334,(R Z5704 u117 117),Z2334,Z2334⟩,⟨Z3333,(R Z6560 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4760 u76 76) u84 84),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u65 Z1694 65),Z5252,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),Z5838,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,(R Z6801 u104 104),Z3564,Z3564⟩⟩,⟨⟨(R Z938 u27 27),(R (R (R Z4908 u14 14) u78 78) u84 84),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u116 Z1860 116),(R Z5366 u90 90),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u62 Z2792 62),(R Z6088 u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3760,(R Z6955 u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4092 u14 14) u78 78),(R Z7508 u108 108),(R u1 Z36 1)⟩,⟨Z1199,(R (R Z5020 u14 14) u78 78),Z1199,Z1199⟩,⟨Z2141,Z5606,Z2141,Z2141⟩,⟨(R u126 Z3195 126),(R Z6412 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z310 7),Z4524,(R Z7771 u104 104),(R u7 Z310 7)⟩,⟨Z1557,(R Z5151 u84 84),Z1557,Z1557⟩,⟨(R u126 Z2380 126),Z5733,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3385,(R Z6612 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4791 u76 76) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1734,Z5275,Z1734,Z1734⟩,⟨Z2585,Z5910,Z2585,Z2585⟩,⟨Z3616,(R Z6841 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z1038,(R (R Z4927 u14 14) u78 78),Z1038,Z1038⟩,⟨(R Z1922 u117 117),(R Z5395 u90 90),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2850 u56 56),Z6158,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3806,Z7054,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4124 u84 84),(R Z7547 u104 104),(R u65 Z70 65)⟩,⟨(R u57 Z1244 57),(R (R (R Z5047 u14 14) u78 78) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2188 u108 108),Z5646,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3228,(R Z6456 u28 28),Z3228,Z3228⟩⟩,⟨⟨(R u7 Z338 7),(R Z4636 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1603 u79 79),(R Z5182 u84 84),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R u107 Z2428 107),Z5763,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3471,Z6672,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z817 1),(R Z4839 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1759,Z5302,Z1759,Z1759⟩,⟨(R u116 Z2645 116),Z5988,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3668,(R Z6878 u108 108),Z3668,Z3668⟩⟩,⟨⟨Z1080,(R (R (R Z4947 u14 14) u78 78) u90 90),Z1080,Z1080⟩,⟨Z1955,Z5514,Z1955,Z1955⟩,⟨(R u57 Z2939 57),Z6292,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3860,Z7096,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z4239 u117 117),(R Z7596 u28 28),(R (R Z189 u67 67) u76 76)⟩,⟨(R u91 Z1378 91),(R Z5071 u84 84),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2264 u43 43),Z5680,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u126 Z3294 126),(R Z6514 u104 104),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4737 u14 14) u76 76) u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1649,(R Z5207 u90 90),Z1649,Z1649⟩,⟨Z2463,(R Z5785 u117 117),Z2463,Z2463⟩,⟨Z3521,Z6737,Z3521,Z3521⟩⟩,⟨⟨Z875,(R Z4883 u76 76),Z875,Z875⟩,⟨(R u107 Z1808 107),(R Z5342 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2722,Z6030,Z2722,Z2722⟩,⟨Z3725,Z6900,Z3725,Z3725⟩⟩,⟨⟨Z1121,(R (R Z4980 u14 14) u78 78),Z1121,Z1121⟩,⟨(R u7 Z1990 7),Z5537,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2960 121),(R Z6334 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z3882,(R Z7297 u28 28),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4068 u14 14) u78 78),(R Z7445 u28 28),(R u1 Z15 1)⟩,⟨(R u71 Z1163 71),(R (R Z5005 u14 14) u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2056 u56 56),Z5580,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z6382 u104 104),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨Z289,Z4424,(R Z7741 u28 28),Z289⟩,⟨Z1487,(R Z5126 u84 84),Z1487,Z1487⟩,⟨Z2345,Z5711,Z2345,Z2345⟩,⟨Z3352,Z6576,Z3352,Z3352⟩⟩,⟨⟨(R Z620 u14 14),(R Z4770 u76 76),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u65 Z1701 65),Z5258,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2535 121),Z5845,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3570,(R Z6814 u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u91 Z958 91),(R (R (R Z4913 u14 14) u78 78) u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1888,(R Z5371 u90 90),Z1888,Z1888⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6112,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3776,Z6965,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4099 u14 14) u78 78),(R Z7517 u104 104),(R u1 Z40 1)⟩,⟨(R Z1207 u56 56),(R (R (R Z5032 u14 14) u78 78) u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2154,Z5611,Z2154,Z2154⟩,⟨(R u126 Z3200 126),Z6420,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4539 u117 117),(R (R Z7787 u104 104) u108 108),(R u7 Z317 7)⟩,⟨(R Z1574 u27 27),(R Z5156 u84 84),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u126 Z2391 126),Z5738,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3413,Z6628,Z3413,Z3413⟩⟩,⟨⟨Z778,(R (R (R Z4795 u76 76) u90 90) u117 117),Z778,Z778⟩,⟨Z1743,Z5287,Z1743,Z1743⟩,⟨Z2596,Z5956,Z2596,Z2596⟩,⟨Z3633,(R Z6847 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z1049,(R (R Z4932 u14 14) u78 78),Z1049,Z1049⟩,⟨Z1926,(R (R Z5399 u90 90) u117 117),Z1926,Z1926⟩,⟨(R u120 Z2859 120),Z6244,(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3820,Z7082,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4168 u84 84),(R Z7568 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1279 121),(R (R (R Z5053 u14 14) u78 78) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 (R u75 Z2233 75) 107),Z5657,(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨(R Z3233 u64 64),Z6468,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4659 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5189 u84 84) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2433 107),Z5769,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3491,(R Z6686 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z840 65),(R Z4847 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1763,(R Z5309 u117 117),Z1763,Z1763⟩,⟨(R Z2665 u123 123),Z5996,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3689,Z6887,Z3689,Z3689⟩⟩,⟨⟨(R Z1098 u30 30),(R (R Z4966 u14 14) u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1969,Z5521,Z1969,Z1969⟩,⟨(R u57 Z2943 57),Z6298,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3864,(R Z7124 u108 108),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z194,(R Z4291 u90 90),Z7637,Z194⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z5080 u84 84) u90 90),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2304,Z5686,Z2304,Z2304⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6524,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z460,(R (R (R Z4741 u14 14) u76 76) u78 78),Z460,Z460⟩,⟨Z1655,Z5227,Z1655,Z1655⟩,⟨(R Z2477 u64 64),(R Z5819 u117 117),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3527,(R Z6743 u104 104),Z3527,Z3527⟩⟩,⟨⟨Z884,(R Z4888 u76 76),Z884,Z884⟩,⟨Z1820,(R Z5347 u90 90),Z1820,Z1820⟩,⟨Z2738,Z6046,Z2738,Z2738⟩,⟨Z3733,Z6925,Z3733,Z3733⟩⟩,⟨⟨Z1126,(R (R Z4985 u14 14) u78 78),Z1126,Z1126⟩,⟨(R u7 Z1996 7),Z5544,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u121 Z2964 121) u123 123),Z6340,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩,⟨(R (R (R Z3975 u14 14) u76 76) u78 78),Z7320,(R (R (R Z3975 u14 14) u76 76) u78 78),(R (R (R Z3975 u14 14) u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4076 u14 14) u78 78),Z7461,(R u65 Z20 65)⟩,⟨(R u71 Z1171 71),(R (R Z5010 u14 14) u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5588,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6390,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z296,Z4472,(R Z7748 u28 28),Z296⟩,⟨Z1497,(R Z5136 u84 84),Z1497,Z1497⟩,⟨(R u62 Z2351 62),Z5716,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3372,(R Z6588 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z646 u73 73) u78 78) u79 79),(R Z4776 u76 76),(R (R (R Z646 u73 73) u78 78) u79 79),(R (R (R Z646 u73 73) u78 78) u79 79)⟩,⟨Z1712,(R Z5264 u117 117),Z1712,Z1712⟩,⟨(R u121 Z2548 121),Z5855,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3594,(R Z6824 u104 104),Z3594,Z3594⟩⟩,⟨⟨Z973,(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117),Z973,Z973⟩,⟨Z1897,(R Z5377 u90 90),Z1897,Z1897⟩,⟨Z2825,Z6122,Z2825,Z2825⟩,⟨Z3783,(R Z6988 u108 108),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4105 u14 14) u78 78) u117 117),(R Z7525 u28 28),(R u65 Z62 65)⟩,⟨(R u120 Z1217 120),(R (R Z5037 u14 14) u78 78),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2161,Z5626,Z2161,Z2161⟩,⟨(R u126 Z3204 126),(R Z6432 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4567,(R (R Z7808 u104 104) u108 108),(R u71 Z325 71)⟩,⟨Z1581,(R (R Z5168 u84 84) u117 117),Z1581,Z1581⟩,⟨Z2404,(R Z5743 u117 117),Z2404,Z2404⟩,⟨Z3439,(R Z6638 u108 108),Z3439,Z3439⟩⟩,⟨⟨Z783,(R Z4821 u76 76),Z783,Z783⟩,⟨Z1750,Z5292,Z1750,Z1750⟩,⟨Z2632,Z5970,Z2632,Z2632⟩,⟨Z3642,(R Z6852 u108 108),Z3642,Z3642⟩⟩,⟨⟨Z1070,(R (R (R Z4938 u14 14) u78 78) u90 90),Z1070,Z1070⟩,⟨Z1930,(R Z5406 u90 90),Z1930,Z1930⟩,⟨(R Z2877 u117 117),(R Z6256 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3825,Z7086,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z158,(R Z4184 u84 84),(R Z7584 u108 108),Z158⟩,⟨(R Z1312 u28 28),(R Z5060 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2255,Z5662,Z2255,Z2255⟩,⟨(R Z3258 u123 123),(R Z6480 u108 108),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u71 Z362 71),Z4704,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1637,(R Z5197 u90 90),Z1637,Z1637⟩,⟨Z2441,Z5774,Z2441,Z2441⟩,⟨Z3503,(R Z6700 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z849 65),(R Z4857 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1787 u43 43),(R Z5333 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6004,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3694,(R Z6891 u28 28),Z3694,Z3694⟩⟩,⟨⟨Z1104,(R (R Z4971 u14 14) u78 78),Z1104,Z1104⟩,⟨(R Z1974 u104 104),Z5526,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2947 57),Z6308,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3874,(R Z7141 u108 108),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4311 u90 90),(R Z7662 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1458,(R (R Z5086 u84 84) u90 90),Z1458,Z1458⟩,⟨Z2316,Z5692,Z2316,Z2316⟩,⟨Z3319,(R Z6542 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R (R (R Z489 u73 73) u76 76) u78 78) u90 90),(R (R (R Z4746 u14 14) u76 76) u78 78),(R (R (R (R Z489 u73 73) u76 76) u78 78) u90 90),(R (R (R (R Z489 u73 73) u76 76) u78 78) u90 90)⟩,⟨Z1659,Z5237,Z1659,Z1659⟩,⟨Z2484,(R Z5824 u117 117),Z2484,Z2484⟩,⟨Z3533,Z6785,Z3533,Z3533⟩⟩,⟨⟨Z909,(R Z4896 u76 76),Z909,Z909⟩,⟨Z1827,(R Z5353 u90 90),Z1827,Z1827⟩,⟨Z2744,Z6060,Z2744,Z2744⟩,⟨Z3739,Z6946,Z3739,Z3739⟩⟩,⟨⟨(R u7 Z1132 7),(R (R Z4990 u14 14) u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),Z5550,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6354,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R Z4024 u76 76),(R Z7333 u28 28),(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4083 u14 14) u78 78),(R Z7491 u28 28),(R u65 Z30 65)⟩,⟨Z1182,(R (R Z5015 u14 14) u78 78),Z1182,Z1182⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5597,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6404,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4500 u117 117),(R (R (R Z7759 u28 28) u104 104) u108 108),(R u7 Z304 7)⟩,⟨(R u126 Z1535 126),(R Z5142 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2362 62),(R Z5728 u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3378,Z6604,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z713 7),(R Z4782 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1723,Z5270,Z1723,Z1723⟩,⟨(R Z2581 u52 52),Z5862,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3611,Z6832,Z3611,Z3611⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R (R Z4923 u14 14) u78 78),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z1918 u117 117),(R Z5390 u90 90),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2842,(R Z6150 u104 104),Z2842,Z2842⟩,⟨Z3789,(R (R Z6996 u28 28) u104 104),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4116 u14 14) u78 78),(R Z7530 u28 28),(R u65 Z66 65)⟩,⟨(R u120 Z1228 120),(R (R Z5042 u14 14) u78 78),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2183 u108 108),Z5636,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3208 126),Z6440,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z334,Z4624,Z334,Z334⟩,⟨Z1588,(R Z5173 u84 84),Z1588,Z1588⟩,⟨(R Z2423 u43 43),(R Z5749 u117 117),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3446,(R Z6654 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u79 79),(R Z4828 u76 76),(R (R (R Z807 u76 76) u78 78) u79 79),(R (R (R Z807 u76 76) u78 78) u79 79)⟩,⟨Z1755,Z5297,Z1755,Z1755⟩,⟨(R Z2638 u52 52),Z5978,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3649,(R Z6864 u104 104),Z3649,Z3649⟩⟩,⟨⟨(R Z1075 u117 117),(R (R (R Z4942 u14 14) u78 78) u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1940,(R (R Z5413 u90 90) u117 117),Z1940,Z1940⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6272,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨Z3837,(R Z7090 u104 104),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z163,Z4215,(R Z7591 u28 28),Z163⟩,⟨(R u91 (R u75 Z1370 75) 91),(R Z5066 u84 84),(R u91 (R u75 Z1370 75) 91),(R u91 (R u75 Z1370 75) 91)⟩,⟨Z2259,Z5667,Z2259,Z2259⟩,⟨(R Z3263 u123 123),(R Z6496 u28 28),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u71 Z368 71),Z4732,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1642,(R Z5202 u90 90),Z1642,Z1642⟩,⟨Z2455,(R Z5779 u117 117),Z2455,Z2455⟩,⟨Z3512,Z6719,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4864 u76 76) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1791 u43 43),(R Z5338 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6014 u108 108),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3710,Z6895,Z3710,Z3710⟩⟩,⟨⟨Z1114,(R (R (R Z4975 u14 14) u78 78) u117 117),Z1114,Z1114⟩,⟨(R u7 Z1981 7),Z5531,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2952 121),Z6316,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3878,(R Z7148 u108 108),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4393,(R (R Z7693 u28 28) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1469 u30 30),(R Z5107 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2323,Z5697,Z2323,Z2323⟩,⟨Z3326,(R (R Z6552 u28 28) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z559,(R (R Z4751 u76 76) u84 84),Z559,Z559⟩,⟨(R u1 Z1677 1),Z5245,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2504 u104 104),Z5830,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3547,Z6794,Z3547,Z3547⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4903 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1836,(R Z5358 u90 90),Z1836,Z1836⟩,⟨(R u62 Z2780 62),Z6076,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3754,Z6950,Z3754,Z3754⟩⟩,⟨⟨(R u7 Z1141 7),(R (R Z4995 u14 14) u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2024 u104 104),(R Z5562 u117 117),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3019 57),(R Z6362 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R (R Z4051 u14 14) u78 78) u84 84),(R Z7338 u104 104),(R (R (R Z4051 u14 14) u78 78) u84 84),(R (R (R Z4051 u14 14) u78 78) u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39256 ok39256)
