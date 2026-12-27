import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s32040 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375445) (lf 90117) (lf 90117)) (node (lf 123708011454609) (lf 9150422815860589019164) (lf 123708011454609) (lf 123708011454609)) (node (lf 119310502125705) (lf 8265096220299510841420) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129454243881) (lf 747678908983590932) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1269899) (lf 196619) (lf 1269899) (lf 1269899)) (node (lf 11068532865974057410572) (lf 12885426216) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 6107603027) (lf 91267720052774) (lf 6107603027) (lf 6107603027)) (node (lf 7584194665) (lf 8781415875692177211418) (lf 7584194665) (lf 7584194665))) (node (node (lf 10134659219) (lf 1035937874786959432) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 8855355984270085161004) (lf 12550824099) (lf 12550824099)) (node (lf 16711885001) (lf 720650711733633032) (lf 16711885001) (lf 16711885001)) (node (lf 17248952545) (lf 855785096081817648) (lf 17248952545) (lf 17248952545))) (node (node (lf 1286173) (lf 954865381221548056) (lf 1286173) (lf 1286173)) (node (lf 106115288670369) (lf 126456320278586) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510321753) (lf 675616916899020812) (lf 6510321753) (lf 6510321753)) (lf 3211559))) (node (node (node (lf 1138823) (lf 3162463) (lf 1138823) (lf 1138823)) (node (lf 12013887651) (lf 8486421093999130017820) (lf 12013887651) (lf 12013887651)) (node (lf 14698504387) (lf 126457528238156) (lf 14698504387) (lf 14698504387)) (node (lf 16040960171) (lf 8191048005539336503318) (lf 16040960171) (lf 16040960171))) (node (node (lf 7526974222789667537028) (lf 125353654517800) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 1117009263874179112) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726248130400632852) (lf 5534653800828964536328) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 811091) (lf 7010555469509138186272) (lf 811091) (lf 811091))) (node (node (lf 10182981044251920580612) (lf 1035953267949748324) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 94905178124558541550665754) (lf 126455380754476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245001371) (lf 7010555456314998652936) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211529) (lf 111063023042628) (lf 3211529) (lf 3211529))) (node (node (lf 121506572230797) (lf 1008918473160097816) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235342531) (lf 112163071557696) (lf 15235342531) (lf 15235342531)) (node (lf 6913040483) (lf 828753600296828940) (lf 6913040483) (lf 6913040483)) (lf 3522861))) (node (node (node (lf 9463472261) (lf 3211631) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952419553286) (lf 8855446047466539712540) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1062970472097464460) (lf 136353669906516) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584194605) (lf 101165136642070) (lf 7584194605) (lf 7584194605))) (node (node (lf 1302667) (lf 11543085063) (lf 1302667) (lf 1302667)) (node (lf 26941189365801) (lf 16107044904) (lf 26941189365801) (lf 26941189365801)) (node (lf 14564253847) (lf 7010429355525432049672) (lf 14564253847) (lf 14564253847)) (node (lf 7986798647) (lf 7010528451209908797478) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256632915856606773254) (lf 85765531074584) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362575901) (lf 13422362678) (lf 4362575901) (lf 4362575901)) (node (lf 6241820701) (lf 855758702970912776) (lf 6241820701) (lf 6241820701)) (node (lf 3326223) (lf 8191264204709729747014) (lf 3326223) (lf 3326223))) (node (node (lf 4228112411) (lf 1080989262411497496) (lf 4228112411) (lf 4228112411)) (node (lf 98531217785703672605851654) (lf 126456722931776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13134604255219359170628) (lf 7453340366678639755276) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3277119))) (node (node (node (lf 40134926082057) (lf 3539321) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994466657705893576714) (lf 1116987273641295912) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14966972615) (lf 131956697071716) (lf 14966972615) (lf 14966972615)) (node (lf 1648379043718676526) (lf 7969714100451206758426) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 3288473609) (lf 981886982677020730) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607919) (lf 8265006130714777223212) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332287332377) (lf 8191029983444245594120) (lf 53332287332377) (lf 53332287332377)) (node (lf 1007707) (lf 1071957877524906022) (lf 1007707) (lf 1007707))) (node (node (lf 50031738740763) (lf 131948911853592) (lf 50031738740763) (lf 50031738740763)) (node (lf 105565935583390) (lf 16643981366) (lf 105565935583390) (lf 105565935583390)) (node (lf 1576312652513886286) (lf 6272559594774731063308) (lf 1576312652513886286) (lf 1576312652513886286)) (lf 3195163)) (node (node (lf 53328528793625) (lf 7379472334386467536924) (lf 53328528793625) (lf 53328528793625)) (node (lf 57729259987013) (lf 116561655005256) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805726941383) (lf 6125012668180596998164) (lf 135805726941383) (lf 135805726941383)) (lf 3227975)))) (node (node (node (node (lf 155655) (lf 3490133) (lf 155655) (lf 155655)) (node (lf 8265006124671624773776) (lf 8265006121918684200988) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 118760746303624) (lf 9150539935839179931724) (lf 118760746303624) (lf 118760746303624)) (node (lf 66528037642341) (lf 7969786154746709934100) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 42334217805837) (lf 900805696709787676) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611234445) (lf 1035937872303685672) (lf 11611234445) (lf 11611234445)) (node (lf 14295916739) (lf 855780694075883568) (lf 14295916739) (lf 14295916739)) (node (lf 141303419363505) (lf 7969849208440028119066) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10403111059) (lf 981896878281670732) (lf 10403111059) (lf 10403111059)) (node (lf 1466517) (lf 8412670155297269645356) (lf 1466517) (lf 1466517)) (node (lf 136904298930377) (lf 6272640657369000624136) (lf 136904298930377) (lf 136904298930377)) (node (lf 3187075) (lf 8191210149419573297200) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 954868679756480536) (lf 15944730714125) (lf 15944730714125)) (node (lf 869299194036617376) (lf 7822320312737077985344) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123710025212065) (lf 7010456379322219577356) (lf 123710025212065) (lf 123710025212065)) (lf 3326247))) (node (node (node (lf 1597579) (lf 3408225) (lf 1597579) (lf 1597579)) (node (lf 1417349) (lf 8043735265026314502172) (lf 1417349) (lf 1417349)) (node (lf 5167996941) (lf 8265123246295321624660) (lf 5167996941) (lf 5167996941)) (node (lf 16040878283) (lf 828750302432985110) (lf 16040878283) (lf 16040878283))) (node (node (lf 139275) (lf 131950724382760) (lf 139275) (lf 139275)) (node (lf 7449600047) (lf 1035951066443415592) (lf 7449600047) (lf 7449600047)) (node (lf 120960776315090) (lf 6272523563778688778248) (lf 120960776315090) (lf 120960776315090)) (node (lf 2023651) (lf 972878685319921696) (lf 2023651) (lf 2023651))) (node (node (lf 14295408787) (lf 15301640203) (lf 14295408787) (lf 14295408787)) (node (lf 105015911276699) (lf 864793387331960886) (lf 105015911276699) (lf 105015911276699)) (node (lf 999920078253801626) (lf 792708308187611144) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326217) (lf 118759604682840) (lf 3326217) (lf 3326217))) (node (node (lf 121506572181645) (lf 13690830872) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042021443) (lf 9150539929242110165056) (lf 55531042021443) (lf 55531042021443)) (node (lf 1876195) (lf 7010528436916257636364) (lf 1876195) (lf 1876195)) (lf 3309873))) (node (node (node (lf 1155205) (lf 3441009) (lf 1155205) (lf 1155205)) (node (lf 126455045701766) (lf 9150620974244193681436) (lf 126455045701766) (lf 126455045701766)) (node (lf 647239) (lf 131956025983066) (lf 647239) (lf 647239)) (node (lf 1974509) (lf 7969849206241004863510) (lf 1974509) (lf 1974509))) (node (node (lf 1433735) (lf 109960491499574) (lf 1433735) (lf 1433735)) (node (lf 62125695672361) (lf 918828887084285996) (lf 62125695672361) (lf 62125695672361)) (node (lf 14966907031) (lf 8191020976244990836744) (lf 14966907031) (lf 14966907031)) (node (lf 2039929) (lf 7010555472807673069606) (lf 2039929) (lf 2039929))) (node (node (lf 48929945346069) (lf 954848888546885656) (lf 48929945346069) (lf 48929945346069)) (node (lf 35738356244527) (lf 1117004865827602486) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832853197) (lf 999873890375729160) (lf 14832853197) (lf 14832853197)) (node (lf 3277077) (lf 8781650087062056714310) (lf 3277077) (lf 3277077))) (node (node (lf 6375858207) (lf 16107044888) (lf 6375858207) (lf 6375858207)) (node (lf 13490512067) (lf 7822338331533634011208) (lf 13490512067) (lf 13490512067)) (node (lf 1892455) (lf 76972793823244) (lf 1892455) (lf 1892455)) (lf 3408193))) (node (node (node (lf 79791760605869320014209030) (lf 3391869) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 102815948431523) (lf 864793387331960872) (lf 102815948431523) (lf 102815948431523)) (node (lf 7584096335) (lf 136354877866086) (lf 7584096335) (lf 7584096335)) (node (lf 1648378493358686254) (lf 828753601236353050) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 401425) (lf 12483387450) (lf 401425) (lf 401425)) (node (lf 132504104607889) (lf 105564659515436) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769417) (lf 6272586614173472079880) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007677) (lf 7969849215037097885734) (lf 1007677) (lf 1007677))) (node (node (lf 85232590957989897410068490) (lf 900814488306286616) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581121) (lf 9150449853951027707962) (lf 1581121) (lf 1581121)) (node (lf 15101321435) (lf 666609715228344332) (lf 15101321435) (lf 15101321435)) (lf 3326235)) (node (node (lf 35736342700049) (lf 8412490002516081475612) (lf 35736342700049) (lf 35736342700049)) (node (lf 4899528713) (lf 9150593976835685220424) (lf 4899528713) (lf 4899528713)) (node (lf 1108016365720846534) (lf 7969687075554907602964) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3490121)))) (node (node (node (node (lf 286739) (lf 3227993) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 105563585773596) (lf 2886000675) (lf 2886000675)) (node (lf 12175202411205714526218) (lf 8855419052257054507084) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 66527500738601) (lf 7969849205141493235732) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 95118293082253) (lf 10469212167) (lf 95118293082253) (lf 95118293082253)) (node (lf 15906218125) (lf 954875276826345512) (lf 15906218125) (lf 15906218125)) (node (lf 1728659) (lf 96765278486576) (lf 1728659) (lf 1728659)) (node (lf 1153054011731837104) (lf 7969903251635556663322) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14161240211) (lf 1026937272601968724) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 116559775957036) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584825608357357961290) (lf 7305658325498614562824) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3318163) (lf 891809490222497840) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663781805736280076) (lf 918844280247222296) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027619828400288) (lf 9150485886046581620800) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 141302345441441) (lf 6125039685380314759180) (lf 141302345441441) (lf 141302345441441)) (lf 3522857))) (node (node (node (lf 7158066364012550996100) (lf 3375461) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 8855392004271011168284) (lf 1368103) (lf 1368103)) (node (lf 5167947789) (lf 8855446078252865290324) (lf 5167947789) (lf 5167947789)) (node (lf 130857723248842) (lf 720658410730946582) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 385055) (lf 1138728) (lf 385055) (lf 385055)) (node (lf 16040468655) (lf 1035953265466703912) (lf 16040468655) (lf 16040468655)) (node (lf 120960776315028) (lf 7453115184498247565320) (lf 120960776315028) (lf 120960776315028)) (node (lf 1859763) (lf 8191210140623480274976) (lf 1859763) (lf 1859763))) (node (node (lf 14295408773) (lf 15436177510) (lf 14295408773) (lf 14295408773)) (node (lf 104466155454618) (lf 918839882200645686) (lf 104466155454618) (lf 104466155454618)) (node (lf 6510321755) (lf 972878683709308936) (lf 6510321755) (lf 6510321755)) (node (lf 3260685) (lf 7969885257028256448574) (lf 3260685) (lf 3260685))) (node (node (lf 990878240020267148) (lf 1080980466318344216) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 46734143692805) (lf 8486511185782886891584) (lf 46734143692805) (lf 46734143692805)) (node (lf 15504007363) (lf 7010555458514021908492) (lf 15504007363) (lf 15504007363)) (lf 3522871))) (node (node (node (lf 319495) (lf 3391859) (lf 319495) (lf 319495)) (node (lf 57727649128487) (lf 837764092583575592) (lf 57727649128487) (lf 57727649128487)) (node (lf 6375989323) (lf 9150621011627589025888) (lf 6375989323) (lf 6375989323)) (node (lf 16175177957) (lf 82470351962134) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695919) (lf 126453166161974) (lf 1695919) (lf 1695919)) (node (lf 62125695639569) (lf 7527109346167288709164) (lf 62125695639569) (lf 62125695639569)) (node (lf 999917878626533526) (lf 6124994647185017716744) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1693419988130267224) (lf 8781442903887011250214) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 18143619751945) (lf 10469212184) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638576148527) (lf 14227767350) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101304989) (lf 8191264170624869285896) (lf 15101304989) (lf 15101304989)) (node (lf 3227927) (lf 1071978764487688286) (lf 3227927) (lf 3227927))) (node (node (lf 14966595743) (lf 954848888546983964) (lf 14966595743) (lf 14966595743)) (node (lf 15503794375) (lf 8486421118188385828936) (lf 15503794375) (lf 15503794375)) (node (lf 65428391780423) (lf 5682272796012252938260) (lf 65428391780423) (lf 65428391780423)) (lf 3522881))) (node (node (node (lf 900799099506311300) (lf 3506557) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 6862972516324592599178) (lf 1116994970222805032) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7584096329) (lf 747674512212148236) (lf 7584096329) (lf 7584096329)) (node (lf 132507192058063) (lf 8191102050933888303130) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10805715081) (lf 12885426187) (lf 10805715081) (lf 10805715081)) (node (lf 8855301943827497320592) (lf 8412616112101741101100) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12691792317210304249880) (lf 7453178234893030866952) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 14020074998952721350716) (lf 91266444984358) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 120409073885339) (lf 1026915279751708696) (lf 120409073885339) (lf 120409073885339)) (node (lf 11806208975238779502624) (lf 7822338323837052616762) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15101321375) (lf 8191020978444014092300) (lf 15101321375) (lf 15101321375)) (lf 3490077)) (node (node (lf 87046200935750735069642768) (lf 864776894657511452) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4899512329) (lf 9150611991234194735176) (lf 4899512329) (lf 4899512329)) (node (lf 1108016365720617126) (lf 7010483405318030360596) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3342667)))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1138821) (lf 1138821)) (node (lf 1859747) (lf 109961632350236) (lf 1859747) (lf 1859747)) (node (lf 120410282221763) (lf 8486529206778466173004) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129453998121) (lf 972858890352525332) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112710479093893) (lf 105562444922920) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719399) (lf 1080976068271767592) (lf 3288719399) (lf 3288719399)) (node (lf 46734814781461) (lf 118755510911044) (lf 46734814781461) (lf 46734814781461)) (node (lf 974947) (lf 828753601639006240) (lf 974947) (lf 974947))) (node (node (lf 46731190542357) (lf 14630469643) (lf 46731190542357) (lf 46731190542357)) (node (lf 16644571321) (lf 123156845821996) (lf 16644571321) (lf 16644571321)) (node (lf 122610379350171) (lf 7305676339897124077576) (lf 122610379350171) (lf 122610379350171)) (node (lf 3514795) (lf 104465953226814) (lf 3514795) (lf 3514795))) (node (node (lf 88521223397517) (lf 1080973869248479256) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033746499) (lf 8412634137495366893632) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214564941984) (lf 7969714092754625363980) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3309867))) (node (node (node (lf 4630585349) (lf 3506533) (lf 4630585349) (lf 4630585349)) (node (lf 56628540137507) (lf 8412697168098940895260) (lf 56628540137507) (lf 56628540137507)) (node (lf 129757137707210) (lf 125358553464916) (lf 129757137707210) (lf 129757137707210)) (node (lf 130857051963562) (lf 7010555464011580047382) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1187979) (lf 954857684640038923) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 1080990361923141672) (lf 12819226791) (lf 12819226791)) (node (lf 14967054535) (lf 5682263782215928414216) (lf 14967054535) (lf 14967054535)) (node (lf 958565) (lf 891800694129475616) (lf 958565) (lf 958565))) (node (node (lf 84022336846697872777953286) (lf 16643981323) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362575931) (lf 981894675969933366) (lf 4362575931) (lf 4362575931)) (node (lf 6510321749) (lf 7305766411889671651336) (lf 6510321749) (lf 6510321749)) (node (lf 3211535) (lf 108858631045188) (lf 3211535) (lf 3211535))) (node (node (lf 2214846487) (lf 1035951066443415576) (lf 2214846487) (lf 2214846487)) (node (lf 97926681079912863791333380) (lf 8486529200181396406336) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 855785093665898508) (lf 1876069) (lf 1876069)) (lf 3473723))) (node (node (node (lf 1368199) (lf 3424633) (lf 1368199) (lf 1368199)) (node (lf 1333122667058085896) (lf 954857684640038952) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 7449862223) (lf 8855473108646722584676) (lf 7449862223) (lf 7449862223)) (node (lf 15906676909) (lf 6125039693076896153626) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731789) (lf 442379) (lf 2214731789) (lf 2214731789)) (node (lf 91882494649641645491191824) (lf 102266124582956) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1108007568218308758) (lf 7010438362724686807048) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 140754200477880) (lf 909828290939273254) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10330573015638421454868) (lf 109955994943512) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 106115691405487) (lf 1080989262411497526) (lf 106115691405487) (lf 106115691405487)) (node (lf 8265136760400524181660) (lf 5534689831825006821388) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3408153)) (node (node (lf 12819095703) (lf 1116978477548240924) (lf 12819095703) (lf 12819095703)) (node (lf 8486430125394151096454) (lf 8043735289215570313288) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214755541699262988326) (lf 7010438369321756573716) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3227973))) (node (node (node (lf 221195) (lf 105557411430411) (lf 221195) (lf 221195)) (node (lf 11068532865974057410602) (lf 1008911876090232872) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 12396716473472877428752) (lf 792721503602212896) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 1974385) (lf 765696603612069914) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 954873077803057163) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 7822338316140471222316) (lf 3959873587) (lf 3959873587)) (node (lf 14564368585) (lf 6125039683181291503624) (lf 14564368585) (lf 14564368585)) (node (lf 17181802716) (lf 972868785957175334) (lf 17181802716) (lf 17181802716))) (node (node (lf 8043492070650799079562) (lf 112155286749208) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 141300197744825) (lf 119859250413626) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843297) (lf 5903633720499123699724) (lf 1843297) (lf 1843297)) (lf 3244321)) (node (node (lf 123708011454623) (lf 7379535384781250838556) (lf 123708011454623) (lf 123708011454623)) (node (lf 5973286921) (lf 126457259802696) (lf 5973286921) (lf 5973286921)) (node (lf 57731273498697) (lf 6494001592850987663380) (lf 57731273498697) (lf 57731273498697)) (lf 3211601))))) (node (node (node (node (node (lf 155653) (lf 3391829) (lf 155653) (lf 155653)) (node (lf 864779649745649808) (lf 102265050841116) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14497161414) (lf 8412670172889455689804) (lf 14497161414) (lf 14497161414)) (node (lf 66527500755017) (lf 7453250299084138692628) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1400971) (lf 85771235426332) (lf 1400971) (lf 1400971)) (node (lf 11879686315) (lf 918844280247222312) (lf 11879686315) (lf 11879686315)) (node (lf 5704933443) (lf 91267720347686) (lf 5704933443) (lf 5704933443)) (node (lf 7584161841) (lf 8191147086930162090010) (lf 7584161841) (lf 7584161841))) (node (node (lf 10403094675) (lf 13422878792) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 9150503889449974857772) (lf 12550824083) (lf 12550824083)) (node (lf 123709622493385) (lf 7305631303900850290696) (lf 123709622493385) (lf 123709622493385)) (node (lf 17248952513) (lf 972878686393663536) (lf 17248952513) (lf 17248952513))) (node (node (lf 18143888236565) (lf 1008908577555300376) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197695665) (lf 131953878499386) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510288929) (lf 5903651734897633214476) (lf 6510288929) (lf 6510288929)) (lf 3227943))) (node (node (node (lf 1204359) (lf 3277151) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 8855355975473992138780) (lf 15235113123) (lf 15235113123)) (node (lf 8043708269824413548682) (lf 9150666036628746534988) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906660555) (lf 693636812966674454) (lf 15906660555) (lf 15906660555))) (node (node (lf 7527046280383705464964) (lf 126453166161960) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 14227767336) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726246480931749908) (lf 5682227753418909384712) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 811059) (lf 792721502327144480) (lf 811059) (lf 811059))) (node (node (lf 10182981046451145187332) (lf 1080989264223535204) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 94905178124558541550600218) (lf 9150666019036560490540) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 120410684874907) (lf 792708305771692040) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227913) (lf 118759604551748) (lf 3227913) (lf 3227913))) (node (node (lf 88521223348365) (lf 1026932871938015256) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161633475) (lf 8265096213702441074752) (lf 14161633475) (lf 14161633475)) (node (lf 6778806339) (lf 7010510422517748121612) (lf 6778806339) (lf 6778806339)) (lf 3178801))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 9150593952646429409308) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129757137707148) (lf 123159932829786) (lf 129757137707148) (lf 129757137707148)) (node (lf 7315693645) (lf 972878684648833046) (lf 7315693645) (lf 7315693645))) (node (node (lf 1433739) (lf 11543085067) (lf 1433739) (lf 1433739)) (node (lf 62125695688745) (lf 16643981352) (lf 62125695688745) (lf 62125695688745)) (node (lf 16577667223) (lf 7305577260705321746440) (lf 16577667223) (lf 16577667223)) (node (lf 16712130791) (lf 7453250308979743342630) (lf 16712130791) (lf 16712130791))) (node (node (lf 86871553228934) (lf 837755296490422296) (lf 86871553228934) (lf 86871553228934)) (node (lf 4094009373) (lf 954875276826345526) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 891787497708224520) (lf 6241755165) (lf 6241755165)) (node (lf 3178773) (lf 8781560015069509140550) (lf 3178773) (lf 3178773))) (node (node (lf 6375596059) (lf 15301640216) (lf 6375596059) (lf 6375596059)) (node (lf 12027736546106405347334) (lf 9150666030031676768320) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13134604257418382426180) (lf 7969849200743446724620) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3309887))) (node (node (node (lf 79790579942186610048679940) (lf 3187075) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994520702000933650442) (lf 11543085096) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16040714439) (lf 136354743648356) (lf 16040714439) (lf 16040714439)) (node (lf 13503521126143398363182) (lf 8191075029336124031002) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 139273) (lf 1080966174479351866) (lf 139273) (lf 139273)) (node (lf 106114751766673) (lf 8412580083304722071596) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426865737) (lf 675614717875765256) (lf 66526426865737) (lf 66526426865737)) (node (lf 1007675) (lf 855775193229410342) (lf 1007675) (lf 1007675))) (node (node (lf 50031738707987) (lf 136347495235608) (lf 50031738707987) (lf 50031738707987)) (node (lf 864796144299262110) (lf 7379562422871689527354) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 12913153249393756454942) (lf 6493920523659648335884) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3244315)) (node (node (lf 35736342732825) (lf 7527046286976412385308) (lf 35736342732825) (lf 35736342732825)) (node (lf 40136939708425) (lf 8412697192288196706376) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726941351) (lf 6272586620770541846548) (lf 135805726941351) (lf 135805726941351)) (lf 3260743)))) (node (node (node (node (lf 155659) (lf 3539285) (lf 155659) (lf 155659)) (node (lf 1008911880453079184) (lf 8412580074508629049372) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14497161352) (lf 116561923440716) (lf 14497161352) (lf 14497161352)) (node (lf 62129454227529) (lf 792714905257377812) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 80999653353768227677749252) (lf 1026906486276390940) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879686285) (lf 1080973869248479272) (lf 11879686285) (lf 11879686285)) (node (lf 14295916691) (lf 855780694478536752) (lf 14295916691) (lf 14295916691)) (node (lf 140753663541484) (lf 8191210137324945391642) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12013723795) (lf 1008918476045942860) (lf 12013723795) (lf 12013723795)) (node (lf 1515669) (lf 8486457131592242069548) (lf 1515669) (lf 1515669)) (node (lf 1117015867454554312) (lf 828753600028393480) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3195139) (lf 855780693203468336) (lf 3195139) (lf 3195139))) (node (node (lf 18143888187405) (lf 1026926274868150296) (lf 18143888187405) (lf 18143888187405)) (node (lf 1153027620231119024) (lf 8265042170506912530496) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123710025179297) (lf 7453178237092054122508) (lf 123710025179297) (lf 123710025179297)) (lf 3408169))) (node (node (node (lf 1335443) (lf 3440993) (lf 1335443) (lf 1335443)) (node (lf 1876141) (lf 8265096193911231774748) (lf 1876141) (lf 1876141)) (node (lf 42336231399437) (lf 119860995244116) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040878251) (lf 7010483406417541988374) (lf 16040878251) (lf 16040878251))) (node (node (lf 253969) (lf 136348770959400) (lf 253969) (lf 253969)) (node (lf 11879702699) (lf 1080987063388209192) (lf 11879702699) (lf 11879702699)) (node (lf 990910679573217428) (lf 6493884492663606050824) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2023635) (lf 101165808025632) (lf 2023635) (lf 2023635))) (node (node (lf 10537312389) (lf 1080990363735162982) (lf 10537312389) (lf 10537312389)) (node (lf 105015911211163) (lf 1116994970222805046) (lf 105015911211163) (lf 105015911211163)) (node (lf 990912328639266970) (lf 855785093397463048) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178765) (lf 1071975470918910040) (lf 3178765) (lf 3178765))) (node (node (lf 720662262378037388) (lf 1008922871206674456) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 46734412161093) (lf 116561118134336) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789635) (lf 765688907030675468) (lf 15369789635) (lf 15369789635)) (lf 3359031))) (node (node (node (lf 1220741) (lf 3457393) (lf 1220741) (lf 1220741)) (node (lf 126455515504774) (lf 126454307012636) (lf 126455515504774) (lf 126455515504774)) (node (lf 778319) (lf 136354072559706) (lf 778319) (lf 778319)) (node (lf 1941733) (lf 8191210135125922136086) (lf 1941733) (lf 1941733))) (node (node (lf 1695879) (lf 119856096297014) (lf 1695879) (lf 1695879)) (node (lf 62126769446957) (lf 1116987273641377836) (lf 62126769446957) (lf 62126769446957)) (node (lf 16577716375) (lf 666607518621007880) (lf 16577716375) (lf 16577716375)) (node (lf 13872496543863466164312) (lf 7305703377987562766374) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 18143619768329) (lf 1026906483658555416) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356244511) (lf 13690830902) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832853149) (lf 74773770567688) (lf 14832853149) (lf 14832853149)) (node (lf 3326229) (lf 972888577166475338) (lf 3326229) (lf 3326229))) (node (node (lf 10805829787) (lf 16643981336) (lf 10805829787) (lf 10805829787)) (node (lf 127007083520195) (lf 8043699260418551283784) (lf 127007083520195) (lf 127007083520195)) (node (lf 61029942616135) (lf 7969903243938975268876) (lf 61029942616135) (lf 61029942616135)) (lf 3440961))) (node (node (node (lf 110510650499205) (lf 3416479) (lf 110510650499205) (lf 110510650499205)) (node (lf 12550774955) (lf 954865381221548072) (lf 12550774955) (lf 12550774955)) (node (lf 6510190665) (lf 136355548954736) (lf 6510190665) (lf 6510190665)) (node (lf 16175194343) (lf 7010510430214329516058) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731940489) (lf 900825483422728203) (lf 9731940489) (lf 9731940489)) (node (lf 864788446912544912) (lf 7527172396562072010796) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287234073) (lf 7010456377123196321800) (lf 53332287234073) (lf 53332287234073)) (node (lf 893021) (lf 8191210143922015158310) (lf 893021) (lf 893021))) (node (node (lf 102815008792731) (lf 918828887084204056) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356162593) (lf 105565599039546) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025195727) (lf 7305577262904345001996) (lf 123710025195727) (lf 123710025195727)) (lf 3375389)) (node (node (lf 53330676293657) (lf 9150359765465805717532) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729259986953) (lf 123158724870216) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108016365720846502) (lf 6125039689778361270292) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3162443)))) (node (node (node (node (lf 548883) (lf 3277145) (lf 548883) (lf 548883)) (node (lf 1368227) (lf 7527172387765978988572) (lf 1368227) (lf 1368227)) (node (lf 12175256455500754599946) (lf 119860458373196) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 57731139051561) (lf 855765300040679444) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 112710479126669) (lf 10469212171) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062946280693907596) (lf 1008918473160097832) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698569923) (lf 104465953628222) (lf 14698569923) (lf 14698569923)) (node (lf 140753663541424) (lf 972862188887408666) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 7748434236364146507923) (lf 14227767307) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 119858310889516) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584825608357357961242) (lf 7969741112153366380552) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3350935) (lf 909823888732012592) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663780156267462668) (lf 1008916274136809496) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1597507) (lf 109964048269376) (lf 1597507) (lf 1597507)) (node (lf 1153045214564942040) (lf 6272613637970259607564) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3162411))) (node (node (node (lf 1089541) (lf 3391845) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 9150539909450900865052) (lf 30239724216359) (lf 30239724216359)) (node (lf 100344827939107644646129676) (lf 123159530176596) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130857723248810) (lf 828753600967917590) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 647199) (lf 837764098019508268) (lf 647199) (lf 647199)) (node (lf 11745452199) (lf 1080989262411497512) (lf 11745452199) (lf 11745452199)) (node (lf 14967054547) (lf 8190984947447971807240) (lf 14967054547) (lf 14967054547)) (node (lf 1728691) (lf 855771897110446112) (lf 1728691) (lf 1728691))) (node (node (lf 954848892909928580) (lf 1117024658312331376) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 104466155389082) (lf 12885426230) (lf 104466155389082) (lf 104466155389082)) (node (lf 6241869909) (lf 101164197412872) (lf 6241869909) (lf 6241869909)) (node (lf 3293453) (lf 8191327250706466537534) (lf 3293453) (lf 3293453))) (node (node (lf 990879889489035404) (lf 14227767320) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55531042086981) (lf 8855446067257749012544) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 7453277316283856453644) (lf 15504007331) (lf 15504007331)) (lf 3359035))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (node (lf 57727112241161) (lf 864785690750451752) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449731147) (lf 126458870415456) (lf 7449731147) (lf 7449731147)) (node (lf 16175177933) (lf 909809595080851478) (lf 16175177933) (lf 16175177933))) (node (node (lf 7600842271574581133446) (lf 131950724382774) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62126769446929) (lf 7822257251347178405932) (lf 62126769446929) (lf 62126769446929)) (node (lf 1108007568621060246) (lf 6272568599774962565128) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 136905775325369) (lf 855785095410728998) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 48930482233365) (lf 94560953106456) (lf 48930482233365) (lf 48930482233365)) (node (lf 96111964126363120197550110) (lf 14630469686) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832804045) (lf 909801898499457032) (lf 14832804045) (lf 14832804045)) (lf 3277079)) (node (node (lf 10671579287) (lf 1008892084880736284) (lf 10671579287) (lf 10671579287)) (node (lf 13893165251) (lf 8855355999663247949896) (lf 13893165251) (lf 13893165251)) (node (lf 61029808136231) (lf 5903633724897170210836) (lf 61029808136231) (lf 61029808136231)) (lf 3547567))) (node (node (node (lf 109960357789828) (lf 3539325) (lf 109960357789828) (lf 109960357789828)) (node (lf 1417261) (lf 12482723880) (lf 1417261) (lf 1417261)) (node (lf 7584096273) (lf 76974068891660) (lf 7584096273) (lf 7584096273)) (node (lf 16040911055) (lf 6494019610548032061466) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456905) (lf 12886040640) (lf 11879456905) (lf 11879456905)) (node (lf 1080969475564880016) (lf 8855337969871575646252) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 12691900407449987383320) (lf 7969687068957837836296) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2105581) (lf 8191246172719034187814) (lf 2105581) (lf 2105581))) (node (node (lf 120409073901723) (lf 1080958476085461016) (lf 120409073901723) (lf 120409073901723)) (node (lf 1441187618913386528) (lf 112162668904506) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 14967070927) (lf 666609717644263436) (lf 14967070927) (lf 14967070927)) (lf 3522845)) (node (node (lf 87046201075363972919787536) (lf 1008892084880850972) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 48933166948361) (lf 125357748158536) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870067985174806694) (lf 7453205263087864905748) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391821)))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 7822338307344378200092) (lf 11476983971) (lf 11476983971)) (node (lf 13758980291) (lf 8855464088253328293964) (lf 13758980291) (lf 13758980291)) (node (lf 66527500509225) (lf 5903651740395191353366) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112711552835717) (lf 109960491499560) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228259887) (lf 1117004865827602472) (lf 4228259887) (lf 4228259887)) (node (lf 51133264076821) (lf 122054045843524) (lf 51133264076821) (lf 51133264076821)) (node (lf 974931) (lf 7010510433512864399392) (lf 974931) (lf 974931))) (node (node (lf 10182728842672787832836) (lf 14630871130) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1531963) (lf 8855464070661142249516) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 7453250292487068925960) (lf 121510733373595) (lf 121510733373595)) (node (lf 3547567) (lf 891817192172601406) (lf 3547567) (lf 3547567))) (node (node (lf 121506840682651) (lf 1117002666804314136) (lf 121506840682651) (lf 121506840682651)) (node (lf 5570617411) (lf 8486421113790339317824) (lf 5570617411) (lf 5570617411)) (node (lf 1153045214564909216) (lf 720652913172807692) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3391789))) (node (node (node (lf 1409392645) (lf 3539301) (lf 1409392645) (lf 1409392645)) (node (lf 56628540203047) (lf 119857237147676) (lf 56628540203047) (lf 56628540203047)) (node (lf 120960038027404) (lf 8855473099850629562452) (lf 120960038027404) (lf 120960038027404)) (node (lf 1941613) (lf 7969786155846221561878) (lf 1941613) (lf 1941613))) (node (node (lf 1302673) (lf 981879282806915083) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 1117019159478976552) (lf 16040452263) (lf 16040452263)) (node (lf 16577716441) (lf 5903624711100845686792) (lf 16577716441) (lf 16577716441)) (node (lf 958549) (lf 972865487422292000) (lf 958549) (lf 958549))) (node (node (lf 10256524826167014998022) (lf 16644137080) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4094124077) (lf 1026930672914726966) (lf 4094124077) (lf 4094124077)) (node (lf 6510321741) (lf 7453340364479616499720) (lf 6510321741) (lf 6510321741)) (node (lf 3244303) (lf 111057654333508) (lf 3244303) (lf 3244303))) (node (node (lf 4228128799) (lf 1080987063388209176) (lf 4228128799) (lf 4228128799)) (node (lf 97926681115943860034904068) (lf 8855464081656258527296) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 59930162520133) (lf 101164465553420) (lf 59930162520133) (lf 59930162520133)) (lf 3522875))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (node (lf 1333122667527872520) (lf 1008900880973791272) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 13893198023) (lf 9150621013826612281444) (lf 13893198023) (lf 13893198023)) (node (lf 15906480301) (lf 6272613645666841002010) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473613) (lf 1138742) (lf 3288473613) (lf 3288473613)) (node (lf 91882494649641645491159056) (lf 7379562415175108132908) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1777753) (lf 7305586267904576503816) (lf 1777753) (lf 1777753)) (node (lf 1153058410315055288) (lf 972878685722574886) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10330573015638421438472) (lf 116553870016536) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 106115691405471) (lf 15301640246) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826911) (lf 5682263784414951669772) (lf 1826911) (lf 1826911)) (lf 3490073)) (node (node (lf 14966579351) (lf 10469310492) (lf 14966579351) (lf 14966579351)) (node (lf 1646665) (lf 8412670170690432434248) (lf 1646665) (lf 1646665)) (node (lf 131407143526599) (lf 7453160227091591118868) (lf 131407143526599) (lf 131407143526599)) (lf 3342661))) (node (node (node (lf 352267) (lf 123151744958471) (lf 352267) (lf 352267)) (node (lf 11068532859376786292748) (lf 1026926274868150312) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12396716473472877395984) (lf 855771897982861344) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 7584211049) (lf 7969759136447480545306) (lf 7584211049) (lf 7584211049))) (node (node (lf 1543675923) (lf 981894679258415176) (lf 1543675923) (lf 1543675923)) (node (lf 1532083) (lf 8043699245025388494892) (lf 1532083) (lf 1532083)) (node (lf 16711885013) (lf 6493974564656153624584) (lf 16711885013) (lf 16711885013)) (node (lf 17249018097) (lf 999890383721447462) (lf 17249018097) (lf 17249018097))) (node (node (lf 8043618172539944263818) (lf 125351036895256) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691323553) (lf 123157785346106) (lf 106115691323553) (lf 106115691323553)) (node (lf 6510338137) (lf 7010438364923710062604) (lf 6510338137) (lf 6510338137)) (lf 3277089)) (node (node (lf 106113677893777) (lf 7822257242551085383708) (lf 106113677893777) (lf 106113677893777)) (node (lf 7047028745) (lf 9150666034429723279432) (lf 7047028745) (lf 7047028745)) (node (lf 57731273498665) (lf 828753600833699860) (lf 57731273498665) (lf 57731273498665)) (lf 3244369))))) (node (node (node (node (node (lf 286725) (lf 3424597) (lf 286725) (lf 286725)) (node (lf 1008894837821505680) (lf 7527136358968959959068) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 118760746303624) (lf 8486457149184428113996) (lf 118760746303624) (lf 118760746303624)) (node (lf 66527500754985) (lf 7010555462912068419604) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1663115) (lf 774704900767711243) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 954873077803057192) (lf 97318390292621) (lf 97318390292621)) (node (lf 1745107) (lf 101166881873968) (lf 1745107) (lf 1745107)) (node (lf 13577312605488510992432) (lf 792718203792261146) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013707411) (lf 13422362635) (lf 12013707411) (lf 12013707411)) (node (lf 1515699) (lf 112161729380396) (lf 1515699) (lf 1515699)) (node (lf 136904298930389) (lf 7969714090555602108424) (lf 136904298930389) (lf 136904298930389)) (node (lf 17248821441) (lf 101166881767472) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143888236557) (lf 12482723864) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197695649) (lf 136351925076026) (lf 141300197695649) (lf 141300197695649)) (node (lf 12986944728738600517664) (lf 6125012663782550487052) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3260711))) (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 1417379) (lf 9150503880653881835548) (lf 1417379) (lf 1417379)) (node (lf 1679437) (lf 131955086458956) (lf 1679437) (lf 1679437)) (node (lf 15906660523) (lf 6125039690877872898070) (lf 15906660523) (lf 15906660523))) (node (node (lf 7527046286980976582794) (lf 131948911853575) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 14630469672) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726248130400518164) (lf 5903588682303826657288) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 679987) (lf 8781442900588476366880) (lf 679987) (lf 679987))) (node (node (lf 10537312403) (lf 1117018061242564708) (lf 10537312403) (lf 10537312403)) (node (lf 94905178115550791936065562) (lf 131952938975276) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 999920078253867210) (lf 7305703361494888349704) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260681) (lf 12348883012) (lf 3260681) (lf 3260681))) (node (node (lf 121506840682645) (lf 1035940071326973976) (lf 121506840682645) (lf 121506840682645)) (node (lf 15235375299) (lf 8486457142587358347328) (lf 15235375299) (lf 15235375299)) (node (lf 6778806307) (lf 747674510937079820) (lf 6778806307) (lf 6778806307)) (lf 3211569))) (node (node (node (lf 1122437) (lf 3309935) (lf 1122437) (lf 1122437)) (node (lf 95668720124038) (lf 123155772080156) (lf 95668720124038) (lf 95668720124038)) (node (lf 1695823) (lf 125358956118106) (lf 1695823) (lf 1695823)) (node (lf 7315693613) (lf 101165136936982) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695883) (lf 11543863340) (lf 1695883) (lf 1695883)) (node (lf 62126769446959) (lf 837764092583657516) (lf 62126769446959) (lf 62126769446959)) (node (lf 14967005383) (lf 7453151213295266594824) (lf 14967005383) (lf 14967005383)) (node (lf 2040055) (lf 8191120071929467584550) (lf 2040055) (lf 2040055))) (node (node (lf 18143619768341) (lf 864776894657298456) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564735) (lf 981896874993221686) (lf 1564735) (lf 1564735)) (node (lf 15101305051) (lf 909801896486141960) (lf 15101305051) (lf 15101305051)) (node (lf 3195157) (lf 972886378143219782) (lf 3195157) (lf 3195157))) (node (node (lf 4228112407) (lf 1080990361923141656) (lf 4228112407) (lf 4228112407)) (node (lf 12027736546106338197510) (lf 131954281152576) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13134604257418583777348) (lf 855760901994168332) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3350935))) (node (node (node (lf 79791760533807327459983364) (lf 3219847) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102816082665643) (lf 116553870131240) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040845519) (lf 9150666050922397696102) (lf 16040845519) (lf 16040845519)) (node (lf 1648379043718479918) (lf 720660609754202138) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 3288604689) (lf 12482723847) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607917) (lf 8855301941074556616748) (lf 132504104607917) (lf 132504104607917)) (node (lf 48933972287513) (lf 5903651732698609958920) (lf 48933972287513) (lf 48933972287513)) (node (lf 1007725) (lf 7305766428382346068006) (lf 1007725) (lf 1007725))) (node (node (lf 85231410240267290920763402) (lf 327704) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105565935485086) (lf 7527136375461634375738) (lf 105565935485086) (lf 105565935485086)) (node (lf 1576312652513787934) (lf 828743704692031500) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3277083)) (node (node (lf 53328528777241) (lf 7822194192156302082076) (lf 53328528777241) (lf 53328528777241)) (node (lf 5973286983) (lf 119860189937736) (lf 5973286983) (lf 5973286983)) (node (lf 131407143297191) (lf 7010456383720266088468) (lf 131407143297191) (lf 131407143297191)) (lf 3293511)))) (node (node (node (node (lf 286731) (lf 3178841) (lf 286731) (lf 286731)) (node (lf 1008911880453062800) (lf 8855301932278463594524) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1663051) (lf 8412697194487219961932) (lf 1663051) (lf 1663051)) (node (lf 62129454227497) (lf 855785094202769428) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 81000833945388945089052676) (lf 1035913685531148316) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15906250925) (lf 1117002666804314152) (lf 15906250925) (lf 15906250925)) (node (lf 1794259) (lf 972874284387729456) (lf 1794259) (lf 1794259)) (node (lf 1153054011731837104) (lf 909811792090791962) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14161207443) (lf 13690830859) (lf 14161207443) (lf 14161207443)) (node (lf 12349489300) (lf 8855392013067104190508) (lf 12349489300) (lf 12349489300)) (node (lf 1794139) (lf 7010510420318724866056) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 972874282441408560) (lf 3227907) (lf 3227907))) (node (node (lf 33537319477269) (lf 1080969471201902616) (lf 33537319477269) (lf 33537319477269)) (node (lf 1153027620231119008) (lf 8412616123096857378880) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 141302345490593) (lf 7969687071156861091852) (lf 141302345490593) (lf 141302345490593)) (lf 3424553))) (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (node (lf 1876101) (lf 8412670146501176623132) (lf 1876101) (lf 1876101)) (node (lf 6241755205) (lf 8412724220483030745172) (lf 6241755205) (lf 6241755205)) (node (lf 16040681643) (lf 7969714098252183502870) (lf 16040681643) (lf 16040681643))) (node (node (lf 647185) (lf 327687) (lf 647185) (lf 647185)) (node (lf 11879702695) (lf 1117015860944044072) (lf 11879702695) (lf 11879702695)) (node (lf 118761551708308) (lf 7010393326728413020168) (lf 118761551708308) (lf 118761551708308)) (node (lf 2023603) (lf 1071957877122252832) (lf 2023603) (lf 2023603))) (node (node (lf 117108525670533) (lf 1117019160754192486) (lf 117108525670533) (lf 117108525670533)) (node (lf 102816351084699) (lf 12482723894) (lf 102816351084699) (lf 102816351084699)) (node (lf 999919527894007962) (lf 101164197117960) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195149) (lf 122058139566174) (lf 3195149) (lf 3195149))) (node (node (lf 990879889489084564) (lf 1026937269984591896) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55530505183301) (lf 119859653066816) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789603) (lf 7453250294686092181516) (lf 15369789603) (lf 15369789603)) (lf 3408183))) (node (node (node (lf 73735) (lf 3482023) (lf 73735) (lf 73735)) (node (lf 1035923583015338118) (lf 131951865233436) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 909391) (lf 125359358771296) (lf 909391) (lf 909391)) (node (lf 1941709) (lf 855766399552307222) (lf 1941709) (lf 1941709))) (node (node (lf 1433759) (lf 123151745204235) (lf 1433759) (lf 1433759)) (node (lf 35737416572945) (lf 11543167020) (lf 35737416572945) (lf 35737416572945)) (node (lf 16577519767) (lf 5682272789415183171592) (lf 16577519767) (lf 16577519767)) (node (lf 1693419988264583272) (lf 7969786164642314584102) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 48930482233367) (lf 1080949679992307736) (lf 48930482233367) (lf 48930482233367)) (node (lf 35738356211759) (lf 981901273039798326) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305045) (lf 7969885227341442498568) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 999917871512141912) (lf 3162391) (lf 3162391))) (node (node (lf 10805829783) (lf 864776894657396764) (lf 10805829783) (lf 10805829783)) (node (lf 13893181639) (lf 8265060189303468556360) (lf 13893181639) (lf 13893181639)) (node (lf 61029942616103) (lf 972854492306014220) (lf 61029942616103) (lf 61029942616103)) (lf 3473729))) (node (node (node (lf 79174032212100) (lf 3441021) (lf 79174032212100) (lf 79174032212100)) (node (lf 12550791339) (lf 1026922976333217832) (lf 12550791339) (lf 12550791339)) (node (lf 7583932489) (lf 666609718516678668) (lf 7583932489) (lf 7583932489)) (node (lf 16175194319) (lf 7305658335394219212826) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805715085) (lf 981890281211904064) (lf 10805715085) (lf 10805715085)) (node (lf 1080969475564880044) (lf 7822320301741961707564) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 66526963769369) (lf 693629113969360904) (lf 66526963769369) (lf 66526963769369)) (node (lf 892989) (lf 855775195645329446) (lf 892989) (lf 892989))) (node (node (lf 102814874558611) (lf 954857684640038936) (lf 102814874558611) (lf 102814874558611)) (node (lf 1441187619047702576) (lf 8412616119798322495546) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 123710025195679) (lf 7453151215494289850380) (lf 123710025195679) (lf 123710025195679)) (lf 3391773)) (node (node (lf 53330676293649) (lf 94568469331996) (lf 53330676293649) (lf 53330676293649)) (node (lf 5973286981) (lf 8486529204579442917448) (lf 5973286981) (lf 5973286981)) (node (lf 1071983720075411622) (lf 6272613642368306118676) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3195211)))) (node (node (node (node (lf 548899) (lf 3342681) (lf 548899) (lf 548899)) (node (lf 1400995) (lf 8412616103305648078876) (lf 1400995) (lf 1400995)) (node (lf 120410416455883) (lf 9150593979034708475980) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642313) (lf 909808493555908628) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112711552868493) (lf 9328574504) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 1026932871938015272) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 108859906113604) (lf 14698569875) (lf 14698569875)) (node (lf 140753663525040) (lf 8781650062872800903194) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1220629) (lf 1008926172627337306) (lf 1220629) (lf 1220629)) (node (lf 11437512780695877238806) (lf 8855446056262632734764) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584825608357357895706) (lf 747672311913824264) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3449251) (lf 972874283515314224) (lf 3449251) (lf 3449251))) (node (node (lf 85837127663781805736230924) (lf 1026930672914726936) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4765294659) (lf 7822338327135587500096) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976714764448) (lf 7010483400919983849484) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3195179))) (node (node (node (lf 872488965) (lf 3424613) (lf 872488965) (lf 872488965)) (node (lf 56628003282983) (lf 116558702215196) (lf 56628003282983) (lf 56628003282983)) (node (lf 121509793849485) (lf 8486529211176512684116) (lf 121509793849485) (lf 121509793849485)) (node (lf 130857723052202) (lf 7969741119849947774998) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 647215) (lf 900814488306286603) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 1117018059967332392) (lf 12819226795) (lf 12819226795)) (node (lf 14564352199) (lf 630578721601978376) (lf 14564352199) (lf 14564352199)) (node (lf 135255098540210) (lf 891800691847757856) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1237015) (lf 16107044875) (lf 1237015) (lf 1237015)) (node (lf 102816283967642) (lf 918844280247222326) (lf 102816283967642) (lf 102816283967642)) (node (lf 6241869901) (lf 1071957875511640072) (lf 6241869901) (lf 6241869901)) (node (lf 3326221) (lf 972881980096708670) (lf 3326221) (lf 3326221))) (node (node (lf 1302559) (lf 14630469656) (lf 1302559) (lf 1302559)) (node (lf 55531042021381) (lf 9150593972437638709312) (lf 55531042021381) (lf 55531042021381)) (node (lf 1859779) (lf 8191147079233580695564) (lf 1859779) (lf 1859779)) (lf 3391803))) (node (node (node (lf 1122439) (lf 3375481) (lf 1122439) (lf 1122439)) (node (lf 57727649128457) (lf 900814488306286632) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989319) (lf 131956428636256) (lf 6375989319) (lf 6375989319)) (node (lf 16175177901) (lf 972859989864153110) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187857) (lf 136348770959414) (lf 1187857) (lf 1187857)) (node (lf 91880723694654925561987088) (lf 8412553061706957799468) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1108004269683425430) (lf 6493929528659879837704) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 141303956054201) (lf 101166210383910) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 48929945329673) (lf 102258474024984) (lf 48929945329673) (lf 48929945329673)) (node (lf 11732417495893935505438) (lf 1117015860944044086) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14832803997) (lf 972852293282758664) (lf 14832803997) (lf 14832803997)) (lf 3293463)) (node (node (lf 12819095707) (lf 1035913683047612444) (lf 12819095707) (lf 12819095707)) (node (lf 15503777987) (lf 9150503904843137646664) (lf 15503777987) (lf 15503777987)) (node (lf 65427854647335) (lf 6124994653782087483412) (lf 65427854647335) (lf 65427854647335)) (lf 3178821))) (node (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 26941055131661) (lf 918839882200645672) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396644405983100600336) (lf 720657312494387220) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 16040911023) (lf 828755800259641370) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879587985) (lf 918844280247222283) (lf 11879587985) (lf 11879587985)) (node (lf 1080969475564863632) (lf 9150485875051465343020) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 103972048137830297449857048) (lf 8191047997842755108872) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2105565) (lf 891803992664358950) (lf 2105565) (lf 2105565))) (node (node (lf 120409073868947) (lf 1116987273641295896) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691389105) (lf 8265096210403906191418) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967070879) (lf 8781316788803793485836) (lf 14967070879) (lf 14967070879)) (lf 3178785)) (node (node (lf 106113677910173) (lf 10469425180) (lf 106113677910173) (lf 106113677910173)) (node (lf 57729259970569) (lf 8855473093253559795784) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454243941) (lf 7969714097152671875092) (lf 62129454243941) (lf 62129454243941)) (lf 3457357)))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 8265060165114212745244) (lf 12013854883) (lf 12013854883)) (node (lf 14698520779) (lf 9150611993433217990732) (lf 14698520779) (lf 14698520779)) (node (lf 16040960227) (lf 7010456384819777716246) (lf 16040960227) (lf 16040960227))) (node (node (lf 112711552966797) (lf 116553870016523) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449485359) (lf 13690830888) (lf 7449485359) (lf 7449485359)) (node (lf 48933972254741) (lf 118755511042136) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007715) (lf 747685506053357600) (lf 1007715) (lf 1007715))) (node (node (lf 83418980732527781374738436) (lf 1117015860944044043) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638576050203) (lf 9150611975841031946284) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066955) (lf 8191120055436793167880) (lf 122610245066955) (lf 122610245066955)) (node (lf 3383707) (lf 972881985465417790) (lf 3383707) (lf 3383707))) (node (node (lf 86322065875085) (lf 13422362648) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 8855355995265201438784) (lf 13624729795) (lf 13624729795)) (node (lf 1153045214430691488) (lf 8781370831999322030092) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3440941))) (node (node (node (lf 4630618117) (lf 3457383) (lf 4630618117) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 8412724189696705167388) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129756131049612) (lf 126458065109076) (lf 129756131049612) (lf 129756131049612)) (node (lf 7584194661) (lf 792716004769005590) (lf 7584194661) (lf 7584194661))) (node (node (lf 1433745) (lf 1008900880973791243) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 15435874344) (lf 16040583343) (lf 16040583343)) (node (lf 14967054487) (lf 6124985639985762959368) (lf 14967054487) (lf 14967054487)) (node (lf 8121147495) (lf 1071944679627227168) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256632912558071889926) (lf 85764591550488) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4094124061) (lf 1080973869248479286) (lf 4094124061) (lf 4094124061)) (node (lf 6510321693) (lf 7969849198544423469064) (lf 6510321693) (lf 6510321693)) (node (lf 3260687) (lf 118754235842628) (lf 3260687) (lf 3260687))) (node (node (lf 6375612447) (lf 15033171992) (lf 6375612447) (lf 6375612447)) (node (lf 1630279) (lf 125357211287616) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280644) (lf 909828289194442764) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162431))) (node (node (node (lf 1122313) (lf 3473785) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 1026915279751708712) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 126459138850916) (lf 14966972619) (lf 14966972619)) (node (lf 1957999) (lf 7010483408616565243930) (lf 1957999) (lf 1957999))) (node (node (lf 139277) (lf 900822189384204346) (lf 139277) (lf 139277)) (node (lf 106114751783085) (lf 7527136367765052981292) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287332425) (lf 7453160220494521352200) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905708208312) (lf 999900283486847014) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1269787) (lf 123151745089560) (lf 1269787) (lf 1269787)) (node (lf 864796144299262110) (lf 15435874358) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690034767) (lf 5903624713299868942348) (lf 53332690034767) (lf 53332690034767)) (lf 3522841)) (node (node (lf 14966841503) (lf 6862963500321660567580) (lf 14966841503) (lf 14966841503)) (node (lf 4899528773) (lf 8486457146985404858440) (lf 4899528773) (lf 4899528773)) (node (lf 131407143526567) (lf 7969669061156398088212) (lf 131407143526567) (lf 131407143526567)) (lf 3162439))) (node (node (node (lf 614411) (lf 125353654517784) (lf 614411) (lf 614411)) (node (lf 90673421238059478307651596) (lf 1035933474257109032) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12396716473472743178256) (lf 87969185169440) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 62129856913457) (lf 8191120065332397817882) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1812111379) (lf 1008916274136809479) (lf 1812111379) (lf 1812111379)) (node (lf 1466531) (lf 8412634126500250615852) (lf 1466531) (lf 1466531)) (node (lf 15101272265) (lf 828750301493461000) (lf 15101272265) (lf 15101272265)) (node (lf 17249018081) (lf 8781650069469870669862) (lf 17249018081) (lf 17249018081))) (node (node (lf 8043618171440365453450) (lf 442392) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 141300197744817) (lf 8855464078357723643962) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332690018337) (lf 675616914483101708) (lf 53332690018337) (lf 53332690018337)) (lf 3326241)) (node (node (lf 123705863938193) (lf 8264979100320919928860) (lf 123705863938193) (lf 123705863938193)) (node (lf 57730333745161) (lf 131954818023496) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642343) (lf 7010510426915794632724) (lf 66528037642343) (lf 66528037642343)) (lf 3293521))))) (node (node (node (node (node (lf 548869) (lf 3473749) (lf 548869) (lf 548869)) (node (lf 1008911880453079196) (lf 7822284264148849655836) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13490503816) (lf 8855392030659290234956) (lf 13490503816) (lf 13490503816)) (node (lf 57731273269289) (lf 7453277320681902964756) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1155085) (lf 837755301926486044) (lf 1155085) (lf 1155085)) (node (lf 130304007577771) (lf 1026930672914726952) (lf 130304007577771) (lf 130304007577771)) (node (lf 14698586323) (lf 101166881923120) (lf 14698586323) (lf 14698586323)) (node (lf 132507192107185) (lf 7453340374375221149722) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14161191059) (lf 13422911560) (lf 14161191059) (lf 14161191059)) (node (lf 12416606357) (lf 8265096202707324796972) (lf 12416606357) (lf 12416606357)) (node (lf 136903762026697) (lf 720650714149552136) (lf 136903762026697) (lf 136903762026697)) (node (lf 1157561459784024256) (lf 7969849220534656024624) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 51129505521691) (lf 900825483422728216) (lf 51129505521691) (lf 51129505521691)) (node (lf 141300197630113) (lf 7527172407557188288576) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025212121) (lf 6272586616372495335436) (lf 123710025212121) (lf 123710025212121)) (lf 3309863))) (node (node (node (lf 1335435) (lf 3342687) (lf 1335435) (lf 1335435)) (node (lf 1876131) (lf 112160655638556) (lf 1876131) (lf 1876131)) (node (lf 5167996997) (lf 136353133035596) (lf 5167996997) (lf 5167996997)) (node (lf 15906463915) (lf 6493974572352735019030) (lf 15906463915) (lf 15906463915))) (node (node (lf 7527046286980775231620) (lf 131948911853579) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 1026943867054456872) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237781) (lf 6124949611188743929864) (lf 121510599237781) (lf 121510599237781)) (node (lf 111830139851395718072385586) (lf 101165807730720) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 117108525670547) (lf 15301640199) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015911276715) (lf 136350985551916) (lf 105015911276715) (lf 105015911276715)) (node (lf 999920078253867162) (lf 7969786148149640167432) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293449) (lf 108864000032838) (lf 3293449) (lf 3293449))) (node (node (lf 121506840682637) (lf 1080976068271767576) (lf 121506840682637) (lf 121506840682637)) (node (lf 1017928978064261315) (lf 8855392024062220468288) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 15504023779) (lf 6494019602851450667020) (lf 15504023779) (lf 15504023779)) (lf 3244337))) (node (node (node (lf 10000375941) (lf 3342703) (lf 10000375941) (lf 10000375941)) (node (lf 1035923583015338118) (lf 125354795368476) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 647243) (lf 126458467762266) (lf 647243) (lf 647243)) (node (lf 7315497005) (lf 1071957876451164182) (lf 7315497005) (lf 7315497005))) (node (node (lf 1302663) (lf 102263909990454) (lf 1302663) (lf 1302663)) (node (lf 35737416605737) (lf 864785690750533676) (lf 35737416605737) (lf 35737416605737)) (node (lf 16577716423) (lf 7969660047360073564168) (lf 16577716423) (lf 16577716423)) (node (lf 2023655) (lf 828759099599880230) (lf 2023655) (lf 2023655))) (node (node (lf 13745439023113) (lf 900805692213133336) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356244535) (lf 1026932871938015286) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853205) (lf 972852292208853000) (lf 14832853205) (lf 14832853205)) (node (lf 3227925) (lf 999907975907491910) (lf 3227925) (lf 3227925))) (node (node (lf 6375596055) (lf 15435874328) (lf 6375596055) (lf 6375596055)) (node (lf 113812943986883) (lf 136352327729216) (lf 113812943986883) (lf 113812943986883)) (node (lf 15839568098) (lf 909804095509397516) (lf 15839568098) (lf 15839568098)) (lf 3375425))) (node (node (node (lf 79791760605864921497911300) (lf 3375485) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745468587) (lf 442408) (lf 11745468587) (lf 11745468587)) (node (lf 1071978770998051014) (lf 131956831289446) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13503521126143398363182) (lf 6272640667264605274138) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 270353) (lf 12482723851) (lf 270353) (lf 270353)) (node (lf 132503030833297) (lf 9150449846254446313516) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426865689) (lf 6125012661583527231496) (lf 66526426865689) (lf 66526426865689)) (node (lf 1007709) (lf 7453340380972290916390) (lf 1007709) (lf 1007709))) (node (node (lf 85232590831888008332066826) (lf 864785690750451736) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015844126878) (lf 7822284280641524072506) (lf 105015844126878) (lf 105015844126878)) (node (lf 1576312102422429726) (lf 7010429357724455305228) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3293467)) (node (node (lf 53330676293661) (lf 8264916049926136627228) (lf 53330676293661) (lf 53330676293661)) (node (lf 7047028807) (lf 8486511190180933402696) (lf 7047028807) (lf 7047028807)) (node (lf 135805189808295) (lf 7453178241490100633620) (lf 135805189808295) (lf 135805189808295)) (lf 3342663)))) (node (node (node (node (lf 548875) (lf 3211609) (lf 548875) (lf 548875)) (node (lf 1335331) (lf 9150449837458353291292) (lf 1335331) (lf 1335331)) (node (lf 99739700883462732043010058) (lf 8486484170782192386124) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500738633) (lf 7305766418486741418004) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81000834017446539126980612) (lf 1080949681804935196) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 13422362664) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728707) (lf 972874284790382640) (lf 1728707) (lf 1728707)) (node (lf 132507124990128) (lf 84669375217690) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 12013756563) (lf 13691347020) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 9150539918246993887276) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909840411) (lf 747672309497905160) (lf 52232909840411) (lf 52232909840411)) (node (lf 3252619) (lf 96764003123248) (lf 3252619) (lf 3252619))) (node (node (lf 85837127663781805736280084) (lf 12885426200) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1153027620231053472) (lf 8486403099391829803072) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 123709890961569) (lf 8191048000041778364428) (lf 123709890961569) (lf 123709890961569)) (lf 3457321))) (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (node (lf 125355869618308) (lf 8486457122796149047324) (lf 125355869618308) (lf 125355869618308)) (node (lf 7315497029) (lf 8486511196778003169364) (lf 7315497029) (lf 7315497029)) (node (lf 15235375275) (lf 8191075027137100775446) (lf 15235375275) (lf 15235375275))) (node (node (lf 385035) (lf 327691) (lf 385035) (lf 385035)) (node (lf 12819243183) (lf 15033172008) (lf 12819243183) (lf 12819243183)) (node (lf 120960574963860) (lf 630578719186059272) (lf 120960574963860) (lf 120960574963860)) (node (lf 1859795) (lf 7969849211738563002400) (lf 1859795) (lf 1859795))) (node (node (lf 14295474325) (lf 15435874315) (lf 14295474325) (lf 14295474325)) (node (lf 104466155454634) (lf 900825483422728246) (lf 104466155454634) (lf 104466155454634)) (node (lf 1810525) (lf 891813890416492552) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 104460584517694) (lf 3244301) (lf 3244301))) (node (node (lf 990879889489084556) (lf 1035944469373550616) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55531042054213) (lf 8412724209487914467392) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892579) (lf 7969759128750899150860) (lf 1892579) (lf 1892579)) (lf 3424567))) (node (node (node (lf 188423) (lf 3359091) (lf 188423) (lf 188423)) (node (lf 26940786663433) (lf 136349911810076) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214727) (lf 8855473106447699329120) (lf 5302214727) (lf 5302214727)) (node (lf 1941677) (lf 909809593067536406) (lf 1941677) (lf 1941677))) (node (node (lf 1695903) (lf 125353654517814) (lf 1695903) (lf 1695903)) (node (lf 62126769446953) (lf 7084387488397454164012) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108007568621060294) (lf 5903633718300100444168) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1693419988264583256) (lf 792724800862027814) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 48929945346057) (lf 1116978477548142616) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356211743) (lf 1117009263874179126) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305037) (lf 891787499989942280) (lf 15101305037) (lf 15101305037)) (node (lf 3211543) (lf 1071975465952804952) (lf 3211543) (lf 3211543))) (node (node (lf 12819112095) (lf 900805692213231644) (lf 12819112095) (lf 12819112095)) (node (lf 127007486189767) (lf 8412634141893413404744) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273252903) (lf 8781650055176219508748) (lf 57731273252903) (lf 57731273252903)) (lf 3506497))) (node (node (node (lf 900799099506311300) (lf 3473789) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12550758563) (lf 1080966172666970152) (lf 12550758563) (lf 12550758563)) (node (lf 7584096333) (lf 666609718919331852) (lf 7584096333) (lf 7584096333)) (node (lf 16175194287) (lf 7453232287984164061210) (lf 16175194287) (lf 16175194287))) (node (node (lf 11879456909) (lf 1080969471201902603) (lf 11879456909) (lf 11879456909)) (node (lf 1080961229026328720) (lf 8265042159511796252716) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526426767385) (lf 7305604282303086018568) (lf 66526426767385) (lf 66526426767385)) (node (lf 761917) (lf 972868784883269670) (lf 761917) (lf 761917))) (node (node (lf 120407060603027) (lf 1008900880973791256) (lf 120407060603027) (lf 120407060603027)) (node (lf 1441187619047702560) (lf 109963645616186) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15101321423) (lf 7969660049559096819724) (lf 15101321423) (lf 15101321423)) (lf 3440925)) (node (node (lf 87045020344130017658339344) (lf 837755296490635292) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 7047028805) (lf 8855464086054305038408) (lf 7047028805) (lf 7047028805)) (node (lf 1108012517094375590) (lf 6493974571253223391252) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3244363)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 9150485866255372320796) (lf 1466531) (lf 1466531)) (node (lf 13893214411) (lf 123158993305676) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642281) (lf 81370840334356) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 95118293049477) (lf 102263909990440) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719403) (lf 1035940071326973992) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 111058929401924) (lf 1744981) (lf 1744981)) (node (lf 1007735) (lf 6494001599448057430048) (lf 1007735) (lf 1007735))) (node (node (lf 46730922074131) (lf 14630469639) (lf 46730922074131) (lf 46730922074131)) (node (lf 16711688377) (lf 9150593961442522431532) (lf 16711688377) (lf 16711688377)) (node (lf 104576584816600607743361050) (lf 765686708007419912) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3482023) (lf 8781623053369664536624) (lf 3482023) (lf 3482023))) (node (node (lf 88521223397525) (lf 1035937872303685656) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033730115) (lf 8265060184905422045248) (lf 5033730115) (lf 5033730115)) (node (lf 9445746397716005191840) (lf 7453205258689818394636) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3244331))) (node (node (node (lf 1409359877) (lf 3457381) (lf 1409359877) (lf 1409359877)) (node (lf 56628540153895) (lf 8265123215508996046876) (lf 56628540153895) (lf 56628540153895)) (node (lf 130305886871693) (lf 9150611997831264501844) (lf 130305886871693) (lf 130305886871693)) (node (lf 129757540335786) (lf 747680008495218710) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 81605370723245044590002182) (lf 918828887084204043) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 15301640232) (lf 16040452267) (lf 16040452267)) (node (lf 14564352151) (lf 5534689829625983565832) (lf 14564352151) (lf 14564352151)) (node (lf 991349) (lf 87967910101024) (lf 991349) (lf 991349))) (node (node (lf 30238650343447) (lf 16107266160) (lf 30238650343447) (lf 30238650343447)) (node (lf 855786745484361882) (lf 954873077803057206) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241869853) (lf 855758700554993672) (lf 6241869853) (lf 6241869853)) (node (lf 3162383) (lf 999903577860980798) (lf 3162383) (lf 3162383))) (node (node (lf 2214846491) (lf 1026943867054456856) (lf 2214846491) (lf 2214846491)) (node (lf 97926090784102505085681668) (lf 123158187999296) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859747) (lf 792710507210866700) (lf 1859747) (lf 1859747)) (lf 3440955))) (node (node (node (lf 1237127) (lf 3408249) (lf 1237127) (lf 1237127)) (node (lf 1333122667527872550) (lf 918828887084204072) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 7449731143) (lf 136354475212896) (lf 7449731143) (lf 7449731143)) (node (lf 15906676941) (lf 999881587628425238) (lf 15906676941) (lf 15906676941))) (node (node (lf 1140957193) (lf 442375) (lf 1140957193) (lf 1140957193)) (node (lf 91882494582086001678942224) (lf 9150422824656682041388) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1108007568620961942) (lf 828744803935240200) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 140754200477912) (lf 891813892429758502) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 48930482233353) (lf 105557411561496) (lf 48930482233353) (lf 48930482233353)) (node (lf 11732412989545260630046) (lf 15033172022) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832738461) (lf 999873891047030792) (lf 14832738461) (lf 14832738461)) (lf 3326231)) (node (node (lf 14966579355) (lf 1080949679992406044) (lf 14966579355) (lf 14966579355)) (node (lf 15503843527) (lf 112163608428616) (lf 15503843527) (lf 15503843527)) (node (lf 108203214782563847118798886) (lf 6493929535256949604372) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195205))) (node (node (node (lf 106507) (lf 94560952975371) (lf 106507) (lf 106507)) (node (lf 11068316686594672508940) (lf 954868679756480552) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 12396716463577138528272) (lf 792721503199559712) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 1080995317645164718) (lf 7010528444612839030810) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 792721505079361672) (lf 918844284475113544) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1466419) (lf 109962706092076) (lf 1466419) (lf 1466419)) (node (lf 15101272277) (lf 693629116385280008) (lf 15101272277) (lf 15101272277)) (node (lf 1941725) (lf 909818391173873702) (lf 1941725) (lf 1941725))) (node (node (lf 6862900449933387776138) (lf 11543085080) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691389089) (lf 116560715481146) (lf 106115691389089) (lf 106115691389089)) (node (lf 1008928926708908190) (lf 5682272791614206427148) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3211553)) (node (node (lf 123705863954589) (lf 7084387479601361141788) (lf 123705863954589) (lf 123705863954589)) (node (lf 7047159881) (lf 9150620998433449492552) (lf 7047159881) (lf 7047159881)) (node (lf 66527500755045) (lf 720657311219318804) (lf 66527500755045) (lf 66527500755045)) (lf 3178833)))) (node (node (node (node (lf 1597573) (lf 3539291) (lf 1597573) (lf 1597573)) (node (lf 15235080355) (lf 8412634117704157593628) (lf 15235080355) (lf 15235080355)) (node (lf 14698537163) (lf 125358016593996) (lf 14698537163) (lf 14698537163)) (node (lf 16040960203) (lf 7969687076654419230742) (lf 16040960203) (lf 16040960203))) (node (node (lf 6346382602072256233604) (lf 123151745089547) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 1026937269984591912) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726248130400632900) (lf 5460866824533992112136) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1007699) (lf 828759099197227040) (lf 1007699) (lf 1007699))) (node (node (lf 10182981046451145187346) (lf 15033171979) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 94905178124558541550665770) (lf 125355869110316) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610245066907) (lf 828759097586614280) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178761) (lf 104465953521726) (lf 3178761) (lf 3178761))) (node (node (lf 121506572230805) (lf 954875276826345496) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161600707) (lf 9150503900445091135552) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 6494001588452941152268) (lf 1859683) (lf 1859683)) (lf 3457325))) (node (node (node (lf 4630683653) (lf 3162479) (lf 4630683653) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 8486511165991677591580) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062970472097464460) (lf 131955623329876) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584194637) (lf 855785094336987158) (lf 7584194637) (lf 7584194637))) (node (node (lf 1695889) (lf 1080958476085461003) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 1117024657037197352) (lf 1450033) (lf 1450033)) (node (lf 16577667271) (lf 6493920521460625080328) (lf 16577667271) (lf 16577667271)) (node (lf 8121147447) (lf 828755801064947750) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256632915856673923078) (lf 774704900767711256) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4362575917) (lf 1117002666804314166) (lf 4362575917) (lf 4362575917)) (node (lf 6241820749) (lf 8191210127429340741640) (lf 6241820749) (lf 6241820749)) (node (lf 3293455) (lf 122052770775108) (lf 3293455) (lf 3293455))) (node (node (lf 2080595991) (lf 1035953265466703896) (lf 2080595991) (lf 2080595991)) (node (lf 12027628456416746422278) (lf 8855473088855513284672) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13134604257418583777378) (lf 101164465848332) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3244351))) (node (node (node (lf 22541666164741) (lf 3506553) (lf 22541666164741) (lf 22541666164741)) (node (lf 90067113590792198824411146) (lf 1035922479140667432) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714443) (lf 9150666049822886068324) (lf 16040714443) (lf 16040714443)) (node (lf 62129856897071) (lf 7453205266386399789082) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 2214731785) (lf 918836587893719098) (lf 2214731785) (lf 2214731785)) (node (lf 132503030849709) (lf 7822284272944942678060) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769429) (lf 7969669054559328321544) (lf 66526963769429) (lf 66526963769429)) (node (lf 140754200232120) (lf 101166210678822) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 50031738724379) (lf 125351036780568) (lf 50031738724379) (lf 50031738724379)) (node (lf 105565935583406) (lf 16107044918) (lf 105565935583406) (lf 105565935583406)) (node (lf 53332690034719) (lf 6124985642184786214924) (lf 53332690034719) (lf 53332690034719)) (lf 3162395)) (node (node (lf 1318945) (lf 7084324429206577840156) (lf 1318945) (lf 1318945)) (node (lf 48933166964805) (lf 9150539933640156676168) (lf 48933166964805) (lf 48933166964805)) (node (lf 127008828350631) (lf 675621314945531924) (lf 127008828350631) (lf 127008828350631)) (lf 3211591))) (node (node (node (lf 1155211) (lf 131948911722507) (lf 1155211) (lf 1155211)) (node (lf 11068532865973856059404) (lf 1116998268757737512) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1728595) (lf 972865488697360416) (lf 1728595) (lf 1728595)) (node (lf 7584210993) (lf 765696606027989018) (lf 7584210993) (lf 7584210993))) (node (node (lf 1812127763) (lf 1026930675532202056) (lf 1812127763) (lf 1812127763)) (node (lf 1466515) (lf 8486421102795223040044) (lf 1466515) (lf 1466515)) (node (lf 16711950553) (lf 7010483398720960593928) (lf 16711950553) (lf 16711950553)) (node (lf 17249018049) (lf 101166479114282) (lf 17249018049) (lf 17249018049))) (node (node (lf 8043618172539877081226) (lf 864793387331960856) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 141300197744801) (lf 125356808634426) (lf 141300197744801) (lf 141300197744801)) (node (lf 6510338081) (lf 7453160222693544607756) (lf 6510338081) (lf 6510338081)) (lf 3162407)) (node (node (lf 123708011454621) (lf 8412553052910864777244) (lf 123708011454621) (lf 123708011454621)) (node (lf 99135754527523827993837576) (lf 136352864600136) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 62129454243913) (lf 7969741118750436147220) (lf 62129454243913) (lf 62129454243913)) (lf 3342673))))))
set_option maxRecDepth 524288 in
private def p32040 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ca857c3990825408681080b6a15b0a7c7fe50ab8fbe1fb643287eca153020c15580d2a14f01844da4737809a02dc39b88630e3e019c002900085cf0b9c069502381ea08123f0c0b7204604ea39dc0b70e6e1cec43188530e3e1f840328007077d429602c82ad01a5428e1f88474a13f070403c909ea1430c3c4634787861e1e1a84fc0ff061e412a84ec0bf05e5426e01a808ea133111c026839907d20f02849d093016d425e3fb8476a12b407404550938e761c8c03347418e8202da848c04d029604ea847c50f0acd3e0e2bf8f82a11b1c8c3fd470f809a1c3a845c2c905962a02844c737016d4006800823e90a321ac42886a6a10f1c8c3d35085868e2612841c14b01be093c14c8786a103013401c83f500c940b61b582da90970334063884aa01f15fc23d4787809a40b44128787047a0044002900ea05b013439387552059408681082408f83210c3e05015802e02dc80a870a8f3320943cc47d990a61f623f3c7c50fcd407680e80b68e731ce405b4f83816e11ec7c18736a0ff0ac4345507da0ce0dca83dc0ef05d541e682781eea0ef1c8c397425f863a097a82ec05920b941d60ea82af06c541ce12b90718f1e2172837c33f058e0dca3dac86b0f6941b63a88778a0d701540218ff2a0d31ffc3e287348e671e644128732a08301fc077828b2081419e42c87ca8e231c443ff5065855a0912831c6cd20c31bc442b886b10d11e3e426878ea0bf02ec06390288d9f1adc24084e70a661b3a38cc71910114176156884a903321ac40c47c7859e0db23d9c7b310ea1f1a42cc85b10b11cfe39f80b6900721ac401471d86da1c743d9505b83fe0e3a82cc5f71edd415e1c88ff981da3fe23a2c74510ca1c8282ac4650aed1dfe075877ea0a7015c0ec81428f2b02dc80a87948f27218c3c9505190a61e0a827c7790e47214c391504580a2093c822406d81d601b2826c14b03dd412e02780b720460502824c8750f65411e0678366a0571e5481582d680df010c0375045806e018a396c8650e59410e7fd82d69ee71a9c3788f73109d4016353900510614106024809ea06701ec0288211206609843c0903f90ca1e52810d0210f0540f60ff8390a0770144819501d8e6e218c395477f80fe010404f47138fce1c4605b87130e811c263bf87870e121c4438f87e5203940e639d80b68e1f02dc39b873b0e121c3c38f87e1203b40740335037816e0f0439d903590a61f82819c211047d40c60d18202a05f0e641e2502d80c6000c09c502b90ca1e92814c04300d9409e02c884aa04b408c05b501fa03e02da3a8c8530ea1408e3a8902190a61cea80fc73d1f5204e23d4c7110f51407600383c09ff301fc0d18ff88e9b218c3a6476590861d92805d00b0efd406e0df8138a033218c3bf476190ca1d823eec8630fb9405e05b8761202b219439c417b810205ea809c0bb05d5404608081428ea71d4c4218784a01f04e4031900d8e9a402e431871ea01307bc08d87778eee401e4328744a00b21d442750038e221e1a800c787016e1c4439f4fff803600ac117417f810205fa7fec211047905fe084817e9ff702dc3d188630e6d3fe6023809e9fef01140364ff580b20ae4425c213048901ce02a80728e2f1c5c4254ff381e201b21b0c08102fd0d7e1b080cd06bd1ec62a984a88e371c6c3d8421f843a087c35a46cf8942202436787198e32217a7f8c53d03ca16123e3c7c706dd3fbe04984429fdb057c0c74fcd9f9a1eca7f5c6fb0dad3fa67d080308e3b1c743e34fe7859e2c6a7f2c215009208ba7f1c48509f63f7a7f0c4850aaa3f7e09784aa9fbb1f1c3d5c8750f553f6e401886b10513f660f3836e9faf1adc3674fd58a921be23b7c76f100b216c4024817902e21d43b54fd3821e1ad23adc7190eb53f4643a88169f9f205c7e6c87510a93f2e07a82ea9f930ba417080d29f8f155c04981fd035d1c5615a827085a71bc44368715106a16fa0f4c2d303d20dca7e2c5051f871bf436b4fc18c9a15247dfc41d087120ae42c885b10553ef62e386f70951085e10b8fbb842a0cd27dcc4c9098a044a7dbc05501e601b27dac6f50a9e081c10281cf0715135e1ce84d69a9b3ebc1f38d4c9f671dfc43187a28f7b02ec05f857686ab0a6c16c83550f46218c3de4fb1817e033c1024faf87ee0f946a74fad80b61b1c1ec406f80aa03c40374fab8fc63ea642187529f4f07442bb40cb818a032c0184fa58d7217147d1c6f1106a216c4364fa1842e086435a4f9f8d8a1b5a7cec0f1039a080a7cdc46501a53e662a7843e9f2f1aa435784d29f2b03c40e682049f2703c47c8c05500d9208643188209f1f0404099420d8a9e110a103c20d0176081a7c6c65b0df13e2e06682089f13015407980709f0f11d47c2c7dd1f07218c3fb4f81856219da26bc08508b6108a268c4d70d5613427bfc1d10406081438285890df13df624784911ef13dee378836d10d221ac3e44f79845a089c0184f778aae1be27bac6f1102e3dce43a88669ee3086c1384f6f8d6e1b342df8f6d90ae20ce43588329ed709e47b4c6f10f3e21344374f678cb63d962a786f89ec714c42894f61822205e27afc6af0d5617bc2f482bb04893d7635b86bf0d9d3d6e5d3833f16193d66244848b00613d5e37182f9068e0ce418f424d84360acc1264f558596190413c4f53846e095a365c6b70d95) (ReplayFast.packedGroup 6 0x45d61358632a2e74184365517184d60cba8b7c26b22db0bec197516b80f201dc8b4c34122cf079c0c8516590b23f5a8b1c7050df145862408516a2bf01443f29035200640e4006823e9d1701f4229882e9c9701fc07680d29c4315242954e1d9c3a06fc7254e1d9c4238740e38e8a9c4307140e081c91c41392e0e181c11c9542c61e090b100cd45760c5808aa2b700e4070825507ea019a8acc5af0c61455e06d842b007a3ed28aac5510365454e8588064a2a30104050514f8ae61234292514d8cb611022cdc51f1ec116562cd86f50b29452e0e98142a0f30dac0dd9078a29307141878138a28f12342a285690a49451611782fd06191cce14f82110e65450e06e803d0862023a880c64b220145060bb817b022214923cbc29f04220c741878796a27f07341bd820aa27b073c10550db8b6e436a89dc44b08923d0289cc5db0bc21ad289bc07f036144d62aa86f8a2670e841cf86b48f2b01ec150831d0f29402e805823ea2630a2c7fc512f870e1be23cbc79704c514462408510a25b1004038512b85de1c0c1c6512986360d9a893c44b105d449601a83f10862019483b808ca247076c0a151218c9a18da7eecfdd06d9447e00d8f90a23b00647c8511b8b52171a861c2b105d5015e02b90c2a233033410151178ca61be288ac5530df11d7e18e82a10ebe1e4c88a801104c5445618e81c102c9444e1ad80d2a223194c7bb4f9b83ba3e6a887c677221b16bc31b47b189f212143d8510b872a0efa884c66d01a5441e29f86f0a20b08fc00a83c0a20719f43314f9b857a3e6a880c5a90c6d43fe2d785eea1fb192431b50fb8ebe059a87cc431011943de2c181f0a1eb02f405d836285230a4437c50f39f4208ba84bc82f212d43c624e811ca1df0af433b50ed8e7e209433250eb85f60cd2874c72300cd40a607083f9205142468488142a01f01147c84797a01e1e5a873c5cf21cb0e541e050e383b2404286fc7d10de142be23180d2a057073c1014261852e40ac13050a38c7a20fa84fc7f708e9426e32686f8a123042c18650898cae3dda841c72f0e8e046a399c08b0e660982819c6f1205f1f441b7502d838620ba814c67f089a11da810c2bd06c940760218f90a0370c2c86f500fa0a242b2800c14b20353ed603b901c9f5f01448004f6380a24082384c0530e111e0e028878284bf01ec12f4f5581c6428a43ac44b201d21ce14d902c90e301f4857486f854a427a435c451205d21a62ab8fb490cb06e484848638372420a42dc0772135214e14f9032909b0fe47d74067809a019a031c04d00c50196026806480d3013403445158dc21452288c6e10a21170635c85c08b871ae42e1416580f2059211ec0510479023e03b808e84c301ec130416780f2059a0b4c07902d10f0602983c0811701dc045441180fa10421dfc053077d0f1602983c48787014c1e1424380a2090a11fc051047d090602882408283013c0a0413b809e04ea09ec04f027904fe027813e8273013c09c440f80fa103a046c0770119129635d84a489471aec25144a18d761282131c07b04c5104e03e84128d9b1adc366431f8dc60c7a28bc6e10a2d144e3708512908f1b847b143258dc60c92191c6e306450c8637183208da31adc368449f8d76127a422c33f1ea9171635c85c48b7b1ae42de45bf8d7216fa421c05720511ebe42d87ae8f1b216c3c6483590b620d241fc86b10d11fce43587f28f3721ac3cd476d90d61db200bc853002d204642988108e8f214c3a3482f90c642223f5c863107d1f4e43187ea8fa31f4c3e847bb8fa61eea3d0c7d30f411e463e987908ee71f4c3b9475d8fa61d72416c82f1059202641788088fd320bc3f44771905e1dc241ec84d10791fd642687f4906f213441b46a790ea1a9a3e2c7c5108d209e3e28826902b1f1440a47ff8f8a1ffa3edc7c50fb5209641288449047210c41148139086204a3bdc8430ef51c2e432870a8faf21943eb46f190e61bc2436c8710de121a643486f090cf219c378484f90de1bc2386c86d0de11a9e42786a6802f1c3400b470b8e16005a83cc0df009a41e21a9c31d03820a841a950ad80a242b280dc0ff009e406a832c05920c93f8e2aa8fe28e2b020c38a4423810a108a053c07f014d028e03f80a2848b0164122424980b20922123c059048d092e02c824a84e3020c1384f7181063dc21ecc05b07b1050e02b8142814301fc050409f80fe027a052c07f014901c602a80709ec302047b04179810205e20bbc08102ed05f6040817ca1c31b0c7f54f89808a3e22126c05904993fce02b8ff2a0f341e403150df998a062465850dd839a404602b9010a1b716d4018479f909a1e7a822c0e1208943663808694a1af1c147b250d580ae07340a150d38a023e7a85cc057039a42e2868c7051ecd3fce0208ff2a19f196c21c50cd83a2162c10250cb8aee4326246852aa18f193c14947c3904a1f0a7fec6f507151e0e15281c1063a3ff41ab878310a61efa3f8c7c50fe14316395875f90c61d7a861c1cd01a54306109822ea17f0f4426a503787ce40da3cac79504c542f602a804500e11cf61878b5e816f1cf405b406d808201540364ff7808a3e4a063c0bb018e3fda85dc0451f6d407680e808e91d30c7447450b98286006c7f947498236210c3a450b78cfe11da85ac58b09a942ce03d904aa1631f7438f506da0da)) (q (ReplayFast.packedGroup 6 0x1a3c3798692a50307140a0527f8a9210548a7527d81d601c293dc7c50cc549e60f59277a0ce1b4293ac857106616f240bc817032149ce35e86caa4e3010c039526f8aa21662936c1cf23bd126635084990b8549ae37b9269835e06b402380a2a4cf107422052638b4e171a886c65b013a0a4a49bc645067e0b1c14048d5810a020c88648499092234e43e88d18d8a37b21f1cd0b1daa0f8c76b4849926e030c01382452466497443e884911a622a4932892a909324dc919808500fe020c46a88d12202193c31b88a1052618d42cf863d057e197434288490b7d234646889372466498c36688571066021404191010c9e18dc490859f0c7a16fa931c9370186009c122923310fa021404192652202498c31e88cea4c7498c042807f0106440432788cf05260afc34291ff109320d44245263810a020c32e926291ab24dc0618027048a21f449688d51156499611b8edea4c7193c31a4937a466497449b9263116218044985263a466497493186c3126e24ec30b88b0a4c748cc92e887d1bda498c49988a90c2208ac4915263a466498c304861704562282931c87d1bda48cc455860d04562492930c6c31bd9402e8058066a4bf3bfc6df82751e09496e06280c3010a020c35486c3110d49162a7870521353dce2d086b91ee5478628086da9afb10a42138d7ca17f009c1224ded8dfe1b626e8c6b3061935de102838c922347842c248ff89fe1b6a46dc08500fe193421f48c59012127a447c6510df1222e2ab843e910f18dc31c86490ced21f691683171276491444388c511b6231c44780c3004e09141c083750456496c32786bf010a020c185887d10ae20cc471888b0c1218f42df859f0c6d223e0618027048a4974469925d06ea0e04185807f010206ac44788e39bda397418e8d76918f01fc04190c69167140c254487d9fae1b3426d86090bfa185443e892111fe139c85f8910910f4914459925d11c60c2c91683171276231c92d88870d7e030c03f8083004e020412288970c2e492442e878f0c9e0a4c15f83750702095c72e8d77061e37440c181891af1497603f808305ca48f292dc30b00fe020c04081ab03620e0492cc6f70525495e03f80810aaa04bc0d8524780fe020492350bf890a1b1c85f52558a9a13dc8c852538cce209439f5251810a020c880511d81724472927c019045d493692688a10bee228a926c6050c2224820c9c6f10ee6064a6bbc07f010235dc72e48d18d7e1af44685165a2ca1c32925c08500fe10fa91cc6b7249537b60419239249a06140c48deca49b48e403f80831ac2060c6c9524ba0c2492630b86cca48f15440ff81aea48b09cc919c0850032020c0139232a4871384920c481094148fe04280810a8e386a6e8cdd11ab206146e94e1b890e14aa6bbd23f061e374470d818b1aed48fe03f80811cb237840c58d84a47b1954149523b909e20dc2de523980fe020c0408d871cb6062c6f1523786261c6c3665235a21e18d2919d101045d488e30886091151397603f80811b1336249118df1031236523d6c7b50f5936266c48e5c8e371c6c4305231810a02048645077806a019483b885aa45f1c6425046db8d8a1b6a916c0250182050a915c0c301720bba914c717109d45fe8bf870ca44f469c24f52258d6e1b2c42b8de5906620fc34e85be9b1337940c58d88a447060c0c28d669b3306246cc5221855a092a111ca9f15220eb454242218442088c35a521f80f60a5c39f521d889e0e641e290ab0825486e07a838105d548662e983c2a42f03fc3f0521580fa1144417521384aa3b7a908c2a5039240e2907c57b0ac9483607a920b839e034a904c0f5240f07440694f2387e23c8a902c6490c61480e15582832403085413851ff8c7a47028fec6090b8a47ee7b686cca3f30cfc1b75181891a46027efc55109ee12147ef51f78852109c6b44fc39f860c628fac33f05963dea8f9c6850e2e21727e1c1cf1f85454e8a983bea3e335bc0a78d58a3df18e432684229f871b1410584ff1f8547b6287840ea3d70a6480b51e98bca091a0b2c1bf01fe05928f3c2af06c947968468476a3c741dc04551e1905a21b2878c03f21e1477e04182b501a5477626b91db8c9a18ca8ecc2b904891d161f9849d0e8a01928ebc0fb01fe356a3a2c745023947561bb91d48fc3013c3f051d585f60d7a8e9c2e30cb6025414951d181a202fc123801d00e1473e33f82daa35b116c8d650258372409409f51cd83aa0cac1b151cb86561c528e4c28f05eb03bc05142ed85ea02f417651c7871a069437c51c58aae02740d951c3855e0d9a4fdc9fb06822d9a8e0c5a10b7d46fe2a686f8a37b15348b151bb8a9a12a28dcc48d0a4d46de0818176a36b0ad41b251b3890e12a28d8c6fb235f192437c51ad873a0f628d5c6fb0df146a63288694a34f202443651a58dfa1be28d1c547090e12aa8d0c41d228d467e0b890eaa33b200c41985bd0d42127a8cdc53f076610ca8ccc487095d465e0b881b0895b121425651958e0a164a8c9c7010b39464624284aaa31f09ac19a518d8b5218c28c5c70503fe0e328c4c3450661461e2a4841d0a4946162a59180a3071dc4436518182e2149a8bfc80509410d8e15a8362a2fb1c0c37c45ad8b5a16ac018516b8a7a45aa8bdc4870a490b9e16f82e6a2c314cc8b05067a0ce0dba8bcc1fd03ee034a8bbc2cb04f9) (ReplayFast.packedGroup 6 0x14cc29f8c12a75f20d43e553ad876646729d5c6c50d694ea62a78592a74f0afc32e868ea7234e4441c53a58a7e213a82cc5a10d7a416283fd07f0d294e8e3e8906ea74303d488c82eaa44f1aec913539f90161d740ad539d8d8e0f44267538b8d7a4e2a9cdc049014d4ce62a59338a7331bec345539781a202fc175938e943b3da413f4a1b943a4e5c50d853b14554e5e29e85431801287629f85390a8228729cac04901414e4e0f39032a4e717dc93943718ee61f440f38341066a0cbc0ae834522ce0dc404382bf05254e4640484a4a71f117c348538d892a05d4293538b8bee1b329c4c64325ed469e8d384a4a70f1b1c2f45385864e1ad29c1c32f03aa05e204dc09b05254e0630d860315614dfe0f381e3136d4d269a48a0aa6fb033c1b2482b8b0a20ac3654fcf9f9e145a957c34726a9240e9578902a6d718f49b5537b8d4a145a9bcc48f006141f683e8fd6a6ef05748b053758aae110a9b9c4a326e3202441c4f759eea45827dac03b1f694dbe0e9810902f14db63048684a6d718249b4c83f26cf215c3685365848a17b29b1c0310606353624886b4909b35344265361a33a215a9afc6f50d293c8e07490969a633c8c698535d82321b3a9adc7010b314d66066820aa6af20ac3685355a0ce3d729a9c1cb01a54d46172930aa69f18f4378534d875e47f29a5c8570d954d260f2898a831f079c0c753478396082294bc0e3252d49e627692788f2b07043ca4121807e048297bc5f725ed001e0718006a52303c485e4e979d2e4a428e7c0e9239d48460289210a41f112c9074fed867a3fb289fc0f5227d490e2999242a50f070c94352678a92499a90cc457243143e606e90f8a41b0abc906515d807645729a2c6530d29449606e912484bf0a8412f487581ce21d2439c0e510e521ae029886a91671534459533b8a964cea984c44726114ade0eb92b6a687075c97752e380764b8a958c55725614a9e38192a6a683153c46d51ff8bea47fa8f4c2bb23d14cfe0ee9020a303152c8c0514b8212452a42dc0d710b54636325918c8a3f075c28f48ff8dfa23fa2cdc1d70b353dc61598f70a67b174c384533b82e214a299cc1710a4e1acc19a5337856e034a99ac32b071d4cce2818592a6632164366526f83fe49ba997c4f909514cb62fd864523811e2e12c91c110661e2a090c49d02411cee39d8001001e454a995c21304914ca600783bea64f18f42de51efa3de18ca858c0e10e1141e680680649f870ddc7e14e6182a200dc83c4d9985f60cc2384d0b10e11281e23281dd0aed1a4e108869293f727ec19c833d140d36366c68d991cc112ae2a684aaa64b03d42ca531d8c164c72991c3e925cd4b2e96585fd0c2e2a22965ca8d0c022fda6a6d2cb1a994c8607982f2909b4b2c4268d54a5970fa4965531fa63a2fc430b8a86a63b186430a8ab4a6370ecc1d78a82a6332fe41d68c20a3c700d48f1451f8222147a09fc753027d45460759150a62f010c7c75315842a08ba989c4870a4d4c460eb91b69fdb14dc7f6530f8b6600c2986c53909be4892985c7030d214c261cb8427081d4c1e19a8366a3c7035c8f180628a4704442918360a06307340769030a56f117495b53058212414a981c64d0b6a106c318530181ea080c10582eb05e64bfe2a892fd8e024b3a3ebc3ed086200f406e8449072a0f7c3ef90350fae1fec1db84e108e94bee102916304054be632185bca5ef1af42d092750d994bd63218f6ea56b155c0d952afa55e4ad2979c5330902127a978c11524a94bbe2908178a5db0dd41b24d8d8316060c6c652e9838e04ea95ad2e925694bae165833f06e54ba602d92e787e20fec79c504581f6411438f874d10c94b962a4843ea5c7062c06c808ca18b00fc86252e1a57a142a96fc485095d4b7618788628e23217436844798e2211e296dc7190da14b663ab88270ac94b5e35986ad09b14b56070824f05324b4e41787e10e3e000c03152d184223eba81dc29f20754b3e32a86f8a59b414411f52418a664902965c3f907f63d12353c6cb0d4e2152964c7190d954b1e3f190351f5240e4005813aa58b1abc35484d4a58716842de45f1854a1e1a2f6c5f10d5217b2960c55323214afe0dc8d589c8339040a58ea6a57b121495dc553095d4ae620e8630a04b0c3c1529024a56f14842bb52b580b64abc02a8d4f25670fbc6a152b18cb6027422152af87ce0fa402a92ad87ba352a90bc1bf242d32e62a386f8994b329465d8c9f030a32e2652d2ad194a062467252ad8316060c65152ab8a721612858c015000a42c2954c6510b8d4a9e1728390a54b1c7c3ee83be9bdb1b1418b8deca5471bfc18b86da9ea30b3c1b94f4799aa052465f4cd79a62053466b4efd84861d4c0a04efb8a92426a779cf471df63bcc2e58efc9e8f3d447a385cd1e913d462e785d31ea133e667c825119f53a5e12982551d2d4a8614182eaa53f152c37c529d9c1632fc1298df8a537169c2f740078e4a1f8c1f483bf000e0192384c709047d431606e81c30312143c87c90c525194a662a581b287bf0e541ef83bea52f11d4874d0e90ff549f6020927ca52b032c1ec529388c60f62948cea3049e3a72947c0cf017e082a946c0fd0312059a28fc51f06c14a2e10f8244a513027c7bb80a2a50f143c0b4528586ee0cba1d2c48f074a1ad2941c52109ad1a4e14f82428d1f))) (q (q (ReplayFast.packedGroup 6 0xc42a6bd17504d64f1a8bac64f22e9063e1a0818e800f112400351cf853a473aa43c1452a2151d632494d6a29b02748a6526f8a9651d251bc70524dd28a651b8a28a4cf1934933515d81b245728dcc54523714b1e2a59486a04b0144812501f809e407a21ec04f258d10ee21e86f7087554460dc94b8a2a70fc401c806490cb1e143928063000a08fa001c14b000e0fa47d488650026000c8a9550f80f2485aa86c0451fd14ede35c93b69bcb1ae46f2550b85c60b7406955098a6a1c32a83c04300e1541641985c4aa071f143345067a0ce1b323b7c53709020464250876f1fd954061589208a9ff079c29e8584a7bb020403f93dca9fb52dc269467187ae19c49c354fb8d561ab408953f58182030c1b293f4a9f303ac05154f78b56171aa7ac151028a3352a79c5e30d6953c60ff9154a9df120425154ada7be1554a568030a9db02f49ac54eb83960d82a5ad4b5178d53a60e781aaa9cf00c40b693e2a9cb05b408954a9845a52a2a71c19729c336640e791b4a9bf19bca648690a37315a48dc54dd8dc21b8c5bc54db89163de2a6cc489095d535e33586329a9b1b1c6a654d58102020c19a54d38396082a9eec0b901824f729ffd3ff186614fc60b54d18aee4adca67c1dd066153360b681250361532e07a820aa90f05bca4342eb81a20baaa64c2ab056218caa63c2ab04e15316163825aa027033480954c386722b6279bc57f1e6d0bae05f82eaa1f300f487c54c18ca252fe3818694a97b0bec1864ddd88622f5a66fccdf1bea331c0a58ddca97704ec005882ea97303ec09d498189be2602716c237151d337e6828cdf02a238b2682c145028e34121d1c3a30845529619f94a4a96f11841ec48639d76355478a8e5510c63be2a5acb85068e2d829b4c6b726d152ce328911a8833106421c54b18a161342a57c557083610e2a56c12702da4fa2a55c33b067e2daaa54cf79293e049418654a794ce29cc1a38a80a94b0b1c13b543da87250f2a51c3e707f634baa50c1250061527e17e82ff0061459635b93ef22c9527626184b70d69526e7858d41049e3bb296ac05125a9526634d849ea7ff14e429d8c0aa7fb34cc9fbcf05049e3b7a96eceab1a66391478f8f0525ba3b7a5d4d49927fe4ff25c8d3f717222ea426e8bb4a7ef4fdc27184df171552665ff8c4109ba315aa4bcf1d1e060dac754473b80a61ceaa4ac1a70df1524e5a88b771eae2eaa192c339064952162a891a4820b041408386b49a3f521476382531a3d45362ab914ca9234b2c5458bf50c0a2feaa47c6f503595236a1a91ab0a96108aa45cb5f068e2e0aa44c10b09a91e56108879498a32ab411b8c50a90f1254293548584a2095468554838c7e48e2889c35922255206327947f8aa2458a048c09105c60a4a9a8d3b126a151f658884e712ed51ee273899c8a2712042998512a8f31b1c2f544cf89aa448c26754778d7e2d7aa3ac1710a5551ce8358404a8e302f405d8364a8df183c308860915152d16299853f1689514627e9450a8db1ae49b5546b8ad24602a34c6fd09fe3e7aa33c5510b39144e2898866a8cb509c14054638e02154437c5461862e0e32817d02f1075517e3f687f8a8bb311ca2dc6c30dfa142436b54598d06410aa2bc6c70d6a4c3e2d8930ea8ab05c4198545389ce26f2388c7110b7d51461e88402a89f194c221544d8f361f22a25c2c904b544463819110a89341a423a54478fa61caa388c8370e21511618c830ca3f30cfc86f91f8a8870ecc1d78bcca88320ec3c88f52a87f02dc4118562a87b310c2998c32a877026495a54398a7214c4615543789f64642a1ac557285150ce1d78c0aa8631b142808feaa85f140436e542d867e500aa15c1471c7550a632991aaa84f1e8441d542589ba0ebc9795423846e175aa10c33f1ef542be02d90ae9c3715540b88e1aa83f0ecc9799371a6e21712a0cc2bb251509e616386f11ef61e841a2941904f150761638f52a8370d14a0cc25d22d9505e1678adaa82b123c1e483a6a7470cfc0f593a30de1504e12e827aa8230b243425377881a4dda289cfd10a2546d619a91b50661503e1658684a81b084c2f7540b8de60e42a03c5a7280d50163639404a8130aec122540787a24e1aa02c3d10bdd500e0f58372908f12044235401835a06c407680a2a7ff137c27184e713254ff661984e917c14fee61984ed13654fe61648278a7ef2e8c2748b88a7eb020401093e2a7e73aec2bf8f4ca7e34f7c19753ef8d7e1af45ae53ed8d6e45929f5c6f30b8d4fa69ec833127cf073c0d653e5855603bc17753e386620ccc04193dea7c3020404183329d6315ec2c18eb09e673abc2bf8f32a7bf0c041818030a26f020489b53dd841606ba9edc0d1017e0bba9ecc1ad036203b410553d7865e18ac35a411d823a1ddc0f853d58ca246aa9e9c48509f612a29e8c65724c54f3e0ae8516a79b20fc3e48372831f14f40c753cb8aa64f2604c8442a2e71adc8b953c78d620cba9e2c611153946ce2a391b2a78702248b353c18d8e1ad29dfd3bf182e150c52253bf8a7614f451353bd8a8e121c9ddc04b095d46260ae9188a6a330ac29a8c0a985319549a84a29945214c429b8a2a945330a429e8a28a773197415f8690a76f191441f48c5918a20e251bc541146d3fbe2ab8feea76b190c1d99226a76713741d7849e946f14cc29c8a36a763) (ReplayFast.packedGroup 6 0x30c0428083110d22a62e7893081ff030c0608083010203fc45486ad260d22a687f80c3217d1f8e0c281f081ff172444d808500fe01d40418081127648b446787e31c3a03fc6508cd319c2337415084550732014c06e903690d740d41e047e3919e0314060808500fe020c04081650fc621ac6548d1b1152248486548a98106021468d807f1952516c4548d1690d71724042807f01020a8418e8ca319e221aca2d8ced115310ec1f388f690d702040428cf10732113c0b28053018a030405c80752196152c10283c519ca1f9cab647e382ca031401480c10042021400c80810fc6432c37a90d327c60f9c46e47e3810a020c040945b0a8a14ac35983e7066e23720b2c0c5018251a42bb40ff9152233c2e4807f0106020407f8cb319ea347418e87e30fbe1d840b28189061633223f1c0851aa20e6422783e7078103fe2e480850106020422a80ff19e2346c18e87e3078a0e546a247e381020214678807f0fbe1d8480d816481ff172403f808110d61f7c3b087e31256328c18e80ff250d1f8e43587e3104611540e280830102423c674492b8b9221ac81a8455038a014c03a82a101ba40e2467c5c9010a020469d8ceb1256233c69f492b810a34ec03f8cad1256516c1f38d37087623de21588f69257021469d807f195a03140608081219615dc490c6f50a92434c1f3842911ed233e287921c91531b0c06280c3010a020c01386d90de61bec88793649147020c04090ea9137226c49d86c311461b6437988d491471b0c0618083004e020412285ef0d62228c19a887c9147030c01382451a22020467780831a320304012833502860d7466d8d39063a428244dc8a3124222a446785fb0bf250c444d48cf8186009c45082471a2208dc46748a9925617ec2fa88a89257248c30088a0924324942fd88aa9203123429648a3925a228c49086130c1a2404a18892aab6f195c2e355b58caa46aaad9ca3b0a7a310aad8d5b104d24fc2ad8c03102ea4f8a99ad335052556bea5e804b2b3156b637b868aa6db18f49b654278c8a0a04a1385c2ab5742ec1c855a9857a18ca7b6cf6d0b81569e2b48592ab4b105c31855a386ee4cfa8fec63d23f9165e0ff8596a2a7038c8a955a18d7e419aacfc4630d1530be61784ed135d26e626f84e71371567626f84e71375566ea80868a87af0f5c2684ffb81d23feaaccc26b04de08baa11c6c128451a36aa592210d19565e0e59022a7af0cb42cd93d6ab2b0b3cac9c3472b231b8c19c8f7aab1f5224267528b85724a2a710ce2126221492ac6d19d2695562e11582ecab1303c4102550188ca5402ac3c41d2675533e0eb94ce874712341d1504f846e413a717c1bf036e070c7174ed194b20b3c58642a385460a7c14b8ed0ab0b038412a86832ab9022e0c5803b01b2022c32392e2823b03ec0dc811cab0715142a88178a9f30104a7c55818a9a13dc254557f8d7e4922abec64f04d60ccc19786b1021e4d0c31b54758b5e51d2abdc555095d4cbe242932eaaf319ac8ac55778316060c6c255759e36173c7694241854a0902ab9c2990b9e5542ab8c07b00f239fa99ec457267955be06b8066aadb06ec0738740aad71b0411b95108e3b3d5c1a3871c9beb1aec2a0883e98cb31946af4de9803e01c26f0cd6f1bd206146fa4c659bc206146f54c5998b23192732c18b03123992632cc65156a2afc2fa8aba98b33164ab58ab30bfa2ac2ab5c5f70c122ae262cc6050c22185c62c4c6598ca317c3008c5a98cb17ec3068c64aad3184c62f5567a17e034a6d2c24f1b49559612a806899af335c0ab814b1c85558e2a6859caac303fc09d4221844209c28a0c1d50656450270fc50d02f133ce1108714999b3334679814b1c3d548e01a8064999b055c0a68ccca9eb190431e8af086430be41904cbfaa4653d465f51cf80f601e46c34ffb853a3fec8e747979ace35646ad8d5f0f2e3582836c1b920da04e2aafc1451ac9557614b82daaab71f6c39a55598c9e521287bc6fd0b393cce07390f69d633ac47994a3f93e6274c11b8a3e8437086c1598244aaaf040482f8142aaab409c02280bd1f2154b6a96824b021a03340a153d9a7b207340d6555381e2082aaa8d15f07823ebe00780151f5d427684e8bb7131e0794508509da13a29140f189bca13b07ac0f389509f030ac484e8f80aa43192ca90554f809e014418a45d98bee1762aa6c41d1c41552e15d824aaa93111c23b49118a7a2442a17c6c5285d4cce2a687012665551e2a0811909494896304863d0d72489434c869705a555162a591aaa73f4e7c252554388ba108a58bc6b30d5a134a583c12f234525b6583896f09be25b24bacb0f162e13844ba4b0789da139c58355418b5e17aaa9fd38f0cda18c2a9ec4210a4954ee15a8366aa730cf441f55378e060e3a8b3c2f90a7a0cf48b383470ed6412419055358caa45f29fbc05d1a3e4fdaa99c5d30b9a3c9a858c299216154c60e58176a16f03a485b552f833a05e2849c04d212554b610f8248aa57071ca5c43df88920f7aa94c44f07320efaa93c10926851d1601b8744aa4b071c0a0552382a2052c6eb55218b5218ca989c5472625547e76d830f1e3954760708066aa371c9403255198b5e45d2a8bc6b30661413e17c831083df037c0f7904f00c93e8e7d192f8aa2b051c0a28d06aa2715048b9522fa45e1b2aa88c2f9068e)) (q (ReplayFast.packedGroup 6 0x357c3308d628ccf0a9c2228666a49b3e4464f523d81ea015a850c4472141488e1fa8d68a43b17248fac2b31ac201ec1568d63057635d4027829501d2113433f9252a37f0714027830f1dfa40e482590510022090a77ec00b001a3bf2791c67f1e4544de1ba933ea23b052c887c1431ab143fe2648d709f07112c7c14da59b4a198a875c32b03ba54ea28fc05b0a3d43a60798d63211e35cc12890bf9fea357a847c0f11aba03cc6b184011ae635bc341814d0b0625844ae8fd38e021a5437b91928a3f0cac28f81dd211e35b429084c706c218bc7e9508f88c207748ef908f216b12e46b750a1872e1042847c0d5009e111c03e80b70ef605342c181f306d24732842cf891ac541fe3fd87f70ea252ea83bc5cf1ae5413602a80f301a540de03d82a12071406e3418d72a01712f46b74fdb8cee35d27e6c0bd017e19da775c3751ac93b9e2268d749dcb073c9804ec587023592761c0e300cd3b06074868308f53aa61ee8d689d2f0aac9504e71872e35a2737c07b25a139b66b08e6ba39a356a733c0e9054e093c1f4933c9cbb03940de8e289bc339746b08de12075397623081dd00aa477c0788d5d037239062648d588cc31734128903b0f121f1433e85cd05321982714c67d0b9a094414c8dd3001a08fc6f0d27b0f11374e14c805124a532ae2e68d9f1955369641287fc9b3f0004006900a9b1b01f422387368f0f35648f887869b0b35446b94d399a7235926a8c5cb07ce0a7433f84491aa20f043f2c7e5104a199a6a8c3951ad134fe25e83e51add34ee15e89229a7334e46ae90d50212356c0e08d6706ee51c47e14d39836e452c6ad4d1f8ba60e5422b83c49a3b42d426c4d1b8ca649aa68cc04b0265345e3228643160930b627384ed18592d765e08b81068e2d72684cb5b177a0d1c5bf4cfd897e12d435a4cf995d22b341a38ad8843f1314263821e99eb25f4842898e99df3aa467e814f1c5117662d085d899d7053c0aa81571ba525d606f904c92db25b44ba4ce7899a1ad2672c557087133867208d2c99bb10c42138d6c99a7038c8748cb29993007c1ec4cbd81ae41da65ac4271966233e46787f89967109caa44cab854e094c39b4ca7837e328e7d4813a99431b0c575c66b2a8129e63f0843d139b004c1df4933866a07541974931926224cc6558251194d24ce12982551b3d24c66db8da5196924b668f93fc92574274492ce9719f2341a48ac9211229248e358862b260d248649081eb03ca2732490ca7903c6274a48ac95d12ae079c49e490b8aee48c4069489ba53a226c665824f1c0123ee08781769137226c1288cbc91ef2d445bb8347175509fe323827e91db1924a6f45858df616147cf48a997260d0419c89f88b0f1b8c5b745858c92161c2c248298c862baa2c2c6492236136c476855b0d8a13ec414858517d62f845f2899d286a286408c8ff11fb6490a2c2cbe10b0a2f5c1d98bf28b0b267437d85850db120a6476890711da13ec7e085750c921bec34a868b0cda0afc83f890301a60b9c7e488a928e23664aa28829172522a63248519235520a65f58be115ee2f5c5b78a190d76191c454458597d62f845f2943d25e6200c414858503d60c5c5c945878b0e46aa476c6fb11f623b447b890987ce0fa495648fb8972131c36b48ed91da23dc9738d4e91ef192437d8f890d2923b632486fb0d2a3e241fd92b291d3079c7f648e3890a4f02450c79f04f900869288021114123862408119094123767ae8fcd1ead009e00c8027045d0086928808328ea0082469c701237d233e3f68410919736346f048c98a06464a443c08329aa1ac4a3a8886916322c44858531121122c629a853b1229008692680209143008445888a10c2e248a458d2230043008449d48958ca61a2a010c019004a00840628029112a009c94a90d30186020c04286f3286219dc31a48ab8dea4f7244ac8952465226e12982551bf1226618b9260912f151437c48958c9e2352441c65b1eed1c4e35686b10bd10cde32091f482cb01fc041923c81ff0fac973402181fe226c01081651146225a0b2c021115622c40b28883112a226406180c106360d1c1ae83370616397219bc0c10172080a0b2c30b00fe02040d580c10172082c2a891368043228c45580c30182008406280b92ace1c4c362816521fe24c20b2c165247e48b406180c106ca008406280b92ace021401280190102172430388cb0a561bd42a2854b0412434c46488dd066e04cc47148cb8d5e221a389c021010a009c04087130a5a1abc7af88868e2722ac01080c1018a02e4061956704a6233c1b28085010602043898e671d863b0428788e111da0d1c46547139156008406080c50172030cab38253119e48b404083651c3a0134042807f00ea234c7378e6d1b0a39ac22883eb01ae0a84389952891a722ac06180c106ca09541298021018a02e4ab3808511d23b9c7728ec90a1e0fac179943111f5233e06180c106ca020c0408ec51dd623a473848b18042030406280b90186559c45588b124b61b62458c0c301721bec17993f7116122ae45188d29137226c45548a98a7a0cf437181e72799226e0419251124a17ec306892d28ea24ca07fd25101fd22360c48d909113228c424433791062234303888881ff447407f889b1152030c01382470182020c0408d0919ce221c35893071a1a0cdc4744887818a) (q (ReplayFast.packedGroup 6 0x4246ad82e31abe042c086876900a2132c35a862b0f29208e38788cf0212356c03c80b503820b8c6af8051021604343b487410fe2208c3b280f91ae2339c6b6850f250e0c746b0862b0d6a104c1cc84cd1ad5339e6ad80510c5a1e563ca8d608ed31da46b8845508a235ac6b688278c52339a411c8cf0212356c0e082e31abe014403c80b5016e112c6b88769889213246b5470f919e35d40848d5b03820b8c6af805100f202d42ef80b72072208c81a870f1ad6347c6b4470f8212356c0e084c9098235c49078d6e8bcf17346b945df8216042422c84571ae23ee46b545dd8bbe179c35a4363853e35d422b85c900f235cc1f58d390e1d02d605a829505c700ac122429f8bba53ca05acd5f053e35841528d6705c60cac01680250046006c9ef82a71aea00ac31580b51ae212449b184cb022502d66af829f1ac20a9c6ba862d1ada0a946b382e30656356c18d82991ac6009494e8023241a357405a80b101f215fc28792870ed2209c2b142e39abe0a646b180af004a0a5494e82a51ace008c069829f1ac200ac38a82e306c54a766af82a51ace0a540578367054e35d422f8d6d08c635ac1cc84651ae20a7c6b082a51ace02d407c831b0656356c28792870ed21fc42095129a2524a1a7c1c1c7038607246ac8d5b260a359a3c4c1bd1f05199e2e682a704a608fc3c487c50ccd076e0ed8064a4c311341549038a4a715a41b051d7849e54728a4cd6b2292172c6b951499ad60e5422483db078240d43fd88750cf635ca762cd691ad60e542248053010a0f6c46780af08ba45246ba8ec51aba101c02a80f3209a429485482af1abe35846b385d3037621ac81b4ec5815e3fdc07a84050b163b14105514988ba02bc158904d080d42163f38d690a3a0f7c6b5451d87b6160c28e8d71089641e67608d728a3b0e741ed858309b6233c6b9840b0d063b0423e844d084a35d431484d70a3a016c263950d05fe1ad2836c8cf1ada33742238474a01b118c05782b1209a00846b95001857a37a605792ec90df037c0ab80648e6f48846af443d887a0efa09fcd73027e0e746b4843b19ba0fbc4c8413f88c23fdc6ae94b7097213246b78d59027e357c2f28d751ae6008428f8241889a090228fc0af052a0a7428f42418372013c46785830cf60fdc83f847a827f35cc12084611fee35740578021018e04fc14a82990a3f41346b1413fa96e17242648d59037204fc6b388cf1cde543c6b0851f1ab509067fb8d5d099235640dc84c5296e1724057844d1aea44e46b980c7027e359c15e82fb06cd04fe187813f0481031e1289084815f031c05781db87f635ca057c0af089635c44378d6b216a212c6af80af089635c40ee8d6703b6356418781d11aba075c8eb886f1ad6111c6b688cf0b0605348a4906d0eae40343ff867908fa10942ba84d6815f06d46f48d5d0e6e327c0578d6703b207540ee8d5923ae35c480090791ade04ec3ab8827241d41e639b8c9f10de35ac20092a0a00321bc6b580bb029a35bc11dc401217902be467823b015e37a46ae886f1ad6212c6af8051036a0a9405b877b200235640ed8d710afe3e0c33c900d03e61304929500d817603341b4836b05e6358a800c84b1abe233c15291be994f05346b740af919e212c6af8079015e356c0e981d51ab246fc6b347379bd23574467884b1abe1cdc03c80010016356c0e981d51ab2359c0a5907922911cde467823b1096357c0da8d7304a61cdc1528d6703b2075494e8d591ab6475c0348ca70e4937a6467823b1096357c0da8ff70396073c64f8d5b1ace01e415293650e6d233e07180e724c108ee2e4886f1ad6212c6af823b193e3fdc6ae8de9080235cc6b48d6f0b9a160c6ba8fdb10de35ac4258d5f00a206d44679001016e20bc41187f708ea109426b850d0aea158c6b850019096357c14f862d1ac1233e6b68cdd072e233c23a4de990de35ac06780bb1bd20f6211dd2d11096357c152823b046a359c94e900d20014b464258d5f036a35cc6b48253195600e46ba90931fb701ec03e8d610c5a35b2437c84b1abe21bc6ac81d91ace0a940e68d5d01ce3f6c64f83e908924f742e992d11ae94f76384936584a635ca968c86f1ab207346ae80e703a6356c03c81b51096357c02881d91ace0a940ed8d711fb6327c1f48f830cf2033c06685c90ced3f6e7ed92a0a55b0f748854fdb889221bc6ac81d31ab601e40da884b1abe01440e68d5d01ce07646b382a5207240d40ed8d71019e03341ed8f830cf20f0c90c85c91fb5439e1ed8d7321ce35a2437c86f1aba039c224884b1abe01440da80bb0006327c9568d6703aa356c03c92d126ca40e481a83c307b642f29b2d2d110de35749568d6703ba35c42bf844901ce212c6af82a7053e0a646ba8d611ac64d941ed83c31ad240d43fd84750c5a33729b2c86f1aba1124073800325cf3e2464f52d1909641dc6af52ad90de357422480e71096357c1529077237d21be224884b1abe3fdc0e581cf193e356c6b380e310dd4a8605d90bca01b4034034529d839e07646ae814b1ab11c7619c871c9957094c1538caaa4f716bc31685eaa4b70fec92d526b8dee1a52930cd5d1fee327a800c1cf03b207546ae90011ab1496e2259092a4a7494c063c0c7193d494e6b791f102ae07346ae5001a002356a928c28305dd198602d802101a6477c15c82af1ac2) (ReplayFast.packedGroup 6 0x2d40118025028235c425c8241193e47c409c80b3037207140df8d5d1ace356c9068d6321d60b5c6b043638072233c66984771ada109494142d7993e35bc46783db18da31bc6b995650d06095439387290f521ffcac282d708f611dc323858123f104e6016813d028235c425c810d0482327c8f888cf07b20f6c6ac80f9027604e47d48725082201a4156d3651abd0906016813d028235c425c8d6f07b20f6c0868d59016a03e40128ff70bce35746b98d690372160c120813b1aea1d5c80687ff1ac614748364141919e00b409e83d907b612440868d59009e02d407c855b038e112c09c8c9f1fee10042f38d5d1ae635bc26985950fc241fc43a857d0d8a24bc2fe891c827300b409e83d907b604346ac80b501f204e409d87e11f520004a8d4139805a04f41ec83db092200140868d59016a02bc0a58d651aba35a46b980390cc2357c187813904a6359c6ba909306ee475415e807b06ba044c1958d60827b00140868d59016a03e400d802b01a202fc222846108b6118c1238d711ada35d46af81c700fa233c1878d671aca1f8409c80711f86327c0a58d5c827335641ed85e70e1e327a002c10d1ab202d407c8005088a118422d8d711ada071c03e88cf20950016016814107b217240868d59016a233c1b18d71097235bc2ef8c9f055a04f48f883f91ac61d547d4813920061c946af8065000a090a2efcff7027e05346ae42ad86c635c425c8d6f021a04f47d491f107f21c941564363919e00b40a083d90b9212440868d59016a03e40e3844b209601e477e8d5b1abe043c2ee414182823ea43928765193e1d4c6af81391ac6177c6b442ad81d255946b94139805604e415683628ea71d9464f81411f521c943aa900307b602d43b187531ac602b409c476582821d5c3ff83db004a3fdc2008d5d1ad235bc2c1906d210a358c09c900d1dcd1d4e1ed80b526ca1d4c0334763849e475c3a9c005047905060868d590282071c0dc8d711aba3fdc64f813d821a356407c84b923e204f20a0c10d1ab203e40a0469384a6367c7b145e79fee10046538d5c827304346ac804f016a03e409c82af0556359c6b081c500f6179c467903883b71d4c3494139821a356405a80f90046009405780d3209a035407a8c9f1aba052c0dc8139203e3ea4000872503b5097e12f8d630ec6357c15682e284bf097c6ad8111021e00ac3b188711abd1d8e0868d59038a02d407c830f0bce1efc1ab45e78ea2050212fc10d1ab207141a2825d01f2057412f81690a1a179c6af87f10f2d179e05a810d1ab20714027825d02ba179c90f8825005647a46ba86610b92440c6b94661805609222f3c02b23d235d422c84531ae235b48ee86b11f71097e0868d59038a01ec02780b50eca02dc12f8d5f0823104415d8ee68bbf456c6b9441180560d8e12383538bca3b9a12fc7670f861e643b1905104220c3c12f823d058e0d4a086c0b501f20424085810d1ab601e420885e706c635d415882bd056e0aec6b18d671ac2357c074831d00a2177c6b584c91ae2209c6b6928708a2405a2efc41106c635d415d8d5f0bbe0adc6b08211016a006c05e82b11ac6198483b823e8cc3093c92645df88220d8c6ba82bb1abe04246ad82bd1ace0adc6b0831d042202d4411436388220d8c6b182ad1abe01442f381091ab601e405a86610bbe233c39c46618212356c20883631ac60abc6b382ab1ac20c741568d5f042202d43ca4363821a042c01586611abe0d8c6b588718bba09221b1c6611abe03a44388c9f124604246ad810b021a02d401583630491248e12a8d7290e3104405e911e8fe309446b947a587fa35ba387ccab1ae5198622685e701d238a46b945e78822034405e81091ab6008c01281c3036e07046b88d5d1ace3e6c7fb920d057235d464f8d631abe179c7338d6a8bcf02bc265c6611ae510460848d5b0e1e35ac20881c321fd10460128023015e104406987a51aba132c6ba923d1ac619fc22680d505c6357c0848d5b00f2179c6e947a5899635d422681091ab606dc2f384cb1aea009401180af0822034c06a82e31abe014403c80b50f49179e2658d7505c6179c6af470f899635d43f88025004602bc20880d301aa0b8c6af80510212356c03c80b50ba6115c3878d5d036e1e9639f88250cd11c3e06a8ff71d524cf464f44cb815e1c3c6b38109021a042c26589230d69132e20888710cee19e4057810902161c3c6b38d1f1ada1fc4012802301a603546ad80b501f20d9c1b2831b06d23f246b182db0f4a1d8494384cb1ae121c60578109021604343878d671a3e35b42e4913910e235aa68fc62d260d21c63f88025004602bc20880d301aa1c3c6b382e31abe04246ad80b501f2113c4388d711a3e06dc6ae8ff71d521c2464f4d1f9a7e5542438c05100f2070c05b876522511fc6012841105c6357c331c7691ae510464678d39088a02fc3878d6705c6357c02881091ab601e405a873f0e8220943f888711aea104422d8d6b0ba636146b186630cf23bac17944118212356c03c80b5088a0b8c6af80510e821fc44388d6d1aea111403c80b500a21d043f89039206a1cfc4128d1f0a1e35c42308d6b0ba60e6433183c108da104268fc44519cf39c42094871888a118c232845f1ad635c46b6850f10e1208e3c08795a07e098a3b4c0af04a2094c6b1904d193d1c3e3878823119e))))) (q (q (q (ReplayFast.packedGroup 6 0x154002820f2176358c1288d5f1aca01141098031073e0c14438420f9ae60084057820f1abe097c6b180f32149097e1078d5f04263fdc6ae91d91ace06ec1b5844d1ae619f415f865d0d1e229c4528ffa847f1fac3d1420f9ae6008428f8ff71aba08fc6b881bd04be359c1568d6301d219f41078872855b08fc6b88ff71aba06f422c8d730042147c02a80af01e642a46b088cf1cdd097e22c8d7300423fdc6ae80af1cba358c157904c847f35cc010851f1fee357411f80b30376359c33d8de0847f35cc12f8d6301d21134714420f80a235cc0108055000a1e9c3d190511d1608fc6b6820f073a0114018425f9ae6008428f8055015e03cc854904d1ac20abc6b3825f061e00946ac425fa0761e143e087810fda0014057878306ae356c18d83610a1a14846b6845319cd09267fb8d5d000a21cc8298d6684870a6422483e70b9e3b043fd903520a244120edc449037205341f281db001e29e20edc14d07ca076a120c45f0562413210fcff71aba15fc2c1900b1ae1076e0dc843c827f11241ee90e482773fdc6ae844908ca35c4754857f20f104466b58d5f0532233c2228d851aea11946b88ea91f0641dcaa8410d843e092207cc24f01d20014057872300d2050c8f840b59ab207143c34025800a02bc0a14023837a4852002c0051ad6112401180b51ab9008e0028d6b03b6357c7548025004603e46ba81111ae254046b1810d1fee327c83b90b0821b03e46ba81db1abe04446b88023004a02d46ae8ff72a02327c1278d62816b03e46ba8fdb119e076c6af80051ad604346ac804f016a006c0dc80032072327c81a813e81f3233c0028d6b021a356400d813b1ac603e46ae80031f6e327a07cc0f90276358c0868d5903b6357c46780b5000a35ac2e991bf1ace0dec07a8ea905e6486433c87e481f3076c6af80051ad604346ac80b5119e03e46ba85d3237e359c157824081f3076c6af810d1ab202d407c82bd056e359c6b081c5061e42ca0edc2e30cc204346ac82b91ace071490e41398af211d2088c1111abe04346ac81c70056092490e8244822304346ac8111061e04e46b34111800a35ac0888d750ba604346ac81c7016a03e44678efd209504e609c8d63000a35ac0888d750ba6076c05792ed1ac9076e0868d5901f20aac1578d611ace0c3c0ed9524822304e46b1810d1ab2071c0888d5b016a03e405782b1119e3f6c8258243061e35746b3837b01ea0d740b68202848704e46b188cf021a35640e380b501f21f84825955f061e40046b34139821a35640e380051ad6013c05a801b01d204e464f813b1aea3f6c3a087e7027f439c039413b800a36146b5413981d204346ac81c7000a35ac05a824f20ee457c7d783c48223044409d8d75021a356403c80051ad602d40118025015e0ac4467813901a6413407a8c9f1aba052c2249216827304ec6ba810d1ab206fc03c80051ad6013c05a844508be1d046b687e707323aa41df4111821a3564057815d29f604ec6ba8d63027e04e40888d5f061e359c0128023005a006c0158d3b26c60d9a09cc0051ad611246b180e9027104fe074813b1aea04446af810d1ab200146b582bd1ace0c3c2248138827700146b58241027e04446af810d1ab20abc6b3830f119e04ea09fc8cf000a35ac09f82419b0a358a09fc10d1ab204446af813b1aca0c3c6f48d66827700146b58457021a35640df80b500f2013c3a087e70e7e400c0888d5f0ba603e480f8f630486361400a8d6307820f6c03092e6822304443304139821a356403c81bf01f202d48254111821a00140ae811105760b8a088d4fb0e2617a43578112815b043c08885dc800b04ec64f81390b9200140868d59016a008c012813f1abe0c3c6b38d65015a02ac0e381b9037e04dc6b88d5d1ab611841bb91cd241a35846b18211049e08fc80c871f00d204f625c87a51ae502b60868d59000a04fc6af8d65061e359c09d8c9f015a04e42e480b5015e090409e92ed1ac504f60868d59000a35941878d670276327c09c85c9016a03e4074824f027a0ddc6ae814b1946219209ec13904be176c2f080b5015a172409d8c9f021a3564002830f1ace0904016801b0046009401580af0279097e05a80e9015a04e42e4813b193e093c7378d61021a3564002830f1ace35d41568dd304be01e41b48e6a855b19fc6ba425f81d2374c16d800d259a1e9a120c2af056a358c6b080e9049e39ba09fc13b193e02b409c8005021a3564027802b0bca419410d82451aea35cc6b18d61057219f407482551ace071412f921f068e1ea4aae413b82721724002810d1ab200ac7fb8d5d037204ec1208d66827704ec0868d591fee35740dc80ad0272008c01280af079e43a46b980d3119e0af415782b91aea358c7148d5e8277006c03940ad821a356400d80ad193e0ab46b3813b027d0ab605981390b9200140868d59005609061878d5f23ea091209fc0ad193e11140868d5900460094057813f01a60af4773413fa1d204fc0a0c44b1ae104ee2f38072815b04e4002810d1ab200b400d8023004a00ac057813b015a052c2268d651aba35d48f485e10bb6357c1878d67057a0ddc09ed36306b904ee2228025005602bc09d80bd1ae609541298d63214a357a09dc245055902b605680b3027217240868d59016a03e409d8fa910ca0d4c6af4139805a04f41ec810d1ab2) (ReplayFast.packedGroup 6 0x4f60128d59038e35c40df8d5b0022031c64f813d1ad2406c1b1413d804a35640e38d71018e04f464f4069800a00946ac81c71ae203540638c9f00d23aa41fc90b51ad5083e07c8d63004a356406392d5193d03e6008800d1aca0dd407c814180f601e473640f9804a356400280f51aba06e406a80c7193e01349694011800a02fc05e80b90cc500360128d59000a03540638c9f1ace07140068d6301ea35740a5814101f2357a006c0c7193e248c00280d5018e327c02680251ab2359c0e2800d207241443a881411abe0c3c10f80112501050600280bd204d00366b380251ab2001405e807b001a358410a8d69041e050438f90190486087e187823c841f001405e80c7193e093c1228d5e8283031c1538c9e81f34d942f840c98afe159202cc5c9078500161248d6b000a01642308f831ae101661078d67000a09246b5805b015e01646ac81bf038e356c6b880811f36132c6ba4059828209246b580591abe03240638c9f098213246b78d7107f215ec07c87fb20f1083e00282491ad607140e4820e800b05041248d6b00b6032402c8d5f0532031c64f824f01d2001405782b31ac235a401c83f1054e424c38f807d001a40646b6823d08b6477c10f42b38282032402c8d5f0532031c64f824f01d2013403d90390e460ab66b482a780720fc47614141889635c406480591abe0a6407480c7193e093c1538141016a359c1248d6b00b611342238d751ada02147cd41418282092425c8d6a854f09246b584c90281097e00280af026e443a124c0c900b2357c14c80c7193e093c07483e9089241dc384410d8a3205e202cc05904920aec6ba80c90cfe0afc0638c9f1ae61a3c12a83fb1515016612482bb1aea032433f844d0566358403d82b91ace0a54061805901d2084c12f8d851ad635cc1538d7107a20432153c0c7193e013400281c924b620bc01987f705c5097e0638c9f12460322124c059015e35cc01080d30496031c64f8d7307f603243418255057e09246b585e5079e1a3c5454249819235443398d748193358c0648d72843f359c187910e83770aac928411187d23b0a064c0c90b921cdc0648021015e17342e78d751ad60ac485740c99aca04440dd80c91bd106ee0638c9f00b2357c129805b1ad6233c6b382a5089206ea088c0c7193e0444129813a822304446ba8021018e327c057824920ba357c2f682a7043e42a40698d61119e0abc03d903b1ace414412f80251ab20714187844d0d25097e0638c9f07fa35bc25c844d242235c2124c737022235d4057821f21523584467903b20321c7c0638c9f2446031c64f8067007235a210fc2a7018e327c22288cf037635ac230845b1ae235b433d83fb1b1a199c0e181c90422356c6b38d610656480a0ddc3eb0e11044601080af0562034c0638c9f08be35b42318d6b21321f9c394903500fa11946b8844507f6233c1588111027741746af4111818e327c00280af04a648440348d67223a0d941bd8d5c818f09242e4821f018e097c6b140c7843e09242e481bb1ad6031c6ba8d7300420154057844907ce1a0c08882bb01a6117c09d8d6d0ff60e64435421f817a087c121d0271abd087e0dd8d6b1ae60f9c22480f31ac6035405f80bd049217240108ff71aba1da414c821f048509260dd8d6b1ae600847fb8d5d0492357c2e782ad017a02fc06a80f30ed2358c121829908920f9c10fc21f257e5542156c1bb1ad635cc1248d5f0b9e031c6ba80211fee357402a80af055a04446b182b10482034c6b6844907ce11941cc8d7107823e1443a41119abe06ec6b9802100aa02bc12882d70222034a16bcd7304a206ec6b585cf018e35d47fb8d5d056e0af46b08d6720763ecc43942ad837635ac6b982491abe173c12f86831ac5097e0dd8d6b018e35d46b980211fee357402a80af056209040698d6d119e11241f38465073235c41e0857f206a1fec8fb84748493031caa58d7483770ab46b980c71aea40346b181bb0d0602f47fb8d5d008a092c6af825105ae1ff43d488730492359c12f8d5885af0ab46b980c71aea40346b181bb0d0603a42318ff71aba0b5c1ec83db211e21d410742e380620b5e1ce8d691ada0fbc65942ad855a35840638d751ae6178401080051aca0154022821500620c1489942ad818e35d48068d631ae617946af82510b9206ec3418ff71aba40ec82887a710e609246b38d59008a097e87480728377031c6ba84631ae6008402a80af01a63fdc6ae80c71aea0af46b381bb056e358403d900d1ac635cc15d8d5f04a2014414a80e90d0621cc3d387a320a220bc856844b061e083e7208d70818f35cc0108055000a031c2e485cd0b96357c6b588cf089a19ec0228213049600c405e8393073a083c6b48d6d07b632d2107c07123a23322063c0c71ad635cc6a88d631f12031c6b58d731aa2358c1f3867b119e3fdc6ae8d69027e452481a8d710ff63b146598d6c818f083c12f8d63055a19741078d730cf6097c6b182e31fee35742308d710afe0b5c62785950802031c8e88d5e85af19741078ff71aba11846b8857f05ae314a171cff71aba11846b8857f055a2ae455482d7a6b61c04ad642ad879e3e2212fc20f08b635b403e8ff71aba11846b881bd0afe35cc33d88cf088a197415f829d0d1e097c45291f708f1097e05f80d11ae609446af824b079e42f2107cd730042)) (q (ReplayFast.packedGroup 6 0xd1c7ee956a8f5b3ccc3d6956a8afb075c0bd420f8902057c371820f22fe15f43b447b3868e1ecc79948958cd622527f6c4df24813fa635e86050d993f9652284df14693aa630792db1d513f6e22f84229f73093c1114cb7829a32da7dbc63f0c7a307a7d9c2670c693ebea5b92c49f132f14599957f15013e1633a91589f0701e42878451287d3bae7758a109ed314f49c94f65868e40ca7b1cc6b15860b3c5e34f33868e0c8277eca350a7a30ca775c34713e93b9e6fb8cbb04aa37ba752cdf72a2a38c2600c6830cf63a924cfcee718022f24275899e9dcf3b9c5e684e113213b9e26e84e513410a8615282a11d7d3b164dd898d03ce2532761c553222d1f8e0db87e29d5b1904a074cef8c8633ba470c53311c1076e07381da9d5314e49d945d98d7a1762745c0e12ac939c622690b69cdf1924a9f4e6d8a7a45a2735c24f2425399e21390a08b2f1c142cb4e5d88924ab2727c65b1fa90a1614293e49c8f0a247f24241810a0902720c0d72a4538a601a956e9c430524a954d6f89f212b2014c0291add37a62a3917a8ec7068c3b14765832e1d926f0c6492af1374e03b91ce9b3f1214ac0417f83a605fa6c6c0552a19361622e94d09aeb1924a464d73867e4f0a6b8c643283d34160a48d049adf00649fa4d6d8c1e4e026b5c6310c6e118c99b4d6980963fa23f1c0d90fc506fe0df9560843f153c10f859c821b075c081819f02190df61be86f89acf1c049d44d658572092a6b1c53b0766137cac64d6189da4d5c7f84d5fa6c21b426aec6c509f61b5a6adc65522693566360904e8137196c196809b27bd35462aa932e8e930aec81340b78e9202da69fd32d275e41ba69cc1eb09c24aaa69ac6bb22fd347e38294669a3747cc3664cef8a7e4eb2208c6bb0821339e08c922e8b2f15442cb4cd78b42508a669c3430c821c32664c487277a43ca1b1c70306c532ce32093f8995731240af8a4c994f3ab4723814b1a690a061a180890a863da41404ca38d721aec5ed4c9f8d8a31be1d186b4856f18dc31882b70ced31b6acd8694989f169c9e04c2f89aa04042674ab18436092c15c832e952b0abc17780bb2385287674c8e330296342a4fbc2b9048d277610d916d066a0ae40ea836493730b3c78249758912536a491c64d1eed214637182f910a124762469186919f112423b48a7807a0edcaad808c914b090c357954c90e73f24a9b4871a1b643f2435c60b0c122ffa432c703235d000e22480028d1306e40f846878d121a1c37c482782a643c2412c487083a388425748238dfe51823fec7fd13be0ce44ee47fd867e0cec4fb47f186860cf456b47eb8d76469a3f2c4291a891ea66be8e4e84471ea41118a948f87007401581328f8302f488c422384461ea41d58a868f7f04ac092930e8f534c6c11147a781da02923d2c6e32a711e8e26b84048f330d1c5c94123893a048a3bbc1531e661ddc878479781fa1d123cac45123d90446088844925491e1e0d7804703591e16025804903611e0e386869d0b79041e08393788f0315bc2ca4769867a460c7f64767820605e23b2c103039605e23b1c0ed0eab011c050475384562c4a39fc2cb0e6f0b1c5604727892a124c7bc470f8e0246ba384c7090bea17fc54347099512182c55846938c9a4ae233ec63d2699199e0178271056e4c0a331c5b70485198632a8d1a80e7011403945fda8ca16fa2f8c6e3067a4fb22f4c6530e023d922f3c34703c656822f2c61724920b3c83945df8cd654622eec7030caa0b9434a45d38cde44222e7c3b325f1172e34e8f6e8b031bd422145658da205643ad885e8a3f16bca3c451d87a24a6a289d2910b39132e35f8b5288231504208447987a213f42684411823245fa1fec9b9185d0f3e042845d240d0e7e626863d18a90e4e0e5958886c70b941c5435d839608121abccd719dd0d4e1a186470112150c50e42e38cba548216bc64b22350b5677c830f1ca90ace35486ad04d6097c9bb8334855b183c2e242a7867e4eda12fc64f04d618da124c37906c9090e20e9120847b1bd410fc6f30871083e37086bb0a25064e22581c9105d050615e920a827b040ca97413b808644b207cc6f50365031e0ea94e8816b039c89340af8cee117c31b406981be000a008c417001b19348ac4005818e004400280f70276359400682a51ace0a646b18375000a02f40578364804b0a0c1764011800a03d46b1800d0536359c14c90be801b009400280d5018e327c00684491ad601a409e844b089a00446b88d751abe12e405a8d652b46359a034c0691ac6031c64f824f01f2357a09ec0c700d203dc00240f980220032034c00d016600946ac800501aa02fc05e80b9018e327c07a844d1aba35d42258011029635c46af8d65226e359c33185f08023084c00280bd048e11346ba84490bca35aa006c00d217e00440638c9f00d21c7c1564069801a031c64f80251ab201a46b2814b1aba0ddc008800501aa013480c8141105e097c0df90ad1ab6358419590f480d3004400680251ab2001406a80c7193e01346368c6f01f2358c09e836900d21c7c3928727043e1dec3d48d5d05aa0b6c0dc897503e61904417853d068601e40c940698022001406a80c7193e018c0348001041d087e1bb8d64827b03e46b18011001a00946ac80c7193e050410781c71ae201a439487ff027a35ac733933f1ae9) (ReplayFast.packedGroup 6 0x29c28d848d0825146e5eb83b30dc22f942c3854b143214b428d87270bc309ac9e3825e8a5b36642c3441397c22f5c1d98587082645642c386e1215e2f92209c5870a4a19248be8b930dc22f948c28527143205cc2098beb03ce31f410480ed01ea31cc826808915ed104e3878524814f1b845f2848d0a4a1b845f280a7082615142c2852c88271494324870f235614b2053c5e117c22fcc5eb83b30dc22f942c38c990a8a104c210851b0a5a029c00e89f70d6218bc19a49f78a4a161c4fb94750d864e124fbcb4117f227dc7168c80814f015450c8bd7120e161c9ef918f15ee029c64ac08918e514b65f08bf317ae0ecc292858717fe2ea48a78bf90b5e51d436393848827015464d85250c921b845f289070b0e37842968c9702ea0cac22888710c6a007c9498c95073240342094c998a4a19243708be50b0e149c195870f235651d45ff8ba9229e2fe22f0c5250c921b845f2954528c62ea42858c988a4b01542c386e117ca446c29284870a8e456c9dd890722d21784210852127c5178602a84870a8e16a49dd8e1b22024634295826f04da4f5c2328175006219dc2f083a69c3701540b88e1b08424f8a8adc6e117ca1494243911b120e161c5f99199083a461caa68e1b02ea55f4933915b2326436c02392baa3332ff45eb9199234f11bc5f551998dc22f942b49168a2b72ff43708be50a4a151c243915b22ff136c25451698dc22f9429285472236241c2c3938d22da4ef48b445258a4a45fa8c9d54d083a4484349826d0442119436186768a4b1b845f285690a494566abe8a190e4f2bdc044939b18e514965fe91590dc22f942a2852485e3532407782f08a4b1b845f289070e4e161c3708be5271a14942108055120e3de28acc6e117ca2fcc7e08be122b22f5c34b869d17fe21ac8fd85cea3071194865511ba23645fe3708be51f822fac8c18bfca2371b845f28569223532665f98be117ae0ecc64c511b8dc22f942a2911b0dfa45fc2828592a2ff446c8accbe10b0e1b845f286fd22b228642a291a51df6192c3278bd717e62bdc1d9808918e61e9c2cc514189da267288dd11b09b61b845f2914123662f828a0d11b28f62ffa88dd11b17fa45040ee858717d62ffc3708be522fe2fcc23785a917ae152420e86930486119419590caa283161c48386e117ca0cb488d8beb17fe2ff48bf8bf30b5245048c1c46f17ad0cb62a5832ca2b745fc5ff511b8dc22f942a28bff17fa456c379917f22362fca393c0550e4d45fe37386e92449456e37386e90df2192c9128bf2865b01540b8915b230a04ac19651418a92107412191410a5145ee302941ca2d309bc8afc0551c4654f4018515b85f605c4ac38785231e50028acd33b253e189c99c514f8dca1a7493985f724e9452686d86b4a26f079c4c950db80aa436a134c22904d144b61d98b8885c70974171512b8c921a42134c055267246141348e22a25353ac0d951278ca6083288fc32b02f53b961bd8ee4a23b015409594a0a2331c0434547e58fca32ba88bc5412449443e32b90d6a07b190c85a49038e0a40f202ac055120544261278e36a20b193c319510386f21be287fc65322f90d4617c823306a20c4287ac4e70232402a879c5fb258543ae167936ca1d3151438750e78ab63fc2704c5472331016ea158e0880ab015402d84069f8b3f1428286ab0955439622483bea18f143421150bf83c64d5285bc64f0df142d63709508a16711a480a4d638c86358a7d1c6430b423e8a858c3391e65390ea8f8e42a15f0beca2a50ad89fa10226e8c12f1ba255ea7ddd59922d9316e29b87a48b7b16842fa85bc91931534464432d8d663eec71142218d6a0cb41104abb86760cf44f54ab5956a2aec62d861317ed2aee30385fb17e12ad65468ab50bf22aea389c6b10d5a1acc2f794190e2542ae19d833d13c1242699189091a9d1a3634682371a29413e2fd8f529e5b1554258471b868e413c38d8fe880d33cb479384551e4e3aac72280691a653c5e33d86831e2d42960409352957f2afca37931f17de186c5594abfa14a2fecab48abea14b4c7498f860d151929e622d83a2887b0b5cacc400f94f2003c21e4d8b80ee01f46c549b98c2e26e284ccb25058e2f12742cea31b6e061474243c388ae0f0a849c2c7059e2c8a61bc6b90d7630da834c447085211d4834808e9b5b01ec03b807d1b59423e32a90d89caf14b42ac420f867a083a729c6f30b39388e24a8e2286ab03a433f83549c47124c0184d819e5619fc7814d7d9ca236047118ddf1cae431472947a99afa1ea42188d7e9cc7196c1064e2f826a06e471781c71cc5421655f8a61059629fa23dc44d0cfe11ea83fc5450dfa569a83cc59d03a2164a83bc5a91f0b3e1415b506da8e6464a831c25f08be45d2828c6e31709413613590c6a05b1adc83148fb80f240b2194c1d5065223ea60ccbd1180a0ebc60c503f87d242c2775ceeb1405292652489d90bee2752524c5fb0c22292280fd01f07b246b431a86f7229d3ebe7d78f96a077088c792501f8b6a108431c4f23889a3c8a80dcc4109c2315a80cc0cd017607640e6912b202505fe0bf81aaa02f00dc06f815100c505fe94c817ea01b42aca94418f831e14f48c1500b8a7e0ecc9c885cea007400c60e86471639400e32286431605400632e86928edf0794270876e9ff71ae431e87a49fbb))) (q (q (ReplayFast.packedGroup 6 0x1712134c17105f642bc13481dd23691ebe0c38bfe8827153427b8592863f15148b1418796821afc0c38413063e029c5b78bf314322bcc3d788a917d614f45f787030c863b0c5eb48a98a9a1c3a3d7ca1917e61afc38186b717c215043d78ba91fae17c442b863b0c86200c5eb8fd517ca1c9e24087268f5f2f845f9947b14322f8435f88a90a82200c4ce8119094a0ecc3d748a990ae2d8c36547af8bd22f5a209c31f030e1e643d78b4111521adc0538b6f17e628645c9841317d63da40f384850c861ecc5eb815d02be55345f244139726286435f80a70826136c5ed81df0f6e2f5c321854317df2d8c8164bdb97de1eca3dbc70117c51ebe5a086bf17b60c7c454818716de2fcc50c8b9317522fbc79987b710b21ebc9c5951117f208c43638aea97df05740af91b917c92f6e18f8bdb16812f8e2a7859c97b722a43cc841394322e4c85f899c863f0c7c0c3841317971c0c5f64b638c222a3a209c187063e104c5a086bf014e2dbc5f98be117522fac29c8fd710ae2cec2ee8af696770cec9db4413863e061c2a88864863f2d04209831e895704bc8c284aa88272dbc5c98fdf17d6450419c92af03d6267218fcb410f32061c35f80a716de2fcc5f08b930672326c5d48beb1eba4abc29c885703be4fb43da93b70c860c8457b8bd702ba02742ab81ae830f2ffc55f8b410d7e0c7c20980a7030e2fcc5fe8a190c7a179e816853d0a8614dc5f58bd716762f920c3cb41063e2dbc20987990bce061c42b8b38830f1ed41908bfd14322e4c7fd81872b410c7e55f8b41063e04bc2aa841316c6136c8c84b6397fa1afc5f980a70c7a45cc0978fdf17d614c429d8be517ae121c95d4b3d8e0e3dda209c41315e52cde10d94788b2f1c1482d4413863e495c097855516de0cec2458af6863f2ffc55f831f166e2f2c0538bf316822ff45f08a190d7e18f4a89431f957e104c18f8597063e2dbc59b841316822e4c5d48b3910ae46e43da91be863f104c59b831f17e62ff431e80a716822f8435f89f722e62f5c29c8beb16771c1477d431f96de2cdc3cc8bf317fa2d045f08b930d7e0be47ae89f710ae21845eb87b50fa20c7c1b6825d057e0b2c8868af6966f2cdc5ff45979752136c2b48596966f104c5e586e797e62ff45f08c7d1f822f5a209cbff157e104c5e58b410d7e328c3738bf28827104c579cb6f067a2862209cabf17fe2d8c5e584128dcf029c5fe8be117ca1b2c31e853320c1104e59b86bf0d96104c5f08ca3014e2ff43738be48827215c40c8803014e2f6c5f18533090249049b48413022a241c5794b379946029c59e8b3b166e4daa5ecc1ff1a3d2d8e5ff8b63179751ec5f04b6397e62dbc5f28be11672215c19d88030dde33bc2409241022a2f5c42b881915ee241e2ab890690d72fcc4358bfc96731b3435f8b40966f2cdc2998b388827216442b8ca3014e104c41f8bcb17b242d45e44af395e653d45f74b2f8ce619d40694799a3d22cbc8f4879916c547a65b783471681477e35c923aa3af19149d151d5a8824cb28e8c53d20592fb62aa91ae971b18145f64817902e145a5b6c64527d92856242917c8bcf22a45b68bf1171a28544ca85e71675122e257848b0912473e1148f8b844a00c2790c0bd1f152f4e05f80cf0405104e2098bd3179d36f60b591589b7736f421484271b7536f679084311b791f963f28427086232c2894d12903611cce6df803501ae1cca8dfc15d1e6546668a593d8a30b04bc8c2519383aa4f9a8c2c6b3288945fe7ff8178a14b03bc052504fa65a0b1c41d8791209d015602a90a49c4701547114d6980aa35a26b5c0551ad525d602a897498db0154636409b80aa026a438c05510e10f3e02a83ce820f0154083517d80aa515a3dfc0550f7d21ce02a88728ba701542e9414180aa05028bcc0552b6116b602a85ac92170154485516980aa4d8a8adc05527e1456602a950aa29f0154a80511b80aa539a889c055295942a602a94a8a02b0154889500d80aa527a7e4c05527bd3e6e02a926c9efb01548544f7980aa48227afc05523bd0b9e02a82e69c9701547254f5980aa45e279fc0551f353cee02a8fc89d1f01547bc4e2d80aa3df2069c05501a500c602a80309c3701547ac4d6380aa3d7a64dc5510e1d32661a081e306e5325e86d917497f70c64a5e4bd38c8618f45e94be997f62f542378be895e7191431e8af2979714cc29f8bca905319144144c81889611d263ec6090dde0ecc4fb86990d3623149934c73a44e1a6c9f64a898a7e0ecc6b186990d36231497c49f799de4d2a292c4e70a49241e04e914d036210349e7482b906a1a842df472790a216ec97946e78a664daa2c3c6bf205914b60f5903282c718442fb8a8882c305840b190148a4b33bc9b3451b9e7e3cec2878e8e882718fc3218bee814f1494a5985870826146c8b68055014e1b845f2852d0842161c2098175120e09bc9de80308a5b161c3708be5082605c40538de90a4a37845fc855b1432151c324917d1726121c5f986e70d2e234c8d58beb17fe079c2fb917f1055146e2c386e117ca149405385470c9245f45c98bf30dd20d1419588d3235651d45f58bff17f217dc93c899c8827161c6cc86e117ca029c2a393130b0e1494324917d08260cd4358933f0c65104e98981dd0a8e19248be826d06c9029e3708be51f822f845f986e117ca) (ReplayFast.packedGroup 6 0xcfc52852799fea086c8b65257849e3c028cbc53d26d12d96356920c95a30ce419f8ad095bb2b7419d8b64975f1f04725411d81ce04724f7c341067227ba5beca0d03d62902505ca0b26fe4d245d74b638d662df24d1c5a713450c4e3648312956b228c5b141878d92061a3d6c3390f592a2626f8a8882c7058c55a447b81d211ea83fc4ff20fd1c6e35e871a8b971a5c2e540c988960322001c0df000525d692b8974a23f075488f45bd8c7a16f28adc54b232d3c8e2d595b69b1701e46c54c378d6e30da3c1c6b90f051da63718768996b111c65a43718a7a0dc22fec6450bf92d9e14e8f2282230fa40884123807e048a2e5c6e50b951e5e0aa8796904b152441240b5837a02d2064c1bd01911d160aa8744947b4f848ad4a0b9416252c0f58a3c95a73c941ee8f2692ff25fc56f833b16cd25fe19f833915a5250e4bf83410672250a594c9450686259a4f8cb29067a27c24bfc945067a25fa502d279140a0d0c56e5279867e0d044f151f3a3e628441a18ae8a4eb291c1a08bbc8be71b1c35885f3201949ce36383d1090a13e4267526d9a12191467c526b9696150c4fa526791460beca5e81291429496e0a38e548be70f542f944af861612ba928ca030a6e2de2926d5b30a6214dc52252258d664aea907c02d07aa483a5bec2fd19ce4aea244c4a9096212246734ad59fee56aa537c1ff0aa253c408181ae93ff29bc3088b7c93d327a44ff834315a927a619d833d13d1487e27e921e94ef1474a04940692eb04bc4ba957a8957140c5ec84aa85eb0a2c17a47498a3a1d24a034a5994b20b2c53b4a39a9121ad238cca390a861c62911cc250a86293290fc48d0ad24e72173c2fb05cd48760ea902086cb45b44998364a4331b2418c4e599b3245b40b5826d01a505ce0b98e590a521acca674e5982e614aa173c2e7050624ca632d4cf236922366329577111a3962516c38b071a07d479d4a1f943e28b28f4cc3909ce270a616cc3d09ce271a516d1e914592b3e56785f70c2229f24dbcc2d136d46de1a18ad886530ca40ea91b70619485e5a5853f16a148565d0834716e5484e60f853f1871484680c838d03ba1362907c48f099d4836359958ea4172d5c26f8b50a4134474806830ca40f52aca618ae8a3ff07740ec84d0958f07d41c74ac5958e0cfc19c8ac4958f2ca419d8ac6a3f747e451a853f144d47e62a085431815287e2a0853f143d47ce1a091f2a3eb040c5fd51f3867e27b28f8c30d1ffe34626b1d40d1ac542d636383d1258a17ba84bc35b22d941f61d98ba08a3b1b1c28e49d586862752821ca190a862f5a729c53d143132ae6558b8281ff03fc1f392b2947328e429a8a1e8e3314dc606449f8d7e3f5c38c849e98e7195c7ea449f893e31ca5a6cb4d0a6a2d0a24fc69f093d30c62a0853914892fd6024804b036526c6ace8c3109da26c255cc6f71ca52a2e06680bb05dd185607a82ee8c07180c36492cb151618145fa46038c3618543018ab89fe336ec5414f338e0245e26b9c9db06822a02010c0210b5a171a509c6e316ed27864f0864714252ee69ca8292934716ac7d741c99296268c044897082d313b47eb88610fa2217c41688570eda21640f586b70a7a0d047f8907d06de112c07481c90536410c84b87390c8e02246b987610be242d40ca80fd02d126de4db84df13592b3e5dc860514f51ff63fe8f33067a0d0c56751ed805e007c11751e98a86300a8dfcb2106762e028c8cd6d156e181462e4d6d8bee2e363088abc950f0ff430285f7185a257a0b1cd6d02c635b45c68a86a30b1dbc53951798c9219ac34551738dee4d7a8a0c40b008612c2873c68f240651d285fc2a9053a3c1a830c66b20b70f442d793869ebb1efc1864ce78262339a799c3410ff9347e88e81b298db1c04992926b0b251ede38080210ca6359c63687b698fb31f4677c6090c222b0259dc6e316750a06323828099cf04a40184127824e00c263ecc610c2e2ada5f7c3411be92f6e247917c9673040c099486b849e338a2f3c42104bd106680a915a865b139c6734313883228645f98bfd0c7a2d0435f886b065a029c2f387af17e62d045fe886b16720c4c5ed8bf905f618f435f8bef1edd2f6e42b883323fd0c4e20c8a1906862bdc3d78313068a45ba189c41914322ff44358b3910be20b442a87ab10ae200c41987af05f62d045f9832d17b626745f0834315ee1bbc35f84e70232238463e84a117ca2f5c23f86a50d8e152432d86b50626458c09a8beb0a16439c7cb4bdb97fa2fcc8ff8bf888331ebc17d8bf317fa18f45a086bf10d60cb40538419205a2f6c5f090591ede2fe45f7c59f11c52f6e29c853f17d62f5c373c705124510663d7832d08321b3e2aa812f25bd10665fe8b41133a2fcc35f8be109ce31f45eb84190dce2f9220cc9230de626743679375022a0264a5e83791f750cb63d788a3065a2d040538bf317fa28644358b930c7a0d0459c858710c214bc2a185410a6e1f445eb8be117ca4ef44ce81e32b424bac1a28af722f2196c20c411d828a04725b1c2fb0452463c0b68c96865b2d043d78bf317fa21ac1968af38aaa04bc8c284ae865b1afc5f08b3910ba215c5c9802905f62bcc5f28171215e46d40ee832c95e720cc31e80a70a6640b419f8af704522bcc04e8b630cba155ca668c9696c71c5c9b682bf20992bce5eb88a98766)) (q (ReplayFast.packedGroup 6 0x443c6398e091f622ea42858dff14520f64a60884d2922355478a8e191df23d1401b824f089240fc08885d5151a2a144ac89cf09060cb2056c31700c60a8c056924503190a6646c904a831b0e1444640ad862e02b4151830b25821e02056c063070a4d14151406385460c2c182887d062e0da4056822d044e08ac32b92bd221e38242858ba9265652fc03192bd0c0606341fd9490831b331c6938d1304a2258c550811913b1018e64e8d551e2a386475d8ef9006e0544127829900c625744a98963127a19040c69196815b0a8c185831706f20e3c38292e1015918962878d5285ab0fa475c417792823a92056c31706f20e3c3818abf0e0a0a8c185830510fa4b045d48bdf1aaa386475d81510cfa060c0c58e931b9a452c0248e4705aa0cbc4258213265605dc5ed80ad25890de6151830b062e0de431292550a9e17a45ef8be30b3212e407f494182a2052c6ef462586f20a8c18b8625111b142c32691148c4b0de4151830b062e4b043128fff0cb61a543c0c62317bd189618b82a306164b045d48ff520a6337c3128abf1aaa3c5470c8ef91d76411472a462586f24d12151c2d70545188e98e83f71a8d122e2d4864b1ad50a8e185848b24aa1e04100939503f215e41828317111a2afc5ef80ff263a162c2c78cfd22c6193c55f8fff21aa2cd48f6931b01fe0ddc2d786230c3a189499583d9203e4a146d6844502f238747c18d6301c6250444d806101f619f43f08189054639fa4a0cabf044625040a38e1697bf1ebc93c8bde8f030b5c3c04b35a5f2338a16dc2db166924c67288223113624c459b47818616122c92a8705071e3fd4182887d062e1e0411282290c9e223455f8bdf194a4c7407f8cfd235a0e8494983d90c6a10f48234ca58b5e2f6a446c70515551e06185848b24aa1c141c78ff5060a21f418b8fff23da4e6c8298aab157e1e0479f8bdf01fe12e48d683d9228e033c22281791b1635f47178fb90cfa223474292d519493ee6728951507e2332a5efc99b261e0c4c44d8bdf0232285a79fc6c70b5e399667e85ee8f031e042ce859501ee1bdc2a285712a863cfc7af86349c4b08b470ac2271c13169c5ed4a7992fa08dc4e3448b862e122c2858ba914f20e145558bcd85ae3ada53cc31709162ea4285830505ae29e499581631df2355478a8fb91e7929e636385af0d6a218c3558abf098a29e47a58f3d27e6351c2138bcc97b735345ed803089170b5c2454dd5a35a4a4c8c64cdd99ba47dc70a49319262051c0a88e25049e389a498c9311bde093c6f54931997e052c1278dd489170c1498f8485061621f418b8369264616d449882290c9e436c256848b1c121bd47328be909820f6408980bf019e3ec40bd93952669399637a864f0d2924c62da82190d52058c9958fff25be332411784ad0dee00cc024917317d2130426b84b907b24a4c0678fb10c6a05e412e8d7d06a638bc549889b126224940a280fb1cca03648045323862e0c141859322a64f193ca5f5323a5be12b467e917317d303fc5f4531f8b5e238a7c1ce1d1a5233dc6a98d4119c6355c074829b009e3e0a98ecd4726370fb41fc8d4a9557192434a4a93952611ac2388a9895272aac2368a929d6f351c5f44e519d6e352c0a58e50a60b4c144b2530f86262a32982c4ef09d62ab297ec557238a0e147c64be986262fa26a3cd4707de0fc46aa4dff9bfe3d3c1224b37aa2a338a431c66b166e51d216acf3505aa218a4ccc999132211bc4c952f987e23942973cce3061e34521a9c0a706262bd45f88bd5142e1ae41a949bba5ce26ec23689a0a5db4c54a3a5057a082415a965d00d25954b9e2358471134d445e69687ae8e2b405438a86370c721bcc0a0839095073b6c0a78e3293370c4c4cd4a55994e54cc50e495f87f20fb4687495b8c921a2a4aad31525a5253e05389cf150a295454186bb050102be05786329283258c4aa893d12b625844af833d222d19f64a6894b129e25044a486bf0cf94b6e05792d38c6618d404290daa3b303fc3d75087846e223271acebb1aaa052c72a4d479e7a0fec6a34dffa0ca47641c7405b9bfe093c02d4dff9bfe051c71a4367a97a0d9a144c28906693bbe0018e3297a32f4468945ab80963e8435a8d690b5608ba5e8c3f11ddd0b6e11b8bd080c7038412782db210e018a968d05d1fea0e2a966c02d003e04ca7a7c0bd019a08126e4c205019a0bba107c6bb041d2a561bd8a94921300dc01a800483e7037c0f940ff81fe24226b1c3f107f6372243ec8a310f91aae35786ab1ac534b67a783fb07de34b27a7cd3307e23c9278bcf171e9e19fc78a45b38d620e9a2d8c6b10b6216cc965cce706194b0e32d92faa0db315c0f28a4ea08f03448234f8f861a012c7c74cd3a9462b4a415c63d0d760d0c669882b082116f69c885bc952b0e4454a838ca01717d42d0900a8963153425891bb266613148364f599eb21e1a5d1cb9707662e8a5a6cb510a8227d25a2cb45169927c61a089f493df27bc4f847838d9a215c42c88330f0549062e5902c8e4f200c3934907a4820454483512d875a44b295fc3470f8d22c691f88b0a5770cd44998766a5733c8c74752b387921012957c341067e24fa956c54525f94896912830c95c3079457052ab8b4e238a952c1e316f94a861ea929d8a16133a94cc6ad250f142c906528180c201cc6994a518672) (q (ReplayFast.packedGroup 6 0x236c09891ad0aa6193421c413187aa16c45b188e2825301a4031922500c601a4098888902524ae403180690aa643fc098932b01fe2afc987831317ee499459f41318aa612143638fa127a21c4c18688e3026216c4117865b249501a603188d100d102b66d08ddd1da901a60ea806900c602b41c18559297a480c2cc91ad22020e222ccc2d717d115660ea838300d202b4031804b099e04cc1c4822b005a4f6c1ec44cf8a162ea442683a1a9223ca21c1c0ad00d2018c36383a1061a1acc17f82fd07050e860ea80690742169c0258309044e08ac9158bda874302b403483898a162ea475b40ad80c60e2405694bd061a212417f8559222d02b603481d5026204a41d0822b245616b4184822b245612147de8cfd01590e8603481d5026204a41c484cf235a165c1468225252a0f4c1d082b68b2f4f6c8f683d8899f01a45f4438980c607540348389061a0bfc245822b24561562245d4bd222d0e26031813124ce0c2495591168707142c5d484cf1d6e0f54115822d246600c20eac1d500d2142c5d48bcc83ab01a403181d5018a3ec41c883890dea411c17d94bd070608ac1128ce707a62fa21c1c129018a12142d580ad0d5233f425441d580d2018c0ea94bd061a0bf4245822b04520e0c3d792cb0b2e4cac4968a928b2f0f54389448b80c60c3417f9233091615648f683d917d1156674794f70dee5362245c063061a0bfca5e871307aa3a3c88b41d5861204a4098806900c607541158383142a4cac4968a93261d0e0e04180b901822ee4102940a83ab04a4098848500d248cc50a85ab0d5202b41ec8cfd1f7a47b2056cbe91d1e192ca7b406980d2018c4684069815a0ba4381806303aa033c0348d7685c34374a58406983aa033c03480ad05d20b94919806323860b8422d82fb091647c2170c063015a075406791c300d20b8417d850b1f1e07fc96282a285c3018c05681d5019e470c17d806908ba07fe2858f8f09a1075603480ad05ca48cc17482e10e06018c069901903aa0c340ff838d0a163de458b41ff83ba142c58b41d5815a018c17282e105d248cc069901900d21c0c0ff81d5071a142c3e181cb1ef22c5c6cc91f1298e38b444783831cad07560ff80ad05c20ba4172923301a601a4381901503ba075423389010ab2223c253c32d0f5d119e1d1839d07063eb467941ff815a0b94919806900c607fc17282e105d2034c80c8703071a142c7bc84d083ff0b94170923305d2034c28591fe80d302b417292330e06018c24281ff019e3ec41c691c305f652f402581292022499c2d586a900d2116c23083d31bd24b2c3b3821680d301a4151846709a2129c34342a388ca4812034c45d09a2129c447816300d107fe0568063090a0ba4172923305c21c0c06981ff297a0c3490186ad05460e0c031830d0d6252f490190fc870751d48d642a3a03248447bc84d883ff02b403182e505c20ba491980d320321c0c0ff838d03963de46cc8383054612147cb84d31f5a4aa48f6438389a2129c44791d883ff04a409880ad00c60b9417082e92466034c80c905d090a4294381837b202a07741c181ff0547129c447911683ff2c5c1ab917d133a0a8c69881ff0b2e0fe43f2459792f208dc4d2438383aa077498984d7235e129c8ff42a392be2f42142d0dd212107fe9828ff080c7018c0ff86e703fe018c18b82a321120e1432b855712ea142c18581ad22960a12151c1ff00c60a8c1c189228a331b3c196c50b0c450a8e18b81ff00c6155c87f8abf0d9e142c5d48d551e2a19341858e1925fa155c0c08f7722060e1479a8ebb17ea3984860824f1df10a3e325947e83ff0b5c0ff42859346171a0ffc1ff06ea0e04031887d05461544a3f84bf065a53c40d6828f01de0a148e482ef146e03348b6801b24a50cb643e806303fe0a8c1c083830aa21674092812b060e28dc86d832c897f063451b42a380c61b3c0ff8375070621f418b850b17523adc17482a31a8e1ebc72c86492b3d0a8e17480630d9e0c5c2858375070621f442687af22da1924151868a86f3067c8d743539c32496c6aa432d896612ec35a41ff85ae018c18b832d0d9e142c0ff85510e0a165c2cc84bd097212cc25d928b06a62afc07f899b061624c21a9c063065a0c5c3678c9b0a150cb603183171fc22f645d48eb7015b1c0c555406385ae02b4031837507060c5c1968f670cb6445428586230f5e0a0c8b6432d815a0c5c196830b248a4b82196c0ad00c60dd418b904120ba3ffc311843b0f5e45b46cc914b268613448d686c724f502b616b80ad00c60dd418b830520ba0cb4146828322da1ebc07f84bf22663cfc8d692930c690cb6031905d060a02b48f6832d01fe12fc1a993db1e7e0f621a9c38315d64a4c4ad432d80c64174820830b06ea0e0c1c082bf062e1ebc1a9916d1b32452c8bc864902c61a2c547862d065a05dc4cb8991132a251c4b485a1068602242fe4353814e0c4c5f88a1717aa2bd435c8280865b34543f282da8547480c6cc85d32296075c26840ad85ae018c820830b06ea0e0c1c083170c461ebc8b68d9904ba0a0c7ff91ed06a645e415191af0c921a2c94980ac854716742ca85712b0506362b8856f1e7502b62568ba90ab214bc42680ad2296146426840ad814e366446589f913c2285c855916480c70a8c185830510fa0c5c0318385015a08b411392bd1e46) (ReplayFast.packedGroup 6 0x389a46dc9bb133104ce023813291ab174c31943a79c460e9a444cd17111117ce86d85f300610a160f5828491a31a641ea48cb98623bf2373c63d0dce191426f8b0c911f42c44478f56850b078c4f341a5834a0a12353c6b709ce120435348a596d60cf4508488f84ba0574452488d99fe051c7154889983e191c58f45ab8dc2312a245c48b15ce122c2d545cf87664dcc2e7487d82e231948c0484b935226cc54489bc90531b3442b8829205921268a591b503b20cc2414d3b70c7a2c923f8c53f27691fae04e8e628fcb1ab41e8920c8f871b1c27c83d1241a4c7a3d4ccdd0fca051c3d447af829639323c0ce130e2b39340a28eb28ccf3bac29b8bad24a20d1c5a9423d847a2c8c31e8b1c82ef05dc59b8cca8b67199c2d946e78c8a18f458a40cb8b6e032a0d2c1a50c7a25c2065d0db0196020c969467d981e416460646718c9a52ba333c33b067e2da230ec33f1ed5180e068937c8bfb123c9d545b395ae0ce4573456f8d6616ca233c4670ade317a24cc84f0fd6489c41b84988be7199c1bc45d596f62edc1a38b568197436c315861d0186032a2e3cad115b916c661f8641162116ae1a089ea8b331b845a945598ab2190c3228af88b2f20a45e7864715e10e9e21083a6878f0e741e382b68adf18f43218c228ab32c243238c028a33161c5ad44cf8c122a2225fc52f2136286a106c64d0419129e35c86bb1359122e1a1833f141d119e31f863d1839104e70d88b287af44dc4c343d58d720b4a1e9d2af16510e868a590e306610e364b683431fc90e262408f72870709c405740cb8b6a4b4c065867686f3106c8904367a036272a196ca2f06862c2a194c16b05190ba637a8387035d0b866998eab0296391216dc6e316fd0ac615886410c7e18f457e42b185622c6c3238c1a8563190c3228b00851b0d6c6cc4285834a25ca11ec6410c8a317a0ffd3ef1fad06963208645138104c69f786cc815b3a740a28e0080c701cc03140698c9a02ba031c069015a018c481947f051a491c48184bf23160abc5ec82ef01de28dca788a6f096612ec18485aa815b01a403180ad034a08ac09841a58e064b3c17292a706c606940d3925903ea0ad41b341bb844a08a490440ad815a52cc03188d1246601a403180ad215238b403480631ba22ea428581bb0c460e820ddc02d0d8e4a82056c0ad00c604c4381838b246601a41c881bb03f6411c0a08649261506eea5e81a5235d02b6919806900c604c438191ed015a0c3488e88d10a321ebc1bc8216815b018c034923302620c248f6900d009206ec06786b10d5a1acc7ff80ad028619c4468850b29fa4a720ddc7031e76031c5164131815a018c4688382815b01a40318dd080d301a438280ad037646a499380690e0a018c0dd8391040202b42f4838b03f20a140988d9f23e21acc35686b105f60bf468e904708ce1c520ddc069015a1c1403182e5246607fc0fc8f3b050a15bc20981bb111e163c1eb84d107a637520ffc069015a08f4116905d00c60b9491981ff0bd20afc15882db061a3854099802d1baa334c4a78b4105c23b5c7198d0b00063a62170c23717f10b6e03182e500d248cc7168705071a1ab435882fb19e6470c823921108ce43f2158cf8f20320a8e17f8142847b02b4172806900c607fc0ddc8ff23e20bec88b40ad80d21c1403188ff015a3d9c11592d1157e06ec4968d9f207506ee031806911fe02b4115822905060a348de848b061201a403188ff0266040c19a9116815b01a43828063246602b41c58391040207e414281bb297a0c3419486b30d5a1ac48dc8d1d19e64b44823814123ba08f4887939b125a34b47f8423d8e0a411c96891ed07b20804823814128f106ee0318069015a1c14184804b25a20b5c47f822f23e224b410c848509ee104c98786b5098e2132056c1bb00c652f40348705152a48cc0dd8063061a0bfc35886ad0d6652f4901806920824174382838d01ea07e4a9882ef050a46e41588d1d23ba08f4887822d0be634b40568dbb05b63fc211ed4790b2d06ee0348063061206ec1bd81ff05ae47c20ffc70503fd06ee18480690e0a018c1c680f503760bbc15895211b3e47c20ffc4f72ac501a603188d100d107565518a73155e2594552876f13b504a646a8ca480d301a4094865303aa52fa0b2cabb0fe22802098c165246504a6098812900d2018c0ea81ff235a08f418686b108760124adb91451c8e196c31b423d80c64cac49691ad00c610ec151822b047a415a151c32d261d07fe03481d505c204c4094806307aa07fca5e830d05fe0a8a170c08300fe48cc92c88da83ff04a4031804b061238541c141d5826204a4034806303fe0754a5e830d20820bfc21d839d05473a3c25341d580d204c40ff81d5235a410421d41ff80fe021421d41d58252018c025830903aa089465241d586121b1c2674131825201a403181310e06194c7ea81d507220e2c0ff82e1071107fe3298703140e1a420eac12900c60e240318129026201a432981d50ab21aa418482e90e06142c0ff8f7f071a47fc79d845d054515660318129026207541728309099f47c41848e2d0b561ad4080850b13450e2694c830c826304a40ea813100c6133a1c1cabf0a162ea479441d5914648cc11591d8826304a403181d5061a012c3e1813083ab1b1c94341318d8e041c2858c2e825301a403185530252)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17965e08341149512be9df88d0865b018c209832d0bca12bc32193bf11a208a4112905913de0cf44f882fb231e1f0c4fd859f17ee097c2a3817526862cd24fdc64325ea1c4435f84ed12f91f0e32190590f86314a4f8cb7b08de2e0a4f7c7c3149512be32184af0d321b3442b88330b8a0ecc4f1cc3f08de30ca2f2c6430826018c9df88d114de2bc435f86cd10ae20cc2e283b31a3a17944d495af061635ba2f2c547265d0cb62ee832c895f190c97a87110d7e482a216cc53151230f21c6c66b18510cb638186430c922194297832d197217b482c88d116420d0c525432d90ca14bc32184130d924164468832d071a2f32196cb690659104e21684130c1217dc3088a991e662a5a209c413095e10b45d08b4b153a309460186bf059e179482c8f6f1a3608c4610859f134f1974a3c44af895e10b4327870116962a7435f86cd10ba1e3c41e9179184225ac9dc8f5291670ebc54a44af8b96104c2168a05134e0ac4468852f144e278c29b8c1323da2c6c2438cc9116612bc7d68ad30625269e209842d140a172c68b8b4b144e161c8fc853720b2304c61093bd25d91566297870e8827018c21689ef044a08a42ac890f082515662ac89ef085a172c5a58a2723f61afc8168f6f067a167c5b98bf70c9e0c7a2acc9ef085a156431d863d063e288ca3b8c1117a2301c9ae89a693df367c2ac82b1085a172c4f1cb4b144e2a7461291fb160a1afc1a192388cfb2bfc1a18a208ab3156421690590cf926965138343160919f6382864922f243a446993ef0cfa28844d2935d180915665ec855892d72d2c6108c5f153908060fc82008ab318ec18f8645085a2a3459b8afb13c61afc2ac935d12d510b621689ef0c12183c308816893df10b44fd822913de2804112864313e2104c18983ad0b8a20dc42e86cd08da51da4f8c64323f6234454983b30b8a20dc42e86cd1f121afc4f84a93946a0d045d549fb885a27bc32191f311a2488c93586bf198d27be21687010c922a4c96792ad11a614bc32188d113de4bd44fd86cc93df1afc9f785df13dd27ee42b859f10662fdc2e283b313f52a4e32488d3085a47ec8f98cbe885b10b46398c7c8963140c258442d8c862a4c35f86cd10ae20cc2e28063085a234456b854d17a2140c8a091b3262a26a45374ad78c862a4c66b86bf0d9a215c41985c5085a23441d992f50b3e3474327831f15ae2fde17d826b231e2fdc499802d02f1347651a83431621335e54986bf19ad33ce3708aa499af190c3668857106617141d990590c923ccc4698c3c9527190c93588d115e22f445494af193ea0d0c566426187665412108c21104c129b630b8a6c89470ecc25147cb8d6e1f243e58af1107d334e0448936998f10b48fe4cbf8c86234265ac64307661e0a64ec3410672280a456c50d09ad05a65408a670d7e276c5608c73115a22bc557816912c931ce79991908f071adc3c186990d2e48ea11cc23904c1235632480cd056a2352632c22b1f75317e2fd8cd69837192c60d43798b6a0de20b0c07902c1063e1a0818e84d3228c13448178a6e205a617c2512ae51e26073878898470e5c65a42e791460b9a60ec2af1dc92cd659a915e9837034483b4c0f89be3aa204dc0810135303627e919485030b241404c038c8618f46124bf784be418c2114a45948a1e945bd4bf19892293462d8b8295af2b5c5f4c6bf16a12f8e61c91e9259223822f0c26b0bc20ccca6b845f1b792f7e327826b22ea24cc59780ae97b30b948474bd583ca06525e8c64f237923462e588d0979f14fc1d9949913ed2cde2a68b36979b2a244fb86bf16ad2da6381917896c72c645828a8916212cfe1d983ad17c1297e52e85f714bd2cde43282b0966b02040428528965342945554b15962a2c1258ec0dd20d12c6e2b5841f1bd12c56323863f16492c2e137911296130d649834afd8e0a4c2c2ce9079040308042e94af58dc629ca578c69726612bae26f945295bb2ddc5d58c3d15461c6c5a84ad7a3f62ddc6058a35154630fc371833d29052b4615782f295932c4419d8b76957713f45ec48978e02225a54ac4e325e52a4e4fa8b5112fa43d4273869913ed2a363218645159129be53791b714052a1654286e311a323448164a85965a1afc9204a6f86760cf44f64a37a05a4fb43028c2c945b218c55f4a17987a30e450b8aa28bdb19aca3a8de10436135c2f64a1b93b614dc5524a17a65a2c4250ac2531d9926564ca9084941f193c0944a018172030c17988c693f301b485d829293cf4b9c6a049e193b22a6c0448a60939f0d047b44995a1262f0c84989949377105c069402380463d3213dc2c904f526b6320895e93530bec19a893322fd268e3c2940085eb012417a498189da26024cdc99b180e191c586499b8c8218fc57c49998bf635c23d9c3390f65260e2738982932f1afc17c9236932b0b2457342df8caa0b7c34849698c8218f452e4831a1e625a441848dd84ba23724c8c6af0c61261e1d98fa292f308a411292ca92eb41acad549718b5a4aa24b4c7ab1ab1258e0af87ac92ab3ffc4aa495f8592346a4aec54921fd240e4818a0f067a2da24adc26b25751da629b876892b313f420540cb81964b6a4a7c3a7006125065878c09011228ca49ec1451d7524c63b1859c92070d0419c8a00920318cc31a85b5084523fe20d941491c732fc6f78cfb028e) (ReplayFast.packedGroup 6 0x1ae4a6e834908261afc366885710c21ed43e8843f0c7a0d3c41f443f970632ac8584413802e1f0c1088b5f13ea2d4c31e853711a10d26108801716661afc1a4434ba3420382173c01704221b3442e871710ae1ed407082d90b5e090c12e86930cba1f0c332882529260b9c1a5888f14061504542434b978a2a044d68ae885cf2d7c5998ead15990b6610886c901c2005c32693ef06961c1c17382fb0df23bec16c91f30bad0d2e364801701c20b9c17d91a1087e038400b86c905ce46842dc838c85cf038400b821127de1b3443087d110aa1eac42b87c305ce3f04a6e8349069618f4816834f9436199c3e3434b9582319cab58b8286932f145408a11175a18f429b923885cf1ae45af89f5165a18f47fd8c5b169a20945a942d9a2de09ac0ea860321de18d415784352099084610882cd8d9216e46b685af20c228b2108c413042219ac2ef90e68423005c9f786cd10ae20cc10886ed23821792108c6c927de1b3442a87ab10ba20f442b801701c2104c2f4827305b219e416682e70696115c43087d110aa1eac9f78017069208445ae8fd91495084643087d110aa1eac42b87b504220f6c43087d110ba20f442b876d002e03842128eeb069e0d1c8b581e714e623941b98b6718bd0d261a48c52869721843e888571032200c3b6827316ae2d4c46b89f503ce0dbc1b98345053645bc3d88b2d11ee482c0af834b108e45849798e6d0aba455a173d24d10324fbc07080170c9a1ae45e08a8116662eb42d0823718be197417382fb22de09ac8c783450c6a0574188840d26f50b9e59993ef16d6214424087b115b90b3616c801701c2104c2f493ef0d9a21843e8885d107a215c4018273084a16e41738187094a0b3425f8b5d14963f6462944bf81c2005c17388610fa221543d588570f6a17a41398679069212fc108c36d06de03940f38211140512fe43087d110ba20f4775834703ce29cc1b993a718bd0d262ea8aaf1ab22dea166d24d10c21f4442f882d10ae1db45ab8b5314ce235c4fa8b2d09d2079c474815f29fe49dc1b981910aba157c1a482cd1f6912963648bc115022ccc5d688f318be22cc32e8add26060c644bc445785f610fe4ad944485cf0bec8b781d50c060b9c337868e88270b6436480170b72104c33594750d1e0e34901441385b21b2400b85b908260e343fe4413894a4fbc36688610fa2217441e885710660b6433c8017249a104c25f843f16322c8453189ed1182230c11b8c5f03ce1764ad0837308ae0d3c15482cd21d912fe5e08a81265a2ba2108cf572a22356410844a58bd2038221fc6451bc9104e2cc93b715990e364d4832d863256ba16ccfc101c1026e135837929ae45c41998687013508fe20e854924621934246927f2192461c0eb843f012a242c2e98fb283ab09ac1b2416984de28f200bc5b9002e31f400b80e1248a18442fb85b90e0625742ee88951d8628a467993ef150e297c4ea8b6c802f038403184130cb6005c34d86bf13ea1ec45a68b5121ae482c36888571006128408c897c802f005c07087b100c5005e36688571066104c07082d90dda005c451823f0b3e16fa00bc0e108260cb416c86ed0dde1b3442b885d107a05a47e086e90d722fc435c86cd10ae291400b87a516f22ddc9ae8984802f075442a87ab10ae206440189f5140622444498a351fca254451d82f906a246743538fed09020ed41d485a5022e005c3f7847308d2399c0b0c1610a2d05a635c895d18520e340b4865d148a07542dd84a50f4a229462f8b80894b27d462f8a4a85b31b3442b832d05b2172c40180e10c7a30fc4d88a4d1f82312447089c885b31b34196841301c21c0c4ae8c29071a12fc32e816903aa537416c8a3682d330a4336925d04d605a48b742d990ba20f442b81d505b216ec252920b18be30b22ddcb5118be30f2252c85d107a215c40186b9094a16ec41488a528462e043938c46914b25f4596876f16a520a65ab942318a5129625292f30dcb04644da42d99fca0b62209c32d082619f634c86970d7e2b345ab89f515e2191429e83d48827018c07087b10825175e332924d11a1104e07086c9065a1b3442b88030bae19f468e86ed14de16e47e089a90436104c1a18a4d13b63dbc82c895f0b3e269c525467d9a3a1bb4364870312ba2254209834320b2292a2ebc32d0bae19942e5c5cb205a30c451a91d11865199637286eb1051175e3668857100620cc19686c901c216e4381895d1452225450b8413095f1914468441392da27b458988e112ed0cb692280e085b31ae45018a3513ea1c9c51d425f8fa6427a11fc2fb02eb09ac8b8906302d3474c80a40e18b7205a49e285b9065a08a40b4841301c2305c5a58a271742079c1a095a1068a0d1c6328b7281c3038437690590b720cb4114822502d2243c5138c21067a16bc5b9826b05f6097c5fb8335084205d401840e18b72104c257863d0b720da4196827302d22a745a58c030d7e0e343668c2110ba08dc2d0878f107a175c12b82590bb20a7407084570cca08fc16c432d8b7205a49e285b902d2104c1968a050cf90cb62dc8169065a2da44d285b90562104c257432d82d2104c196867d9a2e12ba196c6ed20b219f20b4c32d0c12183c30888a502d127be13595190cea0d924eac9d514bd2296196919116d231f23e1cc9d11490cb6364832d0826081c84e83191d55)) (q (ReplayFast.packedGroup 6 0x26743d48b050c3a2e1a3e1c2fb235e03dc0cd94e08e23018c74b87108e4f19bc89547118df62aaa385d10118364802373c6bb27491b762d782d08d971a6ca2f93088d4f10c47c3813e8d471b1436e469b888e109c7aa469387ba233a22ac74d0fba11544e692e88ccf0a444d146578cae199c4b3467da51e3f349ac86768bcf03342f3466b99be33ac3358d0502a6333a335cceb196e32ea333c2cf058e25ca332c665059e0b2456f4665961a0b1c5d3465785920b1c4c645ed89c2402a2f3c0bb05e517967508e39029634822f0ceb507d634022aec1b30aba06c22ddd4cb019a16ea02dc89b06a6016c0a4815519aa0944668405b80b6344c2ecc2511a4d0d4e1a9814902aa338a2ebc3a508450abe19782af06c9172e35c86bb153d16ee07a82f28b4b238c0bb889b124a0954128814519a1168e37a80f90362072caa9459f9dae115476e45998b320b1c7f3459994ba0b2c559456f98023af433f8ea28adb0f1c4a7455f92c2254c16589568abb072ca6545398cae3efa25fc25d1ed512663209229282111ce22d8d6a88af16d42f3895a887f1034438442d8c92174c345441b958617ec63444138c92153428188c9225e2bf21fed2270d42477a1d3c6b9074d04b6096957a876b12043f843a98b6a3eba1d3c4990d3a1a7c46285c286c3309c1d98c4086a32cfca1942e9963214e458842d1965e476a03fc08300fe0a4a006c017001a045c36482cda29a106c04282d084230b9c0b1400d801a0b3410842e78b5e218a108c00d0c9a005ca31800d022e193400b85b904220bec1a4959912aa19bc1b24211822e1b2400b800d0422215c419864d0b720d7c18c8349262a51d478f8b5d24da4702006c117002e1b24174800c85a30c640dd400d8c9a005c1a486c9002e045c18c800d0b7219342ab91450346110a006c5b90d92005c08b831905a24d047ff82ed001a136c32685570b2a2fd41739123262a43044aa933f22da31f42b883611f8e3e4496e43498aae4f22174ca01063219c40dd400d802e4ac4364811706320bb416880170b724d04174835107b60d240fb81fd001a3164794400d9e0610942e485af165e00348ed8f2b1b02105c7cd90bf089a3694738434985a2045c17482ed002e16e41a4859486a351bc79443498d920c6432685571ffe2fd44aa912321824cfc721949716650ba63648117063216e4174831300e634b2174c4fd05a10b9e326841d0ad615b47cc809301a63e1435790db02de5532168c1170c9a005c3648b3c82e7106c0184161887e1abc0b94117802e16e408b81610e0646bc2a585570bda46420b0ccef022f005c08b870302c215448d74161822e005c5e5838d022e1c0c00b8bed022e1c0c00b9111235e152c2f693ef0d96217441e88571066005c35c884b05ce0b648e086431a2e302c609896b0e4e197455a8348822f005c08b948100c6005c6a8838d05a2045c114822500c6005c60190590e22167c174816106922ad417d916f20c6283c87742e98da2215c401854b24620ba45e78c2107a232941d3900c82c30b4460187110d321a8c36888550f56045c42b88330b8a212c173954f0b4a168c350905927fe20644018229044a018c1748bcf076a309454e8c21182e243c609835107a23294806856f081a11a42398160869f152c9638b34822f005c08b82339576018a08bc017022e1b3c1c64117802e1b3c16885b905621b4442b88330b8a21543d5885d0f1e200c38885a50b461a8c350869920b22d8c9ff884b05ce553c1748bcf076a12846128a9d121a045c4af82c90e16113412b8841046619a2174c9e318150b4600b855705a2027484d834f01020ba4463434f80c60ff42ab909b07520d3c0dd43fd883616d4a0a43a980c60494095830b21b623fc0dd438d95d64fea1a7c38523890b4692280630f621b2416886e712da0ea400b84db0422215c03185af0fca0f443638d4d0d6a12341c6834f0652050c20984d087531b244b6821110ae20cc1fe932d0ab90b461088857106648cc00b82d108ae0ca41d4842d097d0ea632683a8885b005c19486450c9a4fbc2ae895f0e2219747f7859f0859157682c8abc88af084442b8457187e31542ae8b8288af084442b84570b5e1914326885d0e2e1e6c00b85570b32157c164936d0886197404394130c651666322821110ae2fa45518b7712be40041c644578c8a20cc2dc93ef142e157c99691bf261a314a168c64d042221543d59233002e2c944bb8b19159a2c4431e82d10652416459083a98b5e3fbc22b42d18c7a14e46af83b507521afc46088c314c619342dc8ad906a2166435085a50b424dd49178b210126026408b89550cba2cbc68d81b505a242ca2ccc2f90dc61afc3538fc11625157e5578a6314e6157629c8b3a897f2c94560932d18cd0f2e326841719c90f1e1e583c684231b4436686bf042112962f0904c88af2cbc216443f883a49ba216c64d23b618c413689ba882719342bb90552b4905ce2ab841d0d26561c0b8817323050e36a1e8b3a869f26044c18b7482d305a488d434ba296050c1818330869326145b9852516ed0b9e5a5852516a10b662168c2084232d5c90584e90f622d02070c64507a9005e2dc821118fa1b2400b80e10b720b6417382fb13de0e3436485af065a090a173c2110d92005c070834906961c1c727867d05cd0d2600b87c30422) (ReplayFast.packedGroup 6 0x112c42387fb0fee40d43e193290169000676e8001009e3b640588da10f8703bc3e140b19dba00040278ed90162342c07987c38f863b1a058c04f1db21f0c76380f501611f0e14e82970f863b82058c04f1db202c4225884701aa210438f872910421ffc23a842510c5210674c803500ba211c420404f8896211c02787fb0ff21c8c3f6872d111e3b1c07780f501e6368474c8d0b006a2106720886f1081223e14d82971da63afc4478da11daa4c2487c850d0a1e060488f8e68912b39ac714488f857e211c07580ed1a163a6476f892d1d16405c50e90e31bf5013e42380d508ea10a46d080ef11223b1a000cedd0896013c6d080eb01de03b476380671a163a6442380d50002055c420ca1d00cb130476d4001809a1fec3fb8723016a00040324067908e2242027cedd0896211c06a807700ce38cc02781c71081218e26b850d0ac5019e76e844b108e035405f80bd0172218c74c80f1247a342c7638035111e019c39487ff11233b0476f488f9a1639ac763487b82aa37ea439cd0b006a013476380770896211c06a80bd08522c7423a827304ea1fdc75f88fb03264804734832b1da5218e76e81bd00ee112c42380d510c62106417943f0fee143423a842508522102431c1df108e0134685886308023b6c2ca887b02a6555c6fd486391fa13042ca485187ee3b7a425cdfb104a3b62423cedf07de3b52420c4d71db120a607d9082904b06040c28e6902064bba411ccbd0fcb09d43e1c62d1d7d110625e8a1c85d312f471942159d32342c50e8151202237ea0b7c9ab03ce25220b0d3ff119605bc0b0943c82df4ffc32682e904e6232c297943d083a05bc9188441042917ce16491d4842b17cc10a866285d34ffc46592b105d105be0b784952a991e7620e914c88830264220405797a61f0402a805702251c463888ec48f2b190419b941b1ed51e065038d850c691c9e64495908743193c8b8826b0d6202ba1bdc2fb297a25d41d0892d06f60b82360c1d522e20af455a4623804651d22f0c6c30dad10ae38085930c4610ac2f090e100c62e4c2a88a190a8a1b045478b4117ca2fe44b18b6e8d83018c2a285510b2a0beca70936f03963d8436284d28bc310ac31185e117fd1a563608b608c470f6c31185948bc316542f083db0c474a4431145e18e02164c37b85e10d2917d617d83648bc34c94215806321863a5c1158187055f0bec157442b8b2a3fdc2054397806a00ec665408d872e10ac3ca944701190b562f082d48b3321cc0fdc1fb01a516060ee8f5e899b1e343ce43c18b322eec53d82c915c50e36484806485ab0b546834367871a0d9a125ceb319fe094c74d41e183c2092c6a782511a21092e12a824f1de907867888d2504a63b2a0a6c063063104fea4d813f04aa094c764413f9a420944686405180a601f4227903880871bcc2c0403d807a0c2c01e85f50632077c85d838f0e061bd4379806d01f2110c02195551dc6368c7648dfd1dda062c34184311445010e01e85f50632018c021840103be42ec1c7806d01f21c0c38283db00a21e0409f8dd91af638e434182510316275a09fc145037200147078e0501b21124617405183be04d48a584bd1b12366409f805113b6094479b40518afe3c22021c1df007a17d418c90bb071e01b407c87030e0a1c9c09a914b1b12366402180452aaa3e443e18051027f274c4f98a4313fa290430b899680a303540ef81e11d621ef428680510b063842028c05102a6370c7448f071e6201dc946844923d5010e03681df0e4e452c6c4803d0bea0c6485d838f01f21c1403184cd07a21324758952d147e1f0a01ec06d1b7203640a68f19007a10c40218e0d25c61cbc39a90350fb21ffc03983db08023c7c78d8395027d010e0368db91e3210c4938804307b610047c88f1f1e3602f40798449072a3c0434186930ff640d41e085c9049655d20a6cf1d02a6053470695571c7d17d62fa942f00e51f0e77481531bf917d63e1850100e504fe09f83b90bea1a4a3e1c7c300da0c2c3f247fd89aa134424687bc8fcb077c393914b03551f0e3e186fd21a601ca3e1c1df10464272393c727028a053470847279bb2054c724471196fa07949528bb28d173a841288e9a88131c0420491ae8c57414c6cc44098dee1c0430e90d9223218ac27e82fb01061a2c74b80f318da102426284c70d691a2e3368f3b04020a340eb8594885b1b847b542aba2c230e2011c2d7262a012c02482ab042a008c21694310e2110b632480830e0610b40d591cb02d621cc336868a885b1c0c0fa81fb08591c4618c82d7262a012ca5e82ab85ae4c54024804b042a09c430e80bd019a1c0438182aa8b2f05340a78d068557082c07c40239936008a019c7852629008e0118653069252cc98a4023804619bc155868e80471c4437a859729664c545fa804b0066391c381818124023f2c8ad868f0c5a1b3c01147118b2e060430e826d17da0b5c21e8e470066012c8ad80230c9218b4345402380e6142c5d482d700c6391c6f08163049a373479e8d551e963be4111804d01ae093c2158f15011a306474b901326021cac11a87bd00463aea2cbc2d70b2d187610a827124061c9a2f0c5e107c20fd46814597a62a01240258045003e006c37d825d00c6086c38880bd017602fc9008d75124646bc6508bed0a5e0f640a187c3057e03fc2cb80a71946))) (q (q (ReplayFast.packedGroup 6 0x342c1f180e302ce1e9c21284751daa02343fd416781020164382829082234544961877e80b3020403680651dae00d474c8001016208140e68e33039639a403c81cf1da606d47d882071e9e112402980811a160f8c07181471bf61d8c7fc9131084a0d8c7638b6705363b8481c8677206a0162058c0651dae11240298081006a3a640c081a3033237ec73480fd0162342c1f180e3028e05547198edb039a064c0e08ed5072a12f476e81111da60efc03c87df206a1d8481c926102ce0a54770850f1c96117c76c4111806e44fc49681108383070c25e8edc83273b5404080351d32066473481a31bf602c468581551db6162c76e85910af2064c76c850f0d95064e01a8e990102069c37c81a3033210dc33340b180da0202032c08100da020401a8e9900ca37ec7fc81a30ec6000405881cd2062434410240b1810200d474c80651bf61d8c7fc865b04e6068c68580e3009a00047198a83219a3b7476f844b038e02c421a92fb0396073c7348ed300f24104763892d05365162058cff903461d8c867904110d10196685814702aa019471940819daa000404083db07e242f468540819b4210c401a8e9903e608540588c1d010102c601a8e9900ce342c026843101ba01dc60e8ed3032609cc8a187350e5a1ffc7aa84770af219e42dd80b1204606d439c8283054102c601a8e99070e09cc8a1872b1da6019c0fa915901620a8415482871dc21be48e3914f08be066c6fd8edd1db2431473440b19da6037403b80b0832700d474c8c1d1da6019c685804d0862037403b80010326060487c872b0e6a1ffc23b867905de0a54058c0b1105d064e01a8e99183a3b4c0338d0b009a10c406e807700024e8412087f90fee1ffc3f6825f04ea0bbc14a882f032607140e08edd1cce38cc73495271db109d60fc806701ba01dc79d82751dc20aa44178193038a070476e8e331cd215ac9b74275a29e1a1c2c7842a84bf00d474c93a1070e30747698d0b009a01dc8119597036a2a2c3a082a1051a1872120cf5508ee15e433c8dc881033b4c0408083010a4f847348ebf08760c7446f421583e6342c7638da1052e10c439787ef0ff6216c73882751dc23afc31690a11db107ce022815280cf11342258ee1229e3b7201ac001006a342c0338e33028a40746fd415380023e4207ac431114d019e76f8067006a342c07a80351a16000476d8153108637ea07ac0e703a6130425e8ed71daa3b742cf83e11cba15fc81a87fb1d8221d423a8ec70cf6109c77082411db1019e01a8d0b00ce37ec0a98edb1daa39a46fd8183097a3b7407a83db0802167c073857f01da06160368da081eb000485e4067806a342c0008842806b077c02e8157143a3b6c260806700ba077c0ab8edb08823b740a88dfb143a3b5c2cf80f503e600d476a83e3007207647698e6900f206f406f804d1b32085482090192406368413982a1030a425210ac39500f206f406f804d1d8e0a6c81c9035077d00d60ec80c11dba06f406f818100ba0f8c76a859f1dae040425b84c3006a3684023914883e701740ef821481eb01740ef914b1439023681a910a806b39a4769803500ee3b74026808d22163b6481a903720723afc15480f38c5a3b82033c15100cd03b6218944921f103264108562816307040e28e69229638ca033c3091bf5013e25c80f51dad000676a804f1db602c468580011b4203b474c81570b0603bc76391530e4a1ca43bd87ff00ce02cc0f9836906d651c476940018162342c0278edb00023b540648a830fae132476b40c99daa0a7405c80bf000202f40648e991ef23b1c0588d0b009e3b6c4238e41197a1c7c39482750fa61ffc75f90291dc218b47338ed881933b540588d0b009e3b6c01a884710de1ca43ff87210e5a160c00080bb086243e434d92e3109502c60278edb0002211c06a80bb01d603c46d08e990b063b5421880b10302062c0c28dfb1cd220943b38ed90a1a111c12f9308816303ac6d08ed50862013c76d80f11d32160c0798ec7108e035487c87350ffe11ec23e404f81aa02c476b82c11b42013c0798ec71daa10c476f86830d25013e1608da101623b5c2248001017e02f405c8d0b0d4e3a647bc8ec7009e0322349c6930f131fec81a8e5c809f0b0402746a781ea342a160c00101623b5c0758d0b01da3a6407ac4bd1ddd02c625c8001817e02ec05e8edd089600042bf8e9901e2392c07a8d0b1b423b1c05880c9908e035476f88950d064792058c001017602f405f8edd0afe3a64725804f853a3682000cedd0896211c0008ed7009e36840648e9901e203d46858ec7006a02c476c842910e62c741609296816303c468580f51d8e02c4225884701aa0a7423a87f90e5a1f9442d42978e462252064c07700a6112c42380d5037a0a5c3c490390192342c0798ec708f71a0c76f42978162112c423847b1a1603cc76382971d7e019c3fd90350c5a54a476c447b8896211c06a80c90ff611d414ec4311da9032602e81df108e02ec39182151c8102c677080b11d8e03d474c8053108e0a7423d88750fee2084064447b8896211c06a865f0d4e3b5214ece991dc201dc42387890cf63b7a058c07700a6112c42380d501760a7423d87f7105e23ec0e38e691c6604240a1404f80023b5c76e804f1db203ac6858ed50d361fe43f68e66809f03bc763844b108e22440768e9900a6) (ReplayFast.packedGroup 6 0xdfc1af4009800652f2003c003000e3b7429081d700120604a5e817a80133b6c02a8da1000e3b7422e85211daa0fb40018dfb093a00fc0eb8001010a034c01a80091c6603ec87887430e961e4c3ee87db07be3b5c26b8425076e005401d857d03323a642c1811c80770a5418d826d04c63afa004c0071dba0424891400780aa368476d80031bf600d42bd8007009e066474c81bd01ce07c43bc87511c4238cc0e98ed501ce15ec01a81bd03e21df43ff877910221d1c3ba8085081a000c6fd800107da209c43a8009001600ec03780b4809f001c02a8da100ce3b6c2bd855b000637ec8a884351daa4b0424e8a2b0b261bf46b38a331462013c4e8400780aa36840338edb0af6112c0018dfb006a06048a884251daa00fc24e83ed000e11d43fd87d910220eec00b84f4800f01546d0818101d2001a02ac0031bf601540388e9880ab000c6fd80551cd20624009405580aa019c76e852100ae3b5c22e80130302549c7d3808d1c65015e02a80671dba074400083cf08ba342c76d808500060e7402c8e690a42004c0c08f6102f205ec00d810f04da106402b405981ae000c6fd81890f2e3b5202ac0591daa116c04380031bf6004c2188181031239a40e580811c66015476e92830a4208342bb405581ba112c02a40599dae3b6c0018dfb006a004c0c081891cd20204719808d01623b742bd80588163148422e8fa6811b000c6fd80350af2016476e85210b1a4d0c2c4802d2136550a02cc449038e0162040c1cb2a4e3e747ca81092b064652038c18b0025019e76d80031bf6342c1fc857b1daa127409d403b90421f74225857b1db2000c6fd803508b6117c76b8ee10cf60f0c2e890e509e213cc32f86cd0ac20e6c24d88fb1f9d004e0018dfb007600d476a90f90e5e40d43a3801307da019a009ced521f21cbc3a39035006a000c6fd803b0026019e76d811b000637ec07d8e330982397476b4013a1f21cbc3a380dd093a43c400980f480cb000c6fd8035098254ac719405580ee000c6fd8035000203ec0e387e129720a543a780550e5a4b8c74c405981f64b6497440479a16454c39090070241000e00180471daa0164719810100e2367c98b8d0b00ce04cc6d0405980ca342c02c81031cd23b5401a808122a5016602c8e69006a00040df8fa90e4a02c476a803522a5016602c8047011a1d948d98d18811b023402c85950005023602c80470006166c8dd8d1880cf00d402c8edb07f2390439487ff0e4a1dec06b8047000615e423a844b089a111c76e8ee11db24d0c04288231cd23b1c3f180671d31020638f874d037d01660408001203a342c25c8edd08960162040ced700024074685844900b33b5402380030af200d40389153211a3d52023c0030af200d40c080591b42011c0d1819d1d3239a40db8ed501ce07c43bc872322a6054c68540599daa020406b80d900b2342a040c18100020204719808d006a4492046c8431a1502060c080810e6243e2040c181000615e401a8fa90ef606fc3448e69032e3a62037c29501a5013e30b8ede800f41047634003800601946854003800e000c02e840a800f000400380b11daa3a64073800307b600d48a987290ffe01bc038804f1dba15fc64040718002109421887551b4101be01a8ed522a61c943bd8e9901ce06048928da1033a39a40db81f10afe013c76e40079daa001c8358d0a800f00d400091530e3e1d340038205039a072c71981bf1cd1001e01a8181034601c2001c03500023b5400395071a16000c74c91530e3e1f743a68e5d1dae130471981bf1cd2065c1ae400380de00d4001806307ae251a026c7d31ccd000e00080072a0e342c0018ed5006a06040268071a24a3682026c0810302077c0008047033a06a4734808d00f206dc5fe807101ce00d40008d0b009a00e48a981ef0e3e1c941b4877b03e211a44178295058a0bcc763408d8cc246aa001c0070006142a037c00701023b52003cedb00062ea400386c91db63b5401a80010db61bfc1f6806f1a16454c38f87250fba1d344098e5d09e63b5c2c184c91d3238cc0e881bf0412065c73440078002001c76e8edb0af600d476d8ed507e6264a001c1111a16023476d80031c66214424b80351daa46cc8a9871f0e9a04ec2c180e2827700d48a98725102613c2088c11100df0004a834003811a3b6c428808d1db604440018ed709923b742bd813a8007023476d816700de04440008e330006001ea838d0a800700d400380031f52038e74c81bf0eca39a2037c08d1db60f9422483bd022200d4000923f032638cc26885750ae6034c14a81db1d3201bc68580e30e76543c0e28e691da6065c9888359268d064e0468edb02cf059c2c190dd1d31059e0468edb07ca044409dc0351325044604687b11db600d476a840b2366100c26b8ed9084e26842c1857b1d323b740e88d512b11023627c808c81634074685408d9daa020401a899c810300041ee83f11dae04ec68540658002407202cd06b1d3100d6040803500da342a01ac0590162020401a8e9900020194102858f0a9e3b6c3aa887a80cb01640588081006a3a640e781cd011a38cc10381471ffa44c46fd4059800202c401a8e9900b202340328202811b020403680351d32073471980811a162a0c0a385911bf61d8c7b38ff880cb01642bc80b100ca3b5c2248081006a3a6400081f90222)) (q (ReplayFast.packedGroup 6 0x3aaa001c0dd0852000c04742978632081c755829580e2005c50542918732113c1e2401389f2367c9978d6f23661bdc37a829500fe0a5c148831912f20f24202900f2aae004a14bd32f0dee0a5403f8d6f0dea13e4185897915aa4aca14ac4f92176102a148c30b23c10396a388bb881bf037c0728d2882e702140b9428d8c663f6c31b423f847e1c1a143ca0b0c1a1c420abce350b2e055a142c5a10bf6038213ac6c7241d099e13385fb0c022702133c9bf0c1a2712131d0150661055e67181571c61097e2fd878a848312347b0423b892228e210ad0d50217042c6a6409f9516027a108cb5b00ca2ada107c3b326e2069a106cd6524420e2a104ce3b028e349a091c49d024613d440a874a840b2b0448a856e84072a3c5fe82c9282d07cead7920283e3040c0cb8d1883df1b8c19c8f6483db0d0486f8c9883b7295c1658a7483af26fc4a5908712f5074e0e9893f12ce079c4b741d3850a2b844ef416f82de26220e6c16d06f2436c3268a3d243a18ca05ac0b503322f4a0e1c6b9214507062a68488837f190c13041bd825e3f120dbc505160d06d62718d5e81931bf406440b5839602d2040d4d5010106a62d783a8834f14fc25141a3818623520a9c33f02a5064e2998510831314cca7740118ce600420c2c8b102c1060e2a0882a82f7020c58541798d72261a0b3c533041d054e3209176827708b44b841398b6a0f1a099c53f0b9d04864518e58823b0c2ca1b81118dea3572087c211157d03f638080fc82130bec37d80fd83aa19bc16f40f598a22d5202ac80310320152079c6fb22f103b6366885710ba1e6c38b884505c63ab2074d0991581039e71e8d29028e382a071c6570abd036e07182fb1146036c112822904d6463c8cf810308ae00c206dc2d701ce038c06d8abf0616012c11795af24be467c331939a81cf298c93880db061649e449640e38616038c025843c81c749c406d82fb00c645b44998335257604f43b2818113ba21241b282bd2a422afc49682e11a6636fc92f91e281b7018c01d82ec81af4cac03240c98dfe175205bc0dd01d902d60cc8bae8167141c57940b18a9a4f4a055c11903c64e7a052c0a508a211647a140a59e82114c7a440a1828a336a04fc35b071d025e1758e6e811b495c6954081a02a0cba038cbc718ae079c527406f81b2036c751406783da03a41b94065846e000202cc2eb20263df202bc7c7156d014e1a2916f1a11013e31e8641163e18fc31e8c1f0c7a30e402980570dd619e402788571006206402a863d0f3a311202ac481120d014e31e86791f82015402b804f10ae200c0298a4711c2311202bc63d23d1015631e8c3880a718f44e1404f98fa1b42026ce97055d011e04b82928083153c8d2403fa656000201dc283055d00d66a087af1d65005635e869480271ef4268400f9a2617646aa4009a65604fa003c68b1d6500060f98d0b00023b6401a8ed522a6013438f4003a88e103a000c0031bf6002474c800100e23682000c04100123a640008edd0afe112c07384251daa00d4009871f0fee454c23a8d0b07b649f2000c0011dae12e4003400180123a640018dfb1daa00d40078e6900f203f40db8183007e011c01d808500020a5406981dd002a3b4a01fc44900a6039c01f80b6801f011c01d8ed507ba11240048e9901ce001c04280350002075c0698295097a38cc0dc800e808f010476a83dd0892002474c80e7084a3b742bf878908e900ee0208ed507ba11240048e9901ce10940018dfb006a117420a8edd007606f42bf81f108ea06040c187f71cd211549b78e328083002474c8ed5000637ec01a800101ce011c067844508ba3b7401d81bd0afe07c40c0818322a202847348d0b0036454c0208178808f002474c8ed5000e000c6fd8047097212f476b8e3308920f748858fab290d011e0048e9901ce3b5401a80011dba112c0de857f007607c40c091510142342c00f91530846010638f850d019100ee0098774802b0aa407982a080133b5401a80130e3e454c0048d0a80273b5400387dd0e9a397476b84b900ca3b72004c1851daa000c6fd8009002a3b5c00980dd0862397422483dd0302062481a8e690ff604e41c940158012000411d80068013021c76a8007006a342c06b800909723b740328fa90e4a420476f40099a163b5400380031bf600d476b83e3071a1c7c3ee874d221602cc2cf94b905d1001e02a8da10076002476e80071cd23b6c0018dfb006a3b541f6857b093a13c40018dfb01fa00d4407880d200e1d348788e210306005201dc00900ce3b7200ace331fe63a62004c00900aa368400a809d000637ec21b8435000e39a400090410076060c74c81d125f500ee76380551b42002476f8683002a02740018dfb1db63b5424e92c1000200ec5188e99211e177479083ce802b000c6fd8edb00aa36840048ed5093a00fc1f68425000e39a407e80350002005404f818121e21d2c3ed83bb0b72451200ac0031bf63b6c01a8041008d002622e80031bf6001c73480fd00aa368476d803500023b5400480a5014653e40c0801f1a1643c43cb84230e8602ac28690fa801301546d080491daa00240018dfb000e39a407e80551b423b6c01a800101420604878874300763a640d380148077000c6fd8edb000e39a407e81b70eed00560c08e69000600040d690b7079e099c75f875f1da6) (q (ReplayFast.packedGroup 6 0x1b0c497807903d633343698064833b01d42479148818f464c06386f70dea01249444197812e02a617d887c812f239c02c809711e20d7c03c807d00ee01ec19c88c311b20d1c1908e871b821ee40d0879f02a646c449a409780b2025c03b807b240e23c446180a90f921e6c0a98023126902a648f88af058e500c4404097812e4adc03c807b11e2239c1af88d9068e39da04bc097032e016403b807b118606740e580a91b51072e478807700f641d46d381bd858e22ba0cec8e70dc6016446188f1240e01e403b807b03420674a1b8161122602a435d83230f721eec3cf86f102a618ec8d58934812f065c02c862d1ee2189c31780972732247c0de819905e2072c28089350ade160c78b41cba8f224bc8d68ef2837b01643168627012e4e6403b8dcf126a19fc1768db4812f18bc02c81bd0df623b4138802f012e35d20dec1cb037a01641768077126a19fc33d8db6839718bc31380590c5a065c16c891f05e215fc0cc81ca844321dc43c82cb10fd06f6317862700b218b40cb891f037a066416c82f10afe072e2b78934837b065c3628059123e18bc31680770afe36740e594ed0a4608820cbc1970c5a065c02c807900ee189c31781bd1b1e3a5416c82f11d0619fc49a42d98df61a44476907a837b065c317862700b20b6448f807900ee15fc0de89350d2223b483d8fcb1b050b6637d891f126a06f62bf88c311e201dc03d82d8832f01e403d8e7d032e0b7c0de8e7b0af6247a16fc07b00f23a0402c82df05da39cc33f88bf0e6e23ba16fc6492a8a50d49cb8900837b01e403d86d51ce9065e03c807b1cfa016431481970df61bcc6e9807900f60bc473995710d0624d20cbcdd300f201ec30f94951cb615fc48f40a991e2239c1a388d880b34ac405480590df6356c0cb40a9837a02a432d841d111506f62a595b500b106c6149855d061606ea054c09d01521bec32a8d5b2a8a065e0b0807900fa01dc48c890d1226458440e87f5032e10cc1d98148832f190c0a4c22b1251016649a8059123d048e48c90491fa201e403e807b0a2e239c47886a5064902a648f809d126a0166237890c8017556410694850152193427f8197290a18ec0c0807900f63f84177800b29f2048c16f86271cf639e41f98ce8801752140cb863b1fc20bbc2a8818100ee06cc00281fd2522002c02c82f3061222ba091c551033243da054c2e3037a14241ed8197290a15442bc818100ee01ec18e81b1000a452c05481230c4e36ba091c07700f6048c3138daa8247127448940a980fa01dc6e38dcb1afe0524091400b8152002c03b807b195236bc3a28daa863b14240c080a9001601e403d94f9063a066416f86271bc639ec73c874519d10c76284855121ed0b7e054800b00f201f47488cf11bce1d1474641978aa21bf416f819709fe1672184c0770e1e192c0718665078201841d78cae85e701f403b807b1b66189c6d342ef80ee01ec05388eb116a2a3c47c88f5067e0b1c45086e685bf521403c807700f60b7c17185510dfa13fc49842e38dfa248a16fcd870c4e362a16cc153289a4baa106c20d127101964668065113d083637f83171132083449788d900ca22ba160c22b18b90ab692e8294830f045c00b818704731b245794187801a08e460b800d047230cc033944302c20a742dc8643271206d40c38aee836b183c0da418786262f9c2ef81868473019c11c82ad151218443078a8e855b019c0068bd70472137c3078c0f075e1b443508f6c84730b04033800d002e045c14e82ad17922d0c16c82390e362a4216cc4e9001a2d0c57c8c0505b211c460342d98bbe51d446e8b70855b0b6430782ac85b3019c14e85b90626061c57682e30bbe2f72156c64309d20eb4368885710660ab2160c067001a045c14e82c105b22e542358b8885b3003408b8ba1022e16e4321912d15124bdc3078313030e2b6c2ef8b8e8583019c08b86c9172205840068b97174630cc5c586430c1e357a130c3391eae544495f885284732be41628b7080cf019c11c82c105c60b64830826116ae2d442678b5e84c3190c08b8017053a16e435f8c7d0d9a215c177833904c20b7c58842ef8b72045c63e80170d7e0584321829d05de40b458882c514250bbe0b0864307661e0c30489b1093d0b8e321905885bf0b145bb42d9858200342dc919105b10b066a880168473005c6a88067022e2edc5d58a890bee18245e090611789019e08b800d1742005c6a882c1022e003400b829d02c20b8c9f78b05169630849c5885710aa21843d587d105be1ed43718339068e5444ab58f570386019c11c836c85c7003414e82e316090ba617d89dc85c741840068c0305c61b2408b90610e0e05843278017001a045c162929f19de53742c38b4a85c7045c006801706720b7e5b982c585f61b02160c00d182d0a7600b86cf053902ce09780b31e590a8615e91ee853b09cc00b829d0c460a8214ec117053a0034160833f176e045c5d0860915122eaa160c60902c212ba150c11702c2191400682a120b22e3446842a18c8a0cfc82c85b917622e945cd8acf15110a7608b81610c8a09cc5608611001a234419f8f5b17662a245ce40998aae19346728443013205ca14dc703158e166214ac083010a030c0629234811f023c3678d9f040d023e18c808f0d9e367c14a408f8d9e004c0478bf3002e2ffa047cea707de) (ReplayFast.packedGroup 6 0x52e55281491896186c05b86d110ba1e3c1ed89b500c2018c1158bad298a2c4a0a4c3db00c605240a5822b162603cc097414b988a052c624946908e2310a0a5c3db03220524870813d09f630aa0a4caa5214e2a94623814902962d4c11b8c45189218f412f414b8df6052c5528c470c0e0f6c0b9414b829605e4589414b8caa196c0a541798dee1bcc6238149188a2a9430380b707b64cb441c87e902f231243298c13075a11ac1ff8c43077a13fc289884c82f34cb441d8791289505261ed806302f208ac0a4419180c62eb20bccaa5136a0184623860707b61bec328817380e61a345a940b7936a13bc2758c4b28d2310a020c0b702e6010209ec0b7008204f40b9cc4b001a304c32183b3036a41645f29061188d04f6552813d17ca0ebc3098be5136a01840398d4a827b50c402040b78082125c2ac81608083002c24b8917189218f40208c4b0c122a9416780b70dde50e429f84cb2492346c430844d136a1f440f48f510f8e0aa4ab687ff0f8a11d41d792f70cd102de6248aa5059e010462586090c7a04f460980b714760d043e58172827b312455282cf0082312c304863d0766132c3c192f71a360ce419f8c470cba2de4a8c8b12816f06046248aa5059e010462586090c7a26d427386d11abe215c42e8861075e1e6c38b87d1256243ac589844d285a02dc49b4041827a0da40bc864d0082064451d812f25622c4a0c8cc4329ba0bec1b4818103ce04bc4da8207162604644ad8c7482f304f424b8369123619340bc8a3b0aae52140b0819106720cfc5bc8b1304d602741bc81b083231934a428c4318922a9416781c30f92500c4da417998922a94167863d068237d43e48173993226d209ecc4918264ec409e8a3b0682052c5f28aa50c1a05cc237817928ba310a0b9ca3b0d3a1a7c37281328297304c2368c48827b0da409e8149825e2c4a09ecc49182611bcaac8c42825f2eb413982ed189251a46218641067e2a9416389b503d6500c3e4812f027a49341038c7718f24e8a09ec33f154a0b1ca348c4328061f243208fe31856058435d84e1107e11bc6478c130daa248a097cc87190a3a7c41f82071ba20582091caa5025e312c44c8123046e311a097caa5022e31141158b13025e04f46238605029252cc6244149859241ccabf413d822e31141138a7700c504be08b8c4500c62a9411882370a3a311a091c317113200fa07fc0ff049e095477c40ff942a3c52058c23712f9025e0f58c3280fb155c024878517ea3fbc0b59127041501ee35d910680f30cec24c4077867e0a1203ac343050901be299879480cb037c0378d9a801722bc032885700163fa4497807511b21afc366861b126a418448240758016019442b957f11b1019603c807500fa1e6c3b6806500ee01ec04b80ff00ca22f48b58884812f01941b48239001501e603a807d0f36019403b807b0a9a1c3c03c8153118501e6032807700f622fca528ac080eb01e403e822500ea025ca5e407585f601d4097845719cd01e647387b500ca01e485888d8812f01941b49219001501f648980970162206403c807d22c2243448c806506d2002c36480c79c9e468411f40b1903201e403e80b1018e458409188b71176152429c41238f36019403b807b01ff0cfc0de8276818f1e6c032807700f622e419f8277058e2272058c9290f36019403b88c3126e22ba04bc09702921e6c461806500ee01ec19f827e812f1fcc063891280cb23c400581171252025c33c806500162364457957f126901964788065012e02c2063c07d00ee190c8cd40b18016045c4944097a96624d2032c8f10016045c494822b1186215c3cd8641115e01dc03d827a80170834478800b00ca230a005c8af00160d0403c807700f60b1c058809704fa1bac0c887710f9e41ba058c0c70015025e3cf87cd20dd002e005889280cb0194005820d00f201f403b8919112623c41a080971226120407f40979272025c058891e81ff205c063c1e31101025e0058893041a025c1a088f0812f14f40328939041a01e403e8077123223c48b581e70ed6205c7e8812308fe120428a82fb1226156c36284fb1092134a032c09700ca247a04bc9390dfa151485b4065915e0834478800b11260d0403288e7127245ac0f387710f9e3d44084893480cb002c4498065127241fc48f406580ca01e403b916711b1019610688f080b31ae49a7400b927208340058fe30d8a025c063806502da05ac17d8849032e016403e8077027a03fc0cc94cb29da4a3caa985f504de008c04c85d71afe36cc658814701c503fe17d816d109201d407f814b0092436c0b9832f224251c4051417385ae391a0a5c07d00ee35fc6cb8145110103fe17d816d00ea0e94747814b256a06cc07c85d709ae1bdc05f82eb201e4e3c07f82b105de14043d1414b82da0bec1d28e8f0092391c0b481cd0c06175a09ec097018e01940b682fb1092016403a8077000a066402490db027a0e94018817302d104f603b800500da01f403d8ddb1c0637cc662826d0046052c83d82211c0d031e04b806502d60bec42489dd032e23c4a71813d018d05ce1378603039a327a063c07700f6247c44081eb1b2636446bc832b1b2a0c3c46c4065812e0bec42489dd11e2016403a807900fa01dc6cc94e1066a46d4a38826f018e0494095911d20be067444080651cbe360c0b980a280cb))))) (q (q (q (ReplayFast.packedGroup 6 0xc2c78f408d8b721b2430886bf041a045c0c380170aa21c3c36688550f56193c500822504520d7c18c81bb061a00b42da82f70ada0c44894828b00da0232159c64311510aa600b8187041a00345b982a905562ddc29289848557140c7f042a993fe1824536428381520aac33c82a902c20a0c858815d23710a0e3da87c905050aae8d0816085532ddc29f8b73001a10745bf822b0e150a0e37782830a7e2a7495f8b7285072a8c95f8b7684ff0eac03b40a5a276113c052427d8a124a8a06bc0d718d1036e3d880da84f70cfc13c8243847a17a480140db80c6036c5fd41758486019a0acc95d00cd04d6115865b05260afc8b683450102318c5e392b1149e0d041b687c91066031a040d2b121a23f0404040dd8f3a019a063c0c7178e293c56180670b5614dc06e854f0e1e31ac0b389ca81bb293c0338bc718ae01c406e8b8502be1ecc5b040dd949e019c29b85ab15860d040db8c6b0cb60bec135916f12b6463c2ef8371068a0574634841b103e202c1b785a10b821f243b692bd1cda31048b0942501ba308a040c2fb00ce293c32d893b00c61ec44e583671882046483688e11002202c7e8875d02b204d4135916f02ea0acc8e980810f021abc1e684d883e3018c17d94bd03e2538213bc66b01c509c6676850f1a89097e426840500ed093635c91d6848f09b4040423f86862c7a11ccbe90d9908c62a48066844f0b5c1064221858e0b3c580420d8d9201dc031810f0c1e0034106821d06323c9210ec35100ed083608781871fbe005a105c6bf1665080e0058b5a821f1b2403180770632270c0879281156d072e79382531a5d070e135864f065e0d9430182bd1201054e2ff807681fb13ac03b408785ca54d4135904d22da425c0d082fb1611015e1d7807680a716dc015826f0602085c12193828083005c5de400b802e2ef4005801724ea291c0208053163e070c55b4053983e150c2e480570b921afc0299191156e4cac833871b046e00040f38b7f060a03f462640578d92318462c8fb70f96015a020c01724ea002c2e486bf0d9201040438c6118b21b3443087d100af014c02b40878082005c52392750016172435f80532322054c8334041802e291c93a800b0b921afc58f8041010e21843e88ab720de054e0f385e91899021e35f91910d99010632686c90d6e318462c82cb0c821b3468d88570cba1e6c0e58041083a18d4972825d010e054a005c00b04060b9c63e4203802e3172005c6bf002e1b3443087d110ba1c5c42b88190406249c93a8a4718ba0db41b983451a120d3402981e71b322c7c626815d04163184756844d2a06002a105c6491bc243a4469840d05560102101c6bf002e1b3442b87b5156e317416782c718c22c7ca3a85df04ba3d5c5bf4173a966225ca3189a881ff0ecc1d340f3911220fa053c9cb00ee01cc03094b506be34aa03bc07728d203fa03bc063172601dc07f80f302e62fac5fe80a708de4ac45eb40a7951e0b5c5f98bfd0c1a0b3c35c817306d203fc0538af705da0cfc1068fe302c21e520b9cbeb00ee28640b982d717e505ce0f381730a7a2a3c07f80a7036e03cc5fe41b79ea201663e8805880ef01dc5fc4173868205ca03bc06304062fcc03b85c916822a3c2fd8237036e00fc039899d04160d7c0f9420b84d645bc17d9279055e0c2ca388fc310921692101c22b00ed07ce9958eec836f0d148b7879880ef0b5c54781b717e605cc053807715ed06de2e48a8f168208dc29781b701fe00fc37c91a50daa05845f58fe11ca506de0db864917f906de07f81f300c62e4c0db82fb13ba2a3c37980a704063e7c5f984fb28d226740b08beb02ce11bc50c892317ad07ce547806317260b3c5a081b705f6277433c8bf9046e07cc32782ed1d9d080e37985e10d86169c67e929a836f2a3c10180ff0dee56d45fe8063036e0b3c5c941b784061964031879901fe1bdcada8bfd17e61ae432d863b02e62f5c5b79591041614d429f904300ce06dc5f042038c961924547806317e62ff417682030c1a08363cc835f1e15082e8d38bd683e71bdc07f85fb0c022fcc9ea8bfc83db05b486d40ff97fe0b5c18982d717fe19245f980ff030d07a697980668107020c042912083c7154485b41479136051c88480e683971b8429b883e838745ec8388fe8814325940508a8e837b0a0c01141b59b8a368c1298cac83630c6478240ffa8c6005a007c0ff001d02860bb82d507f60f9c0508cc2833b39547fb893c83332c5432386411849065e626829d1631002e005956c8323002c81240e981d2422c57482cf14c505e6956806682e7018c5c941678c7a1ae416781ec82972f6c2d3822e8293091c126821d260d04f6a5e82fb009607c498a8334825f310462b8a4f02ce2e12091cbbd20fa2eaa05bc0b7071503b61af9471009902de0f9916c80cf019c5898b5302462eb405b8be501da311409e8013185503b63a9806796a6048c0208c4b016e2f94a18812e8083010405b8be505ae019c622404181da052c55281491892185c5d682cf0996492442e878f04b6017436480b717ca31140208c2b0a06102a076c14b175a2a940a48c490c2e132c11580ed1625052e0918b52829352cc62286c9016e2f940a48bad008212c46154149a966045c62240b796a6052c6228aa50292312c30d80b707b61afc0068017182627dc615814d1ba1) (ReplayFast.packedGroup 6 0x31745bf8c1f177a30e47f4833909be215c41f8803085e4bca043c0870082002c00681e31106318460f846f1899021e08780410c9e002c89a800d03c626dc0ff88550f560ab4034808f05ca30a4337866d18ba0a6c1a28b7f1ab22d6a020c041012201a400682d705b6002c087808f18ba31845ad8b7f0c921c6c19d8bbd1fd21c0c8888857226a021a020c04101230b5c0068b1e8083023c16482d7021e023c0068c5d00822d6a043c00d0d6e484c079408380163544113406985ae002c087808f0d92021c0488c59026221743c78069057e0bb45458fff04b6050c02e80e10106374409e82e081070c2c1c0817680d3021c04880a90016038419488a3001a043c3648c59011e3ffc8f69279028601a41379315223a0114041814713ce2d6a034c0a90016021c1948fff028649e404880e11146043c3648c59011e45b41ac808321b602bc03486f30dee0dec1bb830b036653e40bb40838152002c0438091009204aca7894bd06ee50ec04140a9801a024408786c918b2021c1e081b08123021c0058091022e19240548fff004645b42fa860328e20af40d189010b6e026208bc6490016444444388650a963ffc8f6802305f6425c14683350d5e1aa40cd81a11b1a03dc2e9930a8123021c005809110ca008c17d916d066a0dd40cf94bc8123021c0058023055d021e0058091010e0b12048c26b0c9e002c0c0810f011e1b2462c8295026221743c78117012204dc02382fb231e017c0f68bde826f09ac13982bf05ba0a2c12b825b07420dd43998efe822f0b1400540b3805a04ec8f6405f81a2091a020c605046e41cc7f4400b85ae002a01fc30b0009002e08793ef044e0f6c047800d007e09cc3278b5b148e464462e800b06d2270c0208c4d0262215c42e885510061e3c41e87ab00be004c61c405f83ca13b429e823700be0464aa384a10aca10bc35086a5026e17c412b942306aa0c42020c00d13860c7c8de8be300cd00fe11380410f621094006803f07b6043c0478197148e464408b8c38808300fc08793ef011e003411f932b2736065c60f8b1f1112061c523919118ba4744044823718e100fe087800d18ba00341138041040649140a7810f02fa08fc995808f0c0a08dc01f830b0166320c58f8187037d053e324814e82fb18ec158814f881205ca020c00d021e089c04786c900820c6492292331ffe47b4995939b061602cc0e390e9081205f40dd86af0d52363427e86490f4618d4100842b03ae448c33540b3943e1c6428191a28083023c00680b3248a17a4005804105da26e45ac40b3844e043c00686c904064e6c382923315aa02cc8f8830d0a9a140c209859d18b243746df8f291a6639140a781c8816747b41018227001a1ac417e80b3143e071c20481ba838f043c36482b118b20a0a087c1c7001a09840874283801a0b6c4f4851884c30f442d7905b280a1c4c355829e847342bc03340838472065a008c5af0106004413080d30c9a435c17d86c707a2353435a848d22fe0a040a187fd1fea3992140c64d069219c40b442618b5e020c05e80cd04da0b42122c5af0436091433a910484070034101423f801a2d6a11cc00d183e11bc6304221a01e42b2105d00d00620c34496810320be46d20e3c64b24c506fe35b902d0d7e51dc4fa82811695061e11f8a46822f270c02fc4df0da2217c3ad8857100614f40068d6103ca238408c954702b61594250844b00be071c24183b90ace20843ea40e1801a270a047c00d011b0b5c55b40178ab62474033400d822e00342dc86c9011e0382006c0e1030e005c97f8cef037e005c070818725fe0034612801701c2045c16281bf001a045c1058b31011a29d2105c63d037e005c0708117001a09cc5a586bf0d9a215c42a886110661ed43d587d1058a2dcc8e08260837f005c0708117058a045c14e82390a7e088465a833904161b340df885684730a7400b80e1030e4bfc677811717560ce43718643002e03840c392ff0d6e08e442b8859107e40f40338b51050630fa14ec01701c2061c97f85b90551088600b80e1030e4bfc677420da43e019a02ac53109be01520ddc649248a43a414640e1822e06ec10680e1053908361068579030d08360dd8b1901c3003407041bb802e326c0c340e181c2005a091c2ab044d038667786c90b72083425581bb0442215c36886cd28fa1a6434b812301c1088611086c9063206ec35b82ed024620fc0748c868247048c1af82a1294e023490b42a185da1b2418c80e91e010886322863d19362c92091c187002e15443878cef0246005c2a8870f28d616e41068d51001a2d1435f82208247005ca3580670dc206ec09186090c7a51b481686bf1b3e25f42738b508247005c2a8870f28d61b240918af328ee08862dc800d056206ec03386e126a240b20e0c15d02da0cac21f9160837716e43648017063206ec17d80a9297a56bc8f6804b045e08641b28a3d01a20a820ddc187002e1544091800d03762b142e3897f011a14944b241bb844e35448f941238e1e33ba059c2270a06493c0e0408d8c2216e435f800d041a045c0c380170aa21c3c366885710c220cc3e8808d01660ac42e281bb05660ecc2e3812304420db2159c97f0cca0db45d541bb91ee0ecc90a408d8d7e184408b8017030e16e436688571066083400682ab011a23dc1599214811b184408b835f011a)) (q (ReplayFast.packedGroup 6 0x119426c4067819e02fc010841708b61174934837f06620d2c96b40418042027410b8029005a026c0d787870082019c05d809301d6431c2da839d04be0bec1988335220618b4094949d0506052452a828c80cf085c051826306060262020c09d005a026c0d68787035e085c02080bb01de03ac6cc9103020e027491a83270f0e06b410b802d00ce04041468129050643bc0a48ca7000217341704067a292436c15b86310bc6070a020c02d013a0ca4069402d910e0a52014c2e30082021405c80c101860314014802d28fe242a020c2e30df20104a3f8105042e011c03386b305ca0cc419a8031056a3d62033c2e3008e085c0108067061a163418481af0f0e04e4051410585e60c04016404185c61be404e8041060200b4186846513210276136833506661ac4ad4404185c6011c10b809d035e06b43c3911b1f9200c419a804105ca04042c081dd061a0a34075862f020a12ec1248356813b0b8c04e802d03a2432a04ec09b05c6011c10b809d0f0a04e6a38911a813b034c1e781cf2a2e019a04dc1f503f5011e17782fd061900860109481013605ac0b6916f239a193c01491e72042011a04dcd990042520404d81fd013a00a48da86030d620c9c0a09104813b00840fb809b804215440d782fb051100861568021012b01740914047808e325a010c26b0c9e02742ab892300424434383837d05790176095846f021d00b60b882e30621008644185570df6025404d4005844e443c11385a90c960adc206828f04fa0a0c1b8870527361be42a682dd218e00b400f81390042088404f8143259a001427e84d1215a098414d855b00ba064c40d878d031a0962110c27d044e192c09c802f0b520e0c05e822085ab033c05f80c508e509f61158227a48a048c1138bd1053e3164113870504fa0b7485b427d850616841b880ff090204ca113c1470506316414f8227238220ec3c8812b009e0b2412b818d846e0152086d23300c609f41e482f108c20a341b8818d021a01b48938fd3218e41ac66e8122821b48cc0c684c5098e13242b8810d0b120b52086c7050722167455c838f0cd60c1c08686911a761ad21c2c2dd0709027e38281f9013d0e161788c0c86f7013c320812a86e34bc4031827d06e203fa1bbd1c306ea52f2085d14b021618aa1b8c06304fa08cc1468119015d0dbe6ab862519ed0db61a8814686d30d4c1a88c5c82a7054c1a98ac0863f01cc699831f09ee3ca20d8c5310a6a06c203bc3dd00ed0d8e1f3807686c30fa403b435d87e201da1adc3fb00ed0d661f5807686ab0fdc03b406180c201da1a9c60700ed0d463098076869f0fbc03b434d87c201da1a3c3f500ed0c961d880768647139403b432188e201da18fc3f900ed0c7626e8076862f186403b43158c1601da189c50d0aed019e2938066862314a4033430d8a56019a184c41d00cd0c0620f806685fb108403342f38ad6019a178c56900cd05c60b8806685df124c03342e5892a019a171c54b00cd0b7e2a3806685bb151403342b9891a019a0a4c2b90291083e321820e8007111c00142db86723f7216cc11506a5017e05e805e830718340c142d58c922bf2168c6010be50af69f084a48567046414642b18566367c15842b3815e150407f42b1821e14f405742ad812a45ba149c2d500ed09a62d091c10b861edc6cf8246838724b40a3413584560a7c321812281cb11ac03b4095812a177417d80e504d2070a072c26b012a177432a82af01c902561358655026a0a4c04a82fb1266228c2e9868e826b0a2c09a42ab829e02b4047864301050aa6091855301fd0a860b3828c81af3264146400b8016035a13dc00b04f5090e0058242853f002c6314135801604d2040c00b0101031e00580c6853b002c83640a78016029a097c00b025d0a6e0058940851b002c4e540f5801603d2038c00b00e10a0e0058c6884c3002c4f0425b8016106a123c00b06c108fe0058902847b002c24542278016119a108c00b0479080e00585b282cb002c0b24201801641420ffc00b132907b60058f6283d3002c80141e3801652d20ebc00b176907260058bc2838f002c60441bf80162d220ddc00b160506ce0058b9e8363002c60a41a3801627620cbc00b1449061e00589ea82fb002c5a7414f80162ab20a3c00b158504f60058b0e8277002c591413780162b9a098c00b178d04ae0058c6a8247002c613411780162e12087c00b18ad03fe0058c4081e7002c59540e180162b2a06ec00b14e102be0058a4e815b002c54d40a980162982048c00b14fd023e0058aa0810f002c51940838a76138407f40698bf201da02ac00b16c1013e0058b2680834b1c033400d890e019a005c0410456013c0058041021e023c0068c5d1fd2215c0418c3900d2015406e4069801a307c0878c5d00d24cac185821080d300344e1804f010630e426f857902c2023c0878c5d1fd2217c416885710061af40348b7f05b6002c0208087177a0ce49f68d3904520894217855b0121021e00689c3011e043c62e8fe910aa1eac35e919100d22dfc043932b16b6084411b82f9070a02b418a404f801600346268123001a002c0878c5d00d22dfc0208c4d29022ef497f8c6106721af416d804f23d24fb4958921281230d3c0f44087801a002c02081e3189a021c00580410c9e4a7c03381e3226a05844418069001a0b6c087808f0d6e) (q (ReplayFast.packedGroup 6 0x6600e8053022e007400f92ff003e006400e822b053e014c100813101fe0b341b3812306720ed200fc019003a08ac61b829f00a608fc1008041056221b440480ff015e12040af82b3003e1da409781891a6a10340ef824709b6087a00cc0ff008e1aec00e817902c2014c10086550082078c00c8867209204c47bd82bf00fe048c1188055061242c411282290061011e00e8087003a014c1008041076604c419c86e700f620dc3dd8047050651d412e8f5700a9011e8798146803b00742f48161026200740238041009e03fc0a386bb058e01c46f09475061209742164071828e013c0b08131008e0a0c16b829f050a34fc100800d00e102462f48160808f08f40068202803b007411e8147009e02bca598123011204c416380ff00820a7c1238cd3284e1e8434e807a803b0034101812301fe14fca59829f048e03fc020801d074e1c3c1b340418082011c09a408784560a7a023c09100821774049831b03c6021c023829f0dda04c416680c700e240ba049c047053e191402780910bba014c08b40878bd20242020c047053e1914027402180420102023c047010d0246023812a810f52cc09540478c7a0a7c115867906f500c60ae8047061a0b940184085862a0ff203ec2e30df101d61b183611a6501be103820480d70f443894053855a0086035916f28e20084135864f052a00ec5dc804900a60de47e4803123ea463a035d16f28e22b44826406785462122008c00d002100a6118830908710046009802900220104095800585f62ac40318283028e03fc057804f00aa0b240058237051a0b4408c829f00ce08b49ed838106ea0014198829d167237aa033c2fb15620c2c6fc4041805204ac014801103fe0bb403386bb00d60dec020406b8506051c3008c9080cf004c07f404183fe0ac411e883f0f9202bc06b813080230bec00885a7189e353415c802f05f6192c116826f025100460148211002630dc14f82fb0d8e228c2d78d4d0d6a0ae43708067005e09741378ca50082042c10d94790022013c14680ff025602bc0a383670305004636382fb0b5e1ad404f8479165e01ac0084041856208f40ff804100de02a40c382a1026d01be158823d1ed500be17d802e80cf1b1c17d86b505721b840148211002630dc1588abf00c60ba411e81ff28f2213c32e87170d0a0106560813b04f20722014c2fb114600a4712906128ea018c1964029a966004c014804080bf0bec4e79189031d010602f829f0506013c033886504621b840204067853e0a0c0a3813100e234fa02fc283053e0ac49cd805f00de019c057804f0246091c64a406f80de0a0a033c1e9053e168461b82d280bf096c14f4029850619241588013296617a4121870f02e60a7c61b82dd0b421b840148371047a56641ea804512b2058a014c6e1056200a4427886d106e202402f808f050a04f202fc5a10b7e12042fd81a7015900a62d0805f0bf600a4240813303760d0c0cb4029810e0d0c09e4013802600a416b829f06da004c014806700c60c6418f406780520b5c0098063029a374414b401385ae019c0098fff24e5019e0148013053e13e41418fe100ce01be374804080bf017c05440679b3e00a4146802909f23f84158829f0506168435c87b1002607a424284a9095a0b7c08a86e10de20f543b985fb149209845ea814e80bf0d0c0d140418562051c0278075015d00be4998e1f066900b60e88312805304449e9401f8d76026a00ec2e30aaa03fc24086bb02621544087855702460074370852f028e007c14f80290456013c9d1828c8053191c115804e803f03fc1b387f0803b003408b8019867204c2008c4c50966097a006c2d7003200a4370806f005a00340088067053e191435c8131067e09e40a3401980421bdc019802100de192437b802f003e006400e802d001a0044033829f0c8a1ae40248d1f03fe077c020833f03ae06cc23781c880831b8437887d106e604c2017c02d0042228c0208029005e08ba020c02100de1bdc01986e1002219240ff802d001a019c14f86450d724c548b68345284204c2017c02b005e16dc04c402d8042010402f8283005a08ba02fc06f0022248c38380210c450106008806f1246193403e8706805b01bc326804101fe00a4370801112461c1c0168067053e191435c801d005600bc10b826f10e205a40ae840d0382026c40d833f106a4cb40484041802201bc326802d010900360b080210362061400640118126155c888864d008200b40b6801105f6017c14083490656032a008c0210126155c888864d008205ac0088062812701bc04a80210126192401482fb00be228c194870310ca19247ff80b300460c2c8b69285260e0ddc0d086910cda174c86380f7008a21c2049c09310ca1c0c17d8329297a56bc05b805f033e4c1a049c09500df08cc037864d0246024c29a86e1028e019c14f86b9004209ec098406f813a048ca31812b00ce51fc09882cb067e00a4370829f0d72036c03780fe813b00a429a94630256019ca3f813105960cfc370829f0d721e5204dc5331ee90266018826f25a618dc22f90c681271544010803382e20bec0198334801b0034096855502e2011c10b8127280102169e58671222605ec0e6821680cf0084027402982e200a2020c021008202fc03383cb24d1019e37c8067019e0dfc198834b0d661ab435882d50c62) (ReplayFast.packedGroup 6 0x161ad8f1e8003000c0088001000a018ca348073040e245414940118032000c00894690d8a00044b2807305f6018c424800505d2228ca1a892315821b540d487fd047617bc00a92b90e12055a00cc00305f600642da85fc80330bec031884911460064114801b1f161244a72401b8616004200cc0110616000ca3482d7002201cc002825f0daa1b14000896505f6018c42480a129c253b494780b5243605ac0b88313218e2aac26c87a915821aac0ed870901cd0046001800112ca01cc17d806310923f8c00281f105c233841a683471a5d00060318011055e000400e81bd05d900460398063000a0ba40f0801100320d8468a401986b20d34687401180060004039806305d224b4185889b28d200140f082fb1092004400a89250b4a00641288253069a348a00cc181003603eca43874f200e047c08d8325006e352a00ac2fb00c6534ca70401180060004039806305d224b4185889b28d21b1417d8849000a228c05e80bb017e0354a3887fd06ca46d409f86d502da05c4152892306261364355848f07463a3c8e780231f9a02941b4801b038a03ec18782988003000c362800300c60ba417d8001297a2124039811d28d2081c00882d7002a249400c8a0b06a2015c7878d4b049e3bc200ac003000a018c076804d1b3202ec120858509b1004600182fb000251a4039806310920014174801109b2533c8da92b7002a00741764015840e249444d81e10e220c5c06f80150036521c3ab87510fce007c14882350372014200fcd53049e3c4a00dc86b1c79005671b8ecf1dee06e4a4382c30ea20142008c00300c60beca34820705d2005405d85e7213a0042000c00500c60ba41859271000201d40e540199756025c0b7400580060bec00c86c5226651a4009807300c6212417488a30616006c8e78e8f000a007c89c84b51f3e3fac176802129c253b405a8365008649ec0138ac112ca088c3d4899f03b63c32013c00300c61b147f582ed28d201cc17d884905d2016c46d40218006018c45182fb00321b14899830b0036473c0028e8f003e44e425a8feb05da3e7c15c86e10bb651a4009816100e62124174866b04ee25940d284a7124a008401783d3097e074a010c6f50de603e49f48bf51c8e073404c401f80c60ba428f400580060bec00c86c52266228c00d8e8f0616473ca34807300c6212417483d9252603442228603251e0bac3478365000a038c723896504ce3b3c7858e3d124a01940c8401b80060064185946900e60bec031884905d21244089816d040e006c05f8463009a1a3c495806e8037000c362802b05f644cc451801b22d216bc1ec401d80c600ea00cc00300c60ba417d88a3297a012c36294690d4644cc36c8cfd096a35a437d8219024a040c8da80cf0bce0f64105913900dd005612091b48023403c492400d8006140485a400b9a1217eca5340038026000a002c17711c616943418ac0800700640058063028e000c300860d05061d2414f4003800a03fc35d81470006013c00a800b0022007400f40058032018c01087490042197402a81470006013c0058283046e548412e8005022e0cec1648257099a32ca002c00b0cf20064001800d0009008602a81470006013c005829f00420b4414140218042000c0084021800603fc35d81470016013c16480150082080408b833b0b5e12fc14f865d002a01048ed82471f49007e03c8116802f0aec06880cd017a0c1499585af0dba1b1c6378638802b00640b0924501fe14fc0914003828e03fc0018123001608ac14f860d0cf2017400c8063001619e41b8827d041e1204106400380061aec07f4003a56200640208081022e02bc07f8201067a000c0188019248a043c0408117015e0cf41008041051a0d9c0f280171221000e00c8081022e4ac4057833d040203fc15882730082434408787a50de21c343ac8773100a0054146836703ca0464208954702b6065424180390005005607f80190102045c3b7828c801704ac00f802100321774a59802729660a7c00c85dd003a00440b08063008247b401f816523e20bdc035900d0506002c0248015084a0564a278389055100fe00c870325a2018c888800b00d63d74a02400b80321774008828d29660a7c029870325a2000402080f5001605f4070803f01e5014e00c85dd0152037419d82aa8043007c00c812b0bba018c27e8abb296647c417f8b65021a165458b81f90285007e07f812b003e1aec00c80630bba0104008801d00aa045c08782f9296613f4a28829f070a0a0c2d0826909020054802401f851a04ac270801f0232008201fc33b010606fa010c019015e051c03187030c92418449194b300fa0a0c0918999053d007e00c806320c20a0c00c801f051a1774057804f028e00849218807106e4cb4a59829e80430b8c432401f80321774008828d0e06060402781170ede05640918089165200fa00cc019025603fc00f80af004204c2018c15f0135008600f8019004201041008bef0f9200c40a3404780ae0212018c2cf01ad007e00f800d022d007e0988055003e00c418d81610632014c0e380ad0a66011a029c1610a7e14d40478047814e0834005403186360d7c0f1801900820c6464981ed2b21007e18d835f03c60064020801f059a07fc1768726803f05843f5801903fe03fc0a3853305b61c74141825d0b5e05d200ec0110401)))) (q (q (ReplayFast.packedGroup 6 0xfc0879027000a000c01f810f0172018c05185af0df217ac2f7861f097201e49488cfd042a049418380b500f901e60028079000502e600280630146041c37c85af0c4217aa059c305000901f6047807d011302241a7835d1a81022669b835b1e5d01f621d80d30f52044a03cc06300b9000e001822904ea000c05180a9014e02342d78225018a40345ed40038026000a03bcc8d191e4f32007c0a7011a1bd408f4003806603a404b80a30152000c0538019025602cc087861500ee01c405180a9014e012c05c808d059201e404484e1001e035c7834079800a0b2405180a9014e012c05c860d1e2a3c2c18284e101a603ac0914077821e185402580b9011a01e403e807709c2183400780d11e6903a605180a9014e0064059816103be03a40198b11067e41bc3e48c39187e16c43068de481d3028c05480a7011a04ac059810f0c2a012c0b081df02120cfc074400fa4f2003c09040e9809602e4046803301d225dc93c812109c2003e078800e8213028c0548019016604bc08486bb00aa04b49e64109834a1384592863d0d02042478a412f8d7602cc39f83730f9204b441f93b70c8206649e88c60825b1b846478c8b09c208e4069412b8166028c05480a7009602340b081df18661aec095812d16ae2c6439f8c550c824f340f786e104722dea096c33f163104ae05180a9014e0192094c0970e7e3b42091c3d10245000e05180b301524a4404080a70096000402a812900060d5478541299a4e0d6c78a4087929a1f1c04341279bee3b9c6f7955504a237aa016c0b90059049600f831080cf0764033808e808f18f4023410d81fe0432091c0a509aa134401682b8823f437406f404b8176012a064c09714ca29ac0649592823b00a451a411382262d2a001c003063a033208bc029145d0256066805701ad009e04b805704fe025200dc0270035002e013800a80cf009c0334113804e4852088c0272055043e01394ec8193009c52c40b5804e02d2001c0c90005038e01380e2821b009c8f3410b804e0b12084c0270781041e01385f4820b009c2dd4103804e19f2080c027294d03fe01385e681fb009c2d140f7804e0aba07ac027299503ce01381d481df009c4f740ed804e1752075c027109103a6013920681cb009c4a140e1804e282a06fc027233103760138eea81b7009c3e040d7804e342206ac02716b9034e0138cf481a3009c67c40cf804e4c82066c02711ed032eada8002818f009c49040c5804e22aa060c0271f0102fe013909c8177009ca3840b9804e4a3a05bd435000502ce8708002815f142400140ad8a02000a054c6d70005029e37e8002814b1b1400140a38d86000a050c6fb0005027e0138ba0813b009c504409b804e284204cc02714f5025e0138baa812b009c5cc4093804e2832047c02706bd023601382068113009c4c54087804e2512042c027131d020e0138bbe8103009c176407f804e29f203ec02715c501ee0138a5280f3009c4b34077804e2b9203ac027166501c60138bc480df009c5de406b804e2f02032c027176d018e36a800280bf009c534405da1a6000a02ac02701d1014e013828712290146013958a809f00a4518404d80522742025c02722790096013802480770c8c07e8c32802b005401d403380262a8c35d802700060134019804b000200fc10389db15022abc4b281eb09c2046402f850118fd00ce0138003009a276c0198965007e2abc16b8ab70c8618f43228a9d1582298c009823102124614551404d8066155c54e804d0c860232026c02700062a0401f8aaf006614bc4b28a670aaa2a8c35d81eb03de29cc00086f521a500ce019808c8097009c01f8aaf13b614f41038a8112ca07ac5338a7306be529c63d81ee8067012c54e80332562009c001803300962a7432d8965007e2abc0098aa309c2058454081eb13b635cc1038119009a013c8d58ac0809f009c35c896503d618f4819805f294d0136001800518fe1b547c640338006009c01f804b153a004c0b086b90b722a04557896503d6299c531864503de29cca148ac101d20bb497587c9054e1b8463c8033040d012e001803f155e012c37d846f1581012e0138003150200fc557853b12ca299c35c81eb0c8607bc53990d30001010e1858004808313fc001403fa8d2000a01dc2d7189a00ec1a88aae8077009c0398001003a2abc2ea89bd007301846a04031864634f2014c02902c214dc018402980520b5c61c40299546009c5d58039005230cc4d980310dc2059a01cc0291866000c27f8031004e000c5d58b51187e50c48708001187a258c5bb4031800613fc37e82dd05e2164a014c031004e2eac0f38341154606dc370846f181619340144031804e2eac0f385790006009c5518c3f2862081c4d980730002007403088f719fd00be02b85bc805700f466c40279bda000a011ce1304aa3302010c31706a22702008c01106b60d3c1b18d42802300446a580771a9d007e00f802106b60d3c138402186b60d3c6a4401f86de0d7428d401186ba0d8479c4005800650bc008801d00e60014695401d80c600041af401b931e0b3c4e44011800637b400840198de6498a008c2d70021005607283211849004600894a71a1200541a880731a66018467a4015a85e000a008c0030002140400194bd00960d146cc8103114600442d693eb0dbd00461a295af22d9) (ReplayFast.packedGroup 6 0x3934759839722ba062c414400d801201440038965001a0082004c00f00020034004400f800e2594069808f027e01cc006800712ca29e4047800701a625947768ec904ce08ac0714009800e25944e489c7003618040588ece800f009408a8007021a00cc047927900ce018c02585a4800f001c01280110232026c0198025022a002417d8079000249e4075802922da0b5c723805d015a03f402d4009804a004408c81150066002403e80dd007e03b400a80df064202b400740158dea155c02e8014801f004c00b8115001e02a400c801f05b10066306860101ae006406a400f81460354300819d05b1002601f8013000e00940088119022a002401d84e100ba0274007801f80da03f2004c025022a003c0368073007a0022007c033001e001c012801102320414015802f0125003e0198007004a004408c813f008a011c04d400980ba02b407e808d1d5d001e019802500120b3c0178007022a0114025803500063fdc0078601003e0352007cd2901ce0184007805c803f3fdc059800101d602b400f404b808a007404780bb0096044417d80eb00510116001932a806b3fdc09f4007801200bc0128115008a00d40478007059e0134471914b035a15442ab80ed08de044a026c06d00e603e402e4035805e009408a82fb0069011600482cf005e00940088119022a02cc0228035a4f203ac01a4045811e03747508151007a3482017c04d005e0094040822520ca08ac0868011023201e485d80dd007e092c012815100a63502017c025022a02048e290bb00f20bd4015817f00f605da004c02f008a01f4004802b009b00fc082402b804a0454040808f238a42ec17a817f111a05140a8802a801301f40478009000f011c003813e808f009408a9555008e452ca47805d0111011e38a888d0bca09540a2802a801301f404780031fee0022022c025022a000417d927901d601e40228ff7015a016a022c025022a49e417d80eb00f200d62d2900f008a02f421e8106800f00f40034029815e016c0368028805f009400881191499004600980110456025c01f8161186607ac0168c3f16a230e435c863d03de042c5bb402d80260472008c03f002100a67fb9154803f045400f4011814a004200fc20902aa3d1a008c013002202040948029004a045400f806d01fa0172008c013012e30cc0f5816102520204008804d011a013c63c8c770c824e8a00fc013012e30cc0f581290102009408a801f09b605547a380a9001e33ea00fc0130252020404b8c3303d600a4012801f05f603ac0568208803f004c0b081290102025c066808f14262b247838c891ef63a8400f863b13363ddc04640298026000400e8073019a34841ad8f0a804b00fc0168047045631340378033004a011c0148055005a0b0430081eb02160234017402d806601540128047005a15e402f806b006a11bc04692b11841017e0149279005a15e40198025008e017c11492b100ca00d40828f9300ed019600980970bda027a02fc5790c1a02fc0468e9d006a08dc03a402d8066009430680550052011c93c803f18a62d5c0328237059e3b3c060802c80ab011c01482fb01dd00d630681eb005f010c6fb4029804a011c047805f014a01cc02a803f005e08ac038810100520c541908aa68053000c79a8e131d6600d401480c7245a1efca4e40718026023c03083171a8202546a5402f8026017c052803f02c20154039808f004a011c041803300c2350406680d5005e01c2041c31702a60c84554405f807e004c023805f012e019427080830049029e11b81f2810700cc115806f0c1a02b40218e1880f71834038c22b01ad017e012805f16f60b5c0098c330d7605840198b57073e565202fc01302c200940f5805f14260b5c0198b7718720ce40db405f85ae02b400984e10d7607ac0b08025006601c45bf860d00be3aea038c2cf011e1b8c19c93cd036e1a0406b8f3480bf000c08281031e2d015600984db0076029c05440259582011c038805505f649e4075805f068a0cbc1328025019e010c7fb812706d6036c39e8df8804b015417d805f068a0cbc93c8ac1004a01da02fc05524f22b0402f807700f3009407b40778086226a02fd27905f6017c031c0bb201d017e023832f007a099406780b520d6001a02acac1011e01f405c80ff00e2015401f80f480ab01f4047805f007e015202fc0431be101560f58c54808f015404080e9008e0b5c6308047158200fc1a885fb018a0bec93c80eb00be0034041405f80260584560808118aa07ac5928c67049a000c63c4047807e0b5c0238081006601bc02a805e808f020402382d700aa004c03b8063187101de009816100c6313458f84e103d6190419f80ad00ed018e019805f8c1a03a2023c01301020b5c0008079007e040457a85cb12d2058401d80c900c60cdc04c805f0676011a031c01302c201ec0318a5a80f301cc00e800100f2008c16480d081d3010c70540db8086375a062c08f00fa2b0404080b9804600f402180b59fee37c2011c0430046381203ed48b00e101e603083171a51018e528852c805b0004056802c80630184018402d8c9e0bec075826b01e62ad44fc804301b619aa00bc0d3019a13840764005802e0012014c3070009007e0318004802300a44f24003800600fc04680790aae0b8c0cd802d015a4a4400888ad003d0046203801080f3)) (q (ReplayFast.packedGroup 4 0x4401486431061004e00b800100e60b5c00c800b8202002c069801300c2352a00cc2d7003a00cc1a9801900ae3cba00cc353003a029c00e807312f62d1c030827f1a6d005e019800101aa0074039802500320b5c0308017263234da012c00101aa007403982d7004a34dc03089c6804b09fc012401380260252013c013004d00ae00980908053004c10e402580263062011c013019900160028f768043001402e401f8026025a00dc013022d006600989ae802f004c61a4015802630ea008c0131815003e0098b50801b004c61c4009802630fa003c01316ed001605080038026001c4b280032296019c6cc898501a61b8c0028009027e010c0408051051600fc0b0810503563624072894d010e01644a540098026001c0018067229636644c286e301a625940369557217206ac6c482d7007e03944a680871296058402c40058006086c9168005204d000e0019555000600340048049204e030c109932b0166052a006c0130006001c93c80d3011e41744b2803f02c2011401189850012038c71c8c891a423a846d880fb037200dc06c818b023640243a395910e5e022a004d32b04260912001c0070012000c03c80d28007002485d800900a2043400389650006099c53c8eec8007010c004808104e60434003896500060a2c0da800d1c26) (q (ReplayFast.packedGroup 3 0x60028003010a007403982e700020b5c00380b7004e34dc030809900fe01a47974007803e0b9c006800185ae0004039800b01a9001600282e7000500160038009000a006c05b8014800b0004003800901aa000c3298005138e003601982d7003a01cc030803100220104046835101c233fa004c001001200340a9803300fa00444e4400d80660b5c0008353001e015c00682d706a6003c3298001000a00444c2895112fa413c3d6897702be08c40654011803a01cc01c400f803a000403980d70072270a006c0d300c20c8c01580ab016e0372004c0090ca600140164007802e004c16b80330002008c006800f000e) (ReplayFast.packedGroup 0 0x8400086790005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32040 : (runProg 6 (evenMask 217) (s32040,get4 s32040 0) p32040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6607 := (m.poolC false [33, 36] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h40 h63 h64 h76 h82 h84 h90 h91 h94 h98 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32040 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3707,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z804,Z4977,Z804,Z804⟩,⟨Z1853,Z5710,Z1853,Z1853⟩,⟨Z2673,(R Z7105 u116 116),Z2673,Z2673⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4047 u63 63) u76 76) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1102 u18 18),(R (R (R Z5126 u63 63) u84 84) u127 127),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u57 Z2089 57),(R Z6419 u98 98),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u40 Z2890 40),Z7342,(R u40 Z2890 40),(R u40 Z2890 40)⟩⟩,⟨⟨(R u65 Z415 65),Z4496,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),Z5265,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2276 107),(R Z6785 u98 98),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 Z3304 126),(R Z7688 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z652,(R Z4816 u76 76),Z652,Z652⟩,⟨Z1649,(R (R Z5580 u63 63) u127 127),Z1649,Z1649⟩,⟨(R u40 Z2465 40),(R Z6915 u116 116),(R u40 Z2465 40),(R u40 Z2465 40)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3750,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z854 65),Z5007,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1914 117),(R (R Z5746 u63 63) u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2749 117),Z7185,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z295,(R Z4168 u84 84),Z295,Z295⟩,⟨(R u7 Z1143 7),(R Z5155 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2159,Z6714,Z2159,Z2159⟩,⟨(R u57 Z2945 57),Z7435,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z464 u26 26),Z4676,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1470,(R (R Z5306 u63 63) u127 127),Z1470,Z1470⟩,⟨Z2336,Z6830,Z2336,Z2336⟩,⟨Z3352,(R (R Z7742 u28 28) u98 98),Z3352,Z3352⟩⟩,⟨⟨Z687,(R Z4852 u76 76),Z687,Z687⟩,⟨(R u65 Z1701 65),(R (R Z5607 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2509 57),(R Z6961 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3820,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z942,Z5039,Z942,Z942⟩,⟨(R Z1975 u98 98),(R (R Z5788 u63 63) u127 127),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u62 Z2787 62),(R (R Z7249 u28 28) u98 98),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4249 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1183,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1183,Z1183⟩,⟨(R u107 Z2224 107),Z6739,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u57 Z3033 57),Z7569,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4736 u76 76) u91 91),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u62 Z1516 62),(R (R (R Z5453 u63 63) u91 91) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2367 62),(R Z6854 u116 116),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3390,Z7820,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z719 7),(R Z4891 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1788,(R (R Z5646 u63 63) u127 127),Z1788,Z1788⟩,⟨(R Z2584 u18 18),Z7003,(R Z2584 u18 18),(R Z2584 u18 18)⟩,Z3610⟩⟩,⟨⟨⟨Z161,Z3864,Z161,Z161⟩,⟨(R Z1046 u53 53),(R Z5071 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2021 71),(R (R Z5861 u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2847 u53 53) u63 63),Z7303,(R (R Z2847 u53 53) u63 63),(R (R Z2847 u53 53) u63 63)⟩⟩,⟨⟨(R u7 Z340 7),Z4392,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1217,Z5240,Z1217,Z1217⟩,⟨Z2255,Z6761,Z2255,Z2255⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7596 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z615,(R (R Z4765 u76 76) u84 84),Z615,Z615⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R (R Z5508 u63 63) u91 91) u127 127),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R (R Z2422 u43 43) u63 63),Z6889,(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,Z3443⟩,⟨⟨Z765,Z4925,Z765,Z765⟩,⟨Z1821,(R (R Z5671 u63 63) u127 127),Z1821,Z1821⟩,⟨Z2656,Z7055,Z2656,Z2656⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3713,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z808,Z4984,Z808,Z808⟩,⟨(R (R Z1869 u104 104) u116 116),Z5715,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2677,Z7124,Z2677,Z2677⟩⟩,⟨⟨Z267,Z4076,Z267,Z267⟩,⟨(R u82 Z1108 82),(R Z5133 u84 84),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u121 Z2117 121),Z6497,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2913,Z7366,Z2913,Z2913⟩⟩,⟨⟨(R u65 Z424 65),Z4524,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5271,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2285,Z6806,Z2285,Z2285⟩,⟨Z3318,Z7702,Z3318,Z3318⟩⟩,⟨⟨Z657,(R Z4828 u76 76),Z657,Z657⟩,⟨(R Z1653 u94 94),Z5588,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2484,Z6923,Z2484,Z2484⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 (R u82 Z907 82) 90),Z5013,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u40 Z1928 40),Z5761,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u117 Z2757 117),(R Z7192 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4180 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1149 7),(R Z5173 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2183 u98 98) u122 122),Z6719,(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,⟨(R u121 Z2955 121),(R Z7449 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4691 u63 63) u127 127),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1485,(R Z5418 u91 91),Z1485,Z1485⟩,⟨(R Z2345 u125 125),(R Z6837 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3359,(R (R Z7764 u28 28) u116 116),Z3359,Z3359⟩⟩,⟨⟨Z696,(R (R (R Z4858 u63 63) u76 76) u127 127),Z696,Z696⟩,⟨Z1720,Z5615,Z1720,Z1720⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6973,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3550⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3828,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z967 u84 84) u91 91),Z5049,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R (R Z5836 u63 63) u127 127),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7261,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4324 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1195,(R Z5211 u91 91),Z1195,Z1195⟩,⟨(R u107 Z2233 107),Z6745,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3071,Z7579,Z3071,Z3071⟩⟩,⟨⟨Z550,(R Z4741 u76 76),Z550,Z550⟩,⟨Z1555,(R Z5462 u91 91),Z1555,Z1555⟩,⟨(R u126 Z2382 126),(R Z6860 u98 98),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3417,Z7831,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4902 u63 63) u76 76) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u107 Z1793 107),Z5653,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2613,(R (R Z7014 u98 98) u116 116),Z2613,Z2613⟩,Z3615⟩⟩,⟨⟨⟨Z166,Z3874,Z166,Z166⟩,⟨Z1054,(R Z5102 u84 84),Z1054,Z1054⟩,⟨(R u40 Z2038 40),(R (R Z5868 u63 63) u127 127),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R (R Z2851 u53 53) u63 63),(R Z7322 u28 28),(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z4420 u63 63) u127 127),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1228,(R (R Z5246 u63 63) u127 127),Z1228,Z1228⟩,⟨Z2259,Z6767,Z2259,Z2259⟩,⟨(R u62 Z3183 62),Z7601,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z625,(R Z4772 u76 76),Z625,Z625⟩,⟨Z1606,Z5519,Z1606,Z1606⟩,⟨(R u107 Z2428 107),(R Z6893 u98 98),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3449⟩,⟨⟨Z775,Z4931,Z775,Z775⟩,⟨(R u40 Z1825 40),Z5691,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2660 u116 116),Z7064,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3727,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R (R Z4990 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1894 u53 53),Z5729,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2681,Z7141,Z2681,Z2681⟩⟩,⟨⟨Z287,(R (R Z4117 u63 63) u127 127),Z287,Z287⟩,⟨(R u82 Z1121 82),(R Z5138 u84 84),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6527 u116 116),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z2928 u104 104),Z7384,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u65 Z431 65),Z4568,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),(R (R Z5276 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2316,Z6811,Z2316,Z2316⟩,⟨Z3326,(R Z7716 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z676,(R Z4838 u76 76),Z676,Z676⟩,⟨(R Z1658 u94 94),Z5596,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2499,Z6933,Z2499,Z2499⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3775,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,Z5018,Z917,Z917⟩,⟨(R u40 Z1937 40),Z5771,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7200 u116 116),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4188 u63 63) u84 84) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),(R Z5178 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2188 u98 98) u122 122),Z6725,(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,⟨(R u121 Z2962 121),Z7458,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4708 u63 63) u127 127),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5432 u91 91),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u62 Z2351 62),(R Z6844 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3376,Z7778,Z3376,Z3376⟩⟩,⟨⟨(R Z703 u94 94),(R Z4865 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1727,Z5633,Z1727,Z1727⟩,⟨(R u121 Z2547 121),Z6983,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z977,(R Z5059 u84 84),Z977,Z977⟩,⟨(R u7 Z1992 7),Z5845,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2809 126),(R (R Z7270 u98 98) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4352 u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1201,Z5224,Z1201,Z1201⟩,⟨(R u107 Z2237 107),Z6751,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7587,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z557,(R (R (R Z4750 u63 63) u76 76) u127 127),Z557,Z557⟩,⟨Z1564,(R (R (R Z5472 u63 63) u91 91) u127 127),Z1564,Z1564⟩,⟨(R u126 Z2390 126),Z6871,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3425,(R Z7852 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z740 71),(R Z4911 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u107 Z1799 107),Z5658,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2630,Z7037,Z2630,Z2630⟩,Z3619⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3878,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1070,(R Z5113 u84 84),Z1070,Z1070⟩,⟨(R u40 Z2047 40),Z6051,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2857,Z7329,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4467 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1232,Z5252,Z1232,Z1232⟩,⟨(R Z2264 u43 43),Z6773,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R (R u62 Z3194 62) u64 64),(R (R Z7610 u98 98) u116 116),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z635,(R Z4778 u76 76),Z635,Z635⟩,⟨(R Z1630 u64 64),Z5532,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u107 Z2434 107),Z6898,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3456⟩,⟨⟨Z780,(R Z4953 u91 91),Z780,Z780⟩,⟨(R u40 Z1831 40),Z5696,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R Z2664 u116 116),Z7073,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 (R u65 Z847 65) 82),(R (R Z5001 u63 63) u127 127),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1902,Z5738,Z1902,Z1902⟩,⟨Z2685,(R Z7168 u116 116),Z2685,Z2685⟩⟩,⟨⟨Z291,(R Z4140 u84 84),Z291,Z291⟩,⟨(R u7 Z1135 7),(R Z5145 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2145,(R Z6615 u98 98),Z2145,Z2145⟩,⟨(R u57 Z2939 57),(R Z7413 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z453,(R (R Z4647 u63 63) u127 127),Z453,Z453⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5297 u63 63) u127 127),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2325,Z6822,Z2325,Z2325⟩,⟨Z3337,(R (R Z7733 u28 28) u98 98),Z3337,Z3337⟩⟩,⟨⟨Z680,(R Z4846 u76 76),Z680,Z680⟩,⟨(R u1 Z1672 1),Z5602,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2504 u104 104),Z6942,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3782,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z932,Z5030,Z932,Z932⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R Z5778 u63 63) u127 127),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7239,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4215,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R Z5184 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2220 107),Z6732,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7472 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z514,(R (R Z4731 u63 63) u127 127),Z514,Z514⟩,⟨(R u62 Z1504 62),(R Z5446 u91 91),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2360 62),Z6849,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3384,(R (R Z7801 u98 98) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z710 7),(R Z4884 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1735,Z5638,Z1735,Z1735⟩,⟨Z2560,(R Z6992 u28 28),Z2560,Z2560⟩,Z3594⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3860,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z994 u18 18) u28 28),(R Z5063 u84 84),(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨(R u7 Z1997 7),Z5854,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2816 126),Z7294,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4367 u63 63) u91 91) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1206,(R (R Z5234 u63 63) u127 127),Z1206,Z1206⟩,⟨(R u107 Z2241 107),Z6755,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7591 u28 28),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4756 u76 76) u84 84),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1581,(R Z5496 u91 91),Z1581,Z1581⟩,⟨Z2396,Z6884,Z2396,Z2396⟩,Z3433⟩,⟨⟨(R u71 Z748 71),(R Z4919 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1814,Z5664,Z1814,Z1814⟩,⟨Z2637,Z7044,Z2637,Z2637⟩,Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3999 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1098 u18 18),(R Z5120 u84 84),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u40 Z2054 40),Z6307,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z2878,(R Z7335 u98 98),Z2878,Z2878⟩⟩,⟨⟨Z387,Z4475,Z387,Z387⟩,⟨(R u57 Z1248 57),Z5258,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2270 107),Z6780,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7628 u116 116),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z647,(R (R Z4802 u76 76) u91 91),Z647,Z647⟩,⟨Z1639,(R (R Z5565 u63 63) u127 127),Z1639,Z1639⟩,⟨Z2454,Z6902,Z2454,Z2454⟩,Z3471⟩,⟨⟨Z794,Z4967,Z794,Z794⟩,⟨(R u40 Z1836 40),(R (R Z5701 u63 63) u127 127),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2669,Z7096,Z2669,Z2669⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z805 u76 76),(R (R Z4978 u63 63) u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),Z5711,(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨Z2674,Z7112,Z2674,Z2674⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4052 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u82 Z1103 82),(R Z5127 u84 84),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u57 Z2091 57),(R Z6443 u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u40 Z2897 40),Z7350,(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4510 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),Z5266,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2279,Z6786,Z2279,Z2279⟩,⟨(R u126 Z3305 126),(R Z7693 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z653,(R Z4819 u76 76),Z653,Z653⟩,⟨Z1650,(R (R Z5585 u63 63) u127 127),Z1650,Z1650⟩,⟨(R u40 Z2472 40),Z6917,(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3754,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),Z5009,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1919,Z5750,Z1919,Z1919⟩,⟨(R u117 Z2751 117),(R Z7186 u116 116),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z296,(R Z4172 u84 84),Z296,Z296⟩,⟨(R u7 Z1145 7),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2161,Z6715,Z2161,Z2161⟩,⟨(R u57 Z2946 57),(R Z7442 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z466 u26 26),Z4684,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1471,Z5310,Z1471,Z1471⟩,⟨Z2339,(R Z6831 u98 98),Z2339,Z2339⟩,⟨Z3353,(R (R Z7744 u28 28) u98 98),Z3353,Z3353⟩⟩,⟨⟨Z689,(R Z4853 u76 76),Z689,Z689⟩,⟨(R u65 Z1703 65),Z5610,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2515 57),Z6962,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,Z5040,Z943,Z943⟩,⟨(R (R Z1976 u98 98) u104 104),(R (R Z5822 u63 63) u127 127),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u62 Z2789 62),(R Z7253 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4251 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1189,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1189,Z1189⟩,⟨(R u107 Z2225 107),Z6741,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u121 Z3046 121),Z7572,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4737 u76 76),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u62 Z1520 62),(R Z5454 u91 91),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2368 62),(R Z6856 u98 98),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3412,Z7822,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1790 u43 43),Z5650,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2585 u18 18),Z7005,(R Z2585 u18 18),(R Z2585 u18 18)⟩,Z3611⟩⟩,⟨⟨⟨Z162,Z3866,Z162,Z162⟩,⟨(R Z1049 u53 53),(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2022 71),(R (R Z5862 u63 63) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2848 u53 53),Z7304,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4412,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1222,Z5241,Z1222,Z1222⟩,⟨Z2256,(R Z6762 u116 116),Z2256,Z2256⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7597 u98 98),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z618,(R (R Z4766 u76 76) u84 84),Z618,Z618⟩,⟨(R Z1603 u127 127),Z5509,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2423 u43 43),Z6890,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3445⟩,⟨⟨Z770,Z4926,Z770,Z770⟩,⟨Z1822,Z5681,Z1822,Z1822⟩,⟨Z2657,Z7056,Z2657,Z2657⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3715,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z809 u76 76),Z4985,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R Z5716 u63 63) u127 127),(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨Z2678,(R Z7126 u116 116),Z2678,Z2678⟩⟩,⟨⟨Z268,Z4100,Z268,Z268⟩,⟨(R u82 Z1114 82),(R Z5135 u84 84),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u121 Z2119 121),Z6499,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2925 u104 104) u116 116),Z7367,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z427 65),Z4528,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5272,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R Z2294 u76 76),(R Z6808 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3319,(R Z7703 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z663,(R Z4832 u76 76),Z663,Z663⟩,⟨(R Z1654 u94 94),Z5591,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2487,Z6926,Z2487,Z2487⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 (R u82 Z908 82) 90),Z5014,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1931,(R (R Z5767 u63 63) u127 127),Z1931,Z1931⟩,⟨(R u117 Z2758 117),Z7193,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4184 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),(R Z5175 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2185 u122 122),Z6720,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z2956 121),(R (R Z7451 u28 28) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u90 Z483 90),Z4700,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1487,(R Z5429 u91 91),Z1487,Z1487⟩,⟨(R Z2346 u125 125),(R Z6839 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3372,(R Z7765 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z699 u94 94),(R Z4861 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1723,(R (R Z5616 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u121 Z2541 121),(R Z6974 u98 98),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3572⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3829,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5050 u63 63) u127 127),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R (R Z5837 u63 63) u127 127),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7262,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4340 u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1197,(R Z5220 u91 91),Z1197,Z1197⟩,⟨(R u107 Z2234 107),(R Z6746 u116 116),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3092 u64 64),Z7581,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z551,(R Z4745 u76 76),Z551,Z551⟩,⟨Z1556,(R (R (R Z5463 u63 63) u91 91) u127 127),Z1556,Z1556⟩,⟨(R u126 Z2384 126),(R (R Z6861 u98 98) u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3420,(R Z7838 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4903 u63 63) u76 76) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1794,Z5655,Z1794,Z1794⟩,⟨Z2619,Z7023,Z2619,Z2619⟩,Z3616⟩⟩,⟨⟨⟨Z180,Z3875,Z180,Z180⟩,⟨(R u117 Z1058 117),(R Z5105 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u40 Z2041 40),(R (R Z5872 u63 63) u127 127),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u117 Z2852 117),Z7323,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u71 Z361 71),Z4423,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1229 u84 84),Z5247,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2260,Z6770,Z2260,Z2260⟩,⟨(R u62 Z3191 62),Z7602,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z628,(R Z4773 u76 76),Z628,Z628⟩,⟨Z1614,(R (R Z5520 u63 63) u127 127),Z1614,Z1614⟩,⟨Z2429,Z6894,Z2429,Z2429⟩,Z3451⟩,⟨⟨Z777,Z4935,Z777,Z777⟩,⟨Z1828,(R (R Z5692 u63 63) u127 127),Z1828,Z1828⟩,⟨(R Z2661 u116 116),Z7069,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3729,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 (R u65 Z840 65) 82),Z4991,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R Z1897 u53 53),(R (R Z5731 u63 63) u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2682,(R Z7143 u116 116),Z2682,Z2682⟩⟩,⟨⟨Z288,(R (R Z4119 u63 63) u127 127),Z288,Z288⟩,⟨(R Z1126 u94 94),(R Z5141 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2126 121),(R Z6533 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z7393 u116 116),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨Z436,(R (R Z4587 u63 63) u127 127),Z436,Z436⟩,⟨(R Z1364 u28 28),(R (R Z5291 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2318,Z6814,Z2318,Z2318⟩,⟨Z3328,(R Z7721 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z677,(R Z4842 u76 76),Z677,Z677⟩,⟨Z1659,(R (R Z5597 u63 63) u127 127),Z1659,Z1659⟩,⟨(R Z2501 u104 104),Z6934,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3517⟩⟩,⟨⟨⟨Z35,Z3776,Z35,Z35⟩,⟨Z922,Z5019,Z922,Z922⟩,⟨Z1949,(R (R Z5773 u63 63) u127 127),Z1949,Z1949⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7217 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),Z4200,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1167 71),(R Z5180 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2216 107),Z6728,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u121 Z2963 121),(R Z7459 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4724,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5442 u63 63) u91 91) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u62 Z2354 62),(R (R Z6846 u28 28) u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3378,Z7791,Z3378,Z3378⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z4867 u63 63) u76 76) u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1729,Z5635,Z1729,Z1729⟩,⟨(R u121 Z2548 121),Z6986,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z980,(R Z5060 u84 84),Z980,Z980⟩,⟨(R u7 Z1993 7),(R (R Z5846 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2812 126),(R Z7281 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4360 u91 91),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1202,Z5225,Z1202,Z1202⟩,⟨(R u107 Z2238 107),Z6752,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3107,(R Z7588 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z559,(R (R Z4751 u76 76) u84 84),Z559,Z559⟩,⟨Z1574,(R (R (R Z5487 u63 63) u91 91) u127 127),Z1574,Z1574⟩,⟨(R u126 Z2391 126),(R Z6872 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3427⟩,⟨⟨(R u71 Z742 71),(R Z4914 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u107 Z1802 107),Z5660,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2632,Z7038,Z2632,Z2632⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3879,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1076,(R (R (R Z5114 u63 63) u84 84) u127 127),Z1076,Z1076⟩,⟨(R u40 Z2050 40),(R Z6071 u98 98),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u117 Z2863 117),Z7332,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4468 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1233 u84 84),Z5255,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2267 u43 43),Z6775,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R u126 Z3201 126),Z7615,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z641,(R Z4781 u76 76),Z641,Z641⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5541 u63 63) u127 127),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u107 Z2438 107),(R Z6899 u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3458⟩,⟨⟨Z783,(R Z4959 u91 91),Z783,Z783⟩,⟨Z1833,(R (R Z5697 u63 63) u127 127),Z1833,Z1833⟩,⟨Z2665,Z7076,Z2665,Z2665⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z5002,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1903 117),Z5740,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2686,Z7173,Z2686,Z2686⟩⟩,⟨⟨Z292,(R Z4144 u84 84),Z292,Z292⟩,⟨(R u7 Z1137 7),(R Z5146 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2149,(R Z6619 u98 98),Z2149,Z2149⟩,⟨(R u57 Z2940 57),Z7414,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4648 u63 63) u127 127),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1447,Z5300,Z1447,Z1447⟩,⟨Z2330,Z6823,Z2330,Z2330⟩,⟨Z3339,(R Z7734 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z682,(R Z4847 u76 76),Z682,Z682⟩,⟨(R u1 Z1674 1),Z5603,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2505 u104 104),(R Z6944 u116 116),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3783,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z935,(R (R Z5035 u63 63) u127 127),Z935,Z935⟩,⟨(R (R Z1972 u98 98) u104 104),Z5780,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2772,Z7244,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z320 71),Z4223,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),(R Z5185 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2221 107),Z6733,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7484 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4732 u63 63) u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u62 Z1509 62),(R Z5448 u91 91),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2362 62),Z6850,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3385,(R (R Z7806 u98 98) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z713 7),(R Z4886 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1738,Z5640,Z1738,Z1738⟩,⟨Z2566,(R (R Z6993 u28 28) u98 98),Z2566,Z2566⟩,Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3861,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z996 u18 18) u28 28),(R Z5066 u84 84),(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨(R u71 Z2016 71),Z5855,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2818 126),Z7295,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4368 u63 63) u91 91) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1207,Z5235,Z1207,Z1207⟩,⟨Z2242,Z6757,Z2242,Z2242⟩,⟨(R Z3120 u122 122),(R Z7593 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4758 u76 76) u84 84),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1582,(R (R (R Z5498 u63 63) u91 91) u127 127),Z1582,Z1582⟩,⟨Z2401,Z6885,Z2401,Z2401⟩,Z3437⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1818,Z5666,Z1818,Z1818⟩,⟨Z2651,Z7047,Z2651,Z2651⟩,Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4021 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1099 u18 18),(R Z5121 u84 84),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u40 Z2055 40),Z6313,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u40 Z2884 40),Z7339,(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨(R u1 Z389 1),Z4484,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5260,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u107 Z2271 107),Z6782,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3301 126),(R Z7630 u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z649,(R (R Z4807 u76 76) u91 91),Z649,Z649⟩,⟨Z1640,(R (R Z5571 u63 63) u127 127),Z1640,Z1640⟩,⟨(R u40 Z2459 40),Z6908,(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3472⟩,⟨⟨Z798,Z4969,Z798,Z798⟩,⟨(R u40 Z1837 40),Z5705,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2670,(R Z7097 u28 28),Z2670,Z2670⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3710,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z806 u76 76),Z4980,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1866 u98 98) u104 104),Z5712,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2675,Z7119,Z2675,Z2675⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4055,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R Z5128 u84 84),Z1105,Z1105⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6493 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z2900 u64 64),(R Z7351 u116 116),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4511 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z5267 u63 63) u127 127),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2280,Z6789,Z2280,Z2280⟩,⟨(R u126 Z3306 126),(R (R Z7695 u28 28) u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z654,(R (R (R Z4825 u63 63) u76 76) u127 127),Z654,Z654⟩,⟨Z1651,(R (R Z5586 u63 63) u127 127),Z1651,Z1651⟩,⟨(R Z2477 u64 64),Z6919,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 (R u82 Z895 82) 90),Z5010,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1924,(R (R Z5751 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u117 Z2752 117),Z7189,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z297,(R Z4177 u84 84),Z297,Z297⟩,⟨(R u7 Z1146 7),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2162,Z6716,Z2162,Z2162⟩,⟨(R u57 Z2947 57),Z7443,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u90 Z472 90),Z4688,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1472,(R (R Z5311 u63 63) u127 127),Z1472,Z1472⟩,⟨(R Z2342 u125 125),Z6832,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3355,(R (R (R Z7746 u28 28) u98 98) u116 116),Z3355,Z3355⟩⟩,⟨⟨Z691,(R Z4854 u76 76),Z691,Z691⟩,⟨(R u65 Z1704 65),Z5612,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2516 57),(R Z6969 u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3546⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3824,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5041 u63 63) u127 127),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1977,(R (R Z5827 u63 63) u127 127),Z1977,Z1977⟩,⟨(R u62 Z2790 62),(R (R Z7255 u28 28) u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4252 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1191,(R Z5208 u91 91),Z1191,Z1191⟩,⟨(R u107 Z2226 107),Z6742,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7575,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z547,(R Z4738 u76 76),Z547,Z547⟩,⟨Z1553,(R Z5456 u91 91),Z1553,Z1553⟩,⟨(R u126 Z2377 126),(R Z6857 u98 98),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3413,(R Z7828 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z722 7),(R Z4895 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1791 u43 43),(R (R Z5651 u63 63) u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2586 u18 18),(R Z7007 u116 116),(R Z2586 u18 18),(R Z2586 u18 18)⟩,Z3613⟩⟩,⟨⟨⟨Z163,Z3868,Z163,Z163⟩,⟨Z1051,(R (R Z5092 u84 84) u91 91),Z1051,Z1051⟩,⟨(R u71 Z2023 71),Z5866,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2849 u53 53) u63 63),(R Z7305 u116 116),(R (R Z2849 u53 53) u63 63),(R (R Z2849 u53 53) u63 63)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4417 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1223,Z5244,Z1223,Z1223⟩,⟨Z2257,Z6764,Z2257,Z2257⟩,⟨(R u62 Z3181 62),Z7598,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z620,(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127),Z620,Z620⟩,⟨(R (R Z1604 u91 91) u127 127),Z5510,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6891 u28 28),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3446⟩,⟨⟨Z771,Z4927,Z771,Z771⟩,⟨(R u40 Z1823 40),(R (R Z5686 u63 63) u127 127),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2658,Z7059,Z2658,Z2658⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3725,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z810 u76 76),Z4988,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1871,Z5726,Z1871,Z1871⟩,⟨Z2679,(R Z7128 u28 28),Z2679,Z2679⟩⟩,⟨⟨Z269,Z4104,Z269,Z269⟩,⟨(R u82 Z1115 82),(R Z5136 u84 84),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6517,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z2926 u116 116),(R Z7371 u98 98),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4551 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5274,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2295,Z6809,Z2295,Z2295⟩,⟨Z3321,(R Z7708 u98 98),Z3321,Z3321⟩⟩,⟨⟨Z664,(R Z4835 u76 76),Z664,Z664⟩,⟨(R Z1655 u94 94),Z5592,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2490,Z6928,Z2490,Z2490⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 (R u82 Z910 82) 90),Z5015,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u40 Z1935 40),Z5768,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u117 Z2761 117),Z7198,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4185 u63 63) u84 84) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),(R Z5176 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2186 u98 98) u122 122),Z6722,(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨(R u121 Z2957 121),(R Z7452 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z484,Z4704,Z484,Z484⟩,⟨Z1490,(R (R (R Z5430 u63 63) u91 91) u127 127),Z1490,Z1490⟩,⟨(R Z2347 u125 125),(R (R Z6840 u28 28) u98 98),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3373,(R (R Z7766 u28 28) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R Z701 u94 94),(R Z4862 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1724,(R (R Z5631 u63 63) u127 127),Z1724,Z1724⟩,⟨(R u121 Z2542 121),Z6976,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3830,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z969 u91 91),(R (R Z5055 u63 63) u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R Z5842 u63 63) u127 127),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7263 u116 116),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4343 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1199,(R (R (R Z5221 u63 63) u91 91) u127 127),Z1199,Z1199⟩,⟨(R u107 Z2235 107),Z6748,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7584,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z553,(R Z4748 u76 76),Z553,Z553⟩,⟨Z1558,(R Z5465 u91 91),Z1558,Z1558⟩,⟨(R u126 Z2386 126),Z6865,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3422,(R Z7849 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z736 71),(R Z4908 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u107 Z1796 107),Z5656,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2620,(R Z7032 u116 116),Z2620,Z2620⟩,Z3617⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3876,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u117 Z1064 117),(R Z5109 u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u40 Z2042 40),Z6029,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u117 Z2854 117),Z7325,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u71 Z362 71),Z4440,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1230 u84 84),Z5248,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2261,(R Z6771 u98 98),Z2261,Z2261⟩,⟨(R u62 Z3192 62),(R Z7603 u116 116),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z631,(R Z4774 u76 76),Z631,Z631⟩,⟨(R (R Z1628 u28 28) u64 64),Z5526,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2431,Z6895,Z2431,Z2431⟩,Z3452⟩,⟨⟨Z778,(R (R Z4936 u63 63) u127 127),Z778,Z778⟩,⟨(R u40 Z1829 40),Z5693,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2662 u116 116),Z7070,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3732,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 (R u65 Z843 65) 82),Z4996,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1899,Z5736,Z1899,Z1899⟩,⟨Z2683,(R Z7146 u98 98),Z2683,Z2683⟩⟩,⟨⟨Z289,(R (R Z4132 u84 84) u91 91),Z289,Z289⟩,⟨Z1129,(R Z5142 u84 84),Z1129,Z1129⟩,⟨(R u121 Z2128 121),(R Z6603 u98 98),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2930 u104 104) u116 116),Z7396,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨Z440,Z4624,Z440,Z440⟩,⟨(R Z1365 u28 28),Z5295,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2319,(R Z6816 u116 116),Z2319,Z2319⟩,⟨Z3333,(R Z7728 u116 116),Z3333,Z3333⟩⟩,⟨⟨Z678,(R Z4843 u76 76),Z678,Z678⟩,⟨(R u1 Z1663 1),Z5598,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2502 u104 104),Z6937,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3778,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z924,(R (R Z5020 u63 63) u127 127),Z924,Z924⟩,⟨Z1959,Z5774,Z1959,Z1959⟩,⟨(R (R u117 Z2769 117) u125 125),Z7223,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z4207,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),(R Z5181 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2217 107),(R Z6729 u116 116),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7461 u98 98),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z493,(R (R Z4727 u63 63) u127 127),Z493,Z493⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5443 u91 91),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u62 Z2356 62),(R Z6847 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3380,(R Z7792 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z705,(R (R (R Z4882 u63 63) u76 76) u127 127),Z705,Z705⟩,⟨Z1732,Z5636,Z1732,Z1732⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6989,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3858,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z989,(R Z5061 u84 84),Z989,Z989⟩,⟨(R u7 Z1995 7),(R (R Z5851 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2813 126),(R Z7288 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z334,(R Z4364 u91 91),Z334,Z334⟩,⟨Z1203,Z5229,Z1203,Z1203⟩,⟨(R u107 Z2239 107),Z6753,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3116,(R (R Z7589 u28 28) u98 98),Z3116,Z3116⟩⟩,⟨⟨Z561,(R (R Z4754 u76 76) u84 84),Z561,Z561⟩,⟨(R Z1577 u63 63),(R Z5492 u91 91),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2393 126),(R Z6879 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3428⟩,⟨⟨(R u71 Z745 71),(R Z4916 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 Z1805 107),Z5661,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2633,Z7040,Z2633,Z2633⟩,Z3632⟩⟩,⟨⟨⟨Z194,Z3881,Z194,Z194⟩,⟨Z1079,(R Z5116 u84 84),Z1079,Z1079⟩,⟨(R u40 Z2052 40),Z6111,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u117 Z2864 117),(R Z7333 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z368 71),Z4471,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1234 u84 84),Z5256,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2268,Z6776,Z2268,Z2268⟩,⟨(R u126 Z3202 126),(R Z7616 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z644,(R Z4782 u76 76),Z644,Z644⟩,⟨Z1637,Z5544,Z1637,Z1637⟩,⟨(R u107 Z2440 107),Z6900,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3469⟩,⟨⟨Z787,(R (R (R Z4965 u63 63) u91 91) u127 127),Z787,Z787⟩,⟨Z1834,Z5699,Z1834,Z1834⟩,⟨Z2667,Z7078,Z2667,Z2667⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),Z5005,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1905 117),Z5741,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2746 117),Z7179,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z293,(R Z4151 u84 84),Z293,Z293⟩,⟨(R u7 Z1139 7),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2151,(R Z6695 u116 116),Z2151,Z2151⟩,⟨(R u57 Z2942 57),(R Z7421 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z462,Z4667,Z462,Z462⟩,⟨Z1461,Z5301,Z1461,Z1461⟩,⟨Z2332,Z6826,Z2332,Z2332⟩,⟨Z3341,(R Z7737 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z683,(R (R (R Z4848 u63 63) u76 76) u127 127),Z683,Z683⟩,⟨(R u65 Z1698 65),Z5605,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2506 u104 104),Z6945,(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3789,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z938,Z5036,Z938,Z938⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R Z5782 u63 63) u127 127),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R u62 Z2783 62),(R Z7246 u116 116),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4227,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2222 107),Z6735,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u57 Z3020 57),(R Z7488 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4733 u76 76) u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u62 Z1510 62),(R Z5451 u91 91),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2364 62),Z6852,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3386,(R (R Z7813 u98 98) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1765,(R (R Z5642 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2581,(R Z6995 u28 28),Z2581,Z2581⟩,Z3606⟩⟩,⟨⟨⟨Z141,Z3862,Z141,Z141⟩,⟨Z1023,(R Z5067 u84 84),Z1023,Z1023⟩,⟨(R u71 Z2018 71),(R (R Z5856 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2825,Z7298,Z2825,Z2825⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4376,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1210,Z5236,Z1210,Z1210⟩,⟨Z2253,Z6758,Z2253,Z2253⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7594 u28 28),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z599,(R (R Z4761 u76 76) u84 84),Z599,Z599⟩,⟨(R Z1600 u91 91),(R (R (R Z5502 u63 63) u91 91) u127 127),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2403,Z6886,Z2403,Z2403⟩,Z3439⟩,⟨⟨(R u71 Z751 71),Z4923,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u40 Z1819 40),Z5667,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2652,Z7049,Z2652,Z2652⟩,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4028 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1100,(R Z5122 u84 84),Z1100,Z1100⟩,⟨(R u40 Z2056 40),(R Z6319 u98 98),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z2885,Z7340,Z2885,Z2885⟩⟩,⟨⟨(R u1 Z392 1),Z4485,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5262,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u107 Z2273 107),(R Z6783 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3302 126),Z7631,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z650,(R (R (R (R Z4812 u63 63) u76 76) u91 91) u127 127),Z650,Z650⟩,⟨Z1641,Z5574,Z1641,Z1641⟩,⟨Z2461,(R Z6909 u98 98),Z2461,Z2461⟩,Z3475⟩,⟨⟨Z799,Z4972,Z799,Z799⟩,⟨Z1838,(R (R Z5706 u63 63) u127 127),Z1838,Z1838⟩,⟨Z2671,Z7098,Z2671,Z2671⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3712,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z807 u76 76),Z4981,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),Z5714,(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨Z2676,Z7122,Z2676,Z2676⟩⟩,⟨⟨Z247,Z4068,Z247,Z247⟩,⟨Z1106,(R Z5132 u84 84),Z1106,Z1106⟩,⟨(R u121 Z2115 121),(R Z6495 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2908,Z7364,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4512 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u90 Z1317 90),Z5270,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2282,(R Z6791 u116 116),Z2282,Z2282⟩,⟨(R Z3315 u127 127),Z7701,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z656,(R Z4826 u76 76),Z656,Z656⟩,⟨Z1652,Z5587,Z1652,Z1652⟩,⟨Z2481,Z6920,Z2481,Z2481⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3757,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 (R u82 Z899 82) 90),(R (R Z5011 u63 63) u127 127),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u40 Z1925 40),(R (R Z5752 u63 63) u127 127),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u117 Z2755 117),Z7191,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z298,(R Z4179 u84 84),Z298,Z298⟩,⟨(R u7 Z1148 7),(R Z5172 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2175,Z6718,Z2175,Z2175⟩,⟨(R u57 Z2948 57),(R (R Z7445 u28 28) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z473,(R (R Z4689 u63 63) u127 127),Z473,Z473⟩,⟨Z1484,(R (R Z5312 u63 63) u127 127),Z1484,Z1484⟩,⟨(R Z2344 u125 125),Z6835,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3357,(R (R Z7752 u28 28) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z693,(R Z4856 u76 76),Z693,Z693⟩,⟨(R Z1706 u98 98),Z5614,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u121 Z2535 121),Z6971,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z966 u84 84),(R (R Z5046 u63 63) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R (R Z5831 u63 63) u127 127),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u62 Z2792 62),(R Z7256 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4316 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1193,(R Z5209 u91 91),Z1193,Z1193⟩,⟨(R u107 Z2232 107),Z6744,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7578 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z548,(R Z4739 u76 76),Z548,Z548⟩,⟨Z1554,(R Z5458 u91 91),Z1554,Z1554⟩,⟨(R u126 Z2380 126),(R Z6859 u98 98),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3415,(R Z7830 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1792,(R (R Z5652 u63 63) u127 127),Z1792,Z1792⟩,⟨(R (R (R Z2607 u98 98) u116 116) u122 122),(R Z7010 u98 98),(R (R (R Z2607 u98 98) u116 116) u122 122),(R (R (R Z2607 u98 98) u116 116) u122 122)⟩,Z3614⟩⟩,⟨⟨⟨Z164,Z3873,Z164,Z164⟩,⟨(R u117 Z1053 117),(R (R (R (R Z5101 u63 63) u84 84) u91 91) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2024 u104 104),(R (R Z5867 u63 63) u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2850 u63 63),Z7320,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z4419 u63 63) u127 127),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1224,Z5245,Z1224,Z1224⟩,⟨Z2258,Z6766,Z2258,Z2258⟩,⟨(R u62 Z3182 62),Z7599,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z621,(R Z4771 u76 76),Z621,Z621⟩,⟨(R (R Z1605 u91 91) u127 127),Z5511,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6892,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3447⟩,⟨⟨Z774,Z4930,Z774,Z774⟩,⟨(R u40 Z1824 40),Z5688,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2659,Z7062,Z2659,Z2659⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3726,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z811,Z4989,Z811,Z811⟩,⟨Z1893,Z5727,Z1893,Z1893⟩,⟨Z2680,Z7138,Z2680,Z2680⟩⟩,⟨⟨Z270,Z4112,Z270,Z270⟩,⟨Z1118,(R (R (R Z5137 u63 63) u84 84) u127 127),Z1118,Z1118⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6519,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z2927 u104 104) u116 116),(R (R Z7375 u98 98) u116 116),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4552 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,Z5275,Z1358,Z1358⟩,⟨Z2310,(R Z6810 u98 98),Z2310,Z2310⟩,⟨Z3322,(R (R Z7710 u98 98) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z675,(R (R (R Z4837 u63 63) u76 76) u127 127),Z675,Z675⟩,⟨(R Z1656 u94 94),Z5593,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2493,Z6929,Z2493,Z2493⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u82 Z913 82) u84 84),Z5016,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u40 Z1936 40),Z5769,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u117 Z2764 117),Z7199,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2187 u98 98) u122 122),(R Z6723 u98 98),(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨(R u121 Z2961 121),Z7457,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4707 u63 63) u127 127),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5431 u91 91),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2348,(R Z6841 u28 28),Z2348,Z2348⟩,⟨Z3375,(R (R Z7774 u98 98) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R Z702 u94 94),(R Z4863 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1726,Z5632,Z1726,Z1726⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6978,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z976,(R (R Z5056 u63 63) u127 127),Z976,Z976⟩,⟨(R u7 Z1990 7),Z5844,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7266 u98 98),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4348 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1200,Z5222,Z1200,Z1200⟩,⟨(R u107 Z2236 107),Z6749,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7586 u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z555,(R Z4749 u76 76),Z555,Z555⟩,⟨Z1559,(R Z5471 u91 91),Z1559,Z1559⟩,⟨(R u126 Z2388 126),(R Z6867 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3424,(R Z7851 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z739 71),(R Z4909 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1797,Z5657,Z1797,Z1797⟩,⟨Z2623,Z7035,Z2623,Z2623⟩,Z3618⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3877,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u117 Z1067 117),(R Z5112 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u40 Z2044 40),Z6031,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u117 Z2855 117),Z7326,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u71 Z363 71),Z4459,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1231 u84 84),Z5251,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2262,Z6772,Z2262,Z2262⟩,⟨(R u62 Z3193 62),(R Z7608 u98 98),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z632,(R Z4777 u76 76),Z632,Z632⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5531 u63 63) u127 127),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u107 Z2432 107),Z6897,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3454⟩,⟨⟨Z779,(R Z4952 u91 91),Z779,Z779⟩,⟨(R u40 Z1830 40),Z5695,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R Z2663 u116 116),Z7071,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 (R u65 Z845 65) 82),Z5000,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u117 Z1900 117),(R (R Z5737 u63 63) u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2684,(R (R Z7150 u98 98) u116 116),Z2684,Z2684⟩⟩,⟨⟨Z290,(R Z4136 u84 84),Z290,Z290⟩,⟨(R u7 Z1132 7),(R Z5143 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,(R Z6607 u98 98),Z2136,Z2136⟩,⟨(R u57 Z2938 57),Z7412,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z444,(R (R Z4645 u63 63) u127 127),Z444,Z444⟩,⟨(R u90 Z1433 90),Z5296,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2320,(R Z6821 u98 98),Z2320,Z2320⟩,⟨Z3335,Z7729,Z3335,Z3335⟩⟩,⟨⟨Z679,(R Z4844 u76 76),Z679,Z679⟩,⟨(R u1 Z1666 1),Z5601,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2503,Z6940,Z2503,Z2503⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3780,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,Z5029,Z926,Z926⟩,⟨Z1960,Z5777,Z1960,Z1960⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7225 u116 116),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z4211,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2219 107),Z6731,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7466 u98 98) u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z499,(R (R Z4728 u63 63) u127 127),Z499,Z499⟩,⟨(R Z1499 u125 125),(R Z5444 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2358 62),(R Z6848 u98 98),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3382,(R Z7794 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z707 7),(R Z4883 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1734,(R (R Z5637 u63 63) u127 127),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6990 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3859,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z992 u18 18) u28 28),(R Z5062 u84 84),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨(R u7 Z1996 7),(R (R Z5852 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2815 126),(R Z7290 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4365 u63 63) u91 91) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1205,Z5233,Z1205,Z1205⟩,⟨(R u107 Z2240 107),(R Z6754 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7590 u28 28),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z564,(R (R Z4755 u76 76) u84 84),Z564,Z564⟩,⟨(R Z1579 u63 63),(R (R (R Z5493 u63 63) u91 91) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2394 126),(R Z6881 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3430⟩,⟨⟨(R u71 Z746 71),(R Z4918 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 Z1808 107),(R (R Z5662 u63 63) u127 127),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2635,Z7042,Z2635,Z2635⟩,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3983 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1097 u18 18),(R Z5117 u84 84),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u40 Z2053 40),Z6305,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R Z2876 u127 127),Z7334,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z386 u104 104),Z4472,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1235,(R (R Z5257 u63 63) u127 127),Z1235,Z1235⟩,⟨(R u107 Z2269 107),(R Z6777 u116 116),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3207 126),(R Z7621 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z646,(R (R (R Z4783 u63 63) u76 76) u127 127),Z646,Z646⟩,⟨Z1638,(R (R Z5550 u63 63) u127 127),Z1638,Z1638⟩,⟨(R Z2451 u127 127),Z6901,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3470⟩,⟨⟨Z788,Z4966,Z788,Z788⟩,⟨(R u40 Z1835 40),Z5700,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2668,(R Z7080 u116 116),Z2668,Z2668⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3741,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z853 65),Z5006,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 Z1911 117),(R (R Z5742 u63 63) u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2748 117),Z7184,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z294,(R Z4163 u84 84),Z294,Z294⟩,⟨(R u7 Z1141 7),(R Z5151 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2157,Z6713,Z2157,Z2157⟩,⟨(R u57 Z2943 57),(R Z7434 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z463 u26 26),(R (R Z4671 u63 63) u127 127),(R Z463 u26 26),(R Z463 u26 26)⟩,⟨Z1469,(R (R Z5302 u63 63) u127 127),Z1469,Z1469⟩,⟨Z2334,(R Z6829 u28 28),Z2334,Z2334⟩,⟨Z3351,(R (R Z7739 u28 28) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z685,(R Z4849 u76 76),Z685,Z685⟩,⟨(R u65 Z1700 65),Z5606,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,Z6960,Z2507,Z2507⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3818,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z940,Z5037,Z940,Z940⟩,⟨(R Z1974 u104 104),(R (R Z5787 u63 63) u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u62 Z2786 62),(R Z7248 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4243,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,(R Z5190 u84 84),Z1182,Z1182⟩,⟨(R u107 Z2223 107),Z6737,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u57 Z3022 57),(R Z7568 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4734 u76 76),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u62 Z1515 62),(R Z5452 u91 91),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2365 62),Z6853,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3388,(R (R Z7815 u98 98) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z716 7),(R Z4889 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1787 u43 43),Z5644,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2582 u18 18),(R (R Z6999 u28 28) u116 116),(R Z2582 u18 18),(R Z2582 u18 18)⟩,Z3609⟩⟩,⟨⟨⟨Z155,Z3863,Z155,Z155⟩,⟨Z1044,(R Z5068 u84 84),Z1044,Z1044⟩,⟨(R u71 Z2019 71),Z5860,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2832,Z7301,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z339 7),Z4380,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1212,Z5237,Z1212,Z1212⟩,⟨Z2254,Z6760,Z2254,Z2254⟩,⟨(R (R Z3123 u116 116) u122 122),(R (R Z7595 u28 28) u116 116),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z609,(R (R Z4762 u76 76) u84 84),Z609,Z609⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R (R Z5507 u63 63) u91 91) u127 127),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2405,Z6888,Z2405,Z2405⟩,Z3441⟩,⟨⟨Z758,Z4924,Z758,Z758⟩,⟨Z1820,Z5670,Z1820,Z1820⟩,⟨Z2655,(R Z7051 u116 116),Z2655,Z2655⟩,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4039 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1101 u18 18),(R Z5125 u84 84),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2083,Z6335,Z2083,Z2083⟩,⟨(R u40 Z2888 40),(R Z7341 u116 116),(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u1 Z398 1),Z4492,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5263,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u107 Z2274 107),Z6784,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3303 126),(R (R Z7650 u28 28) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z651,(R Z4813 u76 76),Z651,Z651⟩,⟨Z1642,(R (R Z5576 u63 63) u127 127),Z1642,Z1642⟩,⟨(R u40 Z2463 40),Z6911,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3498⟩,⟨⟨Z800,Z4973,Z800,Z800⟩,⟨Z1842,(R (R Z5707 u63 63) u127 127),Z1842,Z1842⟩,⟨Z2672,Z7103,Z2672,Z2672⟩,Z3696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32040 ok32040)
