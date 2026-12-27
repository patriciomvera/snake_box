import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s31186 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441003) (lf 57349) (lf 57349)) (node (lf 127005875298467) (lf 7822239228152575868956) (lf 127005875298467) (lf 127005875298467)) (node (lf 4899528773) (lf 1035944470044786772) (lf 4899528773) (lf 4899528773)) (node (lf 61029808136231) (lf 7969741127546529169444) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155211) (lf 954848888546885643) (lf 1155211) (lf 1155211)) (node (lf 7449468967) (lf 8486403088396713525292) (lf 7449468967) (lf 7449468967)) (node (lf 121509793800333) (lf 6125057697579801018376) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407076245678) (lf 936849889374634032) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7674638256168252833928) (lf 918844284206678088) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9076653868811560468630) (lf 9150611981338590085174) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577716441) (lf 7969687071156861091852) (lf 16577716441) (lf 16577716441)) (lf 210014103650366)) (node (node (lf 6375596059) (lf 864785690750451736) (lf 6375596059) (lf 6375596059)) (node (lf 869299194036617376) (lf 9150593972437638709312) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6510338079) (lf 7674737329858134196246) (lf 6510338079) (lf 6510338079)) (lf 3522871))) (node (node (node (lf 1335431) (lf 3539321) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 8265042150715703230492) (lf 1400875) (lf 1400875)) (node (lf 5436416009) (lf 125351842627684) (lf 5436416009) (lf 5436416009)) (node (lf 7584145481) (lf 7674728330355460833316) (lf 7584145481) (lf 7584145481))) (node (node (lf 112710479093893) (lf 94565516541963) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362477613) (lf 1008900882047959084) (lf 4362477613) (lf 4362477613)) (node (lf 6375989319) (lf 7305658325498614562824) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 7969930285327948841008) (lf 811059) (lf 811059))) (node (node (lf 116558702723204) (lf 954875280248963148) (lf 116558702723204) (lf 116558702723204)) (node (lf 104466155454634) (lf 8412616119798322495546) (lf 104466155454634) (lf 104466155454634)) (node (lf 66526963769429) (lf 828759097855049740) (lf 66526963769429) (lf 66526963769429)) (lf 3227913)) (node (node (lf 35736342732825) (lf 900825483422728216) (lf 35736342732825) (lf 35736342732825)) (node (lf 1017924579749298371) (lf 8412670170690432434248) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 12986944728738600452128) (lf 8781415875692177211418) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3195205))) (node (node (node (lf 1122437) (lf 3539327) (lf 1122437) (lf 1122437)) (node (lf 26941055082509) (lf 8412724189696705167388) (lf 26941055082509) (lf 26941055082509)) (node (lf 972891882211819656) (lf 855780694075883568) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 13355938164705535475786) (lf 936849888703545382) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1695889) (lf 100064618741814) (lf 1695889) (lf 1695889)) (node (lf 1466515) (lf 8412553067204515938358) (lf 1466515) (lf 1466515)) (node (lf 53331750395977) (lf 891813890416492552) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986798647) (lf 999913478834339920) (lf 7986798647) (lf 7986798647))) (node (node (lf 10404098780955983101962) (lf 123154362925152) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 4228341815) (lf 8486511182484352008250) (lf 4228341815) (lf 4228341815)) (node (lf 16711885001) (lf 7969930265536739541004) (lf 16711885001) (lf 16711885001)) (lf 3211543)) (node (node (lf 864779649745649808) (lf 1026932871938015256) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 117111747322053) (lf 109958679838792) (lf 117111747322053) (lf 117111747322053)) (node (lf 141302345375905) (lf 6494001599448057430048) (lf 141302345375905) (lf 141302345375905)) (lf 3178833))) (node (node (node (lf 1630343) (lf 123154631229464) (lf 1630343) (lf 1630343)) (node (lf 130304007577741) (lf 819749697698054188) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344237589254090412032012) (lf 7674521149379438624776) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906676941) (lf 7969930279830390702118) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731785) (lf 900825487650652224) (lf 2214731785) (lf 2214731785)) (node (lf 11437512784544503480342) (lf 900819988549009462) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 941365585509941392) (lf 8781541966586139164680) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 140754200232120) (lf 8191291226307494019142) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 10478164998020239958028) (lf 7517061131) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1581121) (lf 900825486107148352) (lf 1581121) (lf 1581121)) (node (lf 6510321693) (lf 828759098526138390) (lf 6510321693) (lf 6510321693)) (lf 3522845)) (node (node (lf 8338730055520019054755) (lf 125351842578456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 9150611993433217990732) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 1071957877122252832) (lf 1876069) (lf 1876069)) (lf 3244383)))) (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 1035927981061849222) (lf 7527109337371195686940) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453641) (lf 1117009263874408532) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805189808295) (lf 828759099465662500) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1155085) (lf 85769020735499) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 7822338316140471222316) (lf 12819243183) (lf 12819243183)) (node (lf 8707800064226900869260) (lf 7010501413119470108680) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211025) (lf 7453340386469849055280) (lf 7584211025) (lf 7584211025))) (node (node (lf 1237139) (lf 1008916276754251848) (lf 1237139) (lf 1237139)) (node (lf 16711688377) (lf 100063075188790) (lf 16711688377) (lf 16711688377)) (node (lf 16577667223) (lf 8781370831999322030092) (lf 16577667223) (lf 16577667223)) (lf 141303889002688)) (node (node (lf 10805829787) (lf 1026915279751708696) (lf 10805829787) (lf 10805829787)) (node (lf 1153027619828400288) (lf 1035933474525855808) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15101321375) (lf 8781587010278994346006) (lf 15101321375) (lf 15101321375)) (lf 3506491))) (node (node (node (lf 1597579) (lf 3391869) (lf 1597579) (lf 1597579)) (node (lf 102816082665643) (lf 900805694897848348) (lf 102816082665643) (lf 102816082665643)) (node (lf 110514274869385) (lf 1117019159479009382) (lf 110514274869385) (lf 110514274869385)) (node (lf 843849) (lf 7969930278730879074340) (lf 843849) (lf 843849))) (node (node (lf 7526974222789667537028) (lf 837769590141796363) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62126769446929) (lf 1026915280557473836) (lf 62126769446929) (lf 62126769446929)) (node (lf 14027448519) (lf 8781397851398063046664) (lf 14027448519) (lf 14027448519)) (node (lf 2023603) (lf 891817192172601406) (lf 2023603) (lf 2023603))) (node (node (lf 10256632915856606773254) (lf 112157300195339) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362575931) (lf 9150485882748046737466) (lf 4362575931) (lf 4362575931)) (node (lf 66526426865689) (lf 882806691430170636) (lf 66526426865689) (lf 66526426865689)) (lf 3195149)) (node (node (lf 53330676293657) (lf 105560230330392) (lf 53330676293657) (lf 53330676293657)) (node (lf 55530505183301) (lf 8412724213885960978504) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025212113) (lf 936849887898239002) (lf 123710025212113) (lf 123710025212113)) (lf 3211591))) (node (node (node (lf 11074117765) (lf 126452897726475) (lf 11074117765) (lf 11074117765)) (node (lf 90673421184014633310388236) (lf 9150593952646429409308) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 99740291179273090748661770) (lf 6051162634893771505672) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13355938164155175485482) (lf 7305766428382346068006) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1302663) (lf 864793387331960843) (lf 1302663) (lf 1302663)) (node (lf 12550824099) (lf 7379562420672666271798) (lf 12550824099) (lf 12550824099)) (node (lf 53331750363153) (lf 7231979435594699227144) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023655) (lf 8781541996272953114686) (lf 2023655) (lf 2023655))) (node (node (lf 10537361555) (lf 1035953265466703883) (lf 10537361555) (lf 10537361555)) (node (lf 106115691405495) (lf 1026922977138868282) (lf 106115691405495) (lf 106115691405495)) (node (lf 136904298930377) (lf 7674566193072293806102) (lf 136904298930377) (lf 136904298930377)) (lf 3424537)) (node (node (lf 1008911880453079184) (lf 1026937269984591896) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 117111478853765) (lf 8412670172889455689804) (lf 117111478853765) (lf 117111478853765)) (node (lf 9445746397716005126304) (lf 7969741125347505913888) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3342673))) (node (node (node (lf 110510650499205) (lf 7113736203) (lf 110510650499205) (lf 110510650499205)) (node (lf 1062946280693907596) (lf 8264979109117012951084) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100344827939109294114897932) (lf 7305604282303086018568) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 7010555475006696325162) (lf 1957999) (lf 1957999))) (node (node (lf 5436088337) (lf 1008911876090232843) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091735) (lf 918834387058524214) (lf 105015777091735) (lf 105015777091735)) (node (lf 5704933395) (lf 8781587002582412951560) (lf 5704933395) (lf 5704933395)) (lf 761917)) (node (node (lf 14832345243) (lf 136348502524016) (lf 14832345243) (lf 14832345243)) (node (lf 1441187619047604256) (lf 8412634137495366893632) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1843421) (lf 7674638250666331865110) (lf 1843421) (lf 1843421)) (lf 3277089)) (node (node (lf 125905692565667) (lf 7517061144) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736546106405347334) (lf 112157703094348) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 130307497681061) (lf 7969876233336327274528) (lf 130307497681061) (lf 130307497681061)) (lf 3375457)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319525) (lf 7822284264148849655836) (lf 319525) (lf 319525)) (node (lf 48933703852101) (lf 1035951066711900256) (lf 48933703852101) (lf 48933703852101)) (node (lf 1108012517094375590) (lf 7969786163542802956324) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 81000834017446539126980612) (lf 819749699241558060) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452267) (lf 9150503889449974857772) (lf 16040452267) (lf 16040452267)) (node (lf 1695823) (lf 7969732104954111623176) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510795824) (lf 7305793455477668479024) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013723795) (lf 1035937874518523976) (lf 12013723795) (lf 12013723795)) (node (lf 11584834534455804051498) (lf 7527136375461634375738) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 16577519767) (lf 7010510422517748121612) (lf 16577519767) (lf 16577519767)) (lf 3350935)) (node (node (lf 10671579287) (lf 864791188308672536) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 1116998268758081600) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 7453205266386399789082) (lf 1843297) (lf 1843297)) (lf 3375425))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 783720904639398026) (lf 918820093407363100) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119311039013061) (lf 720652914045222924) (lf 119311039013061) (lf 119311039013061)) (node (lf 8121000009) (lf 7305703377987562766374) (lf 8121000009) (lf 8121000009))) (node (node (lf 647185) (lf 918834388602028086) (lf 647185) (lf 647185)) (node (lf 105564995961004) (lf 9150620983040286703660) (lf 105564995961004) (lf 105564995961004)) (node (lf 14966972619) (lf 7010555456314998652936) (lf 14966972619) (lf 14966972619)) (node (lf 958565) (lf 909834889216999492) (lf 958565) (lf 958565))) (node (node (lf 18143619768329) (lf 1035944469373550603) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362575901) (lf 9150503897146556252218) (lf 4362575901) (lf 4362575901)) (node (lf 66526426767385) (lf 7453340366678639755276) (lf 66526426767385) (lf 66526426767385)) (lf 3326221)) (node (node (lf 87046201075363972919787536) (lf 954873077803057176) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 97926090784102505085681668) (lf 9150593976835685220424) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 141302345490641) (lf 8781559990880253329434) (lf 141302345490641) (lf 141302345490641)) (lf 3162443))) (node (node (node (lf 13221798021) (lf 94560952975371) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 9150620974244193681436) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198019) (lf 7305541231908302716936) (lf 13893198019) (lf 13893198019)) (node (lf 7315742797) (lf 7305793449980110340134) (lf 7315742797) (lf 7315742797))) (node (node (lf 1695903) (lf 954865384644313146) (lf 1695903) (lf 1695903)) (node (lf 1466533) (lf 8412580088802280210486) (lf 1466533) (lf 1466533)) (node (lf 101553901350691461164236816) (lf 7305793433487435923464) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1693419988264583256) (lf 8191246189211708604484) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 6862900449933387776138) (lf 1117018061242564708) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691372703) (lf 1116994970223198266) (lf 106115691372703) (lf 106115691372703)) (node (lf 14899970250) (lf 7010501420816051503126) (lf 14899970250) (lf 14899970250)) (lf 3195163)) (node (node (lf 11476967587) (lf 1117009263874179096) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311429) (lf 9150539935839179931724) (lf 125907840311429) (lf 125907840311429)) (node (lf 7181475939) (lf 7010555469509138186272) (lf 7181475939) (lf 7181475939)) (lf 3490133))) (node (node (node (lf 109960357789828) (lf 136347495104523) (lf 109960357789828) (lf 109960357789828)) (node (lf 3288719403) (lf 7822284272944942678060) (lf 3288719403) (lf 3288719403)) (node (lf 130305886871749) (lf 828750301493461000) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584211023) (lf 7453340383171314171946) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879456909) (lf 105562176831552) (lf 11879456909) (lf 11879456909)) (node (lf 135802102669463) (lf 954863184077553718) (lf 135802102669463) (lf 135802102669463)) (node (lf 12544308438262509879364) (lf 7453160222693544607756) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1941725)) (node (node (lf 990879889489084556) (lf 900805692213133336) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 141300197744825) (lf 8412670166292385923136) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101305045) (lf 882806692101259286) (lf 15101305045) (lf 15101305045)) (lf 3391789)) (node (node (lf 125905692565637) (lf 7084324429206577840156) (lf 125905692565637) (lf 125905692565637)) (node (lf 13893181639) (lf 8486511196778003169364) (lf 13893181639) (lf 13893181639)) (node (lf 129757741858980) (lf 8781559994178788212768) (lf 129757741858980) (lf 129757741858980)) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 1335429) (lf 1335429)) (node (lf 3288637449) (lf 864776897476165660) (lf 3288637449) (lf 3288637449)) (node (lf 48933166948361) (lf 1117015860944126048) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121016421) (lf 7305766427282834440228) (lf 8121016421) (lf 8121016421))) (node (node (lf 95118293082253) (lf 900814492534374444) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 954857686519414828) (lf 1450033) (lf 1450033)) (node (lf 7449747535) (lf 6494001586253917896712) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 7969885249331675054128) (lf 974947) (lf 974947))) (node (node (lf 1286277) (lf 109960223391816) (lf 1286277) (lf 1286277)) (node (lf 11584834533905444192282) (lf 8486367067296275890234) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 135254427353238) (lf 7010528436916257636364) (lf 135254427353238) (lf 135254427353238)) (lf 3547567)) (node (node (lf 14966579351) (lf 864793387331960856) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 8486421118188385828936) (lf 15235326147) (lf 15235326147)) (node (lf 53332689952801) (lf 6494019610548032061466) (lf 53332689952801) (lf 53332689952801)) (lf 3506497))) (node (node (node (lf 2483134469) (lf 3408255) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 8486457122796149047324) (lf 1417261) (lf 1417261)) (node (lf 972891882211819716) (lf 792721503199559712) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 991345) (lf 855785095410728998) (lf 991345) (lf 991345))) (node (node (lf 1187979) (lf 1008906378532012043) (lf 1187979) (lf 1187979)) (node (lf 3959873587) (lf 7379535399074901999670) (lf 3959873587) (lf 3959873587)) (node (lf 16040845519) (lf 7969786148149640167432) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 972886383511928902) (lf 8121147495) (lf 8121147495))) (node (node (lf 1261056276323049494) (lf 1117009263874179083) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 35738356244535) (lf 954865382698156090) (lf 35738356244535) (lf 35738356244535)) (node (lf 14564368585) (lf 7453376395475658784780) (lf 14564368585) (lf 14564368585)) (lf 3260687)) (node (node (lf 106113677893777) (lf 109958276907032) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907571876035) (lf 9150611991234194735176) (lf 125907571876035) (lf 125907571876035)) (node (lf 123709890896033) (lf 6493992592248802672672) (lf 123709890896033) (lf 123709890896033)) (lf 3440973))) (node (node (node (lf 581639) (lf 105562176487448) (lf 581639) (lf 581639)) (node (lf 130303739125925) (lf 7084369473998944649260) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388921869) (lf 6493929528659879837704) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194605) (lf 7674737338654227218470) (lf 7584194605) (lf 7584194605))) (node (node (lf 1140957193) (lf 102262098051083) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 8265042165009354391606) (lf 34638307581975) (lf 34638307581975)) (node (lf 114912724066449) (lf 7453376393276635529224) (lf 114912724066449) (lf 114912724066449)) (node (lf 140754200477912) (lf 8191327254005001420868) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 10478164982626875817996) (lf 126451354222603) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 864796144299327646) (lf 8265042170506912530496) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 14899822746) (lf 828753600967917590) (lf 14899822746) (lf 14899822746)) (lf 3375389)) (node (node (lf 12013854883) (lf 123152819290136) (lf 12013854883) (lf 12013854883)) (node (lf 8412634141899923931268) (lf 1008918474234003532) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369789603) (lf 891813892027105312) (lf 15369789603) (lf 15369789603)) (lf 3277145))) (node (node (node (lf 106507) (lf 837755296490422283) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 864785693971841068) (lf 3154468903) (lf 3154468903)) (node (lf 130306155323589) (lf 7674566185375712411656) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927759) (lf 855785096081817648) (lf 7449927759) (lf 7449927759))) (node (node (lf 14026940553) (lf 105562445316160) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651925158) (lf 1008906379606097974) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368581) (lf 828747003226963980) (lf 14564368581) (lf 14564368581)) (lf 7449862207)) (node (node (lf 4228128799) (lf 85769020735512) (lf 4228128799) (lf 4228128799)) (node (lf 106115288670369) (lf 8412724209487914467392) (lf 106115288670369) (lf 106115288670369)) (node (lf 14832803997) (lf 7969849206241004863510) (lf 14832803997) (lf 14832803997)) (lf 3359031)) (node (node (lf 3691307043) (lf 9150359765465805717532) (lf 3691307043) (lf 3691307043)) (node (lf 8486430125394151096454) (lf 1026937270387376212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 828753601907441700) (lf 1892455) (lf 1892455)) (lf 3457381))))) (node (node (node (node (node (lf 90117) (lf 3457387) (lf 90117) (lf 90117)) (node (lf 127005875364007) (lf 8264961085922410414108) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 9150621005030519259220) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143526599) (lf 8191102056431446442020) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1269899) (lf 1008892084880637963) (lf 1269899) (lf 1269899)) (node (lf 7449600047) (lf 900814490588217388) (lf 7449600047) (lf 7449600047)) (node (lf 130305886822541) (lf 6272631650169745866760) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040706222) (lf 1071957878195994672) (lf 16040706222) (lf 16040706222))) (node (node (lf 1204243) (lf 918844280247222283) (lf 1204243) (lf 1204243)) (node (lf 12953526455) (lf 1035927976967716918) (lf 12953526455) (lf 12953526455)) (node (lf 14967054487) (lf 8781343810401557757964) (lf 14967054487) (lf 14967054487)) (lf 17249018081)) (node (node (lf 4228112407) (lf 900814488306286616) (lf 4228112407) (lf 4228112407)) (node (lf 1153027620231119024) (lf 8486529200181396406336) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1576312652513787934) (lf 7969885235038023893014) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3359035))) (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 58827831877675) (lf 8412616103305648078876) (lf 58827831877675) (lf 58827831877675)) (node (lf 5973286921) (lf 1117018059967381604) (lf 5973286921) (lf 5973286921)) (node (lf 925799) (lf 7674737337554715590692) (lf 925799) (lf 925799))) (node (node (lf 112711552835717) (lf 1116987273641295883) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583703085) (lf 9150593961442522431532) (lf 7583703085) (lf 7583703085)) (node (lf 7449731143) (lf 7674593206973476683784) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 8781587024572645507120) (lf 679987) (lf 679987))) (node (node (lf 1237015) (lf 1008918473160097803) (lf 1237015) (lf 1237015)) (node (lf 104466155454618) (lf 8486403096093294919738) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332287332377) (lf 7010555458514021908492) (lf 53332287332377) (lf 53332287332377)) (lf 3260681)) (node (node (lf 53328528777241) (lf 1008911876090232856) (lf 53328528777241) (lf 53328528777241)) (node (lf 1613893) (lf 8486457146985404858440) (lf 1613893) (lf 1613893)) (node (lf 12986944728738332016672) (lf 828759098794573850) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3227973))) (node (node (node (lf 11074084997) (lf 100064618266635) (lf 11074084997) (lf 11074084997)) (node (lf 33538124849165) (lf 8486511165991677591580) (lf 33538124849165) (lf 33538124849165)) (node (lf 972891882211803272) (lf 1071953476190060592) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 13355938164705535475754) (lf 972878685722574886) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1302667) (lf 100063074762763) (lf 1302667) (lf 1302667)) (node (lf 12550856883) (lf 8486340043499488362550) (lf 12550856883) (lf 12550856883)) (node (lf 62127843418185) (lf 936849886690279432) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712130791) (lf 1071975470918910040) (lf 16712130791) (lf 16712130791))) (node (node (lf 10404224882845061103626) (lf 123152819290123) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4228341791) (lf 1008908578226700346) (lf 4228341791) (lf 4228341791)) (node (lf 123709622493385) (lf 7674539171474529533974) (lf 123709622493385) (lf 123709622493385)) (lf 3227927)) (node (node (lf 1008894837821505680) (lf 112157702848536) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125907840344261) (lf 1117002666804592712) (lf 125907840344261) (lf 125907840344261)) (node (lf 9445746397716005191888) (lf 828753601639006240) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3211601))) (node (node (node (lf 1122313) (lf 125353386082328) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 7084387488397454164012) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827885064449117683724) (lf 7969669054559328321544) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906676909) (lf 8781587019075087368230) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473609) (lf 900825483422728203) (lf 3288473609) (lf 3288473609)) (node (lf 101717107957927) (lf 9150485880549023481910) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008921229322190992) (lf 7969903241739952013320) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958557) (lf 8781587036667273412678) (lf 958557) (lf 958557))) (node (node (lf 10805813403) (lf 136347495776267) (lf 10805813403) (lf 10805813403)) (node (lf 35738356162593) (lf 9150485886046581620800) (lf 35738356162593) (lf 35738356162593)) (node (lf 6241820749) (lf 7010555464011580047382) (lf 6241820749) (lf 6241820749)) (lf 3178785)) (node (node (lf 1351717) (lf 1117018059967332376) (lf 1351717) (lf 1351717)) (node (lf 12027628456416746422278) (lf 1035940071595622476) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 6778560549) (lf 7674701306558673305632) (lf 6778560549) (lf 6778560549)) (lf 3277151)))) (node (node (node (node (lf 548875) (lf 3375473) (lf 548875) (lf 548875)) (node (lf 1035927981531652230) (lf 8264979100320919928860) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5973286983) (lf 1026943867457142880) (lf 5973286983) (lf 5973286983)) (node (lf 1108016365720846534) (lf 7010555471708161441828) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 42334217805837) (lf 85770967580700) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040468655) (lf 8265060173910305767468) (lf 16040468655) (lf 16040468655)) (node (lf 8707854109071898132620) (lf 7231862342004387381256) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584210993) (lf 7674701315354766327856) (lf 7584210993) (lf 7584210993))) (node (node (lf 1269907) (lf 1008916274136809483) (lf 1269907) (lf 1269907)) (node (lf 136352328261814) (lf 1116992771199942710) (lf 136352328261814) (lf 136352328261814)) (node (lf 16577716423) (lf 7010501415318493364236) (lf 16577716423) (lf 16577716423)) (lf 3195139)) (node (node (lf 10805829783) (lf 94565516541976) (lf 10805829783) (lf 10805829783)) (node (lf 1597507) (lf 1035933474928508992) (lf 1597507) (lf 1597507)) (node (lf 15101321423) (lf 8781623039076013375510) (lf 15101321423) (lf 15101321423)) (lf 3522875))) (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 102815948431523) (lf 7822338307344378200092) (lf 102815948431523) (lf 102815948431523)) (node (lf 119311039013063) (lf 1117019159479058534) (lf 119311039013063) (lf 119311039013063)) (node (lf 8121098341) (lf 828755801064947750) (lf 8121098341) (lf 8121098341))) (node (node (lf 7527046280383705464964) (lf 864791193073483830) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751783085) (lf 9150611975841031946284) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966989007) (lf 828755799051681800) (lf 14966989007) (lf 14966989007)) (node (lf 1859763) (lf 936853188446388286) (lf 1859763) (lf 1859763))) (node (node (lf 12282159251) (lf 112157702848523) (lf 12282159251) (lf 12282159251)) (node (lf 4094124077) (lf 7822338323837052616762) (lf 4094124077) (lf 4094124077)) (node (lf 66526963769417) (lf 909828289194442764) (lf 66526963769417) (lf 66526963769417)) (lf 3244301)) (node (node (lf 53330676293649) (lf 105560632983576) (lf 53330676293649) (lf 53330676293649)) (node (lf 55531042054213) (lf 8486511190180933402696) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025179345) (lf 7453340374375221149722) (lf 123710025179345) (lf 123710025179345)) (lf 3227975))) (node (node (node (lf 13221601413) (lf 136348502523915) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238059478307651596) (lf 1026906484464451612) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12175328513094859710474) (lf 6124949611188743929864) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1941613) (lf 7674701309857208188966) (lf 1941613) (lf 1941613))) (node (node (lf 1433735) (lf 900822189115768890) (lf 1433735) (lf 1433735)) (node (lf 12550824083) (lf 7527136373262611120182) (lf 12550824083) (lf 12550824083)) (node (lf 101553310987325458780586000) (lf 7305766411889671651336) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577781943) (lf 7969930293024530235454) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550643867) (lf 125351439925259) (lf 12550643867) (lf 12550643867)) (node (lf 106115691405487) (lf 9150611983537613340730) (lf 106115691405487) (lf 106115691405487)) (node (lf 1117015867454554312) (lf 8191075027137100775446) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3490073)) (node (node (lf 1008911880453062800) (lf 1035944469373550616) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125907571875973) (lf 8486457149184428113996) (lf 125907571875973) (lf 125907571875973)) (node (lf 9445746397715736690848) (lf 8191102054232423186464) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3391829))) (node (node (node (lf 79174032212100) (lf 9060614168) (lf 79174032212100) (lf 79174032212100)) (node (lf 1062944631225090188) (lf 837764096207568940) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724082885) (lf 6051252706886319079432) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856929895) (lf 1071957877793341482) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5436219409) (lf 1026926274868150283) (lf 5436219409) (lf 5436219409)) (node (lf 135802505339063) (lf 8265096208204882935862) (lf 135802505339063) (lf 135802505339063)) (node (lf 1744981) (lf 8781623031379431981064) (lf 1744981) (lf 1744981)) (lf 1711431637323710524)) (node (node (lf 10805813389) (lf 136347495825419) (lf 10805813389) (lf 10805813389)) (node (lf 1441187618913386528) (lf 918839884616663104) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1810645) (lf 7969786155846221561878) (lf 1810645) (lf 1810645)) (lf 3326241)) (node (node (lf 15369281699) (lf 136347495776280) (lf 15369281699) (lf 15369281699)) (node (lf 12027736546106338197510) (lf 1117004865827848268) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 125909316706469) (lf 8781532972581023940640) (lf 125909316706469) (lf 125909316706469)) (lf 3408225)))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 1106053) (lf 1106053)) (node (lf 3288653833) (lf 8265006121918684200988) (lf 3288653833) (lf 3288653833)) (node (lf 5436416069) (lf 1035951067114553440) (lf 5436416069) (lf 5436416069)) (node (lf 1108016365720617126) (lf 8781442902787499622436) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 81000834017453136398098442) (lf 819749693805658123) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819226791) (lf 8265096202707324796972) (lf 12819226791) (lf 12819226791)) (node (lf 5436465227) (lf 8191093033839028895752) (lf 5436465227) (lf 5436465227)) (node (lf 974965) (lf 7969876242132420296752) (lf 974965) (lf 974965))) (node (node (lf 1286291) (lf 1035937872303685643) (lf 1286291) (lf 1286291)) (node (lf 11584834534455804051482) (lf 7822284280641524072506) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 135254830153926) (lf 7969741114352389636108) (lf 135254830153926) (lf 135254830153926)) (lf 3449251)) (node (node (lf 12819095707) (lf 900819985864507416) (lf 12819095707) (lf 12819095707)) (node (lf 5570617411) (lf 1116998268758130752) (lf 5570617411) (lf 5570617411)) (node (lf 53332690051105) (lf 7674566195271317061658) (lf 53332690051105) (lf 53332690051105)) (lf 3408193))) (node (node (node (lf 872488965) (lf 3539325) (lf 872488965) (lf 872488965)) (node (lf 837765199746654346) (lf 9150503880653881835548) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 114912455598217) (lf 792710508083281932) (lf 114912455598217) (lf 114912455598217)) (node (lf 991333) (lf 7674638259462424887334) (lf 991333) (lf 991333))) (node (node (lf 385055) (lf 918834384642424843) (lf 385055) (lf 385055)) (node (lf 97318457409680) (lf 94565517049900) (lf 97318457409680) (lf 97318457409680)) (node (lf 16040714443) (lf 7231916385199915925512) (lf 16040714443) (lf 16040714443)) (node (lf 958549) (lf 936856486981271620) (lf 958549) (lf 958549))) (node (node (lf 48930482233367) (lf 116555346771979) (lf 48930482233367) (lf 48930482233367)) (node (lf 4094009373) (lf 8265096210403906191418) (lf 4094009373) (lf 4094009373)) (node (lf 12691792317210304249880) (lf 7674701295563557027852) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3162383)) (node (node (lf 106113677910173) (lf 1008916274136809496) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926681079912863791333380) (lf 8486529204579442917448) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025113761) (lf 7969930273233320935450) (lf 123710025113761) (lf 123710025113761)) (lf 3195211))) (node (node (node (lf 1105927) (lf 100064618266648) (lf 1105927) (lf 1105927)) (node (lf 97318390292621) (lf 1116978477548781596) (lf 97318390292621) (lf 97318390292621)) (node (lf 927853687049044106) (lf 7969624018563054534664) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315742765) (lf 7674728331454972461094) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695919) (lf 1035930177937129530) (lf 1695919) (lf 1695919)) (node (lf 1515685) (lf 8486367065097252634678) (lf 1515685) (lf 1515685)) (node (lf 114912858317001) (lf 7674728314962298044424) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303956299961) (lf 7969903274725300846660) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1286173) (lf 126452897759334) (lf 1286173) (lf 1286173)) (node (lf 105015911309487) (lf 1116994970223247418) (lf 105015911309487) (lf 105015911309487)) (node (lf 14899970202) (lf 7674584207470803320854) (lf 14899970202) (lf 14899970202)) (lf 3244315)) (node (node (lf 12013838499) (lf 1026943867054456856) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182341) (lf 8412724216084984234060) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181492323) (lf 7674638256163890004000) (lf 7181492323) (lf 7181492323)) (lf 3539285))) (node (node (node (lf 109960827576454) (lf 136348770959384) (lf 109960827576454) (lf 109960827576454)) (node (lf 3288719399) (lf 8265006130714777223212) (lf 3288719399) (lf 3288719399)) (node (lf 112713566560397) (lf 7010483398720960593928) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584210991) (lf 7674701312056231444522) (lf 7584210991) (lf 7584210991))) (node (node (lf 14026940557) (lf 105560230330379) (lf 14026940557) (lf 14026940557)) (node (lf 100617327796375) (lf 9150539923744552026166) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544308438262711230532) (lf 7674521151578461880332) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 17181802716)) (node (node (lf 1302559) (lf 1008892084880637976) (lf 1302559) (lf 1302559)) (node (lf 106115691323553) (lf 954868681233039424) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101305037) (lf 936849887629803542) (lf 15101305037) (lf 15101305037)) (lf 3457325)) (node (node (lf 15369281669) (lf 7379472334386467536924) (lf 15369281669) (lf 15369281669)) (node (lf 15503794375) (lf 1008922871877861460) (lf 15503794375) (lf 15503794375)) (node (lf 125909249589412) (lf 8781587015776552484896) (lf 125909249589412) (lf 125909249589412)) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (node (lf 401445) (lf 864776897878818844) (lf 401445) (lf 401445)) (node (lf 4899512329) (lf 1117015860944175200) (lf 4899512329) (lf 4899512329)) (node (lf 6913040457) (lf 7674701308757696561188) (lf 6913040457) (lf 6913040457))) (node (node (lf 112710479126669) (lf 1008900880973791243) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719405) (lf 9150539918246993887276) (lf 3288719405) (lf 3288719405)) (node (lf 5302214727) (lf 828753600028393480) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 8191246178216592326704) (lf 974931) (lf 974931))) (node (node (lf 14295474309) (lf 109960491827272) (lf 14295474309) (lf 14295474309)) (node (lf 105015911276715) (lf 864793390553235514) (lf 105015911276715) (lf 105015911276715)) (node (lf 135254830006422) (lf 7453250294686092181516) (lf 135254830006422) (lf 135254830006422)) (lf 3383707)) (node (node (lf 14966841503) (lf 1026922976333217816) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 918844282663174216) (lf 13624729795) (lf 13624729795)) (node (lf 53332287299617) (lf 7010528444612839030810) (lf 53332287299617) (lf 53332287299617)) (lf 3522881))) (node (node (node (lf 4630618117) (lf 3441023) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 954848890023739420) (lf 26941055131685) (lf 26941055131685)) (node (lf 7969930299079227113608) (lf 1071944680097038368) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 925769) (lf 882806693175001126) (lf 925769) (lf 925769))) (node (node (lf 1187975) (lf 1035927978913873974) (lf 1187975) (lf 1187975)) (node (lf 1499315) (lf 7527109351664846848054) (lf 1499315) (lf 1499315)) (node (lf 1712209) (lf 8781442887394336833544) (lf 1712209) (lf 1712209)) (node (lf 8121147447) (lf 999907981276201030) (lf 8121147447) (lf 8121147447))) (node (node (lf 1261056276323049480) (lf 1035951068658057312) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 4362592315) (lf 954865383100809274) (lf 4362592315) (lf 4362592315)) (node (lf 16711885013) (lf 7674737324360576057356) (lf 16711885013) (lf 16711885013)) (lf 3293455)) (node (node (lf 123705863938193) (lf 109958679560216) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747289283) (lf 1035937872572366920) (lf 117111747289283) (lf 117111747289283)) (node (lf 141302345441489) (lf 7010501426313609642016) (lf 141302345441489) (lf 141302345441489)) (lf 3457357))) (node (node (node (lf 1122439) (lf 109960223064088) (lf 1122439) (lf 1122439)) (node (lf 130303739125901) (lf 7379517379178834346028) (lf 130303739125901) (lf 130303739125901)) (node (lf 42336231399437) (lf 828744803935240200) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 7969885243834116915238) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731789) (lf 1116994971229945914) (lf 2214731789) (lf 2214731789)) (node (lf 11437260579116744491030) (lf 8412616117599299239990) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123709085524113) (lf 7674737322161552801800) (lf 123709085524113) (lf 123709085524113)) (node (lf 140754200477880) (lf 7674755370644922777670) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10478164998020239958042) (lf 1117019160485757030) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 864796144299262110) (lf 8412616123096857378880) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1810525) (lf 7010510428015306260502) (lf 1810525) (lf 1810525)) (lf 3391773)) (node (node (lf 15235080355) (lf 1117015860944044056) (lf 15235080355) (lf 15235080355)) (node (lf 8412670170696942895236) (lf 9150593979034708475980) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007363) (lf 909828290536620064) (lf 15504007363) (lf 15504007363)) (lf 3342681))) (node (node (node (lf 221195) (lf 864776894657298443) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 9150449846254446313516) (lf 4228243499) (lf 4228243499)) (node (lf 114912724033677) (lf 7969714090555602108424) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927727) (lf 882806693846089776) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879587985) (lf 1116998269764829248) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651925142) (lf 9150593966940080570422) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832804037) (lf 7010456379322219577356) (lf 14832804037) (lf 14832804037)) (lf 210014640652382)) (node (node (lf 6375612447) (lf 85769423388696) (lf 6375612447) (lf 6375612447)) (node (lf 141300197695665) (lf 8486511185782886891584) (lf 141300197695665) (lf 141300197695665)) (node (lf 14832738461) (lf 7453367393773962166294) (lf 14832738461) (lf 14832738461)) (lf 3408183)) (node (node (lf 3691372583) (lf 6863008536317934354460) (lf 3691372583) (lf 3691372583)) (node (lf 1646665) (lf 1026937270790029396) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 7010510435711887654948) (lf 7449927751) (lf 7449927751)) (lf 3506533))))) (node (node (node (node (node (lf 155653) (lf 3506539) (lf 155653) (lf 155653)) (node (lf 819750800901554310) (lf 9150404801462079504412) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852103) (lf 116555749605460) (lf 48933703852103) (lf 48933703852103)) (node (lf 127008828350631) (lf 8781397866791225835556) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1400971) (lf 1026906483658555403) (lf 1400971) (lf 1400971)) (node (lf 11879702699) (lf 900814490990870572) (lf 11879702699) (lf 11879702699)) (node (lf 8707854109071898132676) (lf 6493992579054663139336) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407076245678) (lf 7231979457584931782704) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1812127763) (lf 954873081225707592) (lf 1812127763) (lf 1812127763)) (node (lf 16711622839) (lf 1035927977370370102) (lf 16711622839) (lf 16711622839)) (node (lf 16577667271) (lf 828750301761896460) (lf 16577667271) (lf 16577667271)) (lf 17249018049)) (node (node (lf 6375596055) (lf 954857684640038936) (lf 6375596055) (lf 6375596055)) (node (lf 1153027620231119008) (lf 1026926275673751616) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1843423) (lf 8191246163922941165590) (lf 1843423) (lf 1843423)) (lf 3391803))) (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 8486403079600620503068) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455614661) (lf 1117018059967430756) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121016393) (lf 7969885242734605287460) (lf 8121016393) (lf 8121016393))) (node (node (lf 112711552966797) (lf 1116987274916986924) (lf 112711552966797) (lf 112711552966797)) (node (lf 62126769446957) (lf 8486529189186280128556) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449862223) (lf 7969741112153366380552) (lf 7449862223) (lf 7449862223)) (node (lf 13651122103079349665842) (lf 8191327243009885143088) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 30238650343447) (lf 1026932874287022156) (lf 30238650343447) (lf 30238650343447)) (node (lf 104466155389082) (lf 900822187169611834) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526426865737) (lf 8781442889593360089100) (lf 66526426865737) (lf 66526426865737)) (lf 3326217)) (node (node (lf 53330676293661) (lf 1026926274868150296) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042021443) (lf 954873079682203720) (lf 55531042021443) (lf 55531042021443)) (node (lf 12986944727638820388896) (lf 7674638252865355120666) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3342661))) (node (node (node (lf 13221568645) (lf 102263641554955) (lf 13221568645) (lf 13221568645)) (node (lf 90671650296583557193433100) (lf 1008892085552283676) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1663051) (lf 104465953628222) (lf 1663051) (lf 1663051)) (node (lf 13355938164705535279146) (lf 999900283486847014) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1433739) (lf 1116992772206690358) (lf 1433739) (lf 1433739)) (node (lf 12282388643) (lf 837769593765707830) (lf 12282388643) (lf 12282388643)) (node (lf 62128917192781) (lf 972878683709308936) (lf 62128917192781) (lf 62128917192781)) (node (lf 2040055) (lf 7674728344649111994430) (lf 2040055) (lf 2040055))) (node (node (lf 102815008792731) (lf 1117015861950873696) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228309039) (lf 1008908578629353530) (lf 4228309039) (lf 4228309039)) (node (lf 136904298930389) (lf 828750302432985110) (lf 136904298930389) (lf 136904298930389)) (lf 3277079)) (node (node (lf 1008911880453079196) (lf 1117004865827602456) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 112713432342661) (lf 1117002666804641864) (lf 112713432342661) (lf 112713432342661)) (node (lf 8302034753247350751392) (lf 7010510433512864399392) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3244369))) (node (node (node (lf 4899151881) (lf 126452897726488) (lf 4899151881) (lf 4899151881)) (node (lf 792728653582860428) (lf 7379535393577343860780) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100344827939109294114947084) (lf 8781325793804024987656) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906480301) (lf 8191327237512327004198) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957257) (lf 900825487919087680) (lf 5435957257) (lf 5435957257)) (node (lf 101717107957911) (lf 7822338321638029361206) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008921229322158224) (lf 7969930263337716285448) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 893021) (lf 8191327255104513048646) (lf 893021) (lf 893021))) (node (node (lf 88521223397517) (lf 136348770959466) (lf 88521223397517) (lf 88521223397517)) (node (lf 1441187619047702576) (lf 7822338327135587500096) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241820701) (lf 7231916392896497319958) (lf 6241820701) (lf 6241820701)) (lf 3211553)) (node (node (lf 6778363941) (lf 126451354222616) (lf 6778363941) (lf 6778363941)) (node (lf 98531217785703672605851654) (lf 1035940071998275660) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076771388835266596) (lf 7969849211738563002400) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3318163)))) (node (node (node (node (lf 286739) (lf 3408241) (lf 286739) (lf 286739)) (node (lf 3288653861) (lf 9150422815860589019164) (lf 3288653861) (lf 3288653861)) (node (lf 48933166964745) (lf 1026943867859796064) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108016365720846502) (lf 7305703376888051138596) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 80999653353768227677749252) (lf 85769423388683) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 918828889097732140) (lf 11745452199) (lf 11745452199)) (node (lf 8707854107422429315212) (lf 7305649318299359805448) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856716849) (lf 7969849220534656024624) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1466515) (lf 1026930675263766600) (lf 1466515) (lf 1466515)) (node (lf 1531963) (lf 1116992771199991862) (lf 1531963) (lf 1531963)) (node (lf 14966907031) (lf 6494001588452941152268) (lf 14966907031) (lf 14966907031)) (lf 3227907)) (node (node (lf 12819112095) (lf 1116987273641295896) (lf 12819112095) (lf 12819112095)) (node (lf 4765294659) (lf 9150620994035402981440) (lf 4765294659) (lf 4765294659)) (node (lf 1827023) (lf 6493974574551758274586) (lf 1827023) (lf 1827023)) (lf 3178813))) (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (node (lf 102816082649251) (lf 8265060165114212745244) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912455614601) (lf 136347495825514) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584129097) (lf 828759099599880230) (lf 7584129097) (lf 7584129097))) (node (node (lf 7527046286980976582794) (lf 864791188308672523) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106114751766673) (lf 1035922479409578028) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040730831) (lf 7305676339897124077576) (lf 16040730831) (lf 16040730831)) (node (lf 16510632114) (lf 972881985465417790) (lf 16510632114) (lf 16510632114))) (node (node (lf 12282224791) (lf 1117004865827602443) (lf 12282224791) (lf 12282224791)) (node (lf 4094124061) (lf 8265060181606887161914) (lf 4094124061) (lf 4094124061)) (node (lf 53332287234073) (lf 936849886958714892) (lf 53332287234073) (lf 53332287234073)) (lf 3260685)) (node (node (lf 87045020344130017658339344) (lf 1116998268757737496) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55531042086981) (lf 1008916274808094792) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345490649) (lf 7674701303260138422298) (lf 141302345490649) (lf 141302345490649)) (lf 3260743))) (node (node (node (lf 1351813) (lf 85770966892568) (lf 1351813) (lf 1351813)) (node (lf 90673421238057828838834188) (lf 9150611967044938924060) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893214411) (lf 6493884492663606050824) (lf 13893214411) (lf 13893214411)) (node (lf 7584194667) (lf 7969849215037097885734) (lf 7584194667) (lf 7584194667))) (node (node (lf 1695879) (lf 918836583665713163) (lf 1695879) (lf 1695879)) (node (lf 12416606373) (lf 7822284278442500816950) (lf 12416606373) (lf 12416606373)) (node (lf 101553901283135817486237712) (lf 7674701293364533772296) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023607) (lf 7674737355146901635140) (lf 2023607) (lf 2023607))) (node (node (lf 12550660251) (lf 125351842578443) (lf 12550660251) (lf 12550660251)) (node (lf 106115691405471) (lf 1035930176393625658) (lf 106115691405471) (lf 106115691405471)) (node (lf 14967087259) (lf 8781370837496880168982) (lf 14967087259) (lf 14967087259)) (lf 3522841)) (node (node (lf 2885984291) (lf 116555346771992) (lf 2885984291) (lf 2885984291)) (node (lf 125908377247941) (lf 954875278302806092) (lf 125908377247941) (lf 125908377247941)) (node (lf 9445746396616225063072) (lf 8781397864592202580000) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3424597))) (node (node (node (lf 900799099506311300) (lf 7516389387) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062946280693858444) (lf 9150422824656682041388) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306155323595) (lf 6125039683181291503624) (lf 130306155323595) (lf 130306155323595)) (node (lf 7584211051) (lf 7231979454286396899370) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731940489) (lf 1035933476472012864) (lf 9731940489) (lf 9731940489)) (node (lf 101717107859607) (lf 8412670160794827784246) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632900) (lf 7010438364923710062604) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2105581)) (node (node (lf 14832378013) (lf 136348770959472) (lf 14832378013) (lf 14832378013)) (node (lf 106115691389105) (lf 9150503900445091135552) (lf 106115691389105) (lf 106115691389105)) (node (lf 1810637) (lf 8781442895090918227990) (lf 1810637) (lf 1810637)) (lf 3309867)) (node (node (lf 11611185285) (lf 136347495825432) (lf 11611185285) (lf 11611185285)) (node (lf 13490512067) (lf 1117004865827897420) (lf 13490512067) (lf 13490512067)) (node (lf 130307497435301) (lf 7674737335355692335136) (lf 130307497435301) (lf 130307497435301)) (lf 3440993)))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 401447) (lf 8412580074508629049372) (lf 401447) (lf 401447)) (node (lf 44535120437257) (lf 9150621011627589025888) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870067985174806694) (lf 855785095276511268) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 95117487743109) (lf 837764092583575563) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040452263) (lf 8412670155297269645356) (lf 16040452263) (lf 16040452263)) (node (lf 5436465223) (lf 8781388844198808289288) (lf 5436465223) (lf 5436465223)) (node (lf 958563) (lf 7453376415266868084784) (lf 958563) (lf 958563))) (node (node (lf 14295474323) (lf 1035937874786959432) (lf 14295474323) (lf 14295474323)) (node (lf 11584834534455803985946) (lf 8265006138411358617658) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 122060287819926) (lf 8781397853597086302220) (lf 122060287819926) (lf 122060287819926)) (lf 3482023)) (node (node (lf 14966579355) (lf 1008906378532012056) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 8265060189303468556360) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018385) (lf 8781370839695903424538) (lf 53332690018385) (lf 53332690018385)) (lf 3440961))) (node (node (node (lf 2483101701) (lf 3359103) (lf 2483101701) (lf 2483101701)) (node (lf 837764100167843978) (lf 8265096193911231774748) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 119310502109321) (lf 936825696159399948) (lf 119310502109321) (lf 119310502109321)) (node (lf 827465) (lf 7969786164642314584102) (lf 827465) (lf 827465))) (node (node (lf 647199) (lf 954863185621057590) (lf 647199) (lf 647199)) (node (lf 105564995960976) (lf 1116987273641803820) (lf 105564995960976) (lf 105564995960976)) (node (lf 14966972615) (lf 7305703361494888349704) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 972885284000301124) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346057) (lf 116555749425163) (lf 48929945346057) (lf 48929945346057)) (node (lf 11658630518499585654812) (lf 8412670162993851039802) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 12691900407449987383320) (lf 7969849200743446724620) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3211535)) (node (node (lf 123705863954589) (lf 1026930672914726936) (lf 123705863954589) (lf 123705863954589)) (node (lf 112713432342723) (lf 1026930673317609544) (lf 112713432342723) (lf 112713432342723)) (node (lf 123709890961617) (lf 8781587012478017601562) (lf 123709890961617) (lf 123709890961617)) (lf 3342667))) (node (node (node (lf 73735) (lf 100059182202891) (lf 73735) (lf 73735)) (node (lf 130304007577771) (lf 1116978477548830748) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679437) (lf 6051207670890045292552) (lf 1679437) (lf 1679437)) (node (lf 7584194661) (lf 7969876236634862157862) (lf 7584194661) (lf 7584194661))) (node (node (lf 7600842271574581133446) (lf 1035930175722176523) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12349489316) (lf 864791191529979958) (lf 12349489316) (lf 12349489316)) (node (lf 123709085573321) (lf 7969876220142187741192) (lf 123709085573321) (lf 123709085573321)) (node (lf 136905775325369) (lf 8781560013969997512772) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 18143888236557) (lf 126450951569419) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911309471) (lf 7527172407557188288576) (lf 105015911309471) (lf 105015911309471)) (node (lf 122060556288154) (lf 7969732112650693017622) (lf 122060556288154) (lf 122060556288154)) (lf 3277083)) (node (node (lf 15235063971) (lf 1035951066443415576) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172896167502018) (lf 8486511192379956658252) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504023779) (lf 855785095008075808) (lf 15504023779) (lf 15504023779)) (lf 3178841))) (node (node (node (lf 109960827576452) (lf 774704900767711243) (lf 109960827576452) (lf 109960827576452)) (node (lf 4228259887) (lf 8412580083304722071596) (lf 4228259887) (lf 4228259887)) (node (lf 130305886871693) (lf 7231844327605877866504) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960551) (lf 7969876238833885413418) (lf 7449960551) (lf 7449960551))) (node (node (lf 10805715081) (lf 105562176880704) (lf 10805715081) (lf 10805715081)) (node (lf 135802505322647) (lf 8412724203990356328502) (lf 135802505322647) (lf 135802505322647)) (node (lf 121510599237829) (lf 7969669056758351577100) (lf 121510599237829) (lf 121510599237829)) (lf 7986864191)) (node (node (lf 2214846491) (lf 1026906483658555416) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744817) (lf 954868681635692608) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101304989) (lf 972878684648833046) (lf 15101304989) (lf 15101304989)) (lf 3506477)) (node (node (lf 1026915284114751620) (lf 8264916049926136627228) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503777987) (lf 1008922872280514644) (lf 15503777987) (lf 15503777987)) (node (lf 1062975421309026468) (lf 8781623044573571514400) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3539297)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 303113) (lf 9150449837458353291292) (lf 303113) (lf 303113)) (node (lf 5973352521) (lf 1035953266137808996) (lf 5973352521) (lf 5973352521)) (node (lf 843877) (lf 7969849213937586257956) (lf 843877) (lf 843877))) (node (node (lf 112711552868493) (lf 1035922479140667403) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703087) (lf 8412724198492798189612) (lf 7583703087) (lf 7583703087)) (node (lf 6375989323) (lf 7010510420318724866056) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 8781541988576371720240) (lf 974899) (lf 974899))) (node (node (lf 1745053) (lf 1117002667811340360) (lf 1745053) (lf 1745053)) (node (lf 105015911276699) (lf 9150449853951027707962) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777753) (lf 7969759128750899150860) (lf 1777753) (lf 1777753)) (lf 3178761)) (node (node (lf 1318945) (lf 102262098051096) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 9150503904843137646664) (lf 15235342531) (lf 15235342531)) (node (lf 12986944728738600517712) (lf 7453250302382673575962) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 3473791) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 954848890426392604) (lf 26941055131661) (lf 26941055131661)) (node (lf 936859236700815496) (lf 792723702222815268) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 991305) (lf 891813892429758502) (lf 991305) (lf 991305))) (node (node (lf 1302673) (lf 1035927976698888203) (lf 1302673) (lf 1302673)) (node (lf 1532083) (lf 7822257256844736544822) (lf 1532083) (lf 1532083)) (node (lf 53331750412361) (lf 855785093397463048) (lf 53331750412361) (lf 53331750412361)) (node (lf 974951) (lf 1071965575314260038) (lf 974951) (lf 974951))) (node (node (lf 1269787) (lf 1035951066443415563) (lf 1269787) (lf 1269787)) (node (lf 4362592311) (lf 9150539925943575281722) (lf 4362592311) (lf 4362592311)) (node (lf 15101272265) (lf 7969903243938975268876) (lf 15101272265) (lf 15101272265)) (lf 3326223)) (node (node (lf 123708011454621) (lf 1117002666804314136) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840311491) (lf 1035937872975020104) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709622460577) (lf 7674584212968361459744) (lf 123709622460577) (lf 123709622460577)) (lf 3490125))) (node (node (node (lf 1237127) (lf 116557292929048) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 7822239236948668891180) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162629) (lf 7010438362724686807048) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315693613) (lf 8191246172719034187814) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473613) (lf 1116994970222805003) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578662) (lf 8486403093894271664182) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008921229322191048) (lf 7969885227341442498568) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1153058410315055288) (lf 8781560015069509140550) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 85837127663781805736280076) (lf 1117019159478976523) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 864796144030826654) (lf 8486403099391829803072) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510321749) (lf 7674593214670058078230) (lf 6510321749) (lf 6510321749)) (lf 3473693)) (node (node (lf 12013887651) (lf 1035953265466703896) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172895966150788) (lf 1026932872340865100) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007331) (lf 936849888300892192) (lf 15504007331) (lf 15504007331)) (lf 3162463))) (node (node (node (lf 352267) (lf 900805696441352220) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 8265042159511796252716) (lf 7449468971) (lf 7449468971)) (node (lf 121510062301325) (lf 8191075019440519381000) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040902862) (lf 891813893100847152) (lf 16040902862) (lf 16040902862))) (node (node (lf 14027071633) (lf 1116998268757737483) (lf 14027071633) (lf 14027071633)) (node (lf 9076626847213796245654) (lf 8486529194683838267446) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 120960776315076) (lf 7305604284502109274124) (lf 120960776315076) (lf 120960776315076)) (lf 210014640652350)) (node (node (lf 2080595991) (lf 1116978477548142616) (lf 2080595991) (lf 2080595991)) (node (lf 141300197695649) (lf 1008911876761583680) (lf 141300197695649) (lf 141300197695649)) (node (lf 1826911) (lf 7674728322658879438870) (lf 1826911) (lf 1826911)) (lf 3424567)) (node (node (lf 6912663591) (lf 7084369465202851627036) (lf 6912663591) (lf 6912663591)) (node (lf 44535120453701) (lf 9150611997831264501844) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927719) (lf 7305658340891777351716) (lf 7449927719) (lf 7449927719)) (lf 3359083))))) (node (node (node (node (node (lf 548869) (lf 3539307) (lf 548869) (lf 548869)) (node (lf 1035923583015338118) (lf 7084387479601361141788) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436416071) (lf 1117009263874359380) (lf 5436416071) (lf 5436416071)) (node (lf 135805726941383) (lf 7010528450110397169700) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1663115) (lf 1035913683047514123) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 9150485875051465343020) (lf 11879702695) (lf 11879702695)) (node (lf 8117504253868195217548) (lf 828752500516749320) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407076245678) (lf 7305766433879904206896) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5570256915) (lf 1008916274136809479) (lf 5570256915) (lf 5570256915)) (node (lf 136902151184567) (lf 9150620988537844842550) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564253847) (lf 7969714092754625363980) (lf 14564253847) (lf 14564253847)) (lf 17248821441)) (node (node (lf 6375858207) (lf 1008900880973791256) (lf 6375858207) (lf 6375858207)) (node (lf 1153027620231053472) (lf 9150611986836148224064) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15101321423) (lf 7969930271034297679894) (lf 15101321423) (lf 15101321423)) (lf 3473723))) (node (node (node (lf 1335435) (lf 3375485) (lf 1335435) (lf 1335435)) (node (lf 96218878664867) (lf 900805694495195164) (lf 96218878664867) (lf 96218878664867)) (node (lf 119310502125765) (lf 126451354255462) (lf 119310502125765) (lf 119310502125765)) (node (lf 991335) (lf 8191246171619522560036) (lf 991335) (lf 991335))) (node (node (lf 6346382602072256233604) (lf 837769595309211702) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7583834161) (lf 1026915280154820652) (lf 7583834161) (lf 7583834161)) (node (lf 14027448523) (lf 8191102041038283653128) (lf 14027448523) (lf 14027448523)) (node (lf 2023651) (lf 882809992917844030) (lf 2023651) (lf 2023651))) (node (node (lf 10256524826167014998022) (lf 1035940071326973963) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 102816283967642) (lf 900822187572265018) (lf 102816283967642) (lf 102816283967642)) (node (lf 48933972287513) (lf 855785093665898508) (lf 48933972287513) (lf 48933972287513)) (lf 3178765)) (node (node (lf 53328528744465) (lf 1035933474257109016) (lf 53328528744465) (lf 53328528744465)) (node (lf 46734412161093) (lf 9150539933640156676168) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025212121) (lf 909828290133966874) (lf 123710025212121) (lf 123710025212121)) (lf 3162439))) (node (node (node (lf 1155205) (lf 116557292929035) (lf 1155205) (lf 1155205)) (node (lf 90673421238059478307651620) (lf 1008892085954936860) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12175202411205714526218) (lf 936853183950094398) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13355929156955920744490) (lf 1071957877524906022) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1695883) (lf 1116992771199516683) (lf 1695883) (lf 1695883)) (node (lf 12282388627) (lf 9150422830154240180278) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192777) (lf 1071957875511640072) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130743) (lf 7674737351848366751806) (lf 16712130743) (lf 16712130743))) (node (node (lf 10671595675) (lf 1117015860944044043) (lf 10671595675) (lf 10671595675)) (node (lf 4228309023) (lf 9150593969139103825978) (lf 4228309023) (lf 4228309023)) (node (lf 136903762026697) (lf 7010483406417541988374) (lf 136903762026697) (lf 136903762026697)) (lf 3326231)) (node (node (lf 8265006124671624773776) (lf 1008922871206674456) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125908377215173) (lf 8265096220299510841420) (lf 125908377215173) (lf 125908377215173)) (node (lf 9445746397716005191840) (lf 7674593220167616217120) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3260753))) (node (node (node (lf 79791760533807327459983364) (lf 126450682494987) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1062946280693907620) (lf 7822257251347178405932) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100344827939107644646129676) (lf 828747002958528520) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307430383788) (lf 828759099868315690) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 3288604689) (lf 918839882200645643) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091751) (lf 8265060179407863906358) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008921229187940496) (lf 8191291192222633558024) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 892989) (lf 8191327260602071187536) (lf 892989) (lf 892989))) (node (node (lf 10537361549) (lf 136347495825415) (lf 10537361549) (lf 10537361549)) (node (lf 1441187619047702560) (lf 8265060184905422045248) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6241755165) (lf 7305703369191469744150) (lf 6241755165) (lf 6241755165)) (lf 3244321)) (node (node (lf 11611185315) (lf 1117019159478976536) (lf 11611185315) (lf 11611185315)) (node (lf 12027736542807803314182) (lf 9150621000632472748108) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 130307497681093) (lf 7674728328156437577760) (lf 130307497681093) (lf 130307497681093)) (lf 3342687)))) (node (node (node (node (lf 548883) (lf 3457393) (lf 548883) (lf 548883)) (node (lf 2617548809) (lf 7379562406379015110684) (lf 2617548809) (lf 2617548809)) (node (lf 4899528713) (lf 9150612004428334268512) (lf 4899528713) (lf 4899528713)) (node (lf 1071983720075411622) (lf 7674638258362913259556) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 81000833945388945089052676) (lf 1116978477548142603) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226795) (lf 918828889500385324) (lf 12819226795) (lf 12819226795)) (node (lf 8707854109071898083468) (lf 7674584199774221926408) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7583965233) (lf 8781505959779352690736) (lf 7583965233) (lf 7583965233))) (node (node (lf 10403111059) (lf 1026930675532202056) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 7379562422871689527354) (lf 34638576050203) (lf 34638576050203)) (node (lf 16577716375) (lf 828753600296828940) (lf 16577716375) (lf 16577716375)) (lf 3252619)) (node (node (lf 14966595743) (lf 837769590141796376) (lf 14966595743) (lf 14966595743)) (node (lf 5033730115) (lf 105560633327680) (lf 5033730115) (lf 5033730115)) (node (lf 1826975) (lf 7231844337501482516506) (lf 1826975) (lf 1826975)) (lf 3350935))) (node (node (node (lf 1597603) (lf 3473789) (lf 1597603) (lf 1597603)) (node (lf 6862972516324592599178) (lf 8412634117704157593628) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119310502125705) (lf 693631316280950796) (lf 119310502125705) (lf 119310502125705)) (node (lf 925797) (lf 7010555472807673069606) (lf 925797) (lf 925797))) (node (node (lf 7527046286980775231620) (lf 900819990092513334) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 864788446912544912) (lf 1035922479812231212) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 13893198023) (lf 828759097586614280) (lf 13893198023) (lf 13893198023)) (node (lf 991349) (lf 891820490707484740) (lf 991349) (lf 991349))) (node (node (lf 819742003734659206) (lf 1026937272333533268) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575917) (lf 918836586081779770) (lf 4362575917) (lf 4362575917)) (node (lf 66526963769369) (lf 7231979437793722482700) (lf 66526963769369) (lf 66526963769369)) (lf 3293453)) (node (node (lf 87046200935750735069642768) (lf 918844280247222296) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55531042021381) (lf 1008916275210747976) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025179297) (lf 7674755346455666966554) (lf 123710025179297) (lf 123710025179297)) (lf 3342663))) (node (node (node (lf 1613957) (lf 85763786211339) (lf 1613957) (lf 1613957)) (node (lf 90673421238059478307602444) (lf 1035913683719208988) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13758980291) (lf 828739306377019400) (lf 13758980291) (lf 13758980291)) (node (lf 7315742821) (lf 8781505954281794551846) (lf 7315742821) (lf 7315742821))) (node (node (lf 1433759) (lf 918836587893719098) (lf 1433759) (lf 1433759)) (node (lf 1515699) (lf 8265006136212335362102) (lf 1515699) (lf 1515699)) (node (lf 101553901350691461298454544) (lf 7969849198544423469064) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2039929) (lf 7969885260326791331908) (lf 2039929) (lf 2039929))) (node (node (lf 12550627475) (lf 1117018059967332363) (lf 12550627475) (lf 12550627475)) (node (lf 106115691372719) (lf 9150620990736868098106) (lf 106115691372719) (lf 106115691372719)) (node (lf 14966939803) (lf 828752501456273430) (lf 14966939803) (lf 14966939803)) (lf 3162395)) (node (node (lf 11208532131) (lf 116555749425176) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289221) (lf 954875278705459276) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859683) (lf 828759099197227040) (lf 1859683) (lf 1859683)) (lf 3473749))) (node (node (node (lf 900799099506311300) (lf 136348502523928) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433647) (lf 7379562415175108132908) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 6493974564656153624584) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211047) (lf 7305766430581369323562) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805715085) (lf 1035933474257109003) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669479) (lf 954863183674900534) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544308438262711230546) (lf 7231799293808627335180) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 2105565)) (node (node (lf 14832345229) (lf 774704900767711256) (lf 14832345229) (lf 14832345229)) (node (lf 106115691389089) (lf 8265096213702441074752) (lf 106115691389089) (lf 106115691389089)) (node (lf 1810589) (lf 855785094336987158) (lf 1810589) (lf 1810589)) (lf 3375405)) (node (node (lf 15369347237) (lf 6862963500321660567580) (lf 15369347237) (lf 15369347237)) (node (lf 127007083520195) (lf 8412724220483030745172) (lf 127007083520195) (lf 127007083520195)) (node (lf 129757741859012) (lf 8191246169420499304480) (lf 129757741859012) (lf 129757741859012)) (lf 3473761)))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 1204357) (lf 1204357)) (node (lf 319497) (lf 8486367050803601473564) (lf 319497) (lf 319497)) (node (lf 5973286981) (lf 123152819372128) (lf 5973286981) (lf 5973286981)) (node (lf 7584145509) (lf 7231979450987862016036) (lf 7584145509) (lf 7584145509))) (node (node (lf 112709673787525) (lf 864785690750451723) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040583343) (lf 954857686116761644) (lf 16040583343) (lf 16040583343)) (node (lf 6376005711) (lf 6272640657369000624136) (lf 6376005711) (lf 6376005711)) (node (lf 958515) (lf 7674737344151785357360) (lf 958515) (lf 958515))) (node (node (lf 1745043) (lf 109958276907019) (lf 1745043) (lf 1745043)) (node (lf 11584825526706189451290) (lf 8412580091001303466042) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 135254830153878) (lf 828755799320117260) (lf 135254830153878) (lf 135254830153878)) (lf 3514795)) (node (node (lf 12819095703) (lf 1116992771199516696) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 8412634141893413404744) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018337) (lf 828753601236353050) (lf 53332690018337) (lf 53332690018337)) (lf 3473729))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (node (lf 837765199679471754) (lf 8412670146501176623132) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 119311039013001) (lf 1071941381562155034) (lf 119311039013001) (lf 119311039013001)) (node (lf 8121098313) (lf 8781442903887011250214) (lf 8121098313) (lf 8121098313))) (node (node (lf 81605370723245044590002182) (lf 1008906381149601846) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105564995944592) (lf 1116987273641852972) (lf 105564995944592) (lf 105564995944592)) (node (lf 16040714439) (lf 7674638242969750470664) (lf 16040714439) (lf 16040714439)) (node (lf 991351) (lf 936857586492899398) (lf 991351) (lf 991351))) (node (node (lf 48930482233353) (lf 1117009264881107028) (lf 48930482233353) (lf 48930482233353)) (node (lf 1564735) (lf 8486457139288823463994) (lf 1564735) (lf 1564735)) (node (lf 15101272277) (lf 7969876222341210996748) (lf 15101272277) (lf 15101272277)) (lf 3244303)) (node (node (lf 123708011454623) (lf 1035937872303685656) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111478853827) (lf 1026930673720262728) (lf 117111478853827) (lf 117111478853827)) (node (lf 123709890961569) (lf 6125057710773940551712) (lf 123709890961569) (lf 123709890961569)) (lf 3375437))) (node (node (node (lf 188423) (lf 102263641554968) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 6863008545114027376684) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921925) (lf 6124994647185017716744) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194637) (lf 7453376409769309945894) (lf 7584194637) (lf 7584194637))) (node (node (lf 1187857) (lf 102261695397899) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 9150449851752004452406) (lf 1499191) (lf 1499191)) (node (lf 123709085556937) (lf 8191237149027105013768) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303956054201) (lf 7969930296323065118788) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10478020867438799962124) (lf 126452897808486) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 864796144299327662) (lf 7822320312737077985344) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 14765605018) (lf 6494001593950499291158) (lf 14765605018) (lf 14765605018)) (lf 3326235)) (node (node (lf 11476983971) (lf 123152416636952) (lf 11476983971) (lf 11476983971)) (node (lf 7822338331541218279556) (lf 1008918473831350348) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789635) (lf 882806692772347936) (lf 15369789635) (lf 15369789635)) (lf 3227993))) (node (node (node (lf 1138699) (lf 819740897712504843) (lf 1138699) (lf 1138699)) (node (lf 7449485359) (lf 8486367059599694495788) (lf 7449485359) (lf 7449485359)) (node (lf 121510062301381) (lf 7305631303900850290696) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449960527) (lf 8781559999676346351658) (lf 7449960527) (lf 7449960527))) (node (node (lf 11879456905) (lf 105560632983563) (lf 11879456905) (lf 11879456905)) (node (lf 7010591510958326464662) (lf 1008906379203444790) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832836821) (lf 6272586616372495335436) (lf 14832836821) (lf 14832836821)) (lf 7986733119)) (node (node (lf 2214846487) (lf 1035913683047514136) (lf 2214846487) (lf 2214846487)) (node (lf 141300197744801) (lf 9150539929242110165056) (lf 141300197744801) (lf 141300197744801)) (node (lf 14832804045) (lf 7674701301061115166742) (lf 14832804045) (lf 14832804045)) (lf 3522861)) (node (node (lf 1368103) (lf 774704905331245084) (lf 1368103) (lf 1368103)) (node (lf 15503843527) (lf 9150593983432754987092) (lf 15503843527) (lf 15503843527)) (node (lf 129757741613220) (lf 6494001601647080685604) (lf 129757741613220) (lf 129757741613220)) (lf 3424613)))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (node (lf 401417) (lf 7527172387765978988572) (lf 401417) (lf 401417)) (node (lf 48933703852041) (lf 9150621013826612281444) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121098343) (lf 7305793448880598712356) (lf 8121098343) (lf 8121098343))) (node (node (lf 95118293049477) (lf 94565113888779) (lf 95118293049477) (lf 95118293049477)) (node (lf 62126769446959) (lf 1008900881645305900) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449731147) (lf 7231871349203642138632) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 8781560002974881234992) (lf 811091) (lf 811091))) (node (node (lf 1745029) (lf 1117002668079775816) (lf 1745029) (lf 1745029)) (node (lf 105015911211163) (lf 8265042167208377647162) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287332425) (lf 8191120057635816423436) (lf 53332287332425) (lf 53332287332425)) (lf 3211529)) (node (node (lf 53330676293663) (lf 1116994970222805016) (lf 53330676293663) (lf 53330676293663)) (node (lf 15235375299) (lf 8265096218100487585864) (lf 15235375299) (lf 15235375299)) (node (lf 12986944728738600517664) (lf 7674611231267590848538) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3178821))) (node (node (node (lf 9463472261) (lf 3506559) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 9150539909450900865052) (lf 24741897609229) (lf 24741897609229)) (node (lf 972888033719779464) (lf 101166881873968) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 61030076604459) (lf 909828290939273254) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433745) (lf 100062672109579) (lf 1433745) (lf 1433745)) (node (lf 1466531) (lf 8264979114614571089974) (lf 1466531) (lf 1466531)) (node (lf 62128917192783) (lf 882806691161735176) (lf 62128917192783) (lf 62128917192783)) (node (lf 974903) (lf 972891881070067792) (lf 974903) (lf 974903))) (node (node (lf 85231410240267290920763402) (lf 123152416636939) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576148527) (lf 8412724206189379584058) (lf 34638576148527) (lf 34638576148527)) (node (lf 16711950553) (lf 8781559983183671934988) (lf 16711950553) (lf 16711950553)) (lf 3162391)) (node (node (lf 123708011454609) (lf 1008918473160097816) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377182403) (lf 9150620998433449492552) (lf 125908377182403) (lf 125908377182403)) (node (lf 141302345441441) (lf 7969732118148251156512) (lf 141302345441441) (lf 141302345441441)) (lf 3539277))) (node (node (node (lf 1368199) (lf 123154362794008) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 8264961094718503436332) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 7305586267904576503816) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 8781559997477323096102) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957261) (lf 1116994971498381370) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503578646) (lf 900819988146356278) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8265082710607389065360) (lf 8191246156226359771144) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 136905708208312) (lf 7969930297422576746566) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10478164998020038606860) (lf 1117019160754192486) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 860289795624386718) (lf 900825485704495168) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510321741) (lf 7969741119849947774998) (lf 6510321741) (lf 6510321741)) (lf 3490077)) (node (node (lf 15235113123) (lf 125351439925272) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172896167501956) (lf 1026932872743518284) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1035953273856082082) (lf 972878685319921696) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3211615))) (node (node (node (lf 614411) (lf 918820090991050763) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 8412616112101741101100) (lf 4228243495) (lf 4228243495)) (node (lf 130306155323533) (lf 8781370829800298774536) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040902830) (lf 909828291610361904) (lf 16040902830) (lf 16040902830))) (node (node (lf 14027202705) (lf 1116998270033264704) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651826838) (lf 1026920778115612726) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967054535) (lf 7453178237092054122508) (lf 14967054535) (lf 14967054535)) (lf 210014640521278)) (node (node (lf 4228112411) (lf 819749693805658136) (lf 4228112411) (lf 4228112411)) (node (lf 141300197630113) (lf 1008911877164236864) (lf 141300197630113) (lf 141300197630113)) (node (lf 6510338127) (lf 7969876227838769135638) (lf 6510338127) (lf 6510338127)) (lf 3506487)) (node (node (lf 100617059360931) (lf 7379517370382741323804) (lf 100617059360931) (lf 100617059360931)) (node (lf 48933166964805) (lf 1035944469642133588) (lf 48933166964805) (lf 48933166964805)) (node (lf 6912794663) (lf 7674593222366639472676) (lf 6912794663) (lf 6912794663)) (lf 3391851))))))
set_option maxRecDepth 524288 in
private def p31186 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8de0428236845f02141174231810a08c2119c08504653c160428f04846b021411a43f980c20fe2097c05d025d01ce02d80728153020405440a78102029a056c081015901be02d806e82a3020c0a8505b852e3f4282cc137035d415e0c58f9e8ee720443b9505588fe16e2829c0ef010202a405381c3209a0702828c7071df9413e33282669e6b150479a504d8e0e3bfa825c01f005a0fe2824c18f0b5e070a3dac78f0f691d3e411874ea08f00b41ee50458106065481c504381f60a1c15950418316035281fc1cf03e940f61f985189e0f02147834fc785221a1a7d9cb1b06822b5239cc05b1f6502de39c80b6807f00fc02d8fc6a077010c796503981fe40de25580d4a06b3ef404849fb93f60cf4503503380ba3eca03ac04500e940c614582b4a05f1a34266502d8b5e1462815c7a70e391cd639a80b6a05315f428d47358f661cd2813c7a90f6720943d947ab810a0a1406a473781f6070a399c0b70e661cdc41188150e3a1eac033800707c5409620a84caa0473f340d8470f82fe01ec38750218182034c159501d897240723ffc7ff1056407e41c86faa03b0a54341470f820a0b64387501b81820ad280cc0330121405e02a840907c940563e084cca0273ef4046501189661a0a807c2910d051cf639e80b6a01b13e42a5412780aa04c4093500b817a402606782b29e3b166478e50078e421f12802c733016d400e06880cf0d05400602a80370836019a7c5c0cf01923e2a7ffc599099d3ff605e80cf05691f961a088c88ea71d0c3a9476d8fca1db27fdc0d309c91e8e40a87a28f5f1e3c3d74fbd9f7a02da7d4c735016d04fe18780b71f5204fa78ec0b7099e3c743994ff99fce0daa7fbc0f1055d3fd6390872a844b0c3c1124fdd80be3f727f9c28906b53fc619782a106d53fbe194833b06c93fb641c878590561e121acc05b00820d627ecc05b1fb13fae07d82b49fd31f243c787308e5f1db43f2872e9f830204078825d1f813f9e40d87949fcb0a1c1024fe38dd6206441588289fc302f40648fb29fbf0fcc28d4fdd850e3e2a7edc4e70b3d3e0615383648f073f543c188371f01206e40e881a8e771cec05b47cb90561f2a7ecc0f71f653dd61b28f750f053f5e0de83869fab0ae41a083129f2303bc7c84fd3895a1a0a7e8c4ad01a93f3e14b868280d7016c03580c10d053f363b38721902a1c827cfc05d1f3d3f2e02e819705d23e7a7e4c057024d3f1e076806a8e1f015c3874fc5906e1e0a036c04100d91ca641287289f8720d437f4f098d5e3dfc41ac6eb1e1220d27e0c049014d3efe0de83889f7b1ccc41187268e231ebc05b87110e793eee39b80b69f7302dc1f287371f6f20543d54fb582d607027d9c04100d53ec604384a701a91d0e40a87428e1f02dc39b870f0e8604a27c8c08102d63e4239fc8230e7d3e8e02b8fa28eab20243aa4faf8f4e1d8a7d6c29305f93d1e0268f468ea320943a847a790461e9a7d5c0b70e6e1c3c3d583e29f531d4441287349f4f1d8c0d74fa5817a0aba7d1c1051f4302dc39b870f0e86049a7cfc109025d3e7639f88230e393e560428f949f3720e47ccc82b0ffd3e5e07882b29f2b0a3c1194f93886a01c27c8c047014d3e3e05e80bf06bd3e3602f82931f17073c102407180b601c2407c05f0526073c10347158e2a203a789c0451e250d6607a806a86af0d6406783569f1303441ad4f8787821e062bb84fc8e331c643c04f8583b2076c356409b8af6026a7c1c5610346167a7c0c79106cd1c6e40b871b106a3dfe35b86fe9ec73d8c3c14f698dd616847b488289efb1b1c18286dc9ef71e641b34f79835226227bbc1d300613dd638d87909ee71e4438d88351ed93dc61538aa89edf074402481f49edb1afc37f4f6b8f221de641b87789ed320ac3f546d18d5e1b427b3c56d0de51f3640e87cc9ecb03f41c4474b82761c5e38b874a9ec720dc40b4f61837a1732389c7130efa0b7a7afc323064a0b241184f5d8d5a00ac01685de9eb7077c1488230813706e404d81709eb30a3c1174f57851a08c27aac7030db13d4e2ce84e7903620743f644dd89ba03042734f518bde3d3e37884fc9e9b1afc19e82dc9e97005c01683d69e930c8c193808503a20a3c1184f4780b603dc0354f458c4e2d327a1cf4319ca101c66e46e18e061b827a1c41d0816336a7a0c0c101a2070a79fc0610d920fe2036c05b01ea01b2000c007000a000424a840507c6049c79ec7ad0e8b20243a24f3b857a0b5279cc0c7019a00c20e9c1d303aa1ab279bc6c90a2a018425783f89e6b1b1436c4f3389720352798c6a70a2d3cbe36186de9e5b03d4795c05b00d51f7641187dc9e53042409041cb8ae6123a0e2c1cb017a0712793c6650de53c962d98f2389561392790c0fb06f20ad278fc4cb0f4e3c7641187c09e370a2c34245b98b8216e43794f198b6216a43794f178a2e14543648f1589520184212839507f13c4e02d80f9086601b2788c6eb06ca20a441587929e1f07cc0f580309e1b1aec29786d099db33b40998d349e1715ec3794f09906e209a783c29104653c160eb822e9e07091c780c6eb0ee620444174eff8cca3bf62b986f29df7135426d80d49df31bf477bc8171deb20dc41a4ef38d5e1aec3684ef186620ccc53c49f794360cbc4fb4eef85720ce4776c32906213bae1528659048d3ba626184c717b5) (ReplayFast.packedGroup 6 0x1484885831909ce24c4290807f00fa16742be910110321d6c3c287cb1f3213bc34f86a321c201ec03c807d02be0c5c44388d51a2715bc689510189ce444c4984d358ebe20a268ec7e70f6d139e273811d110e068c4334d138296154a273c3190d6e219c29785a509ce1b4218cc3190a5e219a683c3c71ea133d608e888686330c64498884900ee01e403e91010afa166488d856b0aa6154402784f9072e042c018911d1a3a341c0ee81df03ae43143568d13063e1b3469a88bd20ae0b6467a511d872e013c0b3847301520304229511b8ad613f429c8913098e256288cc5d90061440635b91010da1445e2b584fca203205c77a86fb0d12256218cc07f00fa148418c87eb0f963e64277869f12aa192433689588633148418c85992202221c7c18866a22b1f4440f86d0a21b1f342775101a202235429086b7221a01ec03f807d0f0a1f2c7cc84ef0d3e1a8c18b90e18dce4382880c56f0b32067429086b7029605c4023845d8da21adc424807700fe01f440c88170f963e6477a84ef09e61bfc34f83370aae0c8c08682c90062113c4aa892708ba191a18cc52100f601e403e859f0afa0c6488988190eb61e143e5815f09de221c351856f062e44042a951138a42444635b86d0a21f0a3c1ad43198a421adc18c910d90321b4218cc6e70afa01ec03c875b0f0a3e640ac88870ade154c0a5831911a9442e3f587ed0f96206c277869b0da1442626291078cae1192882c5d90bae00c2874c56121d1440e3f38812a203052c46a41bb9fce0d9a0dac1bb036a035287fc32b066623540a58886a1fb0a9412550fb865e23ba87cc64b0de543de15e8320a1eb074411850f38cc225548788948a1d701fc03c90eaa1e301fc03e90e4a1df192c03f807900fa1ba42af89270cca198444e89551292174432388070eee43b60f2824ca1d7131423250e980f601e419881a502b9439e40d86d0a1cb174432350e38e0e1bca18cc07f00fa04f487183190df219144aa50e380fe01f435090e18c8e255286fc7bb0eb9437604080ef01a9026e2bd809b01aa02040b850db8ada155a86cc04b015140de0c780fd206d435e06e845b0076209a86ac03708060f94869d02b00cd3a467498e9908323a42749c403081a3a4a868c4ad0d01433e2c68550a19b06440878150a197199424645cb818202fc34145c58b961bbc2e24765811a1d940d750c9832204ba863c5690b0a1542862c10b0312058c0a850c381be00ec22f8090a1830acc06984e0a17f16ec37950bd886e01ca303c6030c0e1ab285dc5df0d5942e626b806e85cb0b9417890b7873a1ab27c8cf9102d6011c13090b6827f01f413d813ea16f05bc2dc81c5216b0dfc37950b389520fe2829c26120a542c61bd86f2a15f0aec16a50ad885e01ba855c0ff056942a607d83730569429e24b87b0a14b03c415a50a38b660722850c033082a117c84fc067213b3fd4047509b833204ba84ccf6b06c9425e14582aea12b0a2c159504180ba4102849c42d00dd424606781c0a11f0dcc1448feaa11b034c26f508b8aee1bca844c35b06ba421e1618326a10b0a2415a5083869a035281cc289033640e214bc19b052d4206090810d05a941fe29c8f86a0fb166c265507b871a0f8a82dc19700ba416a3b2c7290ec941e677583da9e67158c3754297852e3cca83bc45f011d41d62cd81aea0e70b3435650718952137a837c0bf017a0d6a23ec2630de505be079816f08fa02a2836cfc5102541ae1ca83d6a0d300bc1ec506783a607d27d3c7b11f4d40563d890148ea73f243a98140a0cb0af41935063896e41861ca83f8a0bf010c795505d871a0f9282ac0a920aa071a829c47f015540d60cb8f9ea04b19543f950198f82132a80bc6611e154016079847b01553ffe1ca83da9e6f1bac778c79b06cd3bae1cc86ac93ef01241318483015520de0c087b090670a5c1ae483190521fc42ce482f820a04a2416c04702d6414a17fc6cd05f10bde17b86a905fd20ae0c08fa2904f01e481a48259e6e145a112c07d0449208e0729024903b125c7ff470f84fe1c3a093c177024d205624a9016902301e480c406780aa019a2f2c6b10bc9024603c8090828301ec0a0414380f6050a1f3c05907cd0f9602c83e4811b01e4046444980fe11221f1c05907c50fae02c83ea87d301641f4412980ae04a2223c07f088d112e03f844a811f01e4047409380f2024a279c6b309e513c635984f089df1acc27744ed8d6613b2404cef113ed200e1978eea8efb20743be4749903a1d223fbc81d0fed1fce41588268ee320ac3b8475b90561d6a008c81500211f5e40a87d68f63208c802479d90461ec23cdc79d0f351e2e3ce878a8eef1e743bb47618f3a1d823a6c79d0e991fc63f987f08fa31fcc3e847bd8fe61ef23afc7f30ebd1ff640888028f7720443dd47f990221fe2352c8370d491f9e41b87fc8f1f1e3c3f347db8f1e1f6a3e4c78f0f911e963c787a48fc720243f147d990121f623b4c8090ed11c2e412870a8f4320943d046eb90661baa414c8310dd5209e41486ea9027209c375478d905e1baa386c82d0dd51a9640986a4866b1e3419a40118e1a0042385c70b00213f9602f8fe49eb702147ad4f57810a3d5a7acc0851eb13c9607e8f24815f020405740ab810202aa102c05f0409114e04384528413017c104420780be081a105c05f0415)) (q (ReplayFast.packedGroup 6 0x1c141848159033a0e1419b8349117a256435f8955113b19b437e48678f72201c3b0807b00f20934443815f07bf0934443831912ba15942b385611262249c49e85451f0e0f7a126c31912ba256444e8949049a18b42a08912849b256444e89490caa1ac418c895d0ade0934379870511de1c0c49e807b00fa36c443388d506520cec375878b0629219e0a58866913b0c644ae856f049a1bcc38288ef12b201fc03c807d1a7a30bc44e8659054a33d2617cd3d063225742b7824d0de61c0c49e8959186e23540a58c2f0abe15746d88927126202941e6854702e2154c792848e986f0c644ae870511de01ec03f807d06760c546808786985f0c644ae856f049a1bcc381893d186e01ec03c814b185e36726d8c3df0abe15744938f87126136764ac807f00fa44848944d0192aa1ff48914867863225742b7824d0de61c0c49e807b00f2047449888670aba148c61b8d009a7b0c644ae856f049a1bcc38288ef0e0624f403d807900fa1ba41978329186e227446a814b057a07bc79d817119ee0c8c182818d100b0a3c1ae424d92b20c644ae807900fa192c12689490cc6449444e88070eee0a8c1258249065e0cac0f188ef11aa0c2479d424d8c9625642b7831912ba01ec03f807d049a19944aa8927224619b440388050f161ef46ce86e921de158c49e89312202151446a83df09fa052c1db8d3d0aa6161c2294d9d8632257403f807921d61194233893d09860e8c1d689131262152427e424d8632257444e824d065e0cac47788d50612052c15e8f491e75093644e86b10c9636c48798927049a1ddc6ce86ea849b2274376864b12b20c644ae807b00f201f4126824b03c60a6415288ef06120b541c483831e760afc0b581631eb233da6d8c6b10dda192c4ac831912ba01e403e88070ffa1ddc3c6824b225a43bc14c88ef127a06f418483889b3b158c8934d41865244ba61bc56f0632257403d807f00fa059c4aa89590c9a448c33688050ffa1ef48758927014a227469e844d08ea19f43798c370e0a43ec3c64d3d9b3a36c4148867e88c303cc27143df80fe01f44ac83df0fd63e6489843df863225742308703127a0f7c498855d1226147c4ac84c70e0a23bc37780790b4a16740d2857d110e154c2a881670d8a350428984a708c70e6c1fc43df88c21bbc1ef84fc88c3244c23184610ad624c2231c3df21da118c49e8d3d113a0f7c489851f0de61994331892709ba25244ac83a909863b5a69ec3df1a7a43b627e89309a7b34f4231893d0d66446c2ae878d0ffa44943794d3d8632257419788ef10930c24241c6c50db9118e489831912ba212403b848308c6227469e8333065e221c47781bd061217342e3838920720e12231c9130906118c4a48f7f8cc61bca231c913090601fc03c86f30c961994493895912aa0ea42314d3d80fe01e403e89590cb20a8c67ac24b0ede1f9c89844838ae2118449843df87be120c49883cd129234f4489448387be120c44e86650746244c03f807d19ea24f42ae851f09e61f3c3fe913299eb118489e448392260f7c67a89312236118418c895d00fe01e47bf832f11de1c1443386f30a4e120a7bfc3a3122644e448984611efe24f4359913f1b653dfe359855d0a3e36ce8a084f299eb0f348a589490cba33d43b787e71b6533d632e807900fa43b21efc92707be3dfc2b38cf488c7130c8788d1d08c53dfe1d1807900fe249c7bf84670f6e1f9c3dc514b866633d23dcc07f00fa44ca1efc927009e0e8c489807f00f224c41eb8563072e0f7c7bf846687bf1ee43e684f30a3e431c49e43d587aa006c1ef4d3d8c5a2562241c471090634f28a4c0f30155451e0258473072e0f5a8a2c6d90d4e17c28a1c6ab0be945063e88828a27f158c493913d0cc225643168948a27b0c644ae913b8e061bca89cc52710cd11862308569127911862ad807f00f2147c2b6892709820e9c23087b90f9a13ca89bc64f21e144d60a59064a2672564898c95522471934891512f86760c52896c6e50dd201e403e90fca24b01fc03e864b224a2562322c65310261f9c322511f8d9a146a88ec6cd05f5444e38385c29eff195c4ac4f098f1a1ff4323445d8fce1dba18cc3190c66252218cc3191e1224c42b288870ac6249c2ae893d0ab61ba4330845d1032205c3c28ef5220223540a591130aa615f47bf445da2223c2422e89309e130c642ad86b7023a221c2b389271e121b4428e84fd1f0e0f34489863112913c2618c88870ace249c2ad86e510323e648798f090de543fe1e685f49e130c64374807900f61d6c0ab8561127a1c1c47781a110cd36ce878895488bb14a44334319863243fc4ac4319a23a0c6449e85690d6e01ec784911f11aa1bcc38388ef0662221c0a5811d0232154c49888670afa3c642d6852908ba36ca88fc5690652447a784c6af10521d7c2b486af00f601e4409815f1f8a221c88088d52226052c784912b8afa154a87fd11d0d5e01fc03e90ff2253204c3f39124a1ff447418c893d0ad21adc03f807d12aa19b489187fd107a1bec2be85530c56252433190ff1139449e08e8930a24b2554891c66d0c8944863268954a23f438c477511d92aa19344ac511b8ca62552889c3370ad2052c19182c30de622f4383833d11dd440603d807d1faa0c5445e8337067623bc18190e18e0e06f41c244e7866e0c8a18cc4e71262) (ReplayFast.packedGroup 6 0x3e8e33280a5091d31f61c88446921305f47d148aba32e33021d3d1f118fa14741d391fb0a8214ec8ec88ab23fe24248f9890524021fa477a91f91ed947fe21091ff2407018402d8407198147fe169806100be016c2038c8d04223282455c0c90176072445788ab084247fa900c55d0b3d47fe030805b080e31da8fec03700ce0ecc3d0871ea3f731f41d3854123de216a8cbc409082a3aba183c6c7060e465a8f8c6c50612465a6dfc20f042636fc1bc8e10a3df217c263886a90931c1442451d98d8e0c148ed51d5854e0daa86ac38d21a93b06030805f00b63284752cdfd043238c274dc06100be016c202841f1941379e106820f197136fe02e805b1aaa32440988dbe9b93017c02e805b194a357c0988dc89b97018402e85189b6342ac7524d4b9b96214a696d0ab1d350e9e1d38c7d80c20174362851890b333140998c5a874f21642a08c7d0a7614041d38d4b0dae47441848d2d0ada36c43794d2d80c2017c011801307ae34b47608ded1bce371c8f885ff120a24448ea89009d83018402e813123de47ca696c06100b634b26d8c0cd0196018402f80230042198434186130bbe36a616786ac9a5b31e466d8cd3080247ca1d3c0c90a7602ec030805d0046004c0e481c302a615bc8e8830902d6058c2ab8ec107b6476475b8d731a5a36a4759803301b204140be8403028224143aa83a71b61476602d8cc29d831c14066802323be114a63ec54118fa3b026a5c0cd017613948ec4c7d8a82216402d80cd017647ec63e84e519cd31f61848d4b026231f26a5c06100ba36146a5840f23e547ee06480bb06120722760d1d11d8147e619e88e0a3cf0334065806100be1b0c341861290b347e48fd919f10a6217c28e8859067a3db441f853b0fe2479c42e51fb8196032402f805d05ee1b1c17e919705860d6a8fcc85f0a3a47e41828852a3f30c2442c833d1eda20fc3f8859d23f20a9c43551f98dd247dc1848858a3ef0cf47b691f586ca22de3cd8840915722dc0d488aaa3e7242442d81a911c147c620d8de6a3df103c6c04dcb83fa2192637cdcb18da085463751ed819602ec15a51eb9b9631b41088c6a9b97085c10f8dc098fb017c02d8dcb042e31f28f4c251055d479e2ae859ca3cb15bc37951e39bfe085c64751e18426083c70451438cc607bc8a182d4a3bf007c009866123bb1bcc2bd8120a3b7017c02e82bb05f9476602e805b1ae6330c0988ddca3af198c2fb51d580c2017c8e9c5d50c21474606680bb09c9473e79580190409473639187ad08120f8c0038066a3970b0c19151c9871a0ffc1f14f93808a3e4a8e3cf3907f1471606880c103911a1e06080bf0d0d470e7c28204905f05f441751c186de0c828dfc39f0d5946f602783d907ba13e422051bb82ce09328dcc56d089a433a8dbc1b5236146d636686aca367010403851b18aea17228d7c55108c6146a8d6c18d1a0146ae37891a982e2011c05551a78baa17ba8d2c6cd0a25468e33280a504d146861dc83cb0061411e00b9046a2370cf488d519f8d8a465a8cecc9b1c76100c71e519b9c5638fc31f8e46a3331b0c8cbc7050db535866b08e2d05b239e28c5c55d0d66462a8cac5f10d560b52677d19519e6115c677519588b2116c6be5193818e02e42724831898a20c28c8cd3d0b3d463e29f8482a3170ae48c5518d89ae17328c5c34122a546262bd848aa30f0204042916b8cc645aa8c2c54309f945ee040808322f540f6364903ca30739a41208d18a3031bac8bfc76102bd439e873870c847708fc11d8d22a2fb342c11e8e0aa2f715d40de8170a2f31c3440d9110a2ef021c041856b0aad45ce8b9915f0ad645d60128015024145ce2b7915ea2e31bc40b8516f82460b7a8b6c7fd0f0d45ae0f7826aa207440c3215169906a1bf28a9c32b22a5459e3c687150d211c4e389883aa2cb42d48b1c25f05654586272848aa2bf021c04185569feb00cc0338ff51021457601280c3025d456e06280b905654436886870ca28345042765159851a075c1035157850e453a8aac6530cea1fcc41c9132a2a7194c11188131f8a0c420efc1dd03be1ab28a8c6ad03be0c9a8a7c1cf040d453607f84e2a297114c89fc56d0aa544f60788253015544e60c9831f02a144ce35e86fca26303ec0c680d4a25f03ec896c18f01a944a625484e0a24f0a14128822f83a208ba892c6310c562ef2890c61f0c4a18645db511b865e0d9a880c50b216d43ee1f6803085c3017417050f38ba21792878c05120f1249668080d501060c9a480c3a712020eac49243a7875a0e9c48650eda1da0c2a7f1c6af1de60cbc7f150ef865e0a9478850ed831a43b2869d0d307c543b636281c91eab14fc7aa4fa18a6a1f6c39242e180c2145216dc2db0d3a0b827acc03308b2023a6d8c72d011d3676144835c9a7b1fc44144d01810a0a3c06a4cf58526081261bc0571f4130be028803092bb176c4acc6cb0d59255625185fb07c9118e25784629293190c49ec33704420c82498c6990df50c761ad831d21110ade07880aa85630adc05f82b0924f0e140b686f292270d24161832091df0d047798ef70dfd22f645e838891ab12e478d48bda0721732443c59f10cf1fc441f47b98e0a1bca1efc57121c50c662b884fc849b042c0a8415980f201ec18c895d049a221c1ef87b9100e1ff43b0883d10ce0cc419688ef11aa))) (q (q (ReplayFast.packedGroup 6 0x31dc62f85bd030a336c416849718a200ec06f845f1e4232d41398827047208f41188cac8d0b016c2008c750b7a184a1f5c279128a13d425e806100b6330465f8c7107fa16f466142799906251427a84bd08ee0fec030805b02f6335c6608cbf09420ff41c68cc30b6a0fac13c8ce7189d09e639880cd0176016c029801f00f2036c01d873d04fe09e42708cbd19561154047815302aa44e463343eb80b6018466084a1019a032c3d783eb0bf218043428cc699af320c4a284f5097a11dc030805b19ae338c66c8cd099cf16ec6734cd980c2016c1fd841319b616ec66c8c5119cf339c3794cd980b601842098cdb0b7605ec1fd80db00761bcc06680cb0176018402d80530042138422a866508da08c466c8cad093a09e4413823d056632d2673c0cd017611fc2704ce39906251427a805b05a610041088c8a99bf018402f86c90c21335e00f80130ae215d40904613880e184a497c3fb125d320e4a284f500c2017c02d8ca10802327a4a2c41b128931ee120809098d31084766494580c213d4207805f042e394227ac4f5097a11dc2be83fb0046004c27c8e1f07b60b4c4a285f098a7088c777494580c20174353851a89eb25141fd84f5097a033405d84e518d242fa4a2c05b128a314c2078cc298a725142049202928b018475b805b00c216c62108cc089eb0fec25e84f50dde320a2d4c5a91982106475745a9881a0ffc65f44bd88ee15f4170447787f6032c25e894518a616c423b8409080610342d48cd718f63afc79085cc98f70fec2048403081a16a42d880cd019602ec69684e08b5331ec76c85a91dad335e6298477097a25142d88cd7081a100c1fd80cd019602ec02f805d00a600843798c691db235fc72a8e930b66361407182731bd21384769817708aa199423f849b046234dc6718e7499af1034204805f1cc2084c7504477928a314c23b806119d111de629894500c211dc02f8e5b1d72083c66f4c69819a02ec634447798a6106425e894508ee16a42d883fb019a032c05d806109c2335c6738e911a5b3c9c1594ce780c2017c1098e5099c700cc6734cd781760fec06684e1097a251462984770b5216c423c86f288ef16c41fd80cd017601847728419083e3b44770847719ad16c606580610e0e338c6d88e230b6234b2711c06123da3a5c20f8e989b631c1c0658409081a36c42d891ed1d4136c66d88ee699c7017c6718409081a084c73285b11cc1338e030805f042639742d88e9a99bf0b4c7124c53928a018402d8c531e85325e1068cb69907008c0098e2698f7008c00984fb0ae60f5a629c94500c2016c6298cc108163312629c3fb019a02ec27084bd128a0b8466f82d308aa16cc2d885a907f6032c05d806100ba016c02980211c4633746318c7b192233540bb803d0de63614332847f19c60acc1188c53093632e464b80db1906209a711c2d30b6216a47118f1900b60184646805f1942032c05d86650566394e1068cb49c47032c05d805f00b60ffc64f8c8b0de61994159820d1965388609981770361325e02f805b04e609c464b4cdf88f212f44a28f1905c1320e11e8241190511de011801308ee13ec1eb4cd78de631a623c84e0928b12f41fd806100b6008c009894518d216ac2dd8cdf08023aec66b4ce7847a209a634c4bd128a339c6344e1f89f23d526f7c14b239524be4808921075224ba673c3fb00b6008c00984070802334c67384f907ae3d542d691d098d3251425e83fb00c2016c011801319b6337c2d684131d7633424a2c4bd128a14dc6344d85819a02ec23684e098d3100c20a83a307f6033405d806100ba31a42d585bd0b6a16ec6c28def0262217437983ab09c219844314c6980c2017c6348e5905a6083c7114945897a25142d685ab07f6018401180131c3e3aec8cb8eb29c3f12f44a285ab0b5a169c29b83fb00c2017c16986f31eaa38842048e51041e387a710c05f1ca6083c7104f558046004c1ed866107ad3aee27c8e2787b6477c1eb494580c2017c2078ebb1cba0b4c1078e26897b12f41d389450c6e250274dc06100be396c74d8e5899d310842118ede89931b147aa40098f5a3edc3a28fbb00123f2225ec591099212f41fd80cd0176018402d8ce909ca336a674c4c907f6033405d84e519d147ce2ea85f0a3bb1a9c28c51d1803e004c8ee4ce9897a0e9c06680cb00be016c65191d119ca14ac8f7895b0c021a1467451d180b612f41fd83a7201a184e2008cd2899312f41fd84c90c26474420183a7201a033405d805f09ca083c72951d1819a02ec030805f09ca083c72c461387f6474425e861308060b4c06680bb00c21394711461389920fec1d3900d097a184c16991d08c27033405d84e51c411326264840d23a212f41fd80cd0176017c2728e6105a6083c71444c9874e132425e83fb019a02ec0308612a3df1b246e5461389ca3b7a307c6130d4e183a8e8c4bd23a212f41fd80cd017647bc03084bd07f6033405d840d09ca3ada8e8c3fb074e01842a584f923a231a28f7c4e51d7d31a675b888b88063aca25ec3fb074e018402d8407097a330420f9197201a3ae225ec42109791c3e35b86fa897b0e9c25e84c98a5614b443744bd80c2101c02d805f1942017462f84bd0992032405d888b18ee070c0e4836f19961c3c0b18c6891170fec1d38061080e016c66e854b098e47bc0d1811d1115) (ReplayFast.packedGroup 6 0x415c78b49bd85420d9228fc9db137a147c4e852c1889a12128b0c081010e02e4063916090b709cc42d401d8106007495c52bf8c7226ea95ec2c906414aee0418027251519ae2e9866b0c85439e35790e6a5730c8c192808505914ade041808506490b2616482cb00614ad62ec81e0a56707240b852b1850a08c27adc3211eb61ab2418c55f10614abe1cb84528e1f19b438752ad859217643565299a5321944329864d151d25262e98675129244ca94ed29d0ca6193455b52aba3ea1bf2954c5d90baa471a953c53b09f93d7e067819b1ebd489e3309226a54b48cc19e91f4a54719b432086990df94a861f9921ca53f1fcc3c9836aa53b30b432c8ab49a6f00c41648d36a4bf244c1a4925ea5334a645f4865f15654a6e0d19190a533195c32c8a8c954f4a6432c8655154d4a66610865d15654a5e02380a6a52b04bc28d52938346056a8e7c561239d48b629d922ca5231b2c2ee86aca51f019409d5267865e499a946c3cf091d4a2e1938323051e08c2944c2c323693f6e7ed86d0a50f2e042b08a1ca2f31abc8bc5285845609aa941c6c90d593dee3af8f7aa5030b0c1a98320a4ff49fc519855f149149fe2b3856117b53dce7b98366a4fb1b2c69b44e7827a139a93dc33d1e2149e61508f10978f19d45e392779f3644ca93ac2c30d8e1ab2906d20d046149ce32e87f2a47b0cbc91e520d8bb24832938c221064d49be36691bea4db022c0b0524d8d8a1ab2876c0f721d91fee92687faa4d7158c3c64a038aba280a88cc5f70be20f4488c5269a3ea48ca933c1a918a1499636582fca4c71e6c7f85261874613ca8a0c6b32281497e66c8ed0a4bb04f40ad474d8fa61d3409d525b8d920fcc2894bc78ba619d43204a3581fe0aba3fbc7f717bd28b61618349064528ae5168bc71456157c51a4bc78ac2159c5e34a2d8ac615742b28a2ca4b301240545257947e159c5e85255834a3cda929c33d06cd494625385c2a49f0a64134524d8fa213ca925c39f0bbd49260a78552a48f0b0c4ae5245873612bc2295243887201142204ef19de2210275dcebb0a29490625384e493a706940d089d2934b269450a4979834a25e291fc2731239238613988e0a47b0cf40dd523b850a08da91cc19306b525164a2836a9e1319347845237827a05c291ac4d901a93fe67fc86d0a1cb193c87252338d7e0cf437e5231828a05c2911c707244548be3648512a45b1b14289522b8a4214945d752298d4e144a913c3c3234d489607e84e4a447135c2e152219a6a058290fc6bd0cde1bea90ec6c50a82144a5c4cb8f0cde2e2290dc66d0cea2ef290cc03105961ab290bc12b223d4856795843ca02b03ac80a52138c9e2de288ad11509e548462ea86c30c191c6e38d86d08c93174c33a8648a41f0cec5a5520d83a217d25ddcbbb1781482e1e185f4a4131364903c3c5091d4816891866d24071ff441e86fc837706ec77951ff8cde44ca8fdc1a518a147e632a86eaa3db193461251df850a0ad24d2c1a3134921f6139887ca3a309cc48251258d6244928e7c1a502b547360eb828d046d46c6215860ea31f06945c951858312071a8bec64d0c9e3032892c64f224944c63f39122a24b17447845121985a195461148ef8d7e23ba3b2c0db0ec904fe0bf813e9b6303946d850f381ca473211dc23b22f94166070905897bf193c5ef4c7b807231ea876c287239d43ae30c9124a0ef037c83b50c9851244c285fc65721d5428606f90a0844b09ec112481d81d22072829c57123093d0e2b78f429d2707647494ce78926339a7d1c57b1f453f1e19e8f6c9067066c4194fb5821e43227abc0f320a5204606c88109e1b1abc7864f558e06463a0b7c04702dd3c161468f0488eb11d412d8ef70156006400d823101a6114a7a1c14b0aa93bde05f80c1046200bc2294ee789720a4406a4ee5898a167244fc89f0cc6252a770c1bd23613b660e782049da73c041254ed185860be236ec5450db93aee8d290569d4b14e427e4e9b8ee2092a74cc28704151cce39980030016434a749c2e304113a460e782089ceb0dbc8764e65857a0c8a72ec38d07cd39562598fc697bf0eb48794bdd97be395432b865517b939565ef8c210cb62fa25efc64d0ca2193c5ef4e5381fe03ec2e24e518c5a188431b8c1e977719bc3368bba9c4f1b2c2ea860a9c4b18e43118bbe99d333a47a14e2381ee0ad270fc32704a23d22674c40f19d1383631d8639177137a630b862d0c562efa6e3cbb922422eca6d8c41f0b36133a6c2c0411e5135fe0e881f49a7b06541264d378d5a3bac696c5dd0061339e1c78457088d338e193835e99b3075c7ab44bd9d4a084c25e4cd7831603bc7da4cc7807a104c2f183b2995b0aec8df4cab8d92182a33fc19706b919f633e80d30cfd320e143820698ef104422f803b01be12541c691c90f523edc3d087c50762148c2654c75871a1254861872b1f6e0f8a42fc85f00c20174290886f0a2a15f41d34c69819a032c3414c678df63bdc3684c5f854e06c2628cd3d0b49313e1078dc6928b1fc43cc482d8b7616d43794827830a3f22342c2a5065e0daa309c41b18d113d6394808c897b083c70644779ca632321f5c45b011d09ce1fd80cd017609cc27284f5128a018402d82798c2633442098cda84e7251427a84bd08ee032c064806100ba016c0298021190609e41f5868519a2)) (q (ReplayFast.packedGroup 6 0x15ac2a94d55826235529f8c6c511f53b962ff8e429163199445888c10abe3b92431c61910c54f3e15c82dc835b03840d68fcd00cd3f6e2ae85211fb5476e02f805d0d561a9c17e4c698d96476a49dcc6912754dae2ea806100be4daa4a0c30305ed24ee49d805f00c2183a49dc9410c4624ea9b4c3c7234d473e19891cea1e712548795309814a4da2980c56f260143fe32793089dc31c1c7704c7b8cc243fa06ec0dd18f542fe2af90bea79315a49e453ad8ade4eb282ac663279d20ae0799054891301ec415400980ae0022243c4890de2121a869c415006e019a002c13121e610243a28127001e0014869490980f62422939c6b124e5219e2ce88670dfd4fbe15682ab01a94fb60278f4b02414fae1538f10a7d3013c1eb53e7851644ba9f2d3e5185a195c5f553e58c9a19445f652b38106020495953e386764aaa9f0c081010e12329efc12b27bb14649cd8516a7b704ac17e5089893a31f200ec083010a030c062908900394f662eb83bf0bdd433e2b790cea7af17dc2f885d707ad263e19d898ea7ab066c1ad50cfa6ca155c867819501a94f4e3658610a7a3443c0c6819302e14f3e2ec81e90be14f36732818d10094f2e15d895c848f088c12353c98b0a154a9e3c221027a0c529e2cef50d261bfa9e1c18d20de07229e0c083010a0c9a9dfd3bf17ee157c5e853bf8aba158c5ed53bd847639a468c82411c0d4ace05c80c325654e8604393a0a777066c19153b986720c4a52bc33d0676295a9dbc33b06254ed680291b4a76729c42ae8a7296cb15742af8b64a76302e406282aea75f03ec0e453ad8292154a9d5c22306214ea60228070a5f702f497d53a780a217ba7d2c0cf1f494e9685b8512a7471ca483bc03b20ed0dbe1b78e64a7430e5c018539f851e08da4dec32f13794e761498206a73712d41fc539986520cec1b3539785760bfa9cac3291fa94e4e15d91b4a7230cac7ea538f889e12129c5c56f02924e2c9c6d2db0aad4e2e2b793650aa6114c0a48f38a713051c2a9538782263c3a9b7c6cb200a1ab256bd36f15ad2ae619d8ab8a70b197c1275383872a4b0a97ec79b03523fc28f0d2fd190e47846fc45b196ee0cec59e4407880e16c29c0c5f10bae17649bfc11300614b0e15f82c10061401616292c28097012c802537b81a20fe29b9c5090d594bf69bd9372a5870b1c01844df8956137a5cfc295040d26c696189b10a5e2e7a961c5290a4226ca77cc6b71df1319e35b8c6695af2c741a08ad68a3f4b0c28f92fd17ed4df619d83290dfe3fb418a537b8432083464d53798d9a0b1c3565377822a00c29bac1ef04d9462605291889ddb0cec77653739c5a4784657473380b21cca9b8cb1306822b329b7c33d06762b1a9b6c10d0d594dae3618610a6b34d647168217195d4da62bd90caa6cf38945de862717894d962b78550a6c70cec73c48bb9176189c4625361857207f47a64111822214629afc33b23fd4d7604c8170a20f130c883535b8ac63c429acc21526af087c64d50838696420a9aac57521c54d4e364860ca6a3146484d8512a48711049218f2aa69f09cc44c534d88f217329a5c0bf017a0d729a4c61b18554d1e1f9853d087d4d1629e8ef6a6871b2c30643ab875a0eaa8c6c53d23194d062c28d12a67f0cbc35f833d0cda0a94955533d86160b5299dc45d04953bc6374833d1de248ca99cc7b30f854cde36187030a921b621d5c3ab17394cd631c8c0ca667174c321493d927a0d92998c6c90d5a34b62ed8d2ca65f4a44018532d866e4cae0a583228e371adc38d53299a26163c40252e1865e4b82993c05120cd4c163368c249ebf0cdc7b64ef787e610e2175d30506c9008601082ea97bf18bc61647fb8bb64a0a04dc3ad0ff62f7a010c2bd029639941938f4925160d341a58f3b00420dbc77b91b901350bae7af82bd029639947a48f3b05d6454295dc65d0c9e2ad27afc2bd2576052c4028f5f1a253e6e33692dd1f36190a992c66d18114c8e3178c08a64315f4689531f9fd2132a98ec79d0e4d1fde35887f6a6370c2c79d5319875a0eac5cd53178f260cf41b25269867a19b49345315816e1f8c2c152f58f1a1dcc0f282a125ea49e61979278a62715f47e14887910e1bfa988d3091f361c02498c9310c854c3e2628c50a61b150436f530b865e4b22553caa70c9a194c3278aa8a407480c984c5d10c8545468a8928aa60f0a9476953058f261dc4123523589a648d2981c5792603052c2ab47f78fee1c321ecceeb07b146ae14a91c29df33be43684ef78ade052c1b8836f0de646ac77b8556a5ff1f4440f9110a5fb14b45d352fb81a2137a97ac33725ea091a933c6b30a46499a97cc0d109c54bde19b92f5844243da979c2a714dd4bc63c98ff0a5df189c6005167854a0cbc8b35263865e06a493186eaa5db1b1418286dea5d718e45d252e99dea25220b4c1690de54b9e3369232a5cb0b9c1904805864e201419152e3879617ca5ecc56317b14b8615091f6a5bf1bb41c452dd8cda1afc37d501f8fe6407a96dc4b108a532ae1f9866919554b3e2ea92cea5971b2496552d9852a081296bc3f308814b5637685f6a5a7074495852d18baa17ca967c3f319554b3622c8690a5970fcc30852c983520daa7a9cf530da14b1e00c802f07ad4b162ea8958a5874b0c28f45258a42149429489b2a587148c2938bb09e2f) (q (ReplayFast.packedGroup 6 0x26623aac0412159050624b80df08b205043ab87550f6a1cb42238007011d429e07490a6a1d719946f4c56d091d371e6e390eb1bd22f12a7fc1cf185d53f67db905ca9e31384a7884e50cca438a8f4c28523d153eea028e98a9f33e1410354f7808a3caaa72c28529c939763d78e5ca9e712540bb8133080a53cc0058c36a9e704cc20294f2a9eb12cc14594dca9e705dc004505d892a0ff482e54f189c215cc2724955881e25527e8c0ff1fa153be19182368c13181430486ac9e7b04a479e93f49e3b05ec78e54ed89320a0c7dd4fd185163f42a75c0e1026e019a004c00907c553a63e484caa9cf0ff483d4f7586523dd2a72c2510565410607d9040a9c7124ca70c38f0891537e24a87c51f6e472280ac68d20293c7624b8f1ca9bb016c07b80d4a9b705e413a87b0a9b301f413d8fba985f3bac617541d8d1e5072816c0eb0d1e133a1f4c4a307d1271e2148074936310a4037453184ba012a295d02d0a3514962928cd508123b5a292c3fd0806339228fc51f13621494298852b138d535e0e790aea9ab0b54a69c04d0241483e294852f17dd2c5e9078b8695a32b045688341162d2b0619e833b15812b4e569833d06762b0a52cc5050d59295e52b8a590682298aa68c50b1f09377e6ef94cf98e204d46a2540d959e0d0458a4985930a5032a66d0052239532e3668516a71315bc9c454c99832148c60354c7871a25527fac0d91fe9507622b941ca98b039420f84cf200e019a8fdc14d1cc9343619891fa986f30dc0048c87801e0f8a626cc4d042e08446434c4d9bf2087464d4c4b864e064c19049919322313410a8c4a9323085c10f8d0c931f263c4c854c38422085c64a54bf98da31ae6db821718d531b610e821118d937de19d833d157d32168af80d4990352fc6fb8c81297e37dc64254c1840e0c0255cc33d157152fe10d821d04223262640c215190125160d489450b3d27ce197833113e552f607b8072a9770ceca3c530f8abe4c3aa5cc4c50b493d8e33094b89ddf3bcc7b18eeea97315dc1e693e0a96f0f1c75254b58dd61e6c9cc54b38dde4aca8ccc309233152c63328f0aa95f1aa4355860aa1df19648774469811611a2a56cdd5026235ba309c40f0c2552ae2b781209bef085c10f821d1bed0d6e06280c306b552a62b0832d034a4a7a8b0c66122c20f0c9f04ce18bfe3382843c0850106421a8fdc56123f53a7671b85ff1d390d6e832835aa94f05540d754a589f20f6a832c0850106419288cc6612231528e23190b30915528633085eea17b00b486d90bd0aa1527e3628708a51b0274332826b04da08ac07f928d006128465b785611421527651f855d149128de2b0855d146d526ea4c822b25795266018814f2571282e2af85671415525e13580f10151525619985610fe5524e7a38388a923276c26289c4a91f08a4190548d8f4e1f52a45c14b145940ae81593f4a91306f42e354878f4e1e7aa42cf1f27e9520e23d90d8a1a7039486949cb97e214bc4e554818a4214a44ea547f8a4214a44ec547d8d960c02a3dc33928f30ca4788411182224d420ecc2931f1a08140ec82d4a8ef0a4c8e15475a6da00c2a39cd3d0aa1091e1958246a8e308ac1935069803241a2057c047015d51be7f28fdd28db0afc16a546b856251a633181ef23e5519e33185f0a7cf15dc1e684fc897312e49f353bb832a4eea9e7c1fd279d519607180e701d631e205bc05501c609c405b514980924522a31c255056151862b8853728bf013c27e545d86820ae4188545b8cda190aa2cc4b91f9d515e33085f6a8ab042c2a94b199d5217fc71c4ad396320d04569473d82f203a439e4835852208da320c64d28aa1ff432092a30d2a20d2a2ac83d0f1a1a4c37e4f759dde0ce47ba5453a8a6086c1088e2ca8a7382410a8df8a23748cc45b911aa8a3170c07e85c69cbf1acc2b287f29caf514472b85fb1cbd51462ff85fd1db95136a26944f8c4e18cc31c8c1ca89b5124a25cc250c46307aa24c61d288f18bc61554358c6a30926b5c03500cd216642c8137026235d262ccc59026e04c46b54c59a88e31626aac46b2869315662a81371aa9511e0998cb898ab32440998c54a88b082c10382ef1f09510e019808ca88304147e4543f820a0502a1ec1df046d50ee379847901fe1382a1cc03300cd50de05e80d109c150d625392aea867022c4c6543185720c4aa17c7ab21ed42f60ca8150a0eb01f403d8cf6942f03e485e4977948625dc0d48a16851b03a483a41d783ae0a34102542d82123f84097542b9db2010c05f8f2aa853013481f54278516406c78d507d880a41f2a12d40f0aae154c2f99423872e4b6aa10c4a509321672928c58724a21542a0fc5290aca439aa0ec4930999506e2b09190a61b1b1498654198f360da2a0bc2bd0d5950562b284f2a5ff4bfc2795413952218e454754119f6a146aa07c5530aae0e7c96d474d8e9a13ca929c33124a5502e3548516930b502c4c385211309503654d8aa30a462632a05c52f0a522a4a3efc58302821d443ef54098d921462a03c32d0fe5501618190aea80701449d0446188de1182a00c05d2572043c01847138d7e1c4c7b64513a06e12a428953ff831205429fec665056140be075902ea7f73e1410453f9894247229fbc49523914fd624d839107c5427e20c845b213d41662cb817b20b10dde1bb86f2a7e7) (ReplayFast.packedGroup 6 0x26a42c88d65138228bc0d08b689acb18bc319918e9a8750ac01f8f4720760d24ab24cf399e601e46a149a99a8a3b7426587c51f6e26a434795691386068451849a99ada359c4d48d649a8735246c48d691b02350c6be827700b205d470154ff8086016c214843522e650ac79580bf229e1b2c15d94ff2adb04248ee936caad70cf41988f369dbb125424c84931db955a65c28633172513d627a87a8aacf126434684ceaacb0e2437691cd04d1558e3658e270baa42dca3a5561a156034caaa54518ad21c0c362858528a2145a6c9c1771b2537d609a8df49b2b05f40bb8d949f2b48a492285509e0b3c147ca82f8aabf12cc229541d81d6104ca0e4ee7810a3b9a41bc07b106d557605e80d109c95336a668f30a8eb016c0209474a4af495c2b285631465405624c9014aab70d5c1648804aab30ed49044eb7881e3adaaabc07d04e23eeaaaac0ff09c9409e63e902727e934d68e785611a692a465488be10cbe2aaa548c65d0cb62a4295dd2bb1556194c61155538cae204a9b0c6b10caa501a84cc33921324d823c1c3390f054a3e296928eaaa3193479b554f840e45641438264a99b4e6c8ee54518b8e062ca284fada99a1d9a7b9c0c5200a3eb24fec33d1ee527ee4fe89faa99b1d0c68049fd867627f27d6c6cd1f5a53324fec34113f95146a2881c10b8d49562b0925494132cb42b08a08aa9b0ad41325541867250c2a7ac1a92731538e0d29398942328442b2855d1425273660d8523181127264e4864f1399484eaa0911093d3484c5be49dfa9c6154213fc27f13c2193c4f4427f8caa19344ef427b84fe09ec71549d7a1b209924bcc97916fa29140d089d6a9e727644d581a512f5463e60d918f14a9539e50781a91441538e2a990cd1049531e354943ca7ff34f49ff85c4a94f0d047b64ecd82ea3b327f3c1a91fcd3f3601b8fcca91303a4a7950bd889e42f2a2dc64d28b5091e3298246816f01f405b54498c665122851c18f214549462b49250a05f1264817485f8056217a63ec49b18f9520e22b94e2a8871c1ca445441892a539aa1cc6651ecd3dbe12b8f6ea76f021ca7a509781fe425a9c7c0d9287111862538460a71712cc807401580520052988c56b0aa141ce0b59072a0eb01e483a40f381e6520a656c6cd195931d61fe8c74a407193c90152a98c9e4c423fbc65b0fed3e6e3268f9aa547193495151678cb2459a42fc0172715026e2b1809a803b147442f4015802a0072948c329276d48262b6938ea31b15cc8c651098abe4422838c5d725513e5e1629290812f025c9044f77884a41c2767c04d1eed3b3606d94a69a0305f4a204cdd84ba3e5a66dc23d288533460c98d0094330dd43794291852243d24d4c401298d14964d48525081a10141ff8cd2935326a450c84190822336a50ccecd083e33424d4ccdd1d9d22ae4558eb6822b046c08a8d2c92f325e40d181a9143125e64bc89a89fcf4e647f39332a973157ca5c554b8d8a14ec36c53cfa9620082360c6c1279d55260e888349bc31a346f055478d1a0daaaa2c5471f0d3b7e0d28edea03b17548e9901d0c1548060d485232401550e10081e0a21b1acc88648bd8e0e15d445e90e09ec315d47b0550d8d665432a44c57529114fae19893ea9e2f3c5c18c55419fce4e6276fcfc7116e494a66eccdd1dbd54fea9f8c2b0cea30b2a9fc66d0cde30a2a56d4ad197954f625684e4a7130bfc0974f018b1e4e22127c3330116159c780824eaa771ac43598ba0a94b013ca52527da2ee14dc2c293c9218e518408582e1072e355441285c520ae433475d82c324fa118a78bc5c31e2e171aa9cc5d5250554de28c810926a154d60eb820b05260c82a99c2fb05fa0a4ca7c55319b8635640988c9aaa5f075c87b83270526064c1ae552d86ae39e2a95c305215d1b862a286e0aa530c247aa5527892a1332999c52f22214c6633a93328fff19b43ff4d4f9bf2385416c8d4e87534c645d283a9179d001624a8004a99705dc0d750fb8786515a503d4cb234a04ac87d49ef940e27c419489ee940f0cbc1958a06a70701849c14db38d6636caa92c01900560482848c0bf2121548e08c81131a5954860279078aa3f4cdc8d9551d81de02b2a46c66d21fd14ce250859707c652342994fcd883241647e694ea888f127422354c3895214529e5c64322da0c42997c2bb27964cbaa39d4730aad4d2688281ef2a0141ce0778e51808e02a26e3d0730db518c696186ac8c4b371c72893490c62189460e53499ca230942f08e512691380ea6384a30e21329e015801703e901c60218070992744142f94c6da98632a410e8e0498d731b46358c930b32478a649ce03042e324a636cc6d043a084465385991945546e8ac8300a5c717549715519809a5012a8bc2bb05aa44740f6812b006154560d083670f36159c37555138d365432a88c3f323a5543ea028f3b20dd410e15d830307060e1482182f8aa1b1594886550b87e6542629e8514a9032adc55184c51521272ea4089caa25b021c258912caa0f1bb41c141cb89ae072a66ec525082a3372a82c189038548866189220aa0719942704ddf80be53fa42cc8591bbd19ae326866aaa03198c2fa4753820a1d4aa4ec22305720d041958310a50b0cbc939518983ce4a12856d49d0aca15845fb49998cca00824c7c6652311061e24b81870f611d5e4c7833d0682))))) (q (q (q (ReplayFast.packedGroup 6 0x18402e851b0d9206aa004c86b00ba016c6e586c90012216442e8865003a1ae2004c86b05c2372c36486b50afa24ec1fd806100be016c2bf886f10ba214c4328d4b0aba007438d8c67068a19e41a385b91cb632940048f528aff21ac49d857f0a5e148c49b457f9b961b242bf887d1175226601183030bc112f64608639118911de030805f00b612f423b8ec090d71614435457f80be017402d82d323d631642bf8c5490fb008c02e805b06f20db46e482d31b7e318c16c8cce90d714f41704863842e316a42dc75f02c121362be8f828ef319b44a9470fa3d6316409b813318aa083462b427384e6247431c89188047017c02d80cb01760ad464082d30045187e24a83e28c2f157493346019c9e17fc76445b980c2017c02e86011abd15fe02f805b1a710a0605281bb8cca09b20cfcf9d1a01008e01186170376067c437885d050215c42a191ef296e218c43242818376067c42e80230e1e018402e893b0a720b848ee9393023a15f44298edf1099067e0dd861710de06ec011819f1276018402e853d23ba337c0d5c61f10c9067e2f0819f0a42164438781bb019202ec02f805d00b607244298d451b8631c477982d90b7220820cfc5210e1e06ec0d5819f10a63bcc40c88170f963bd43bc81bb10a6157401183fb0e1e032c064806100b613bc351835d1f8e48cc2bf833d1e9a32f414087331d51206e0bd81ae8c3f187c43546b980c2017c7728eb88c330af499541bb80b606ec387802300ba216429e893b035231c402f82172a6116e63cd821306d106ee06480bb0392008c030805b0a7a0b8485184408047185c387805f00ba016c139923f004616e408e887d10b60cc40d095311a8a533c30c88af05b206ea2dcc5b910b6017402d854b10b116e68e8923f04e6018402e801f0026216c0908529222220643c285b90dd24f249a08585027a232c88f9541115d16e63c287cb09de1a8c9e49341027a4a4446540238046185c91f870f019202ec42d81c9038204740ce827323a214a430c88af0b7248f49a745b98746450c47a86650b723e8a30cc27300be017417b91db066e1ae4197889918d242bc0f789110c32243235cc27300c2017c1b3879510364f4c36886b91221008e01185e1a3b64e4a011c27300ba016c011890d0bc2238442c885a91c3185c91f8273115e1c3c06480bb033a070408e805d10b61aec02f91d10a5223843688d751c86208416c941891c30a6413988e1054207bc44c45e18bc2067430b923f04e622bc35d870f0a3a1b44410879b019202ec0e481c10b5e344c9cc88ca8bc309cc457870f0196032402e805b10b60d7419e94ac8047178447d8273115e1c3c06580c900c2017c1ae833d004647bc47640238046529247dc273115e032c064805f00ba38ec6b882d906ba3a9a30bd1d90c2d23d6480892f1209185e98680cb01920d7438782730c2e018402f88af121a0cf49b588ec8c2f185c139891891db2c644884617a3ce09cc30b891091c3017c02d91e08b8715c42e1400981ca0022300c6011b051c3e470806100ba23d467f854111f61c3c2be851b0d9223b2387c8f519fe147447085410e1d33fe030805d23ba372c67f93f09a730834478c21919491c3e47d86b70da2205c77a870f11e133fe66f88ed8c3e23b20dcc1b926b933f635586a90c2246aca574c37878e151c36c86ef09f9270635385471a0d26a63da820892b34ab490c47b58bb2073c2f8464180d642ba305c7070b8d176e2ed86331c1a18f45db45db8bb650d45e245db8c5e383224fc3db07ae19848f9406b80d601c2005c45f00760ff41c6905d290e0eca004cc370016002221bc07900fe33fa094c66d0c8101ae0218f2b01f201aca7f89c1087101ae02181cf29fe0d64a158f2b017e453c16882d3085e3d1c365806b02460bec6bd903f0bf2030405c82d7007e10dc1fd805b12b209a424f91cd0f6a0c7c7e7860b0bb634b408181291bd2114a094cd9502523cf43a38e5d1da91ed67e78ebc893f3d1c02181cf29fe0d64a158f2b017e453c16882d3085e1b2c0358d7b207e00fc4ac82390bf2030405c82d7086e0fec02d86690c16176c69689a91bd2114c081849f07d21eb47db87450f8a20bc0948d7d02ee36346c7941d1b21127e757849f0f6a1cc43a390c3105e33f224fc0571d2e34ec76d8ded04ee127c0bb90d68f6b1f243da8ce71a723a5422f902e92b3010c0e7835928563cac05f914f05a20b4c7a386cb00d6048c17d8d7b207e1bb412c838912b20c9c8374d7d905e364c0944d7b8172172cab1463f8c7e520a6b6c6cd0a31359e15082a7156d359635886b317f9350e249845909963fa40484cf386822c6a678c65728f133be02c84a31f710bce6f08dce80d701aca1582f300863cac05f914f0172073c02d810912ba00c2035d42b00d62da6182930c945f18bc3198bec80d70b4c0358959a8560aec0218f2b017e453c05c805b12b226a60858d2c92b3010c795942b017e25648a7406b80863cac05f806b2856010c79580bf229e1b2c07c80d7018202e401f8f47207653fc1fd805b1382182c67985db1a5a28bc08989a8945f115467784531af6117c67849c1a856010c79580bf229e1b2c05c81cf0c0a0fbca3a49a9a856010c79580bf229e1b2c07c80d7018200fc7a3903b29fe0fec71394af0c1640fc17d85db19e6350c8758d4508a6) (ReplayFast.packedGroup 6 0x4a0a5e4c55f0aba2f22634c657261d148699a85210d9e45cc31c8a4b0bb6513c6348303170a27843a5c1a5066214bc35b93331ff2207c10f874a98d33cec0268c69022e232a634c9e10a5e292c2b08bfb0242442c1f98f830afa485a62dc8e10d59148699a86cf0bb631a45ee907f18b618e46348bdd0a421584a2791732a32278429781a32666207c3f8856d0b3e232c2be945498d3316c31c8b490ac21abca03881926662782633c659054a52ea290cb49170a2fec0d285212425318e51b85651481316e31c8a4a98b30cc472f4c578666397a62ac10b024130be29489ba90cf211c4334ba782960af49944b9583da00c2564c57115912c3e29b8318959314dc78b4ab98ad2438a537c5850a2d299609e856f0aa520962a993650a963ed428a882507ea118a516c0a50af605c250fc9fd0f0615f409e93f2941f1c247854a078e0e3f5a4ffc13d225522f60de917b117a510a4f9c393127724ec5db499995722b2455c8341161d25a66bc8ccf026237924adc1df0469256632e926292af49c432342f385e637724a9c9ff0ac22b624a0c9410ace15845ca49419442157c50f493b872624de3268bb4925f030406881c0924b249422c84571a512496758845f1a5523b69bd8f9e868b099c852826a83f707ec587832f14c9064e06180cf01a2064c0c6834511da11fc8b84921837e1732056c0f1015900260048ee6923b00244ac491980123b3a488c0091ee52436004955a822b002408a49058012334245ec009117924060048c9291f700249a448f5801244b2477c0092a2d23b600491b691c3002469648db80124cc2469c0092a4523460048a068c63002431848cb80124cba462c0091f6123060048c2e91770024a0148b580123f42458c009293522be004936e914f0024a4c489980124412448c009190921f6004928c90df002490c486b801250ba433c0092579219600493ee8a27002428944b9801212e2431c009219d2176004938090af00249d0485380124ed2425c009270d211e0049082908b00249bb484380124b0a41dc00920091eae004923485930024164477980124ae239ec0091a6d1cbe00491188e2300248d046b9801246b233cc0090f551786004912e8b73002449245a3801243222bfc00921b906d600481b489db002481b429780120a5a25ec009207111de00490448777002478740d5801203521d5c0091df500c60048030874f0cc40d0836a85b30cc4a8a41ab978a2e740d582d917610e4e327865517810dbe4f98a0f066629ba1a3c32b21cd0d1600480d1286e46da1a1c1a913690cd624b84ca85c3450434d90e685b3131476b42738cca0294135420186564eaa0fdc32b065229ba0d5cba707562ee20d3c1a5136504967da91ae819b06240b181c081970eec3c040c9807208fc0e6808d0e5e0892030c00902324dfa02ec0fb23bd008e10093428013008c004830900123d5400483a70afa018402e86c50a3502ee1c683b080bf15f4477405b83de198c8ca40538cc2414200fc7071f7d0026004827280273dfc2ed40098012007c009856b29550026004886b0a72033405d806100b610fc22083c109c500763a290f28013007c0048013024100264358009003a014c011819d1276344c2be814b145a22d409288c480a70074004819d10d624ec0648053126e15742918d130d7e24ec2be8887066e1862029c86b127600240ce801d01920fec786852f102e207c77a87f101961afc011819d1276017c02e80530afa3f6c2cf86ff0b46319c0a588470abe0cdc1a2834706de248480a8999216a3582065cd130039032635f886f10ba4c847ed401d80120674435893b0192032c42e81250afa0072092c6b71fb5032e064886b1276008c02f805d0a5e032c46881250e3623bc19b89411169032e435893b019200240ce86b71fb615f406541258afa0024065d0c50aa503260118009033a21ac49d806100ba21bc49b88db0a4615740648303118a1afc1a088870afa146c36489690c46256a064c0090192178446240c991b6008c06580c90176017c02e805b05ae0d041af8e39197a083c1098d4f22ca3582004c899097a049444c80090a3a069c43781fb0afa1c6c47783370c32215a0d3c023019602ec02f805b26b231340d391631431069e02e805f00b654c4a5682d910c5049644c80090a3a06ac09281a700c201740fd851b0d9222ea0fdc06100ba344c28d86c903f6189c46941fb8c4e0d0477c877912ad069e06580c900c2017c02e805b118a344c28d835f11b61b241a0895b03fa37146ad813119390496435893b1132002428e81ab07f6032c064806100b6014c2be839306be0b8442588c5126e236c2ae82b906821afc7b688670e2620e441d883f024a1f2c3be87f103f6167c0d3813119961254388833485c30fec02986b726661c6c63382e11032207c42188b5114e1f2c3f8855d1fb60d0c7a981a729da3edc19a84770c9622c4873832b112111de01190b105a611da1c9c023057a052c98083270c3205c423a833f86e21bca0fdc2b903f60cfc16e42e19de6207c3f888190f961aec0a983fb00a623bc38d8c67066e0d141a3861911a221142ae8fdb1ea650840d3873d0f621ebc1708335a882187c1c984ec85c31aec0118361019602ec16984772162192c87382b304720cd20d5c86f10a60b3c00e857d11de1c6c9968856803b)) (q (ReplayFast.packedGroup 6 0x544251bca3718c62fba53cc5431f0d0b861708e249013364413342e18d9e0b8431ed4690bb50b8631e811d05c118f6170863d0d9e176c4048a790c722e6c2b38a2894f318f41708ae914f21aec5e08a8f21cd2ba631c8a85066628a2547c0a70d9e176c2ea851d1ea20f4c74a928294f318f476a48098baa2f8a309c3bf080f0afc66542798c2609e21a3c4071d6e330a170cec928d20b8431e92ea85c33b242ea863d068e20241708a790a524afa53cce4f1782029c53c863915c22a145cd85631fc529e68b98e0d10950b8631e83471d92029c96891f30cc24b1c31c83a3178230bc17048098c7a0d1c5e080a706de393c31c8ae1150a28a472f82a1262d0d1e31c80a70c7a2b847648a7903d61aec5428bc1151e30bc1a38707150a2f0476d8b9b0ac6439c1958809164d0d1e5428bc124562ebc010855d068e2c9a547c0a715c21aec5148333283e26ea53ccec923e6198496885d5014e4fa41ca8cfd25050b8617092ff0ac62fa45478ae916d63ac4597880982960af494542e1901228c41704a6b94f20ca41978a6a94f329e41958b1a9db719847b34a6194c20cac5624bc19db62f043298a849dab029c76a4edb8c9a19645414ed58c722b82518c5650ac628c2501c56514053b2636785da9d63088c7774e95a2e63a4e67e83f51085397633181ef0bed38361de94a09b2b45647644d83a6da0482537c62714dd309e44c91b494df29bc75848d18c4e2344613865117c935d63308d8299a30efc7064be3879a52825ecd1f511392f2e1618948969b198c8714aada18e49146684a6f8c9a196455649cf93b215744e748d18c9a195c5f1485397962f542b18bf08bd317a45fa855f179d17a62ae8bd88a4351fc5fa852f139d029e05385e90ae214848b994b70a6e518471283190baa0efc42945e98a42234433186610c9639742f494050c72189c60089e5155e2f945c586b70a520cbc6ba45e98bd24e4a468ce5d1c4a029c29086cd0a7a23440f581f31b2a04ac53748d18a7a45cc2f885f70bb20f2c2c288d093df14f4863925108a51d2e968874b086220868f986f10dda173474a85c88e9747cc37886ed25a217342e384252039029e29091731cba389405383c71b0235ea053ce5d0a42272c3a581ef0c72189c6098aaf014e0c0c88889e517164bf441040a78e961484053806b1d251d2e72e80a71c4a148487d89ef07960ee4a028f2b0182114c31c8627182627945c5874b1fce293c9808b4c9d9f198c9ba4ec18c4e2aba4f7c5211cba389487d89cb1d82029c8b985f30bee1aac35385d70bb2198ca02806100820484085915113dd029e72e8e250a4245cc053851d13960f1c6c08f4f0bed3abe31c8808814f14840538e5d1c4a0f1c6bd91731b03045c6c44d7ba2e617cc6a5c5d71b01029e72e8521014e35ec0f786390c4e304c55786b71d5e0c0c4f28b8b05420cbc6a54eaf8a423a4e15d91730d9a0bf40958d889af7029c72e94051af618e43138c8118262e2c4f28289215206a4a5f4d7b8a4239747128d7b0796029ca0282ef0576198c82a94671b2a1a9c08483009af7148405394050bee198c177c2b11901029e72e8e250a4245cc74981cf014e17ac9bc8710814f3abc72e82ef0a42456474981cf040e02fc9ce8d7b1d8238943679173088610f40f781f3060643dc38483ed09fe18c42f480a7248a4d944f7d29913dd029e6f48f0b014d3abe72e8e93039e4e7471285211d5e397474981cf273a35ec7128443087a0aec283911c9d2739748ac8ec11c4a14848b990fb215e0b9c74983cb060643dc767866320aa553c42e8207017e4362767ce2521f64a648bc86390c4e2d341948b8a9d93081c14382669d2742bc1738e5d1d2614847128d7b22b23b048b9843d0be617dc1f685d90c96198c190830300c227be4f791789d5f45cc1e583b910761c44095911c9af735ec1698eae9d8318e43138c010aba304a757ce5d1c4a148487d8e97288935ee72e8e250a4235ec1e18e9729ae081a6bdce5d1c4a148475781cf040e02fc06984e30cc252846bd812b0a42175c8b983ba9d63309c3298aae9d5f43ec2f985d9040e3a5e05f80d309c5389631e86cf1c4a189c5de4e9589fe407272ec5211cb717549c94e4f8c722d82706c5d507a622ba701d14d1eca138a6f6c4ad04061a0a6f0c5cb2a79372e85a85c89b9316242e44d8f9b1e4f648b985ef0d4e24626dfc5f7009e4f5a6cad1730e2222642f74d938d9a4f7a4eac977034206944ea4d91a4b209a26bdc6ab1af5363e8b985f70be20f4c44c4d8d82120eea6bdc6a71af536261dd85d72725360e8b985f7077a1cba6c0c5d9199535ee17e8d7b05f535f62eb94cc9af71ed49ce4d79818203440e34d758ac6439a5e5c55d0abe2f2a69bc33302b5298e880939a93df27bc69b832d0666298a6b8c02f003607d26b6d3f30962353a6b0c56317dd272e31389ca9abf0aec181940528520be26a7c56b28e5352e0d48ff89a770d4c69d4d45858605341aa83229a770d5406a4d39865e29a2665c11f199534de19889ee9a5b4714229434386862ea2694c6050a3533fe26d8f2a8a4318cc29049218756248406a45218d9e513436785db0a4214f41f98cd099bf53540958d6c99a316148d2424f8cbe093a665c1170061324e1508fee990b15a42e685c70b120eaa290c6cf289a148415d917311a6) (ReplayFast.packedGroup 6 0x3ec612892d29f4712a4aaa4f9da012070a7b1c70706f250ec25585c69a7354fc6364cbf81fe4302455cd390842104c65f488b91563d8c4458cc29ee70f3426e4f4d88f2422a75acf4d1d693d962608bec9ec7465c1fe8cbe81fb03f42714f6185aa3d7e0268f289ea7181417e4e37843238da706d53f1c193d3e2b2832d22193d3666284031d713d2674893589a73330c20d8eb29487450c0f78a42955b14f45564be9961e431c9e4858524fa35545f44bd792ba23844574a5f850209cc142943c94bb161469c90c6948b29742ae8a5e8a5314a42ae856514892f365e685630aba2f5a7a2c655181509ae042808104d53cf683f927d161d34e6922922e94e729cc1948d389517158c5454f1781ca019a595c55f16553c360f7918722860b541dc83cb10852bde1de88428e5f2bc41dd872e94e72bdc5394f0b8e22540277dd38d27e5274e1e389d29df319841de92089de707bc5234ee7834629ca772c94321d2223276ac1a114353b0e1fa854b26a10446354854b02213b06140805d04e53ade135923b04d93ac67c681d721ed3abe1098e7890af3e8c42b898e9c9f011c62a4bcd979a157c5f94e0d8cfa3b0a701c6a902220fb44214d7da30e35963318d649adb42442bf4d6582322172523cc7b1ec6352a50dca1b0352291a4e9c117023e23ea4d2d1870cc64f6482a8cca92eb25d44e989a516f1144e06985128fbf03643ef4b6b8ad22daa694c5d51af9341e3538d2881d703acab3453f8a7e514266dc0d919b529060748a40800b0384002472f95e21cba67fc7071ec1008e2ee8022979f15b485e485f805a217a578c5d71c1910de03d84368d5f1abc6b2486b908e21aa43ec0b910f929be349951294d70aeca6a4513818e144a3efc03b213d06060c087de94c3039ca6d4a4f82f6429a0a0c1810281229e95b88a69483125483e4a15a56e50023fbc5630fed23ee8c388fa91634adc458484b9096280a4f4c9790c9e25d44e989a513d125d650a897503522902521c04f210128ee1da81ca849b353c22980d1049a35b24bdc8350c1d255e775804f07b90f6608f83d8903f09fc82946bba8c21aea40ccaf90aba2bc240bd065057a1aee08b88da8d6f457c46d452997e6158451d443d8cda480a1f7d38311b50e86272848685c32bb42ae8af484ff0edc665405f85c209fc02f83a107de198c0f785f707460f1c31c8e4f25de2f3c35d85290d6d0fbe02f9469074309fc1d0881906660cac527863900423d121d0c2e100be25ec1f780a70c720b8402f881704fe00841d0852114c21aec21e81eb25a20e8c35b8a9906562cea21ec0a700be2f9417043ef85c2017c4bd805f05c2029c40b8a6f0743489c2ea9173078e4da46bd86ed03d6332c16983ef07421144701843d2076524a40cc6391d81205e02f80a70d9e0c2c02d827f1d5e029c367863914d60af498d814b1e911b460de8575021605c235bc6e9222914be33c832080bf017c31c82e104fe1ba478580a70d9e513435b853d07e61b245738ef90a521b4440c87cb09e60e8c9a89345268e005c67f405f80be18e475b405f8d9e5134170827f0c723c2c773852f1e1a017c05383f30d92205c77a8ee5103e290c5f186190afa3d7a40fc0a707e633f43648f0b1e1a207c3f888191f3214bc3738f830afa1ab4758851b0b9e11147da895680bf18cc36483f3014e2d241968a4300be2f8a5f4c1630b89292e29e8a4a97cb2a3c96c92ce84ff18e413f48d39f6a2fa2313c3c720a509fe13f811d04fe0b8405391730d9e189ca2686c907e633f446986ac92f714f496783f31daa172c92142b784ba0ada313c0a705c2189c468c5d51dde3b749414627a5de393c5e786bb0a5209fc170917311a2439c2b186270786528487d85d71095189e3138be484ff09fc4bd82e117bb0f1c6bd81eb22e628c629c8d070bae332a4bdc27f11a20b8435b8bdd12f628f45278529244e28c48734bdd8d6e09fc4688bdd1de6507c9774ef384fe0b840538a6e97bb09fc17080a7179e29be54792cf052a549410248d185c22f744688a6f03de43ea5eed22728d24a6213fc27f0d9e513417080a715cd09fe13f8efb14863be478585291d6e1aec367944d05c22f74779910b0e0e207c773871703463e0c09c857d02463c3e3648fde97bb439c3258f6717b909fe35b86cf2ad2290c77c827f0a523c2e31989e084ff159487386d104fe207c0d087170276087c7fc4efb9486159477cc63317f53b768b98edc9ddf07cc9714ee78c663032772c63318413b7667e83ef1085293e31c8a4e979f189c4f24a4b8b0a496a242c56d0cca123c24280a3013a113442388b0948718cc5254a39947215742b28a4294732fc42b08a38946328c45e74ed5a59e2a3c14a8fd2949f189c5274e4f814e393a75bc0a70c662bfa758c3f30d9250442ac4e959d2a28f42b08bf49d2b15742b28a469c9f189c5824e25a91e03526e4cd6f026a32f25e7cbcf0ace28f26c8d0f718960d7204ac1ed012a09b26b0c30b00b5318e28b84270a352f4e5bc855d16e12f265e48d6117a530be9228d55087d2fa6922851495ef0cac58a4ae78d920fcc29c953695cb2b94573856315d52bbe57b855d15dd2b962af855d15c92f8e78093ad2529280e16a8119108528065018aeb0ac228025b5c1b71b912cbe026803096370b5465394d295d31a7c2f24a8f8d92))) (q (q (ReplayFast.packedGroup 6 0x4ba1efc1e100b63d5429283df0b9307bc2ed43df83c2016c1ef87070a4a3e349ac43dfa042149402682d100b607842e380532a7232fc2e485ed07be4fb22e4cf55161e3af482581208b8f3d542ed452583c20b54354805b0e0e3b5c62641ab8a6e15c42e3405b83c2467c02d86cd057654640f081ab0a4a3d84a9945258d9a179c66f43a18102021c05c80c70741044615d8b1a80b704440d585c900b607847a4852480b745cc088805b1012205a2e4c05b035604447d191730b92118c2928fc1009a121c1ca8fff07f207bc810452583c20b5435485248b9304440d5805b03c21b241fb9555102e3f0402682d10b9207bc83c90ea8b930b4436485c8902f078416a890128ae176a2e4cb1b05a23f5c35681090a9634a2088c1ab0b92044474881e10bb607bc2a5936719d24d648109554822306ac0f0811105a917260d586c90a9654da0d5c05b22e6045c39785da80b7016c183805b0d9a0aeca8c940503c206ac85b85c9102e4e6c2a58d831ec23cc240bc1e100b65014a8c81ab0b921b342f3c2bb1b063d847a945c985761b3485b811722e624620d5c4dd0b9206ac9b345c980b654640f08cdf0576257440b824c80b707848cf805a8a4b152c840801b27360fe4802851683b308fca4041ab84f21724674405b835635c402d81e103b2013429281211fba290c01685e68a4b13742a593ed0a4a4d9a02dcd710356078408f81170bb6016c8ad88991ea20b4430989c29ea3016c8ad82d507760efc7a88a591fd135c60d581d910130b4447841d983c251bc62641ab83b207840d5952504124d620d5c6c903b2152c28f93ed035617546c1804d201107660f088091e820e040ec9358901345cc40482d1057e1aa408b8ccb07ea35c41ca8ff89ae3045c9a884f9138618921fac3f519f9202608b811f03c20b546b8880911b63d22404c0850172030c40481c325bd35c60f082d5022e047c8b988db1fae1a9c7f483f914b20e547a88d709fd3137431283bb077e3af266fc2bb0a96337a480c04f270507868b98fe912020784089872e99eb04742a58bb0920307848b98cf506f20dec7f489010aea3dfc2e38cbf206d2406184917303c2240426e8113023a0464167900d11b63f8a81bcee10a02044c08c82cf11321ab27a5c1ef1af9171e2e685c701fe12ac2704cf583c20c0c7f489011e9604745039355258e33d42f68c809e9724047f483091e960b342f59283203b4d9c02f8f638c7618a46154f4b861207847f4811d0a960c0c8b989010a3e04749638f4b02320b3c44c92830412084a480c1e11fd245cc089811905a624022e1cbbb0a0b19f463641e183c2170c1bd8edb1fd107860f085c90a0934e60f786ab28cd235633e805f1a71172627c93ec8a0b3fa472e8fe903c2170c2e482cd2a72235428290b70bcd23562e18fe90b920b34a9c8309197e3af22e4cfe903c2170c1bd837922e60c2418185f325a217dc81b85d90bae408474c86f119960fe42a582790b922eec46a8c6c91db1ac44df41e18b860c247f490391ec6078416681ef2a7240741ca85e7a0420fe20f0cf6320723fa42e19173060623b42f38663059e4fb4a9c83bf1d3219f466581e1050a0acc06083f919d22eec6364f63a0723fa42e183031ec61bc447681ef197d23b62f891f311d940e681c8bb106063fa480482cd2a720c249b3503986063fa480481ef206f32fc2e150098be64b444764f639ec6137265cc33301164e122e1c2d30b85329665c821519493f8e9b38ce920d62ec65d88423082e10746694fdd8a96147c0d5c4dd035523c6a9c85da83570f540d545c391e23fa40298fe911e20c0c2e185372a4a4fb49688fdc8b870b3c7f488f10e0e45cc18483031fc606fc82b8d290be640249f685c3077e1aec9cd901d99d24d9a7f1c8f11fd20b3c3839173070e3f2c69485f327da1aec7f150099e4a530c27048f1a2e60c244788fe9148e152ca92866128ae0ef41e88031021234a42f848ed8d4e175c69488ed2a6d40160688f9e9fd30c242ed4fe7805a0f6a478d17306120c0c1678fe91fce3efc478854b023e045c80248f19fd20c0c18488f11fd23f9c7df9008a02b13f437885f4a013047c08b82cf22e60c0c802c8db041632027f4c2cf22e60c2418186ed0dde3fa42a5900d022e3fe608f89010bb53fa626e8fe90a3e4fb42fb81ab976206aa7f4c117023e13f446d8fe9113217c27f4d0691fb93f9e1848fe91fce152a7f4c30906063f9c478c51f2a4a23c41094fe7823e045c1c382cf22e6236c7f1cc81052651127efd4051e760d7a0c9c19b032506ae76481aa992312a427241ab89ba06aa5d8cc910826106c6724b9d978a2e742628bb091e323c47df8204935f26ec4d784c513653f761048c809387047c48049bf83ca093a261c9c313b2130c4df4ed7a8de51dc1c14de79bce326a75ec27926cd3ad681f93589777486c5dd49c38982131c4e14e119c8604d46ac45a98b523ad2700ce010bfa17fc75e4e019c7a17ec7234ce199c232842fd8ca89bcf38f42048e4099ab0c24382838899233b5c2108cd491e33f9467a8386842723c46f38c9104263842478ce3511e238027edc04f07b533862fe8ce09faf01340e986ad1232175c0fa4e7d9bf2343c11f8e2a9cf739f473d8403195d3e367ee8f8d07053f46016801b02413efe05f80cf03853ee626e91930e5d) (ReplayFast.packedGroup 6 0x29e45f043d18ba6440a1dec3bd07a220ea880cc1b0aba3022875cc070aba306236ec7030db9439e5bf855d16e931c663884dca1831b3492f4f65858e4f6a5c0c9d117ee068c51f4b7d84d209b40e890c093f32a8c4c681a313f12a2e5bb855d17012a265448a8b1525276e4ed8c1b1eca2f125b9cb730aba2df2808c085010209a2477c6cd05760b540f38fd11ec223bc40782fca0074e7c8e682f89da3158c5b74e2586923b42050c57b0142481a28bcfb50a2d2f3e80188b52022263a4efc6ed070d136606a87ab2581134e5e7856d0b0a488c4ef4485a0ca004c332848520ca0af400984d309b2211c8fd8e24890b556424250198f3a4062435c86b1d6d43761d684f0a03f15f480f484d8fd621324dfc2a3137d2fa629b8be89df715ac77d4edd85763b726c9c02d1b250b162ee82c496d71c1c5b549c1938230da6e5c7071b9520c632b88309a6b0cc469a4f1d81d23c7243ec57710f927561b089d4a1af042c9ff424f8546093a727cf3b057a43dc1b682651c9e0c9a524c4a51491433e1f9853d2811219e42388669f1304aca9941ff83fe36526a1c0df1a8521ae023886a92f319d44bc4525925e14926a7c0d31f1109366a79117072e0932864c1bd0aea46a2162c2c52a8543061a4939ea17b0f1c96850bb8cc609b20cac19501a942d6364886e94d7385471c820d1cf107fe8ac81ff068921ae5358e51017e08da433c86b140d08b61168866a163175c2ec8060a15314f467f50a7a2b24b92852d2b106da0c82851c70713dd427e2b4855294172f440458a9a9413282c504508b854239a2841c2171c6941f605e92f8a0d72a842ae8a98a06f3bac81b50698f56123a829d17d182d414628e903ca0970d642205045810a020405c80c52a992b2e56591b2a08719842f84fe991620ed47f4503986624952804cd671726359c80442eb865e0baa81bc1d321752a262af855d15110ade9918bfc8093012415b478386521e0a804c2a314f540165a9862f169509fe8bb827f222d3fe61048e9128d91dfe16a81e719951c5e09c87170efd2f8e6078a4d034a2e1a565c35915963caa412c6c90ade2f8c1f988249ea7294c2b08c189dd33d4c50e832d1639197632e8ee89fd3199483290f7116247ec11487ab24113f8e890864f23d93f7e52a856118353f765268561181d3f5e5a28b7f27722be27d1ca510ace2f9a1a6c34d17d935e66bc8c229afb35f40104f8d97fa148c6074f5386620ca450649af8062042428b44c3898626ba7a8c04702413d2691c93d50aa527d60d489f49a1b13146864ee9981a196454e4ed78aba2cfa59dcb450aba2cea589cb150aba2c4a6fbc563166527d60d089f4997f37dca064a49820a060248fc91f1dae06a452449a7934e32fc53d4a6388c6298c9884cbf934e32fa76bc9ad123e2872562c33b067a2b12761c3ed2a113af67da8805032e0c8a4bdd1cd12f539b687a8d909a8f159c0458ed298bb351c09b813318b9351e63981351a8d39263e584f29bb32e441988a529b9327ac33689ec902f205c4be45fd9a0e17f2588cfd11fb5197632e865515412b2e26d85cc95772aec1a0833d16212aee55d833b159535e65a5822315552bde1e88af69ae335e49124d2f891e31c6920848c8da331c43688dd6847f39b470b823f1a5d341e195832f163933d64d68329133d17f6536832914f517ee2fe85fb1c9133a632b8655172d337e5c9832916a524064808b9d184932fe19889f8973b195432d8bec94d7525c13349df8b0a277a521d37106760cf455e4a03914a088c46f49db9dd22e724e6ce8d042a39324e1cdc91d59269e199832f1439247e0d181a11701240632b865517c1205e4ed81a5135920262f1800a8da3100c6ec462b8d56184c80a41a7834e2682312d39b2815179e7da90350645162e4ea89a68a572ad41998a528a032adc1998a5487bf05ac24643d98d621acc5fd438993ce300c2918c1486a327344f6434d875a30220a2c14503550786377837f02e106ae1a68e648327196432e8c24818f2adc6168b5318362c348c58c0880b742dc28c4013a366078402d8013018e43841a8801f280a4d5412f8388818f004ca0286cd00b6047415d9519032607bc83c83d90172031ca78830719ea06aa1ecc0130576016c0f09405032607bc1c2895d060e18920c9c05b0026044ca02819322e636220c9c0132a3250140c9802703e906ae48f891b0c56243a0c9c01305761b3402d81131fae5012009c05b0356078487087071eaa15d49aa819300260e268bd801f21c20a2445e82b301fe03c477086d10a023f7c1688fd6870b280c1c1c1e700c106ae0f0919f22e6016c0f081ab109600b4397802d1f72006c02d811d0a963f8c01686c91d8506ae0f0919f0bb50446195906d2721016e02d870703c20f7ca02951902220e240d586cd05763bfc0f783831ec214ac2f3953287070f6458741ab80b61c1c0f0811107060f7c36682bb280a06ac17e81cf070a54e49ce438587be501436681e10576016c0d5942905f906aea0286cd057654647b08b0f236a074c2f581f482230f7c36682bb280a016c38381e103560dcc0db811120862c3c77f81ef07b106ae1ef805b0e0e07841c283510356044636682bb2a3250145358d831ec2009417e91570baa341c088858b10c906ae29b8571161e06ac9a686f28a4b162c2e242c18582)) (q (ReplayFast.packedGroup 6 0x1b145d38305070a1b6c6eb8eb3237e0d541a991c50afe24922e1c3290b8519fe33f8ae1067a170a33fc3370cfe2c9c18286db8db614ec36d86c705860bec2818d131ec11b6e36386de8cff0cec2e14213842626ea2e1c01316c10da636186da8427084c00983690b860af479d91b32a5e07bc15893588b870da4570801316c22c9c1ab83290b860a64158909903de198c8f98bbc8b87004c5b0836915c20cf41098e7905422a140f7866323e63fe4535436980262d84109891b223e2a1415882a106d22c9c3d18baf0352373c9e1936286d30aec79d81eb03e6448489642db86ce22dc8994213860a170c37686d7235246cc5708bbd05a607f44d4801316c22b8419e89bb0426198c1b482db1c9a190471a436985320da464e82191bf50da61ab934b057a3af462e870e85b719fc7fe82db1b3a327216dc135026e0b6c7b583688cff099c7178c99051e04d433f8d5684272d8454282b1054226f41098c990f2a04d43be82da8b870c14570801316c21b144dd91b32a9613245d28baf0d6606a42ae898527f6170c0f78a851776446a4c2c01316c21754a348dc7150a47cc32592628f470c147aa46c186821b02320d34b21090f967b88b85054629d21d9cb6306762ca20f8c1f103d200c2178ccbd042e38e2176c30f25250b96172821f042a3282172ccb5042e38c2120c013061508fe11f821f042e38ba11fccb1042a3272005c00b042a086c11f80e705320f9401f91b30e7203e4172868f05a6342c70b82411bf6117c2178e1918ea29c48ac87c50bf253f2172ce1b00d6392a11fcf9300160f9411f821b042a09066a88dfa847f0b4c1f2423b9dd62462005c23f07ca002c11d80451e5603dc64482ed1c5e08441698e0a84773f64005823f07ca00fc6918e8519123a3417882ed1c5e1ce408480b901f23a2c63b8e8705ca24644e6400b807e285c7c991b307f610bc0058f4700d63a2c6918e851d0e38bc07484950bfe3c7c82e81a327461ea2005d1b300163f64705400b942e002c7ec8e8a80730844725400b885e0fec7c98a17007e3f646918e851d0e00e42f1845f071a002c1d985f90bfe1e8c717872b22b208ec861423f87ca08fc01f819d06163f641c386ed0dde0b4c39c942d01f209047058e8b1a4632247c9848f0bee3a1402f85e308be2f82120c3e5047e0b4c185801313f2047439c80f9033a3f641c386ed007e09b438386ef130a3e4c217848f00be275411d81d7048219041068d0a8483090470d8e191c2e37ec34785ff069a002a4ead4810436386a4c2c3e5047e0b4c185801313f204740ce8fd9070e00fc39c80bf0dda09b4a16870713aa33b41068241130a393481e820a93f306741f2823f06163f641c386ed007e0b4c136942d0e0e2c644ea8ced1912090402f89f899133a340998d6296330f9439c80f9033a08fc1858fd9070e1bb401f82d304da1c1c0098f93085e017c4fc823b03ae190410a89cd8422382a320cdfb1a220904717423b8476460c63a43e5807e349c06d8641142e3aac01f8d271f263a9c22f91b300820fec2178f2b1d5202fc07b8495071a39e43478a710f8a3edc3d183e5198e17e458c914f1c29190675681331ade3f847cf903301ee39e410a86411c7108fe11f88ffa61a46ca11fc2d3060a08fa404c21b1d1508fe70389cd1f264b4450b86d722e61b0c2fc803f033a547c8d980410e723f6421780bf19fa23fc30885dd11c2042ca77826518ea08fc1c3880891ff547c96885f9007e06740eb826518ea322411f880991fe178c10d8e84847f08ec11f8e731cde202468c4e079fb23f847038ed51aa338744ea813305da354276ac21b1d1a04cc6b183051f3d381e7ec830513aa084410d8e2e9ab7084471749cd939a15048d949cd860a3f6439c80bf041650b44e681331ab608546b14c898e0a0e1a63ace1b1c0e38646858e17047631d24eacc891c3925de4bb89d503462dea50dca1b03463b528d4c2d323e53b5676a8b7e9b8b374410a8dc4a34b008411951a195e6157457d5197888a431a8cacc392a3a30ca8c9c6b324d545c68588661241545964c68223133d45261f986c92a6d182e2c285690c15143e28781d288af115c99c8ce684c745241318f189e3f117c78f905c991304cc09b8d51285a3222643c6c50dbd2a66168924c88af124c22b882294e30ff4a9344a18e7e1e9c2508c87104d26ae4d58981054e0a844c549a393460a9c1518a7093472a641508b74932b265419e89a2a2c708a487b4c5d819a4f324d5c2a3054226aa4b4cc5d12d11c3e3878212a2b7456c658821d1c150bae15082eaa2b7086c10f8c88a037034c80d51578b3226ca7f5d3af019e3faa8a6c7031dfd3f9e00b8fe6a2830c841448d90a11b18ec31486351839333e70e821d199d422e8e292249ef302fc8464efd8cc23bf27aed4e7034606845ac4a9d9c3e3fca501c2c71eb923fe53a8f791539237e71e84a11c8922969d8808511fe237c4528a030676422a501ca0312c944be02681eb22164e4a896d10b236944ae8878ff304d144862ea86cb05761b6c85786ed26f223048d34f7185423dc288fc1ef215d0b1611582c4a23352444f651158ada11ac2ab51118afe09b2886d159273a0c82885c5d71f131b3441d8f8900613d963668f64a20b1b1c38186daa03f14dc9f34a79aa7e407a36ec6c70db9174e2b2856717fa) (q (ReplayFast.packedGroup 6 0xce47c087911dea4b9c41d4181820e14a42ad86c7256654ac182811902260604897906683030aec35b41078ab614a42f4915f1e961ba44d48ba705c2041c5e9886715821afc0c0855d054e2f645fc41818d7e3d2c37482a717b2302a083c2e10c5e439c083855d0dd2187431a8c010426273c0d489fd0afa4a82083c2e10c5e439c29485e90ab6457c4d48ba716760ce415c811302a61b8c37486bf182e174408387911fde187414c8c1323460a0402686c311c2473430641079dea3f1435286fd0dfe3f5c083867703010b8629485e90ab6457c4d48f4b103218bc17049bb959a157456749a982261b1ca9582bb060a079c4608385089e4c224c2c529066e0ce430c897690a72d947688b668bd317a44af8bc90cc626148d3862310a526164af8bc920aa156c8af898513521c449f48399249926a642f8528930b257c69c8bc892ef25dc6fb8b2c92ef1574595495f8c5e17a2308c341067a2c4a306c60d0c2212dc807486797f61574606485790ae0a2c5e74857850255248d1483b953e157454b47b994ce157453445298a5228dc3178e948a5314a451586610ab620ec3dc90ac907718e474a4529942220ec500833d0d7e1ba474a82a7255619b4294483b9076029c856483b9d2a20ec3178a369077156c515916110760ef633086c7234e17541de86ac90773a543118a388db31b0c36c4771943653ca2c5c9770b1511de326910285ff20ec17f43898af6263c23b8550837f1dc452881bf1806159435980ad171a0cc461582a7185219341c441bfa89a06fc7798856837f215c615886717ce257c60a84c50cae02b45c6877114a206947d18331037e2d3c634956b1ed21474583857d251215ac7ca495f90ae257c433c6b110ce307a4afcc2917ce215c61587711f4602b45c68a510662554c4d280ad171a30ac77a92e7160e307c3168aad177d216e32b8d0c90af1dc452888570aca300c7d183cd2899215e55880ad171a1dc452883310542215c5f3808b0cbe0ac442d87930fe6246e0578c3290b702b45c682a10ee2246c52848579562511c60f80ad171a0a843b88a51066230ac158865910ae078c5238c031cbe1e4c48d4857815a2e34150877114a20cc40df8b4f0f5630fc1698c3c8f57196487792f71e051dc6a2681bf169e1ae67a58020837f02b45c6895f067606fc0f186b914a21dc455881e5183e04748588c030d6630ac877856320862f9a3b8d44d0d723d2c52846b982a61ae47d188570f261dc45588c2b0f564d8460f477190ae1e4c3b886b917ce02b45c683290542197c045824b044630a242bc0ad171a0cec1948f8118551ae6a2686b90f562ac235cc1bf03c602b45c68329192607943c98c1f148e300c72f8653185106fe35c81bf14a251343d5c0ad171a0cec1948c2b1f021e4c4d28c031376397a0dfc1bf0d732ac40568b8d0542324c3c98771048e30a21f8c1ef1b7d0e26375879b1235028633287ab0142215a056c0ad0712198c42d438990b60fc45a78013015a3c344e9838906e20dec7328ecf0216059c7a84389815a07bc4f3801313a6300c379855b185647945288edb15722f9c60a8389098a19fc3f587cb24c217da1f8cc2b015a513443386630d7229444d4832d130a2c1c1f889bb8c9a30a2433c6b3134a300a35cc0ad037f3d2ca2640ad985606fc60a89bb17ce2ac44338a5101161ae400989e70546068c4df8c1f078e27548ca900b015a1cdc61849d5849e078c6bd49bf8d6226fa4ddc85b0d720f361e68661022e363a35cc86714a206fc60a856115620ccc4c28b0712be300c35986bf185619643c694950e2a20e435c8be710b630a41f8889d169e0cdc732814f0e5d216e615862f183d1ae61518659098a54fc34844d39052068c42d43f18d7e0d04a9f9168837f004ca238c1f0c4e300c558886714a21c1c77e8be70116197c2b286b3066606fc09e9180837f004ca238c1f0c4e300c4338a5115621c1c2698efd17ce197c15e85650a7a0ccc4af8e6503560c9c1a583ab137617140df86b907e23aea4ddc3370c4e300c3598985160e1afc98944d38026219c29e93c90b0a134c8668ec32145219e558895f1376219c1958b4f028b004c29e90a9288612ac0a24867956226ec4338be7130a047460185630d66197c58386bf13aa29e4a2149d59376273629e8012937730545588985160e30a40108b4f2316047460149a98ac22ae460a4985aa7e50141818985185224945a789a91562088c33e8e6a935307bca264985924a0aec181940503a21b3480149258d9a244c16183490606456417c491b874e279a175c33b05d5219e0de8707231a004a0a2c013028a136c43348b7857a364236fc2bd22811b6e1c7845b088e4c7404741258ada049489f467f834615842d244cd8d1213322e1c6cd1c4915fe1fa928286a72bc442542d98426017c5e2421385b228a40098b610992084c5d742d9823a004c5b084c9175e0b6451482138cfe084c5db86b1072640e216cc6c5174a004c5b082d90af6084c48d83530b860cbc5938a85057a04640528ba720f2432c18283a9a37e0e121a9c4c9175e26ec0098b610352157433f8213176e1ac41c98f3685b3004c1098bb71736196c4dd867f0d622d841a982d914510d4e2648baf13762d840d48b9b0abe084c5db865b09ba19fc358891b24c63cdc54285c3164e0af408e83a907aa) (ReplayFast.packedGroup 6 0xe0d88e411c8a01140018e3d01de343c0498dc301ea03ec64d8e2d0066024471f822f0536350a048c0f5193603ec71680910362390424b804501ae02cc26587c323c21ca44088239047a0a02059c1b11c82030422a845f0165024e03c80590362390424b804501ae03040498a4f0f82132c22a845908be02cc71f4093812206c47208497008a09dc64d80f71c5a09d41388e391c5614443e287c31f6e1ca404993f51c7d024e0d88e4101ae02fc14880dd1bf2074487a883504720c7c2f480928523115422f955f072e38ea13bc17b0362390424b82770fc2160a13bc063033a01140d88e41017a02e47db8721271e54c40a481090d9a187c1c580eb923242ba048ce47012238b407d8dc300b201140d88e4101d619cc40e87c50cf60114087cfb707d103ae6e18e4700f206c472080450d123c72048c07900b206c47208497008a035c05e829904ee1a340758f1d0f861f046e187290f62061c41b80f523c2061471c8d97193608bc6ac80331c7e043c048845f025e38ec17a81d3117503be078838881674abc71d40039c8a000c0778e3f073602cc68780ed01e238b413b82711c8e38acaaf809d05224782059ce450362390424b80b30e561cc439087c90a2238b407d80f70a52326a059ce45000603bc71f839b017202cc64d80f71c5a09dc1388e471c56557c22a80dd0ada37e4a2a81d1165d02ce0778e3f0c0e38b407d80b28c0f0e6c13b8e472abe115414d8810816702cc0d88e41092e14a438e86038fba160a2f4c1551b2d14a66e1803300c6011429440ef8362390424b804501de1f143e187210f661ca42f48e2d01e203ec07b8d0f1b86326c0198529a71e53ac29445e98362390413b82711c8e38ac2f48d0f08b203746fc81d119ce38ec028821f1936030405c8395085200c41fc8f3f0c064db22f4c299071303b49ac40ef808a06c472080d70996116468780f1205a38b2001c1b11c82391424b83891a1e03b407880ef1c5a144464d8dc30362390402280d7000604dc294d5310a0e390a001c0550f8a1f043908a4f0006019a288c045036240b4720438983623904722849701ae01e41c48d5900ae061498a4389818202fc05c83891b8603d48208338845f326c01980551c5a01e40d88e41092e011406b80bf08b2350c2658239047a1f048f08e2b106e061c1178d97063e38e21c4ce4502f601e40d88e41092e035c98a819d008a06c405c8055193603dc1c4842f085201a4a298ef707da14440e98f8928590e2648385070b8901160d88e41008a10747214353861238fa022c3fb0362390406080b906a610842098c9b1c7603dc07680f5008a0e5427f8e2d1a1e370c1fc85071c8a16640bd8d5900ae14a413a827704e238e47238e2b0c06181c18d88af071114a60d88e41092e01e406b9314871309d47c78e3886a70fec0d88e411bce38f41fe93a91c750ce69ab8e2c8613055412342e19fea037411c823d1bf20a061488e2a848f153c6cb42278a0654c2109c4ff1c890246048808f047a054c89c8e2a836303e464d80ff0303087c71641499f3e54c2083c7c10ec6038c2cd81b1054e36c2056c107042602b48734107844e041c0c0822302920a847ba418184260602113c2130a52041c11c80211675084e2948107047200840a480ad04262c4c99f822684270524083855b0dd2084c152833906ca1e4c3c291f713fe4e52109c149057214a40838239004202b417086110c1905261098529020e08e40108149048e0cec0568357056220641528aef044619b47348f071d1d091e10980ad1375084e18481070a52084c11c80211676156c8af805f050218bc33b83bd0c46091a184c3530bd2156c8af82130302188c1848633077a18bc1c44633814e43aa2f4c107054214a41098239004202b415882230c661c2480b86a50bd24402352c62f0d4918ce36382bb060a3c1473343538ab6457c10980ad0a52439c02f862f15162f4c182835285c302b45b942478a52041c11c802105c1084e1098107015a214c15086e9048e078ca958ae5130a0d943c987850c65091e08380ad10a60a8411c852900422f344bb82470ee61e5c7f746b79c160b4c73c4633815a214c08382390a5200845e68c5312ed02b602f80ac8c1b088c18845e98c66219a056d1f1277e44040098623015a489c31785e8862319b437286e906224f2c3c58699108222721c4cc0b0aba2fe2184cc110aba2ffa170cb370aba2d02113c529020e08e40108b390aba2d0a0c0cc050aba305a0a4cabd0aba2afa083c55b22be14a4113810729160b840c080a50cca3d2c8f2830306121aac3538a5f03a6400c8d182ab03c20e240a4804d17ae492a184c2e12372156c294810703020b84113915f2916215c7a583091e0221948d191cd26a65132113c3090dd21adc31991a10d7e43ac30682810682089c09e8fd50f16210444e91008c1b14a40a582278ab6457c29482e10302041c51681b90c1a13b415585572346089c371c44f00c113b647a84ed131d1ade29481811e960c24352c05f0bd119de76b8b348c1b156c2a9418183020c26083919f0612041a170c1071512156c10987051efe257c5e4421380be4efa083c10705c2084a2f4cbfd0aba303a170c52900be4efc3328a0e85032cf42ae8b468427041c0c0c05f153615745514107820e4ecc0c08a4520d61ba429480210f72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x370c0b593591f823132004c0851c76089c00480c301a2070464d8e11009e13e40828395084e3f6c79f83f90baa18c2082cd0f001a370c00481891b2e063c71e81c10976379c1138d59021e38fc0428e3b1936384427c8105031a38e411280c30322034402b80df0466054c0d9813f00ba38aa119cfd1229507060428e3b0283000ca7b410f88b2409a004c2271ab208940428e3b1a1e00346e182770012390c7088c9b00da0fec214810f1c720a241b9835c821f38f48b9819100ae037c03c81830282391425c8e471c02043ca7641419c7a037c2ca8141276e38fc22c948482831be47234009810a38ec11282271ab2015c68780df001a370c001804f211e38e400481c1275e03340a9816d0b5e16fc6cb86f31c8a041424b8141027e38fc7158397050a09543bc8232801300346e180851c76089425d908f09f2013c00485b70b5e43846e58121210217b412f8ca6801308940068dc306fe089c6ac8003010a38ec7c98c9b211e38e40c180571a1e037c0e1815302c6249c6cb81050012391424b813f1c560a1412a91a48013037c03c800309fe38f424a813f1c560a1400488f51c8e38fc1418fbd1eb109de0068dc3211e0bda113c00d1b86062c7cf80851c7608940068dc322e6089c138c3992725089e027908f05fd089600180851c7653dc9ac41dd8a420d420c3c07319350216687845f074612ec0068dc3032e07740c3908f0109061e0068dc30322326c02a845f01be01e48478e39044a08e486187310e521f2441185911fd6061c39b81731f5209ec1288c4c830f0aac0068dc306fe08e486187271c7206cc432818704f6095449341879c72037c03c8003030e39142588862844b00346e1908f1c72064464d805501be01e4001822502a641dc393879d044d08960068dc3211e38e40c88c9b00aa117c06f8079000608943e187c10f66089e159826f050a0a2c3d881871c56391c0bf8e450c7e0a6a112c8230b223e72042ce390106021404392b71b2e38ac243830f119d07760cb83388363117c39587c5102203748178239047a37e41408e46832f010406441918932125c72384b91c890036001800d02931ce464d40c980063caa054c00300e500360ce8063026e54c472185070152018c0ce81371c86089c72295311c7a237c0c880c9001a3d8427c8e3b233a00dc0cb8e391b2e01ec0bd80e100aa399416a81491f82402c8938d0f047209ec0aa901282930e3403d817b01c2015471682751f5500360cb80cf018639140bd810901c2054c16a85090476018c8ce8e3b1c72365c46f8e3d00aa14240d88d0f001a077ca7740c98322018c0ce81371c86089c46f80a91c8a05eca98810901c201540a486cd26e607746878081008e22640408e3d05aa074c7b7906704ba23047158e2d1c764674064955683bb04249b986cd1b2e3914070803302aa0b548b981d3123223041cf8e3b0db638fa0c8c063033a04dc721822711be02a4722817b2a62042407080550006020c0c88fb527120894687807903ba054c0d18151227234ec71593150b0609f43f18e470f8e416c2598e411bce38fc22c84ca844b020c8dd81671a7646e472841dd9f6a042403180330d9a020c71e82d503a601346c488c120ce38ec8ce823909ea41ea054c2bb015103267db907a815302a46878063033a54c40708149206a3ed40678d9702aa365c71c82d1057a37e406494c71c5506c671c803300f20154001907b0f523edc3948fbb011a09d411c82b31c5902a635586a900c6067409b8e43044e39140bd95310212038402a8003008e06c40cb81911b2e141c0ee80a905a2360c63d8539245a176a0eec8df1c7a01ec71c80cf008e02040a9800d03ba00c41c5822507c63edc7dd82751c5a094c118422587f6379c8ce847b286d003671e807b1c5609ec09f94d90e76003c0068fb70eda08941f182391bce012c8ce422f80aa05ec2cc849700fa09c405b8f1d0ed2317a0d8c2bb0291060622f931f20ed041e0828d5881db38447da82c32189035e27f81811c7902ce2cd8137204653aa001c003045e343a022c13700aa05e45308106800702e40608003017e01146e185e11c5a02cc9ab4093892638fa022c0b3193600cc0498e43000601140d88e410b3653ac09b871f0e461c9439487690f923b346cb80d708b20a4206bc0450362390406b808f0996124c1a940b38126390c00180450362390406b80ed01ea343c6e1859b016638ec22f8277061238fc249901919cd09de0768d0f036239040598e3b08be09dc71e80931c8603d46e1859b0006011406b90770e5a1cc43b487c9099602d414681330a1a3562059c2771c7a03dc71680450362390421480b284ef03b468780931c86000c0d88e4105ea38ec13b845508b2508c71f42778362390424a80f51b86024c7218003008a29043e287c31f6e1ecc3948277000e0f8a13bc0ed1a1e03d413b8dc285eb03d46e180ed1a1e06c4720845f29be2902049c1b11c82035c0498e3d045e343c17a80f71c5a0e6c71d845f0d1e0e221cdcf9305e90e2653887c51f6e510217ac0b90182000c05f80931c7a0bd46e185e106710bd664d81b10302390214dcd970523153c71f427781ae023c63e8352845f03b407883388303140c077c0051ab102ce34782d8812713fc001409189321332001c1b11c82391400185991b8603d464d80fb0301) (ReplayFast.packedGroup 6 0x3902054ce43001a147c11386cf1c8602ec71d80090006120c3828f231c8210440548c9b21a61c7439187a70e7e1f64a2085351c7a166c2868dc31ab2063c680817f038d089e367800309061bb43778705030e391472180bb1c76002400180370832043c6e182270b2a3904638955d008e05ac41542278012390c05d8e3b083226ca087c5971f4253aa05dc2331f2602ec00484dd0986390205dc10f1c7a002464d80bb1c8211ec2358d0f1c7e103c06640bb8466043c71e8009081202ec6e180d722ae391205dc009021e38f4879874501ca102424a8227009e003405d81210f5e05ac392938f1a1d08ce0878e3d0012000c721825f19361034138845504661d140768e41092a09d40728dc301763edc3d787c50e4a132c9c785951a1e39140b5818f0026071a05dc455021e38f4027800d0012000c9fa83e31c7e001c8a380671a1e1c7c05d87291b2e023c680815304ef3ca46ac4275892a103452087c51f6e1c841f1800729d503b6004847b08d6343c0768e3e84e3043c71e840d001a002400193e9072e38fc07693f51a1e1eb483990d902ce1da46e181531b2e41640ba8e45051a137c720425f809e000c03742379f5e4fd2113c10f001a04241138e430a321b1428f42338e46002420690f3271e390423d8d0e844f00347f3854b00061b14039936d0bd631320e4cbbb0cfa391a087c04f001a3ffc1ca83d708aa043c6cb81c9038200ac081810d02123564a9c822582fa0e54004846307f2418c71f80d3092234043a087510f66050c225830d046e466a0e0d175009e07047ff41c9801a013c1ca83d71ffe15ec8b0800d009e3ffc1ca884a821f003408741c1872a210c1dd82d4821f013c7ff808302160e54425804f024102ee0b1801323090036004800d1c8202ec72181c1044e26cc0e48e3d04660e540068e41021e326c05d8e43038208946ac82270012000c2cd85951b86391425a818f27363cfc12f8d971a021d14391938f1a1e05ac0e1425f809e020c0b1810b0e7a34f2119c0bb222d089e0018411083e38ec03ac0751935089605d8e43001a390420e80bb1c86003472081c1039238f42868e450b2a08920e4c0bb1c8600347208405092a0f840e08009000645dc0e48d590a2a163c2c680d504de52246e1806d1936039439989090306365c71c81631a7a0d2c8c241c98176445c02791771c8600347208003044e166c2ca8dc31c8a063c82b858d039209c406a834f05fd089e05d8e43001a390420281c1044b00244d941c18176003488b83c7021e4b5c643944c821f02ec0a09116817714e40068e410176115408740bb801a390427c8e3b02a213ac0048003136601cc64d803721a61c7438f873f0f4202ec1d88e3d001e13fc2838e450b023f246ac415180060ff420a8e3d0eaa326a087c4f91c76000c22f8d0f023a3942006c003001a054408784df2621043e08781511c7e0fec71d838f09d60024752816f1a1e00ec22d83b10f3e1e943d3872527ea4e3c71e8173885a326a0a8c00d027f000c093410f801a000c0878127894e138a087c10f0866326c1fd800d00063ddc71e84f91c8613ac71f81271c8a12ac27141278722002429980ed1b8641cc687410f801a1372082c0ed193502166808d96801b02140068f4d0f0103b620680cda0564e3a042c45509d6002450b84f9193638ec01b8085019a38f48ce80bb0f4a1c94071d38f00ce343c0718f911c59033621584a92449021671d8a171936000c0428dc2801b11542758003001a370c0668e430f023c4c1e0846b193638fc0768c911c7903b60048003081a0e442998f231c8903362758003142e13e464d8e3b010b038404280cd19224672066c0e1006e0024033871d0e3e1cfc3d080bb076238f40078507024e3562042c03700120fec21580671c7a1c7c3d080ba801b41fc2bb800d08d63c942a8400d8dda489425383df1e8100260068dc3001239040878c9b010a384482b86cd01da03342899224819b000c0068dc3021e326c0428e110316042482b93c9019a058c2e1815081db00346e1810f1936021470890570212062c0048e410006041426a80ed027e020c0b18d3b02a104fe9e4810481db0024720800d1b8603b4082c00d1b86043c64d80851c22415c9cb800d1b86043c64d8085000638440c581c302c605b40e49057001239041a788c50aad03b62d9810f19360214708810903164e24076909e810b0214687810f1936036402a8079001239040068dc3000616f409f81c3209205cc0c68e39020a0fec21584311c7a237c71d838d07c63edc7dd827504f638b4a728c4c820b00346e180091c8216f4082813f801a370c0048e410b7a0214687810f193600cc06c800302a604fc27284dd0952129c25684551c7a38fc723808f07221cac7db8954827f002472084311c7610ac71e838d07f600346e185bd021e326c10f8e2d027e05fe0b18d96827f45cc71e80851a1e043c64d80d900f20024720800d1b863fac84781b31c7222d40bf8e471c020a0c677410f801a030e1ac8dc2810b00346e1816b001239040068dc3000600fc64d8085038616f4708907309ae030a042c03f193601540048e4101e638ec0068dc302e606240c7818d1b2e391471c807b1f2241cc716845508de038c13a8e3f071e127439a84468013002401f8084820b004c0e240c38026335a042c009001a)) (q (ReplayFast.packedGroup 6 0xfec0048a170856326c71e80cd27ea343c3d69359189a1d140228fc0800f356471f80051c76000403783fb0012001c2168e3d27ea1ea43d687290e8a34046cb80b302a6058c0b38dc31a1e00ec06d83ea8167002403783fb000210b471e93f50f5a1d146808d97001a3152003cd591c7e01bc1fd800d0012326c00380a90e3a1cfc6808c551b2d02a664d8009271e4d646268fc11a1d001e0028e3b006e01bc1fd800902a61f7c687816b02ce370c6cb819f29d50016000806f07f600242188433084a326c71e80051ab2001c71f80cd27ea343c3d680f30e8a01160b38084800f326c71e8e4301da04fa002c001000600142358126800b01bc00084251c7a10cc64d83fb001238fc002804502ce001a022c00901e6001e0668d0e800b0034084804f0242000c037800122e600146e18d9702ea109471e8e3f093610cc64d80e10862390c1fd800902a6001c72284ab033203541378732800f08dc82c4005821202cc82b4001801a39040028e43015238ec02780d71c8a00042cd8dc3000e0424794905702c605b4857850f1176155a003d1731ab20014721800700de3904000859b2096370a003c06f1c8202a471d8001000a390c2cd8dc3008a12540c88e3d08524d62000c0a91c7639040378009000e05446ac8001092a124c71e8e3f0852021c0c8935882a3042482b886101671b3415d823b215d000600380d71c8a02a471d8e4100de0fec00180451c7a00040c1817d1c72365c0b190c5230a15342a78f3b06ee38fc4fb902708b2343a022c0d71c8a063c0548e3b009e3904037800900060e5421484b5193645cc07280d504de24246cb810b02c643148c2822d006100060028e431c8201bc1fd80090002003c38e80451e2e326a022c359000f02a471d80051c86390403783fb0012000c6e180e9000e10a48198e3d1ab21254a44817704de003c3b187c11c4240b41b08e231c59003e3d3873f07c6003c7e440079c82370c06b8e45015238ec02780051c8601bc1fd8c9b02a2001c0598d0e800f03a4004800301024a5c728845508e638fc03f849309961f143e187210f6653ac6b580071bf211247e08257233638b414b80451c71054664d8e411b86035c72280051c8601bc1fd800902a605fc68781671b2e05d414681511f5a35620bfc0e900124e3c38f87230e521da47ac8ecd053505460a98c9b01ae39140028e431c8200240b38d9702ea0a343b4850d21e638f206bc0051c86390403780030316054c06b8d592066326c0bf81511b8505fe0c5857d02c605b42a941518b2a0fec00490590ece1dac3eb87c90a6a18e440e40d79c82125c0028e430b2a01bc0bf8c9b02a2035a0bfc005024615f40548e3b02fe01ba0c5ce41092e001472185950afa02a471d804f00de00347948d5902a2035c64d817f8852145206bc3fb0012035a0a8c1850c05035e07284970b2a1f043ea84cf0c7214d2059c00d001231542f48972815300147218e4100de0fec0048003016639142ca84970152370c06b8d592066326c8698fcd0e4a054c3e480ef1045035e0bd84970b2a160c07480090fc61e3c3e3876b0996035ca6540a9800605fc0598e45000a390c72080a91ab216541d1806f07f600340048d010e8e1f6c29a8ef7139502a6001818b206602a2059c0b31b860d6400180b31b86063c72080a9993602a40e140b387460014037800301663564819850d087502ce05980e3832e326a059c1771c820014721859b01d201bc1fd8009000600dc86980b30e461c941b087690f92532c0a980ef1046134424c82a71c8e40c471640d782a603ba00ec3e1193600247db8721271e019c687800726b2313440a8e0105163372002ce41000600740a480051c76370c074806f07f6002486987250f92038c07780d71c8a166419a40ef8006115422f8e511a1d038e00480051c76434c39187691b8603a40a990a11a1e059c6cb8175035e166406b8e44800b370c074806f001210d42138c9b1c7a038c0a980051ab2140c722817b0b3206bc3b490f2800b01bc2138e3d086a001464d40e380de109c71e84351936013c6e1800d0242042407740bba6b23374626401d9c8201bc1fd800d0012000c05d8e3b009e10d42138c9b1c7a038c82481211e5239140818d59003a209a071d1731c82326c072800902a605ac6878033271e1c7c394808f1eb2115471f8397109646f205dc0bb06b2326a05dc0090006434c38e873f0152070c0c58189010a3562054c00902a605ac0a8406f8012000c05d8e3b015201cc64d806f1b86038c72090d30e3a1e9c39f94411c7a141c6ac8d0102ff365c0b1950481c705fc0378dc3017638ec0018073193600dc6488e3d01c61c743d3907b1e4a237a071c00901c505fe001807302fd01be001807302fe00240378013034e25c2037c003015201cc64d80bb1c7600240a981c71c8201bc0a8d0a11a1d01be0a881530006011c0b38d9700f605d416c806f01d200240018c9b00aa00dc86981ad0e3a1c8c1b08769035e12fc3d8826f053e0ad471641c78152000c50b8c9b01c2071c113871d0f3a3c8c26e84e508c239142548e3f1c7a11548444227817638ec0548a17193600dc004817f00cd071e05d8e3b0152285c64d803702a6002468781c7011e1cac390817f271d071e001845508b64bec7bc88c51c7d05fe05480bb1c76000c0a8919d1922) (ReplayFast.packedGroup 6 0x760008003000a39442b992970cca1ce464d80091f82095c024847d1c5a38ac4168e450b7e51947208dc3084208ba007c00300021ce464d85911c7a003c01e8e411bce1254072800d1c7613e40228455099600743e240498b4e16b423e4045801a38ec072800500021644004800321b24fa46878397271e38fc392845929d100f601e8e3b000a13e402780010b5616d4a2a8120807b00042de8dc30b56000c39c8c9b01c2237c71e8009080600dc033871d0f4e41ea007ce3d0006000439c8c9b0012003c72085bd086216ac6e18e3b11be038486a85f90cfa3802007c0010a8600147e883fb00061ce464d8591092a03940068e3b009e00743e284cb099e40b422a86891c5a0f74723828b1e1a0aca006c0050002164400480ef21a6401c4114005800216440048153000a343c023816b02ce370c6cb8175001a38ec0078e4101d206bc3b3872121a6032464d400f801a38ec0028d0f02d6370c0b38d9702ea00040a985910012000c0078c9b006e03840d787670e42019c1fd8419233a390c25484e108fe20b2007c0051a1e011c0019093000a343c0238001000638f485c800d1c760e3450b8e4300b20014687816b1b86059c6cb817500f6011c0a98001000602ac0078f5704ba44f478c8df91c56391401e81cd27f21ea43859033020d003e2c880091c5a039c0d787671f6e4fe4722826328a500360028d0f02d6370c0b38d9702ea011c0a980010006003423d8085001e3c4c64d400f9c7a164400480e1035e1d9c3b48721001e37e46b58219081a38b47218f571059003e025847b0a62095c1318e2d1c56237c05b400d800a343c0b58dc302ce365c0ba807b02a600042c880091c8203a40d787670ed61c843e4800d1c7a016424a8fa7001e326c6f38d6b0076133c14e8df9009238b2007ce41001a38f424a80051a1e05ac6e180010b2200240a980e900063e4c7218405001d0036001800d138e326a006c0051a1e05ac6e181671b2e05d400085910012054c72080e9035e1dac3e487670e42018c0068d6b1bf200ec0249358807711542398093099500362108e40800b00040a98591000a38ec0068c9b0076370c0228d97010601bc720808f07f6379c20f83951c86212ca52408f81b200249c7817f0e4639143b4881a80df01146cb803b1b86003464d80051c7600040378e4309f210c4416847907aa17b4626406f810603640a985910012000c03780851c7a10349c7871f0e461ca43b481af20b205e47228e390956241425e8e2b19b638b2042c425225101be01980d908aa11e40478f190e5a39143b49058808b00ec04480010aea48da01dc00102c64f22006c0c30076390400080051c7600340018f931c86054c2c88009138e38f42028495001f003c8198d58801f05dca65800f0ec500ee0028f131c75003606f8f131c81001600280d901b6030c64d400582a600042c88003000a390c01d8d59001a285c3aa80731c8238f41fd8495030100360a985910012326c8508e410b7a370c00694ca80770014721800102a6164400480030a0639148198c9b214239042de8dc302f606bc006c7670e424002002c005000f4f240004005800a35640a9800302c6370c0038e3d07fe003422d8e3f2066326c7e6854f1c89003601d8009000602cc8198c9a800f058c6e180051ab200ec0a980010b2200240038455011e1cb43b481af02f603b2003c1631b86020c01d8153000216440048003000e023c393872d0f3a1da40d780b502f605e47228e39096a153c48282971c7e466ca70400788be116c720800d1c7d0016000851d117a00ec0a98009000e1eb4396800520ee023c71e8e4108aa116c71f800d1b2e05f43a9400d8952054c001854f02c639146e18fcd02e61382003c1530002164400487450ed23404a658d9702c6370a002c38d07fe00ec2c8800927ee4fe41f383e327ea390472285f9016a128c71f85b31c8e370c3b28239212e38b411e8e551c550006004800300de0fec00080051c76001c0068153008a11542378d0f007602cc64d842d206638f46ac8085011e1cac3938743094234041238e44810b01bc000800907f600340a9804508aa001c2378d0f000a38ec01d80b3193610b471e8a171c86000c8198d590162036c8e48dc30f5a058c3a2808481674e3c06c909c808b000409f8006801b001c0008003001a11bc728400d800605240378d0f0002001c253800d008a042c6cb8017005601bc1fd8009271e1c7c39480d9000a38ec01d8001000e129c00184e3016611542368e2d1fea023c11e823902aa38ac0fa8dc31f7e4832059c10b1b2e01bc1fd8009271e1c7c39480d9000a38ec01d8001000e129c00184e308aa3fd4047823902aa402c0e18dc2801b018c00680b2808b0fec6878009271e1c7c39480031bf2138c22a8ff501ba08e473e8e2d201619e2003c00d0006001c0849033008a02ce0598120808b001471d8003000e40cc64d80371c7e01bc1fd800902a60114687938f01b2116c84e4045800e01147218503000205bc0b38554808b0114687800d000e035c00180072066001428e806f087e01146878c9b1c76054c0b58dc31f9a03b62868e4481af011c7944045800600340039033000a01bc64d8e3b1c7e0e3c1fd80090fbe036422d815323fa178c7af8df8800f356471f80451c86001c02080b3809a3132022c00100de))) (q (q (ReplayFast.packedGroup 6 0x2402180450be617dc96891d70bb22e7c641939d2a0e00ca022c043007e003c87d805f001210cc1e5843529ee03dc07a90bb19b2011437686f125be17348048e811c12399c0ec8d20808b17c48f987b522160822021c00f0e7203dca29400f801e010c79580b9008a03e402a843907da0eea02ac05500863cac05f806b151e0304340842f00d60b4c700405580d62a3c0048048808b003c0218f2b01720ee41dd400f801e10a41e1843300d62a3c00480450093017c0df404580863cac34380c11e8e00fc016806b08a6395c02f953f006e00f474e8459042a345201ece630bfe3b8a01bc62317d9003e03582d31eca2a3c02180091e563d1c81d80bd017e00b4012802b2286210c1188687001e017c019d53f20123a0a007c3810216338a004c5410d8a0024ab680090d8a150428c8541190e3cd4376800f0066010c79580bd060a04ba019c5f70be20f2ca7b80b91131003e004854109921b1479a86ed001e10fc1e583c3088212ac27180b90e2222640e985f0801f00242a0843f07723cd43768c87245214542f8830522ba0eea004c0091e6a1bb42a08c87001e3cc416985f0801f150479a86ed190e2da400786ab059a17c2007cf350a821b1464386ad021217648ae871105a64b52004c541190e0b4c004400d9486148c3ab40099e6a1bbc37686c5186e13242fb90fb0796002462a942480133cd437687052966002442e85eb1531002608e8f350e0a52cc27f8429072a0f740308c870a160b4ca6881df04e60bba003c05f2a7d001651f86391479000e02f89da80030004002800f1c76000c6ac8109000e39040778b0f1b0a326c01e8f511a1d001e0038e3d0952000c6ac8109001e00140008009001a3cfc5878d8522e600ca006c00f001a001400083191fa100ce48c8c4c8013001c71e80031ab214340008569001a001c71e842d09ae30bc2a84003800a0024001810b1b2e00cc0cb819f015100ce0078e3b001a105c7214003801e38ec0068e43000600cc1fd8419030d00ce01b8d97008a038c6e1800f1c760034721800500021644004800300661c8c3b48ecd1a1e020402392971ca2048406584070efd011601b8d970012000c68087450e4605240078e3b000a0004004800321a64e3c7208d0f0b824a5c77f8e50806f003c0068005006e431488b803a806f0114722800d1c86001c71e800f1c76000400480031b8617140248c9b006e017c08740498082424a022c00f001a00140008d3d063200ee090804d1e7500ce01b94ea800f0004003800f161d001e00280071a1e011c13b800d02460f840198000800f00341f08001000e00ce2c28514800f00ec00080331c82135c007800d1c8638ec1ff8005001236140038c9b1c7e036424d90d50bf2072201dc03b1c7e000c0028e511a1e003c71d800d1c860ffc00480cd029100ee00180051ca2343c0198e4107c200042c88009000e356401d88df0b66370c1238fad1d99001e0068e43001e38ec1ff80050012361464d938f0e3a1e9c9fc8e450a9e001a01dc00d1c86003c71d83ff00021644004907b0f5a1f6402f853480670034721800f1c760ffc00280010b22125407780df29be132a007c00d1c860014004800f1c7a00cc72080f31a1e00ec71f8141020900ee0198d551c8100ce007800d097600042c2801d9d761712007c00f003a326a007c00f001a001400080331c8210947aa81c100764f9c2ed403b884a12a400184e0806700ec6878033001a390c00085910012107c9c787250f9200f422c8e3f010e12bc02294c500921a24723404989761644001902d1c5a0a2c06a8b6b1ff9011624b85851c8900f6004800d1c86107c9c787250f921c8c3b4871f0e52036400085910996125c24c84931c8a391c71f854f010e0b846cb8e2d1d9a06446e1403b801a390c002800901e6390400e8c9b01ca107c01d87c50e4235ac6fc8fc126b1007602780031361003e00280010b22002400181030212042c6ac8d9700ae01ec0be800f1a1e39440798e41003a3f243a387c900ea00ee00280f31c82000c728800d1c8600042c880e5083e00ea00ec4731c7e124c1fd84291936039401d87c10f6209bc05d400f821235640858d970012003c1fd84291936067c9c7400f821235640858d9702fa040c0068e43000216440048fc90e861d143b387231d9a370c0368c9b08464e3a006c0050002003c00e8045001a38ec02784f9072a07047ff93e9021a15cc330953929450036000800d1c8216ac7228045007a000c39c8c9b0026012472384a5083600042d58e450b7a370c0bd8045007a000c39c8c9b003a343c01980d900f2015400480671306268438e82a10f6238b413782b28093425c9ac400d801e000c39c8c9b001a125c1094045807a000c002873919360074687803301b2003c00483fb0856109c0338e411c761c9439080ef0f9206c40488e2d212a391a01ec01d1a1e003c00187391936002411c803d1c8201141fd84271fea117c71d4045807a390400780030002001439c8c9b09fe14dc7228497001a38ec0278fff03de420201ec0030002003c254842b2a0620b200ec0030002001494b8e510cca00744168e40803b000429b8001000600147288573252e1ce464d801d1c76003424b8e450b5a3c9a00ec01d000600147288455008e003c1ca8427038200ac0818109021635646cb849f0449) (ReplayFast.packedGroup 6 0x148c5d141c7807e417c13641c3821253349b641c19c1e084471941b183ae09920d7c2d905464bca0d6c1ef05a9069e8cc946a82cb1dc41518164833331fc6fa8d4c82cb05940cc419f833e084410d8dc0833f36e410a8db6833325bc4c081a5130d05964fa8ee713e102ee05d8165125d065e3589024832306444cd862f133906464ce81910c7600240784191933a18e44cf418f9f0e09320c4c1e704d903c64dc8189130603c40c78993002601544d0418f85b2188c31789b71cb6015a0c5c1ef2a55062616c81810c4626da0c3d469030718bc02b418182fa05fea34805682fb18bc16c40b58ca602d20bdc52d0a4e01620bcce5b225d05de15d83211cca3cec8ac814f02eb013446540c98e06032205dc1890175015635f805481274f0404941738ac6437208dc56702350436197810c82df1754a33415582fa50fa0a8c70712410316062822c829301045654141a7c241a209fc2bb1c05049e1948a1e8237197c234410f85c6429a086c65921f9041e9078f8c82070b4431540f58baa198c82a80b7216a4a0c161857e81c70aec17c82fb039e038c50a40f38dde552a077c7fd25d1018e363952b0232419a02bc0f300ae2b6c19e8063175203bc76f8f6d144620fc08e87f1174248044da40ef81de015c16c8adb054e4c84511833124d22ed2031c0571d922ee456d833d05b203d45118103174254ec2b293eb0c96018c674410381de0b6448782bd0c461aec5d940f580ae03bc1b08ba680af041c3d1810701de0b0c1b082d9175203d4182834300ae3cec53f82a703ce040c511833123aa1e4c3ad91cf027a0c8c70f8337176a30fcaa841038d8e0b0c4878061237e4c02077c10d020e0434081810d16420cec1b082d906860c1415380ef038a37546e78ffd1fe50436590832906760b6456d85db0d7e0ae449d810d021e2ea408e80ad2a761c3437594791e6e45a47e1877d0f160aa414f81a90ce20b7c2449430821f13242ed410d95b624ec511810d09922ea2086c329067640e40d28a1f2a7503be16c893701de041e0538bb881df1e8c16c811d015a03ba081c0a70205041631182d8820713245dc40f585862ea448780ad0ac2157c5118b9702964c0c9e7949f0236113c19381df108903ce0098b5a81e319b416c40efaa7602e2076c693255503a61dc91a681cf067469b40e59726295460d8fdf231e0cc41b587930f2a397c3f9874918121ac461289d313da4a3c5e240df8b7a422a04ed0db013a113469d40d7937a0cbc74d8792807b037c01e80d705a646cc64082bd04820b9c190863d19b1038615382d881bf035c12082d3236600f415e90a71901035e00982bd01ae54bc8d980de81af46cc01e935901c23cec06b81d1009a0af4832910d0d9625746658d830baa176a070cf3b01ae0744832806101c23cec0e891b3007a4d64071c2bd12ba4432070d1b300260af4a9780df807a4d6206bcf3b009a46cc01e82bd00260c9c08580d701be54bc9ac40df9e7600f48328d891d6900f600982b1007a035e2e48f3a807b004c80d9065057a3ff412080df056203c401e916b0bb500f600982b104aa094415e803d0646042c2ed8d75134a0fc201ec0132036419415e8ffd0482037c05f82b10d06094412a80d7297a0b9c2ed80a7134a47cc1f88af1037e54fc9b383f919c2108401e40df9a7614ba06bd01b1ffa03fc85586792501033606b80cd23e22c52040cff90101033606680d701d229a407182a106c229cc07280e1157e039c06f40e981be198c0f78f4b20aa43ec43540e793820164359927a81cb037c056811d20fe2822070c0e1014e2d1a071c659168903865b480df968a18ec58f40dd8a764bb206dc6c705765482066c0cd167d035e02f8b46819b18bc5a240c98e0a32fa061c33b172502ee0b28d6c81730a9ca5d40b7a74e17c205ac22305d502ce2eb85f481632714a19897c81573abc65e40a994da0cec53d40a18e5e0f6a049c8470641024611480a0811f14ec643408784460c448a9408584520d2c192408389763be2040c1fd000101d63a6821d013501be8f486de80c715cc89d405997ea0164549862f17de198c0f791f300c5019e12886de80b3016402f8bf680b32fd402c8b6f2332018e3118bf080b32fd402c8aeb267e2fca02cc0591666018c5fa80ad00af0c1402b405980b2018e0538bf680b32fd41528361047202b418282b1187e319a02bc2a5065e0d8411c8f3b0562078c61f87aa80ab0cbc150833d255501160228a8f001e45cc8974045808a175400781cf27262f92022c00f1d22453c062912e801f45cc00786c9259e4b4497185d5151e0a541dc8033915e470a007c00f0012001a007c00f006619f401b40338066003c15890211e3653ec6364037806e087c10d8c94806f32ec10e8e1280670024007866320aa519c2ea8d9511a9003e8b9800f007e00cca7b80f721760ee487d80c108a610d41e383cb085210cc02f80090b964b3c01b9009280a53dc07b80bd017e3cb4a1691dd0be21bb41c3835f0de2155c021c14b18a900dea9f81bf1a4a3a8c74f8459006d00ce019800f001217cc2fb92d123ae1aac35385d70bb21bc4a5b80430616010439c8061184e04ac05f8c55288a4a2c83783008087003c2fb86f1296e475c37685f30e72176435580bf017a01a407b80f504620e1ca0290b118aa338a019c00f00be)) (q (ReplayFast.packedGroup 6 0x1f483a84b308c2367c7e786831b360a2c12e868f1b31094603d807900fa23a4066889b1a821e1c3b9810d1285074e1828cf8828f09440a38077029610dc03d807d00f233dc11586e30ade052ca0786c5282d051e1298251028e01dc51684371d82113c1c1414780ee215c08986652962051c8958257089e0e143698a5f03a62e5212bc07f00f234c469f86f90dea095c336825d84de23da12bc07b00fa235c9be88f284a704742b7825100f601e403e825304c6095c67b93d119f609bc12f827c84af0474129826304a201fc03c807d028e095c68d910f1a62097412f826f86762362131c0ad00f601f449180cd00b2250c32b83291a821acc836425391ee09dc474416f82de0562128c167014a15bc138827b04a623dc495825105b213041318337067a0cec46191cb11b109460b382710ade09ec12988f700f601f412888d91a821e243f8811d04de154a128c167014a15bc04c809f00ee217c10182510aad098e2b7827b013201ec03f807d1b5e367c6d6828f04c6344c258819b1121094e2b780a500f601f413a827704a60a046cf8dad051e3d22140c07b00fe01f426288cd1a821e1c3fe91231251094e0528253098a09f619d88cc84a701ec03f807d1b5e367c129938b1b4a1a2c6da427b88c2155a13bc25f11cd09d62b7940f24ea2e9a138c56f02ce029403f807d11d2250c138940f127e19b489192750ffa22e441e923284e323a403d807f00fa03346a087870ffa448c49f426f926a15f4900886c84d7047402c4257a48a153c0a5826b243a095a135c25d0982098e2af807b00fe01e403e825f11ee258446c86511a8211943de878884bf01ec03f807900fa44243db8fc50476235c6a088f284bb01ec03f807d11ce24ac4949123100e1e2c0a58d411199095e4858903122e08ec16c4251a48a11841cb9214849b224c35f937c8493232497088a8845f08bca94824d0de2192c4b18249111e08bc03f807900fa09444a78b4d114625ac199912305464cea128c62f12d5093655c822e84930924117857500fe01e408e904d127224b44b182570ac619443db8467075a2d344a7424984a20cdc11781bd00fe01e403e88a312c6194c12b876f101625ac151866d240a09241268bc70d221ad40f1894f02b212ec410425780fe01f43f38255a24625aa128c22f21c20c0c46389630d7e01fc03e896b240a0d0430c88dc849b194c03c807d03ca44dc22e8248845f47c41174247a2da448a11ec5610abe21fa11dc07f00f201f48848d1d224508be117888f046f01fc03e811d127202b44b586b312c608b489187fd0f1a18bc4a78f4b1146008419588dc845f251c11788a312d608dc317894e846f25aca34862302b108ce8918962845f08bc32c896a845f0ccc2b0807b00f208bc49c86b3230108be009856100f601e42b58871034605743b086eb0d6252dc4a74025804a00b43bf8ca68077029c0df952b009a1b1c1829087057608bc0f3910d05fa042401891bf2602029c0df822f00661b1c15d952b03ce0c1488682fd021200ea117c22f014e06fca95804d0d8e419a117c0a7037e54ac182908702f1063e15e952e827f04545f4401da18e16146aa92450039045629c811503ce09fa08ad173045e0edc665811d20fe0454728803315ce047411783c9076e0f1c29c818f11624d2c424944c822b009c09f8033023a08bc1e483b70a7241fc0c78efb116208ac0a6826506da045209fc539023e04fc16a420380620b24a384115a69636744eb403380660aec1018115045e1b340e98539206e40f40959173118108be29c9116840f017c1034033822a501429c82bb0ad613f4a2f822f208a00ca117c0dd0406513208ac20301ba176a019d1b517ae04540194203857646d433181ef04d6352a019c22f02561b34019903d058e080c1699532840708bc09586cd006640f40078a0280671b34095822f18c615f4085851d086a14f42a08033280a071411982031cca0cdc17394bf0e36081e48f8816840708bc29c86cd0256318c29e803304661504a02800f208e02b421a84270a3a15f4163802b074608dc1808203040e25ec11d823d048e1b9c3258251053209347d24251a09e2a9a126ceb70112093427987d30f961e6c3b087eb06d605842cf8a12849b1b9c0568059139225140538b76848f1abc05682471b66464402c423d93d208f4123c0a71dd108f605691791b662e0211dc22f0a7214f4015812b0d9a0b1c6318431086a00cc11982370602042c0079047040650140e2858d0ada155c448847308e2040475b82b08407080c5014237a80a066c1738ff3190108cea02812b058e00b400b8911223a3cec9ea4033845e14e429e80ad0a821474366812b18c6042c163802d002e00941d181e305a624447b2911d008a453c01985cf04664f541938221014e3f8c15b84f31b661f3c6ec87f90ffa17949828642846708bc29c82c705a604ac00b810b223a01143668c630336419c4ab82330cca2df424084730aad08ce3328a9d06ea3d9a117c02d045e045c7ed4231858e18247b2422f802e04ac163802d0d9a08bc4888f652a7253e2117c2c7045e4b146c9422f860a042c9e4900c845b3f8c7a5929c844f089c30e862313c1089e4ee862f13c900de6368e99006d08960eb8e9904cd084e05f8ffa83b314b4263867e839b3ed428c41c9a6f604ba0bdc17b1756) (q (ReplayFast.packedGroup 6 0x20c43a855b0145032e04c822f10f6020c43a809d11021acc051c2351119027604c888d01320274441822f10f6020c43a82a1065e01e403e810d0ee61e5c964884e813b08bc04c887b010621d4150814700f201f438185710a8a3df443b833d21f2035a041c09d12c2020c04e822f014601ec03e88d91a8223da051c09d00fe01f43c387fd226e19240ac946912990276041809900fe01f404e80a31112091c0b740a380f601fc03e8561014643a43ae87590ffa3f148918d4111ad028e117814700fe01f446488f3065a04a4892834104c6062c475409d810601fc03e80a32246201c3b0878b019605bc0d2809c82df0264117807b00fa21e46a0887a8197032c0a3822f11ce453447440cb80fe01f489188070f16051c03d8d41019a453446640a3845e020c0a3809900f601f444488d711e624fc6a087870f161eec420935f02b24cdc48b80a3229a24a2051c07f00f2159c88340838472051c04c80830146032c0b78175111224a449f83310ace195c2b4913b113e1e8c3588233117d05d60a3809900fe01f489188070ffa1d8441e92e702ea069444187030ad23dfc3178884834b01ec03c83310ace057a0bac14712461e8c459416f847a05d4326823b02de21fa0bac889125243a486f90be8197028c0418961019624ac0a38175013201fc03e888d12860cc42b38569224a3dfc4a641758e06250a065c099047a032c446816f80fe01f419890e90eba1d843fe826e8197194449540a3810608bc47988e711ee02761178099028e08ec29f88e8810708bc041809791ee051c117863b11c6002431788ea8107051c2b68665227601fc03e8097013a020c34986990d7a1afc0ac81750196028c92380ad117e3c2446140cb812e027404186bf0d7a05640ba86b50d321a4c0a3856d0cca44ec03b807f00fa05bc0ec80ad1e1207c204ec147045e01dc03d80790056005c01682cb029e229c9dd8805013a074a041c0970afa051c2b68f270cca44ec117807700fe01f404180ad014605bc11b82031162153c18f9459293e39dc0ec8256814714ec0654083813201fc03e80a3111a250c4b08ee502de0cc40d28761224a1fd44a680830b41028e03f807d01461ffc89140a3911224fc19881a504a5025e0a3856d0132199489d92490aa2154c227814d02de028c1268097111224fc19881a50ac2094e87487590ec21d7c77a87f50f321becaa385a0849b15b40a38665227649242a8844f02de01dc03e86930d321ad435e86bf02b205d40ec80ad03e219b423b41f1828e026403b8889127e22fc87483bd0ec247e44a540a38ada02640a38665227649242a8844f02de01dc03f80a30d6a1af435f86f702b205d40ec80ad0252222449f81a51ef643a20ecc2370592316a0bac147013201dc198887702ea54aa0b7c09900ee01fc03e888d1286258477283310ac21d7489287fd129a19240f8816e814715b42a9814d0aa2051c04c86652276025c444893f0662158487487610fea028c48b81d910d1028e08a89330d661bac32a80091295025e227856d0cca01dc03f807d0c9a448c902866d1f320cdc40688b1014609341e28097091e136425d8229249e1a42126c1470132199489d80a3045e01e4126804f091d093625d8d711bc21a441b18d08846f028c332856d2a8a01341e7887d1a5d051e04c888f028e15842b28567128e24e479e892c828f051c4b14233854e49ea0a3c22f11fa25ac04c888f066201fc03e864d028e44c44094147845e23f44b5807f00fa026444783310c9a01ec03c86950c8e45fc403409981321dbc3f3814700fe01f4119896a8133051c04c88a3045e23f403c807d049902660a3807b00f201f4129814b12c6026467b843712d64e2c3368d028133051c129822f12c609543fe883d046e23f403b80991a2615f42c385891f8e03544638229250109560a3807f00fa0952129c14711ba094c3c387fd1e96253c89b896284a708bc47e807b00fa350211bc147046d094615d814b0232044c101926f260108d6197807900fa08d2126c10d12d5051e11784c9028d08d632c9306828f051c010824d060a08d403d807f00f234ac0b38da6849b08d40a3807f00f201f41ab824d04a22254454833d1ce234c446c82a51d120a147fb4251828e08d4126835700f601fc03c833b1b56059c698424d80f6225c46488ad06560d047ea878b10823db4124c57d26c908d60a3807b046a15f41288249112e2324456832b1faa3fb4a53424984a208d42be814700f601e403e824d049235049be87870d7e1dcc08688c2849b01ec03e824d1129094612882350a9e1b1c03b807b00f2044c18282bb2a5633e48df83bb1edd094611a854f04a508d603e825104ba08d403c81671a3d09460a3807b00fa094444d8897112a35043c2879329ea2142128c25f00fe01e403e825111922364086876f1dea1f9c95188d684a3051c128825f00f601f419583150f0a1e4c3c387fd0ee61e2c13a827104ed09ee3c98c9284ef01e403e8961021a23ca13ac07f00fa164c1b388f7224623ca138c07f00fa194c137c6470d2a1baa12fc25d046a059c137825f04c509be19e87e484c722b419d88a884bf01e403e83051a2d09760a386c512b5095e3378158846b051c12991a5046a034c017914a84a7094c03e807b1b4241d40a384610562367c6cc868d11420a8447b425380f6) (ReplayFast.packedGroup 6 0x2dc43178b7480c7051c652403b83d20b12015d2270049004603b8010804b009401182d90c5e015c0f781eb03e60aec015830502ee4d9a015c02500460b64317805722e605e2013c0f1038a3d74a5f402580460094a959366804b0094a95863c804b46cca9590af0046004c01e82b119020b9c8ad80a70765008e0118025236600ac01d80eb004d00ee2ea93d304f237b4713402b8056009e0128023002600ec44585a9004e037c368402780c601c401385c700e301c4857804d004a008c01d888b05761b34039808f09ba0e841d49308811f1b34833407382f20e8426e407180c60094011803b1116004c0388073223e28d40b28e7a80e7004c038863512e901c6038802780760094011888b1fa6009a038d1050bb5009e01191051c4e009a031c025004600ec2d4888b017e034c0318213105a540c2708025004600ec2d4888b0b760aec77e8b1b0dba176a031c0d3017e0094011803b1116139406980bf004a008c01d85a9111620b4a8184e1004a008c01d85a9111616ec80b80630bb500ee03890ae804b009472d85db060a023c06d4025a11a4ea4012802700460c14882834702123ee2012c03b0d96009418285db009f17546d4403b804a00ae1828026804b0aec009802b0d96499417d835b05aa1b2c15d8ddf004a05e47f3402585763344012402b8576447415d82d50576203c36682fc804f029c7b140238056009c01d83950026013c011835b00e5008e01d839500260aec3668023004e00ac09583f90c120c02027c0230d9a0aec009804f0257034c6a783f72981013e1ca937907f2175408b8fe680574e4c01d8027025600ac1ca83f90baa0aec30493a90d9a004c7ed85d500664c9c66593b1190100ae1ca804f1e71009e01d93a9072a1b3415d80130032009c01593930bba076c44c81d507f241e406980c100660abc64040a180be01fa011c3950576062c011819502164a2a011c1a5096e41941ca82bb0046298c0158019014106961ca8f9707f1028605092c683170e5401e906505760c140c583850efe2c420cad06500e7013c018403b80760e749c9403b80e60aec01d80c107f254e4075c3050bb500ee075801306b6065469d83f70c5200ea0cac07301d60c1415d80131a9e23c41fc40eb8d9a0aec0758507060206541fc80d329f103ae07591b3176103ae0398305057603ac85941958576141c52c860528f905de94185d503e903ae96285da80e701cc36690b302ee004c1ad823101d501ce36688ab00e603041fc817700e2543a0bbc2bb0c120be20bace91044905be1b486ed23e5057661f8dcf0fe607140acc11d0159051e10f9082821b150418540d780d60992065c4ab032902c64e6944281330ac461c408394aa19b4529407f93da020c4e889eb0162026403f8cf5135a0a9c9348033132d020e4f5807f135a02640c886b3010627b432680b8810702c42b2897d1e96020a058c099032201fc4d6833b131a324c3c987851f3227ac8b282010d42516c4f640978d663cca03fc08313da055c4f6807f138a02c44c6865f0026026404b90bd13a227ac6e480ca812f004c058898d13da0a8c04c807f138a197c43981e303d628c44e886b30ac6025c4f540b1a8d206fc31189ec80ff27b4009807f02b2278a04ec3491abd02664f680d7057a372404c89ad013a0c2c4cb81ad00aa263204ec2bd13da188c96281be81330264181911f218102660098dc913d6051c08689ed132e1afc31181bf28d226341518099101a20e4348889d25ba12ec88c83370afa189c87b8ee113a208844be80b124ae1acc1998ed2813327b40098623037e51a44c682a3132e37240a389c5021a057441e87150d22446431389d10d66158c3f9833312fa027404c415d9f321afc4f5810d13da227496e83370afa43dc1109123088a1864988897d18ae27420a3c9ed028e004c0acd22702af188c0df4147935a055c0a3832f1319055e0a38021135a051c4c6866113da25f40ab89d127ce14e401e4157854e1acc2b287ab0c46078c8f981be828f07bc87d803c821b27b432689ea81af18bc4f140cb8ac61acc0c8898d22ca0a8c19580a39da6464c3228715259902764c6803d03c6079400789e28133271408e89d10ac61acc4f589ed131a0a8c32f8873028a025e4c6819122ca0cac781408393c601fe31789ec80fb0664099813718c901ee329931880f319343f9407780be01dc117809680ef028c041809d066201ec03c8851034201dc44992530f261d6c0ab40778106028c0a3830500ee3d5444d40778106028c15d8147060a1b1c428809d03420cc404c822f00ee01ec03f807900fa164487481c50eb21d7c6ed8d051f8a1e648df8d4106ce225419b8177008e0bfa051c09d066201ec03c807d0542028c065824b0dca05743af87991fe1028e051809d03422154150807900fa21b419e865901ad032e3b987971fe1028e04e83310106051c04c822f00ee01ec03c807d0d8e028c152810d05621dcc3cb8365066e0c1415d8da305f60be40bb90cc8147028c0f1952b028d028e04e8331028e026403c807d054209143ba875f0f463b9204ec22f013221ec041887500f201f4150809d10ee0cf406586e501ad0276051822f013221ec04188750542027444086b3028e01fc03c807d060a223415882351a4239fc73380ad08ea44ea051c22f013221ec04e88810d66))))) (q (q (q (ReplayFast.packedGroup 6 0x1d6c62c8bfd023e04fc55582a1034a00942e9907f24da2f820d2d31b061635fc45b86df2122373a0cac091149a0cc48ea8c2482b3056419e8b01066e303c3668091149a3f8c87b8e65004a077c09e8d350d5e14e413f415981223f741b08be3181e293419883670f261d6c7f1903903b61abc2be93f300fe04f4949412786c22c5c5a58127155605640d98c0e82b30d840ac412786c22c5c5a58091149a06cc6078be329c61e4c0ca8c59024e2ff20cac36116962c5c0d9870928722402048c1d9170e06940ec89510122065458b8b4b170e06ce0d981c2832b09445d3409181222f840ec8b8715562a440ca832f05422d2c30c8337023a0d945fe879b012d02460ec8b8712a207ac61282a703e2024401041f1970e2d2c58b81b31fdd024605281130cca2e9c89a9189004a351404841eb83b206945c341d98026076408e81eb181e062c4f141eb837a14f430541d983b2004c42f8951023207a6a268edd11b507664a88077814a52c4332801303b201dc1bd818900c1076600980770709074e09e822103c2468a0cacb8715560c3458b8195023a1abc8778c24832b2f842b18194834b07640e9811d034a1abc056822d1e6d076e1b38f37278a1e420d2c1a5181d07664f1811d17fa0ca45a58c0f26421ba40e981a92402041c3f588870f961a6c27741d3866e0d8458b833d1bde2c020c5caab0316074c52692bb17fa068c1998591020e157435781c90dd615f43b0925d227d074e0108b4b25762ff42ae86af15560c34195878d10261ff477a92bb184a308c6bc866d224624c4222824883172a445f08bfd0aba1abc555818b149a022c19984d2831730940e986af15224c845a58bfd0aba2aac2be85910ade154c09e811116021b34195870d0f9a204c7e28be1020e131430b8b8709de1a8c0c5831283a72aac3578bfd0aba16440838a91039229345f0802116960cac4188c2483930ccc94d41818b22041c2b68665184a02b43578bfd12a229340d186f30e12308c0e48b4b002612141e283b52a4a3fa4018837714320cfc0c041c98cda501c1968f4f1072204c3758a6f0d3e1bf43f3876105da516a0e1cfef054e30920d9cc2518461e4477a87931f32465c95141af8342278a093c12700662c020d2c1a913c5065608e8bfc82b32e1c19d832f0472164415089bd0f261e140ca819329521fcc0ac8a4c832b2e1c18686971af23bb20c5c3371abd061e9408344830b198c16181e904564ad448981fe830706a403f41818ada49240a79459222a0bca0bfcb0b06822d420bec6b112b105ee3668d81022a419a0bcc1a91b8105d65b4802482e718d401341658c5a009a0aec3030089043e35f8341294e4e4437e8a4905bd038e181892506921b2c071402383de42c40898663057a3cec01194691e1608ac95a810f02e9008e013801300464cf20adc1b32461050e1d68ae902e5004635886eb0ec21c343e6877d0e92068c291815b28365054a86813b027229bc0b08185075e0e9435184e910221cac393874300221d3c41781f902860d0416e412b802600946b0412583c6003a082c63b004d03c63278bca814f50140f791f1014e3f8a075cbdd004903863108637037d037e9928c0681b719d43378c20816f0ca4a5a4099877223ea03bc56f0cca029422783b50919015e03f8027004a46cc0328ad706ae32f2013c0db0992009400980eb00ae239401380df0baa02dc749953880af026403b8a210662015c16c82a724d22eb203bc2d9004e026402b80e100ee056419e9279030e29f2070c6b304d5026602b833d00ee009c07881a901c20264082811d015a3cdca34953a820b026402b80f103520cf401380e106ce1e4477a879305b24b9c5138561032e05fa04cc05706c203c40d4833d01c20d9c3c88ef500ee0b649738105038a0b640d48361144e2a0c2b0956b054a0262082c05701e206a419e80e106ce1e4477a89fd05b24b9c2be8021164a29943c140e186c203841b7802103f503860c0802680af0b64013818706c20ac416c8a5b054a0cbc56c807701e206a4985879302ba009c09580df250a46a402b40779782009ca3489f2804f009c02b8393020a2b745d5802700ae004c5ae8077067a1ac481c811d144901de056810515ba004c5ae833d004e015c3588bab072640e403b8a2506522e9c591407781c23c42013c0db020a245436281250dde009c29d92a728be0efc0e1889900ed009e0828add01b61c145ae833d05b2037c0568ba30d6643bc540817503de036c3828f4b2366009a092c01301b6552c0828b5d05b203c40828ba30d6602b456e833d01b61b1435f8bab01be06a40bd88870afa47940928a2510b62e620a3c2a527c504ae056811d12a5037e16c81830256037c0098025057a54bc37886ed01b63dfc5af8adf150601543349211177504ae06f8013004a0af4a9786f10dda036c31780571efe188c0958b5d15ba4cfc540412b8dda1b6436185d514b2474a06fc0df0cc603aa06fc0df01d705f402b40df802607ec33082b1035e037c012801309ba0b64325899906ae310474580eb1e222d542628b5881d705644a040df8992036e02f802500262d8c16c80db065e0ca45438b29057a4cf40f7818281b7009457182d900262d8c15392691785034e11083d080ef1ab4a9b81c90c4901ce2fd860080e301c45ab863b16e901c602f8b770012) (ReplayFast.packedGroup 6 0x1b840508147198a076475c84a9072a418479f946103be216408483ee828f3c4c8b986e1014215c40a381b7198212a41ca90611e7e077c42c850d1aaa15420efd4610b6617045648f97135d076e3658820804f108401341d9881e009a0e5c41d004d06de205802680cb019401341af8c52009a0c2c413004d05fe200802682af106c01341478846009a0a1c65b028504fe1949098807700ec0c24023a0ca008a051c5630145021e0a3833b0d261a74043407f83f607d40f9807f027a34d2070cc590f26069205dc0eb263501fe8e5833700fd007605d813f1e7a007405d813f0a6e297200ec0bb027e007405d907f004e012409f901f0c3600ba05dc157005e038412280bb244e04120abc62f01c305442b281f0817704fc33080e10786135c05d40e181c2009a09fc17f001e19b411a80ad20fe004c012813f04a23bc40ab81ae82ff07c42b081b282af15840ab413f8026081a087c4c1004d01fe0fd81f5207207ca007c00f00fe04fa007c10f03d605fc0ff81b70396003a087c11d021d05fe087907f001f06dc00781df03b20a94012803d056209040bf952c8397043c00781df17ba00bc15088ec821f043c11b827d021f003c0ef81db021e07ac62c879304ae076406f91d4834b0e9c050410f83b61acc00781df04fe06dc14181cb050a069413d855d05420ae400781df067a0cbc0a983650f261e543c887850efa3bd4087428584fe0082141c27f036e076c359800f03be0a0c13d81a51bde0cdc93c427b801e077c19787f304f50a0e13f81b7001e077c0568021034a0cec0ec800f03be0cbc15283650f223bd48ff80490503292c012427f9e9604fa13ec1d9046651a413cc623009109de79b80df8342028202fc05f01bd020602f8080805f017c017418380be060a0bfc05f02fd015e02f80568107017c041422d80be08b2061c05f0185039602f80e48153017c054427580be282a138c05f1c1909be02f88a484d7017c6b3426380be4012130c05f1dd1097e02f89a684bb017c1a6425980be2e7212bc05f1bb1095602f8cde84a7017c992425180be4a1a063c05f018d093e02f92ba849b017c280424b80be17f2124c05f1a0d091e02f9008848b017c92b423d80be2b5a11dc05f0b6108de02f929c846b017c93f423380be3f8a118c05f12d908be02f8966844b017c58e421380be2e4a100c05f17a107fe02f8bea83f7017c5b641f980be2fb20fac05f17b507ce02f8a3283e3017c52a41eb80be294a0efc05f1721076e02f8c0683b3017c61641cb80be2c2a0e4c05f15e5070e02f8a9a837f017c55b41bd80be29ea0dbc05f156906ce02f8c1a835f017c57d41a580be2d420cac05f1661064e02f8a6c831b017c5a9418b80be2b1a0c0c05f167905ee02f8b0c82c3017c50e415980be28320abc05f1409054602f8c08824f017c9f241238afa3c3a007c05f0246003c03fd46900be01fa088c05f075a00bc0f78d64801f017c55a8013001e294c09f8bdd180e1acc0888beb185a0494127400f827e003c088c05f0026489c03fc1571859003e02f801300fe04fc5ee8c070d66044460c8ab5024e2d4419594c912ca2fac42f8c2d1062188c2be81bf001e3624412414980be18bc0174111827e004c854805f253a047460386b300262ad40938b5109ae136c5f590c90ac604f4088815d161504fe02f8122824f017c09f802f0c3a06fc0938c19028b292c009413f80be0af4009812718322ad45ee8053180e30b494e8beb0d660a8c09f8a530a56093c6a3862303c608840df832725c6315209fc05f024e30644b28144824f02bc02f8013185a055c02f807f253a0af42c8802114a63d4c55a86c907e62b9c60394c90bce1acc81481c882472f7c017410785861ab207ec0fd155e0a9c53b40fd85420a8c5c540e7861639e2071c84300624d640858fe1100902ee0e585690b0a4f2429e85c5222602ea00ecb0f0a6e0072065c13d0ab103167ec803f04d902c61da8cad261102bea02951901c502460c685a32221007e38385750026007c29e8148803f02bc50380b10336004c0de8091003e3f2c8bd80cb00be01fc06285ab07560a4c38740cb815e0b4c00f40c5a152004a057c2ab055a45ec0de857521c609840b889cd19fe032ca2140918a922122017c091149a049c5c38013005e2d2c4a880af16021b3415d8303280a54640bd906700fe31545fe86af1ec223bc05393c90aca3c3ca038c0f020e2132057d44b005e2d2c15c83410d7e02445268127170e004c36483f3149601fc6078fdd034602bc2be925b0a361474091871705bd02be35f8713110e048c828408185ae0202017c02f015d020604081be805f02440178c0f00fe03147f18181022a00f2057c091007a30945558193149a0ccc03f802f181e3f740d1818b20fe02bc5f0808b098a48840b08f4101fa1d8461a86ea818b00bc048807f1fc6049c5c3801317c2308c6078a4d03463094262866d022a041ca5c87ed0fde1d2438a813b043e1a42017c127170e254407387070ad2004c40f811f0a8649440178c85036e0542017c02f017e0312073c127170e004c0488a4d17fa15943578fe3024e2e1c09f8aab06661bac3b093c90a7a04f4073860a827f049c5c38707209a2ae409f93c90b0a27bc7da8ec2827f244c12c9404824f024452681af024e05647f183610122293419881950f26)) (q (ReplayFast.packedGroup 6 0x50142f3800f0142004c00a801d1c9e088401d8023007a1fb440090e521fe1114041805f0346148c2d284bb00da011c039406d8cca15b42454047875a01d201ec02f014200743e6803d0a4613cc1d183ad145e19942b68140807b003c2e88151039218747cd81230091008e0188221002a3f4400780a1003a096c0238c551cca0cdc19f856d1ca2030422985590afa00f43e6802300be4aa2011c52309de13cc34d8022807b003c3f6880121fe020c02f85231f0500ee018802f002600ec82680dc807718bc0d94031806200ec0a44031807608cc007802f0d62005400e81f104260cc43c688130ffa3bd401e80f1009200540f886b100620a040d9403d807608cc00a801d005e1ac410981f1066205ec19e827680770af40d6830b20ca07bc0078663002a061ca3480a10442012433e800700760cdc01e92770cd500f60f882130662068416d403b83de198c0c38229057a06b4062806d002a3f44012803b1cca042c62a8711008e3b3c85582991e42406c01e8de9040e049c2298c3b1bd637cc63f807f01ca37c4262845680db07bc05d406985823af201ec0a10032005400182bd20ca00f429e806900da021433181ef01ea03140c380070cfa08a41d5852501aa02448e58c55012a161472940918126024403e4085807a14f4001801900d2005415e95250109024e1748f60810b1b3429e85851496041c9d285de80db1b349dd8c4b025a0d54a85951a80d3419415e80a1002a0c2c75e82d503da3f4462a8779121a4f347f088588033008400180190092188c027c01d02a206fc12686b3006701240078237000e455497b83d08053006400e825f048e0ac402482bd001e08dc003867d188600a200cc2bd2a720074001802f0d5e093c00c825f0c5e00ca00cd06500321b2415e88db029e454200cc2bd00062c6c00983f30d92027400c8047251642940e68fb50a361634027806d06424704049947700d246c4080406d99b2183a027cfcf1eb500ce0df92f5042500c615e903909ce34d2014c78d01de204a001c029000600bc027817280070f3408e8029014201b402782d100060efc27c82d3006200cc05981cb2a7209c2019d1731b19000e014804f00662c3c26e8003002603aa036ca470052034408e804f006601b426e800301d501b606880290a6e0214027803d00d903ae18581c5040e3772068c04f002501b601480a1009e00cc1858357047a35bc4e18ead00da04cc6ea40b39ae63afc09a8133198601b46ee40858066013c014824105aa0214019915d0c250216019808509fa3ed428193f2810b00cc37884fb09ee02140689015016617648ae8cca81a3021408484fb0de200cc02685ef22ba2262042c029009e13dc69484fb0de217d427b85790ae20b4c00991b3038a0212027c539006645240148bdd289900a601486c50a762124019811f2a6e013c06881150562419c9fd80eb08523202068c04f0a7600cc362953701d60e540689060809f013c075c0f3254d013e29d80330d8a54dc08b811f09f6457c1f74029809e2704362853b0066047c08b953720e21ab415f81030052471a068c0d11f3e4f72027c6c50a76013c797403381d61b34019811f0332419ca02802f00661b3408f8117033206d44659448836b41941ad826e8333419ca95418980b213140a84171840207e435980b882b70af400a82b1267a063c73680bf0616417c9ac4113854a1e6c3bb893d1005021642c80a08043008400ac14b0029008e21e825c802b008c00f80150aea0af4732811902260c9c10182290aae154c228819b036a4d742dc40238296008c33280a5279e1c240f0901102b5008e2b7814b004602140dc8188804715bc0a587090de63994011802f04b215bc0a583370332096c18d8171279a155c0078445178e012436591bf1a59066619b800f0ade052c19386a90d560b0c2ab8553088a49140cc8833178e0a4c30a8048831306242a9415b8af602940ad814b145a02140dc84ed01aa11347a14199864e0c940cd831c8313163c2c6889083071994507818d0186095411881831f8a06240f380a50cca06620c4cec104e64f1c51641838f2202943328213046206347f793990532060c0dd81890366066603082d31476015a0b2c3070bb645cca8c811303d1051ea2686631571046e317815081bb15a42c2853d0aa2234c2a9408b827a1552039c66d03f1012e4ba81650ee100c601883c9036d00c602583c700260094018830b01b9012e017862f0bb6045483f81f9086600bc25d83a3009606fc0f28073023a07c2039c11b01161efc3bb8cb90532087c4c8903f189100c60ff85db00e610c41e483b7084a45cc3649409021223840188f852595037629b814680e701cc80e83c7289901ce0cc81df03fe01cc0d78173183901ce0ef81ff01ba0b5c0cc8f15086641fc218907d1d2e2124868835d03d630745c2833d041601ca0f5c84905ae41f474b835d05ae42ac105861d047e0cf45c540dd83be07cc06e81eb03ff0f1c7b941f38332037458241998c5e07cc0cc8105078e07fc97681ea83ff4bb457e41f38a8e04120ccc10503be10cc21883c70c5e212416b907f20fa3a5c1ae81f280fb01f40cc8d8b026233aa0f9c1f505ae42ac105833d047d077e0ef83c703e651320fac623170507ce3818f3483d7188c30e8afe83bf132480e41b787a6176a0a3cf1322e6) (ReplayFast.packedGroup 6 0x1e002823102a2001c00881f1049a0cb40c680190036077400a81e303da07bc017944d057a08c446d800f029e026c73281f906e250e200dc011000a001c126802b003900660028007002209340f8832d031a011c0bd86bf057a004c37481511e7602040f680a11ec2315473283370032433c0d940198a46068c0918886802300140038013046200840c6832b037e00441c28f0d02ca05ec04083f50ff500460028007002600840c6832b037e08c4008802d003602640f44011800a001c0098021031a0cac0df801f060605ec2b781dd04620544374807700223dfc017802304ba18747da80490d920fcc28d857d294e392441c4011800a001c010818d060605ec1a0832b037e08c403b86ed06e20dec008803f013e3d2c01783dd04ba332474282d30432385a008c33f06fa0dec169803c800f08c40188019002a001c11c8033015a05440d98029004207c422a822f03de00440174031806602b400381510d660014014818d006207c437587f30f161fac2b6804f027a3f540bd951918a9013e0d985530afa02840ee8f828063063401980ad000e0544359800500521bac3c58031014a52c4027817b28ba074c7ea404f8462004c18180b1070900c60198031000a031ca029519011d00c67a58033015a054435980290f1a1ff400380050026489c0184033800e0014009805314965132015d469028d00760a2944c800f07e40078151000e00bc3fb81e30052158c12e8005002650146d980dd03b9001e0a886b3005207e42b18005000e00ac0df801d00260494781402b8052054435981f90ac61bac38c8231000a51a40f78049280a05ec00a86c10319001e14c800f0052054435981f90ac61bac3c580050026001c0df802b03e200840c6949d02ba05ea015c1510d6607e42b180070056003a00ec00f0442088c0c682bd06420cdc00e4031837e003c02480330061001e00780290cc651a40f78049000e034c133402b82a600a40a886b303f2158c3c687fd037e00ac024804f006301ec111818c8057054c00280131dde175409086c926d900760028013001e05440fc85630d6600a43f98839003a51a42ea81bf195605440fc85630d66001401491690d321a7435f910322a605ec1108913031900760248007226500160148057003a00140a8821303e21acc015803100be0632015c02900ae00140a881f1042609ac0704005805600140fd82790c5e0414913802e805700140158073001e1acc3368057003a098403c8839246601540ca818b00fe009202ac057003a00a4375878b00f220e419d812922d21c04222869d0afa4a4409e81710ada1552015c005001e01c4100825300ea00c40e1811b00aa00bc0e4802b04f10016007806d00e2094c03a803103860a9402b800508aa09d400e80290562046c02a802f0392246c8b38085031101d60388057000a0cc400e8029030208ec15380ed017101b60078057003a1acc036807500e609840ac80790f260a9c0d2407580da0894039c031003101b6007802900ae1acc00e830d04c201e404b919310721d843c587fd00da058403980750442088c18780a902be0224317916b005d01d68c987fd0cda1acca46866b005e0124a3481bd048e028a039c66d113a4a8c380869d088a15f4065831280db015c00e80290171015e036802100ea01cc04380570042020c01481c3282602a412386b326b5021e02b81bd00e701cc03640578042015c038808303f6158c359806d0ade00a41248225012e464c3f9878b0ffa20e4007866d0446440c32289310d4211142be808b062d015e197806d0472020c007866d010e015c00c81810ac6065202bc02100ad0216161866d065e1bac3f9878d22ce1e6c08988390ffa12ec34281e3129206740ed804880af015c007832f00da020c33680870472021433380290302065401286b3012e0114050879b0c46498c3428049019a067436582d30e950216036823900ae00940da862f005e011408c82d310b9020e036805704f20094913814880ff098c3119227009101b60a882130462015c01480250042063403681f9030606fc03f81e303ca45c4017407f816a003a036c021031a030c12a80a104261acc118856328f202dc14c826b035206cc10d86b30ac620a43e891930ff204440a1806d005e059c767405780ae01fc010818b031a003c99f8073032501fe02b815b0449015e186823d06ae015c1098073048e0ac40734075849601ce7a5814880af00a402b817b03921acc31180b9009202b4525810480af01cc18680ad0616015c525808080e70ae4194830d06ae08f401480a1061631143f98f370ef6067400586bf22de52b2036c4f10d3615a4989855280230044050405f81be02da014c029024d011e0578030805308cc116864b008e00a42b682370de61c242c2812b0aa6135c29e90d6805300c4014404780be08b43258013244e012411b904d03de029ca928f0d036619f400380c50412011c050405f8c9a003a01ec9df04d900ee7da8552802b00c400a814d0355005601880150696458a011c55725b6154a00ac031002a0af4009940505aa028400780230cc651a45ee8ab9018a012433e80072a6a549472786bd044200ec01e8047a80a07c40bd81a303fa37347028ca906f238da01ec66b0ffa20f444e83371cca053c3888e5c8077188c0d94023800600bc15e82d50062))) (q (q (ReplayFast.packedGroup 6 0x2602016c02516fd008636b8004803b0094320401b85a60002006c025003a000400f802105a60034019801b006a00b43ab8030805b001400082d3005a005201ac02500020b4c00f8ccd191e00ec3ab401b800a0094019800d00020b4c010801b0352068c0388035199a323c67286d50dae00dc01dc049007900de002802500020b4c64782cf003e27ec10d803d0ade32dc74c86f327fa069c4ab8abb008a2b4201ac01b026200dc01280050b2202b400f8021001a006c0988035034600cc02189fb00ca1f2c2b787eb0b3a15f42a0803b1b0d00d601280011d9635dc086850703b23b1a00dc005004a00cc006800105a600842c880ad0b4a1fac3f687cb0e9204e409d801b00863b2c6238e1b1bc61b5c01a81c5218a054c0b6816b1b5a1bcc699864b01b23144121808d0e4e1d3c0aa4043804a001400f8a4300ca13cc1d185410885006e00082d30092399400d8c4f1b7900ce0028739017e007c019820b040a1b0c7c2403380023f6416980328073010c7324033807a070410a8dfe801b0084019800d1cca00e40208042807300cc0068039008d006e012801a808f012400082d323c500e6019800d00920004169803c80670004169802100650036012801f001900be00281d10d8a002402d800f0bbe21ba010c00105a6009400f835700924d2c19b8739004200946408c6b03363672016c0490a8200ba00ec01d005a011a019c0330072386a019c025003e01241ab8e1b006643b44044049804a007c0c7402d800a00b4024804b0a820132027c541000901367308217042a33947a38ea080970094002801f1d623a4499b8cbe809300940028337003e01240eb90f7197e152499b8e291d32086c7504049807a37fc10a82171c1e3f64647403d8422087410d8ca31fb20702017ce290422398200ec025003e00f40178047066e1d5c4ca8e650046058c00e404780020b4c0238049199a386c7ec880880930094023800105a6007c1ab934b031e1ce46518211191d011e012800105a6007c01883572696063c02382171bfd011e0128219041e4214719402180020b4c1ac802100673334018c21d1c350086012801f06ae4d2c010402f804a0004169801f026a04cc0188047005e0d5c9a58032806300c46de8c7901ee086c6e94047804a0004169801f06b2323c023818f0042328c07d8c96808f0014012800105a6323c167802d003e32fc0648a430d8a002456881e514ae3bfc55d8957008b0eb4669403d805a01140128005007a007c00082d306b2415c01b8d771aa6318465f8219041e4cdc6b48e991ab90116012803d0a3a007c00082d3006e011402381091f3e426c7fe85c5197e333470d82191d15011e012801f1a9235dc63081370ead01160128005285a3f6439c8d771aa635a405f8cbf041a4cdc1058d5c806f009400082cf05a6007c832818f0bce35746a98037041a083c05f80bd018235a4a6e8c60807b009400f835726960af40c78ebd1aba00de00082d30e72354c1078c608067009415e801f026a04cc62e80318e7231e2017c135026633341ac8de2805b009400f8015005a46cc0158cbf199a019408289d880571324002402980f21a4c44e401f82ea001200ec005004a14fa00cd27325e1004e082817313c10006002801f005600b400e91b3197a00bc0148013215600b48d98029003a02ac00c8ed9000100be0138eaa805300148f88029019e0d5c79d82bd100a053c026814b00060482016c013002a0d5a014c01d005646cc65e802900020a1c10f8e78805300740fb8211042a0bc470a8f471cf1007600291f1003900968f88004803b0074002801fa61a009200ec00511fe00140148757005a00740328f0d13820ac48b993591ff21b0c1b4816f0baa3bbc37681cf1b0603a4030401d805a007c8a18f0d035a461c57b801c803f00a41588a57003e32ba00ec029003a32fc26e8cc3021e2aea016c02915a205cc015d30d000900a6002930d0029008e00280150a921c0c2b485cc80430af462e401f85460a847d9401d9eaa001200cccbd1c2a086473c4015803e006400e91b3002a084410b8c8d02fe008200cc0130032008a010c0050d8a46cc08e82bd1afa5484645401f800a1b1400e91b3023a00540098025031e0af4832801f194200840bf8d7d2a42327a00fc023002a004c012818f043a07640138e59003e37f2011c01d23660af40128013023a00540c7906519020b940118021800a1b140ec817f0042327a011c005003a46cc0098025031e3204362801505ca0af408e9065042a085c0bf8cb3004343c477580510bd6247200fc0ff00dd0076002801d099246cc0128013031e007c00cc0190561007e0e28c6f020a1dc200ec005002a004c012818f2366320436284c90dbe0714a5f804b23a6406c8078006802b001400e8015057a1b1485b84c923660094009818f20ca007c36f901b056208ac03083f901ea012ca5f401f802a46cc0128013031e320200ec00509920af40098025279a006e0b181c4802b0b4c00a4019802600940334015800a004c012818f057a419416a804d0d8a321c85b8a591232075408588051ffa038a008c0051b9e0c1466a934b06ae063c0cf905f18dd003e00285412079001e0e294bf006e25e42c540058006001c0078149000a0c0c0228012801f001400980110092003c468802e8023188c003400f8c5e) (ReplayFast.packedGroup 5 0x11c000802700560062013cc73003608746dd4019800602b400f808103523d2c57c80cd07b2028ca3d40118006000400f804d005600b429180110126022c00e8019006a00bc02794bd035e021c01b8027014200143fd8fda805f37940058f9f12d1006600f808b002a0224034804f0452003c33e8077006e00ec03e401180060134015802d0a46012c000801f0022005415e8049009e017c2f380630dda00fc136826903da00ba008c003009a00ac0168523003e011c01a80a92366002c02783591bc9000601e80110132007c0008015057a179c007861d0139000600f8001015500460018001007a0f6401580ad002201146068aa9154e498a008c03d000200ac00f81730c3a02ac15e85e70022003c01b4011800602b4008817d015e2aba008c003015a0f645508af90cba0cbc93d40018056000401e8105003e18bc057809e800300f4082801f000218bc35980990022188c0578aa48023000c0568659065e49ec02b929e8003000c0568033003e00f40478059035218bc54a801900e2000400840af809e452201ec03d0012041204bc00321f64a6454b8097151900f600f802b0156012401986b9007a020400d819e8157011c01a80330152002c00d83591b76086c6e840a98036456a01acac50069028e05190528137015428b8552806b026c01a40a780363202032c5e7001d015e0d48af4807719bc01d8675003e2c2201dc0570cea19bc01d405780ae08e419e82d70cde0a84019861d03fa04fc0d7800913c22d240248e2f005601c400081791819015e30e80db05ae19d433785f90cd2015c559802b03de475c82a8f4b1f2608240034057956607bc33190551e96019410480c500ae001a000ce750001029616680008043008400040a3a2fa3d12050c2cf0001009e013818502ae3332013cec5004e332200cc32f00322bb45fd833d0cb2310479b40438c5e010a012c02d067a2be2006c0030019001e012800680d30094034409f804a07d204ec02501f9026e0128cf2800b069c00240098012001204cc02507c9024e0128fea8123009480d408f804a268a046c0251355022e0128ffc8113009436f4087804a5582042c025275d020e0128cbe80bb009402e4081804a1dc203fc02515a101ee0128ad280f300943ab4077804a388a03ac025284d01ce012946280e300949a5406f804a290a036c0251009019e0128b8880cb45140024061804a42aa02fcf350009015e381800480ab1b1400240538d860012028c02516f5013601280708097009447c4047804a0d5a022c0251709010e0128b78807b00940e2403b804a2e3a01bc025171500d60128ad4806700941584031804a)) (q (ReplayFast.packedGroup 4 0x254437400b80120124053800b00120af400e8321003201247d885048017000400482bd003a0c84114801f00920064008866d0076019c581833d0016029c03086890019007619b8009005a007c00e80090092029a00cc009002a007c15e8064801300240828010801300ac0018009009a0064291801f008e00440008021003e18bc311807f28d201ea010c04f00be1bb400d80c5199d006600880010c460144a3480428013007c00480cd0106000c000801100b21acc05682a70c46006467894691cba0f0c5ea40198006016435980ad014602e2004c003015a007c00881a9003201bc004800300420ca49cc87930f22065c77a802917f10086001862f166900660d4801f0022013c02f86ef015e026c2be92010fd21fd477a879b1f8e487c9cc8ac2802300040088019057a008419b83210452009403b8049003e006c39c835901f2008c0cf40258002006415e8021066e0c8411480490022007c0538fb100ba0184a5f8023804606a401240218032007c15e85e7009200b405380910116007404480730cf2017403680ff004e25a4011802102d20202016c049057a007c00580710e71002e0008321001608a403b83591b89006600f8001008e00d400c80a9007e002c00d83590362067a00ccfd901160a6400880190056021200cc01f006a) (q (ReplayFast.packedGroup 3 0x2947c581cf025e005c0bb400b8006007ca1640038002007c001804903ae064403c8047000a002c01f91b300d609949de808d131600c44bf862f06520d94952866d13121e6c04b400b8006001e002801f0092011c00080790151001600f8e991fca014c7c24003800600140008227001e004a002c033003e07bc0028f4b1fb201d401580068007000400f80a7007e1ce4038800300163b3c0468d5b0d6d002e0008227014e003c8d94003800600040538739003e01c4020803900f1002600f90348003002400f8001057a179c00c801d064208a4115800b00ee00fc7679065057a005402a804f00be016c37685df038e) (ReplayFast.packedGroup 1 0x36002c000801f000632040458f9e8003007c0eb80050002001c01f80d6800300140018055003e00247da8e65000201e49fd800b22b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31186 : (runProg 6 (evenMask 217) (s31186,get4 s31186 0) p31186).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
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
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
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
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 54] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h20 h28 h52 h63 h64 h74 h76 h84 h90 h94 h107 h109 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u45 := (R u109 Z2295 109)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u109 (R u107 Z2121 107) 109) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s31186 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3805,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z958,Z4956,Z958,Z958⟩,⟨(R u52 Z1821 52),(R Z5780 u120 120),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2632,Z7497,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4083,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),Z5253,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1968,Z6793,Z1968,Z1968⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7692 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z386,Z4470,Z386,Z386⟩,⟨Z1393,Z5497,Z1393,Z1393⟩,⟨(R u107 Z2221 107),Z6928,(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z720 7),(R Z4771 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1653 u94 94),Z5636,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u63 Z2411 63),Z7273,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3864,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,Z4995,Z1023,Z1023⟩,⟨(R u52 Z1837 52),(R (R Z5857 u117 117) u120 120),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2672 52),Z7541,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z291,(R Z4243 u120 120),Z291,Z291⟩,⟨(R u20 Z1193 20),(R Z5295 u120 120),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u7 Z1995 7),Z6811,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),Z7723,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z4514,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5526,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2254,(R Z6982 u28 28),Z2254,Z2254⟩,Z3353⟩,⟨⟨Z770,(R Z4826 u76 76),Z770,Z770⟩,⟨(R Z1706 u105 105),Z5666,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R Z2478 u64 64),Z7342,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3633⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3886,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1088,Z5036,Z1088,Z1088⟩,⟨(R Z1869 u116 116),Z6497,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2740 u61 61),(R Z7592 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4358 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5425,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2041,(R Z6841 u28 28),Z2041,Z2041⟩,⟨(R u57 Z3033 57),(R Z7760 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z621 u45 45),(R Z4662 u120 120),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u63 Z1566 63),Z5567,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u107 Z2276 107),Z7027,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3424⟩,⟨⟨(R Z805 u76 76),(R Z4853 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1749,(R (R Z5702 u117 117) u120 120),Z1749,Z1749⟩,⟨Z2500,Z7412,Z2500,Z2500⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4024 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1118,(R Z5219 u120 120),Z1118,Z1118⟩,⟨Z1946,Z6759,Z1946,Z1946⟩,⟨(R u126 Z2815 126),Z7623,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4422,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1366 u28 28),(R Z5451 u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2079 u120 120),Z6868,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3123 u116 116) u122 122),Z7824,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R Z678 u10 10),(R (R Z4711 u117 117) u120 120),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1606,(R Z5595 u120 120),Z1606,Z1606⟩,⟨(R u62 Z2364 62),(R Z7238 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3458⟩,⟨⟨Z859,(R (R Z4891 u76 76) u120 120),Z859,Z859⟩,⟨Z1765,Z5741,Z1765,Z1765⟩,⟨Z2560,(R Z7452 u28 28),Z2560,Z2560⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z967 u84 84),Z4968,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1825,(R Z5786 u120 120),Z1825,Z1825⟩,⟨Z2659,(R Z7512 u28 28),Z2659,Z2659⟩⟩,⟨⟨Z247,(R Z4107 u117 117),Z247,Z247⟩,⟨(R u71 Z1163 71),Z5258,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1973,Z6797,Z1973,Z1973⟩,⟨(R u52 Z2884 52),Z7699,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4486,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u90 Z1433 90),(R (R Z5503 u117 117) u120 120),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u107 Z2225 107),Z6945,(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u71 Z733 71),(R Z4778 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1658 u94 94),(R Z5643 u117 117),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u109 Z2431 109),Z7286,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1051,(R Z4999 u120 120),Z1051,Z1051⟩,⟨Z1848,(R Z5864 u117 117),Z1848,Z1848⟩,⟨(R u52 (R u20 Z2676 20) 52),Z7557,(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩⟩,⟨⟨Z295,Z4315,Z295,Z295⟩,⟨Z1202,(R Z5300 u120 120),Z1202,Z1202⟩,⟨(R u71 Z2010 71),Z6817,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2957 121),(R Z7734 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4539 u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u62 Z1504 62),Z5530,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2258,(R Z6993 u28 28),Z2258,Z2258⟩,Z3373⟩,⟨⟨Z777,(R (R Z4834 u76 76) u117 117),Z777,Z777⟩,⟨Z1724,Z5687,Z1724,Z1724⟩,⟨Z2482,(R Z7357 u28 28),Z2482,Z2482⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3955,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1099,Z5040,Z1099,Z1099⟩,⟨Z1894,Z6717,Z1894,Z1894⟩,⟨(R Z2745 u61 61),Z7598,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z327 71),Z4371,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1279 121),Z5431,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2048,Z6848,Z2048,Z2048⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7781,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u109 Z632 109),Z4675,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1580,(R Z5574 u120 120),Z1580,Z1580⟩,⟨Z2285,Z7197,Z2285,Z2285⟩,Z3434⟩,⟨⟨(R Z809 u76 76),(R Z4862 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1753,Z5711,Z1753,Z1753⟩,⟨Z2504,Z7419,Z2504,Z2504⟩,Z3696⟩⟩,⟨⟨⟨Z180,(R (R Z4035 u76 76) u117 117),Z180,Z180⟩,⟨(R Z1126 u94 94),Z5228,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1950,Z6772,Z1950,Z1950⟩,⟨Z2825,Z7634,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z343 7),Z4443,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1373,(R Z5461 u120 120),Z1373,Z1373⟩,⟨(R u57 Z2093 57),Z6877,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u62 Z3193 62)⟩,⟨⟨(R u74 Z685 74),(R Z4722 u120 120),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5602,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7243,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3472⟩,⟨⟨Z897,(R (R (R Z4898 u76 76) u117 117) u120 120),Z897,Z897⟩,⟨(R Z1790 u43 43),(R (R Z5747 u117 117) u120 120),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2593,Z7464,Z2593,Z2593⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u52 (R u20 Z974 20) 52),Z4981,(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z1829,(R Z5843 u117 117),Z1829,Z1829⟩,⟨(R Z2663 u116 116),Z7518,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z270,Z4194,Z270,Z270⟩,⟨(R u71 Z1171 71),Z5266,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1977,Z6802,Z1977,Z1977⟩,⟨(R Z2902 u64 64),Z7705,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4494,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1469 u61 61),Z5510,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u107 Z2235 107),Z6962,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3328⟩,⟨⟨(R u71 Z742 71),(R Z4800 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),(R Z5648 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,Z7301,Z2454,Z2454⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1072 u117 117),(R Z5009 u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1855,Z6041,Z1855,Z1855⟩,⟨(R u52 Z2680 52),Z7581,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u7 Z306 7),Z4326,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5305,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u71 Z2018 71),Z6830,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7742 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z551,Z4571,Z551,Z551⟩,⟨(R u62 Z1516 62),Z5540,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2262,Z7003,Z2262,Z2262⟩,Z3380⟩,⟨⟨Z783,(R Z4839 u76 76),Z783,Z783⟩,⟨Z1734,Z5691,Z1734,Z1734⟩,⟨Z2488,Z7387,Z2488,Z2488⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3983 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,Z5049,Z1103,Z1103⟩,⟨(R u109 Z1908 109),Z6724,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u62 Z2780 62),Z7605,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4382,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 (R u74 Z1322 74) 90),Z5437,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨Z2056,Z6856,Z2056,Z2056⟩,⟨(R (R Z3094 u28 28) u64 64),Z7800,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z646,Z4688,Z646,Z646⟩,⟨Z1585,(R Z5582 u117 117),Z1585,Z1585⟩,⟨(R (R u109 (R Z2342 u105 105) 109) u125 125),Z7206,(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R u109 (R Z2342 u105 105) 109) u125 125)⟩,Z3443⟩,⟨⟨(R u65 Z843 65),(R Z4866 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1757,Z5715,Z1757,Z1757⟩,⟨(R u57 Z2512 57),Z7435,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3713⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4043 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),Z5237,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1956,(R Z6783 u28 28),Z1956,Z1956⟩,⟨(R u63 Z2833 63),Z7654,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4454 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1377,(R Z5470 u120 120),Z1377,Z1377⟩,⟨(R Z2161 u10 10),Z6911,(R Z2161 u10 10),(R Z2161 u10 10)⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z702 u94 94),(R Z4739 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1639,Z5611,Z1639,Z1639⟩,⟨(R u126 Z2386 126),(R Z7249 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3528⟩,⟨⟨Z909,Z4924,Z909,Z909⟩,⟨(R u107 Z1796 107),Z5769,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2608 u116 116) u122 122),Z7478,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z982 20),(R Z4987 u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1833,(R Z5848 u117 117),Z1833,Z1833⟩,⟨(R u52 Z2668 52),Z7532,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z287,Z4206,Z287,Z287⟩,⟨Z1182,(R Z5274 u120 120),Z1182,Z1182⟩,⟨(R u7 Z1987 7),Z6807,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),Z7714,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R Z4502 u120 120),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R Z1473 u61 61),Z5516,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u107 (R Z2239 u105 105) 107),Z6973,(R u107 (R Z2239 u105 105) 107),(R u107 (R Z2239 u105 105) 107)⟩,Z3339⟩,⟨⟨(R u71 Z749 71),(R Z4813 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),Z5658,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2463,Z7332,Z2463,Z2463⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,Z5016,Z1076,Z1076⟩,⟨(R Z1865 u116 116),Z6305,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u52 (R u20 Z2684 20) 52),(R Z7588 u28 28),(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩⟩,⟨⟨(R u71 Z318 71),Z4343,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1248 57),Z5419,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2023 71),Z6835,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),(R Z7750 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z4583,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨Z1554,(R Z5547 u117 117),Z1554,Z1554⟩,⟨(R u107 Z2270 107),Z7016,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3386⟩,⟨⟨Z798,(R (R Z4845 u76 76) u117 117),Z798,Z798⟩,⟨Z1741,Z5696,Z1741,Z1741⟩,⟨Z2495,Z7400,Z2495,Z2495⟩,Z3674⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3998 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1109,Z5209,Z1109,Z1109⟩,⟨Z1928,Z6753,Z1928,Z1928⟩,⟨(R u62 Z2787 62),Z7613,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4411 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1358,Z5447,Z1358,Z1358⟩,⟨Z2069,Z6863,Z2069,Z2069⟩,⟨(R (R Z3118 u116 116) u122 122),Z7812,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R Z674 u10 10),(R Z4699 u120 120),(R Z674 u10 10),(R Z674 u10 10)⟩,⟨(R Z1602 u127 127),Z5591,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),(R Z7217 u28 28),(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,Z3451⟩,⟨⟨(R u65 Z851 65),(R (R Z4886 u76 76) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1761,(R Z5735 u120 120),Z1761,Z1761⟩,⟨(R u121 Z2542 121),(R Z7446 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4067,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5244 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1962,Z6788,Z1962,Z1962⟩,⟨(R u63 Z2842 63),(R Z7688 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4460 u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1389,(R Z5491 u120 120),Z1389,Z1389⟩,⟨(R u74 Z2177 74),(R Z6922 u28 28),(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u7 Z713 7),(R (R Z4747 u76 76) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1649,Z5632,Z1649,Z1649⟩,⟨(R u126 Z2393 126),Z7261,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3572⟩,⟨⟨(R u20 Z919 20),Z4935,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1814,(R Z5775 u117 117),Z1814,Z1814⟩,⟨Z2613,(R Z7491 u28 28),Z2613,Z2613⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3806,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z961,Z4959,Z961,Z961⟩,⟨Z1822,Z5781,Z1822,Z1822⟩,⟨Z2651,Z7498,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4095,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5254 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1969,Z6794,Z1969,Z1969⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7696 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z387,Z4471,Z387,Z387⟩,⟨(R u90 Z1421 90),(R Z5499 u117 117),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u107 Z2222 107),Z6931,(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z722 7),(R Z4772 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1654 u94 94),Z5638,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2423 u43 43) u45 45),Z7274,(R (R Z2423 u43 43) u45 45),(R (R Z2423 u43 43) u45 45)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1032,Z4996,Z1032,Z1032⟩,⟨(R u52 Z1838 52),(R Z5858 u117 117),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 (R u20 Z2673 20) 52),Z7547,(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩⟩,⟨⟨Z292,Z4247,Z292,Z292⟩,⟨(R u20 Z1195 20),Z5296,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u7 Z1996 7),Z6813,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),Z7726,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z493,Z4527,Z493,Z493⟩,⟨(R (R Z1496 u94 94) u125 125),Z5527,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2255,Z6983,Z2255,Z2255⟩,Z3355⟩,⟨⟨Z771,(R Z4831 u76 76),Z771,Z771⟩,⟨Z1712,Z5667,Z1712,Z1712⟩,⟨(R Z2479 u64 64),(R Z7343 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3915,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1093,Z5037,Z1093,Z1093⟩,⟨(R Z1870 u116 116),Z6529,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R Z2741 u61 61),(R Z7593 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4359 u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1274 121),Z5426,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2042,(R Z6843 u28 28),Z2042,Z2042⟩,⟨(R u121 Z3046 121),(R Z7765 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z625 u45 45),(R Z4663 u120 120),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u63 Z1569 63),(R Z5568 u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2279,Z7183,Z2279,Z2279⟩,Z3425⟩,⟨⟨(R Z806 u76 76),(R (R Z4856 u76 76) u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1750,(R Z5703 u117 117),Z1750,Z1750⟩,⟨Z2501,(R Z7413 u28 28),Z2501,Z2501⟩,Z3690⟩⟩,⟨⟨⟨Z141,(R Z4026 u76 76),Z141,Z141⟩,⟨Z1121,Z5222,Z1121,Z1121⟩,⟨Z1947,Z6760,Z1947,Z1947⟩,⟨(R u126 Z2816 126),Z7626,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4423,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1369,Z5452,Z1369,Z1369⟩,⟨(R Z2080 u120 120),Z6870,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 Z3189 62),Z7826,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u74 Z679 74),(R Z4715 u117 117),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1614,Z5596,Z1614,Z1614⟩,⟨(R u62 Z2365 62),Z7239,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3469⟩,⟨⟨Z864,(R Z4892 u76 76),Z864,Z864⟩,⟨(R Z1787 u43 43),(R Z5743 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u52 Z2576 52),Z7456,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3826,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z968 u84 84),Z4972,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u52 Z1826 52),(R Z5839 u117 117),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R Z2660 u116 116),Z7513,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z267,(R Z4110 u120 120),Z267,Z267⟩,⟨(R u71 Z1165 71),Z5261,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1974,Z6798,Z1974,Z1974⟩,⟨(R u52 Z2885 52),Z7700,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4487,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5504 u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u107 Z2232 107),Z6950,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3319⟩,⟨⟨(R u71 Z736 71),(R (R Z4781 u76 76) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1659,(R Z5644 u120 120),Z1659,Z1659⟩,⟨(R u107 Z2432 107),Z7289,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1054,Z5002,Z1054,Z1054⟩,⟨Z1849,(R Z5866 u120 120),Z1849,Z1849⟩,⟨(R u52 Z2677 52),(R Z7568 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z296,Z4318,Z296,Z296⟩,⟨Z1210,Z5301,Z1210,Z1210⟩,⟨(R u71 Z2012 71),(R Z6819 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2962 121),(R Z7736 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4543 u120 120),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u62 Z1509 62),Z5532,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2259,(R Z6995 u28 28),Z2259,Z2259⟩,Z3375⟩,⟨⟨Z778,(R (R Z4835 u76 76) u120 120),Z778,Z778⟩,⟨Z1726,Z5688,Z1726,Z1726⟩,⟨Z2485,Z7364,Z2485,Z2485⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3967,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1100,(R Z5044 u120 120),Z1100,Z1100⟩,⟨(R Z1895 u45 45),Z6718,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2772,Z7600,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z328 71),Z4374,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1280 121),Z5432,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2052,Z6849,Z2052,Z2052⟩,⟨(R u121 Z3059 121),Z7787,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u109 Z635 109),(R Z4679 u117 117),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1581,Z5575,Z1581,Z1581⟩,⟨(R Z2294 u76 76),Z7199,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3437⟩,⟨⟨(R Z810 u76 76),(R Z4863 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1754,Z5712,Z1754,Z1754⟩,⟨Z2505,Z7420,Z2505,Z2505⟩,Z3708⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4038 u76 76) u120 120),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1127 u94 94),(R Z5232 u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1951,Z6779,Z1951,Z1951⟩,⟨Z2826,(R Z7651 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z344 7),Z4447,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1374,Z5466,Z1374,Z1374⟩,⟨Z2136,Z6880,Z2136,Z2136⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u74 Z689 74),(R Z4723 u120 120),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5605 u120 120),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7244,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3475⟩,⟨⟨(R u90 Z899 90),(R (R Z4899 u76 76) u117 117),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1791 u43 43),(R Z5748 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2596,Z7467,Z2596,Z2596⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z976 20),Z4984,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u52 Z1830 52),(R Z5844 u120 120),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2664 u116 116),Z7521,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z271,Z4195,Z271,Z271⟩,⟨(R u71 Z1172 71),Z5270,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1981 7),Z6803,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2933 57),Z7708,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4495,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R Z1470 u61 61),Z5511,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u107 (R Z2236 u105 105) 107),Z6967,(R u107 (R Z2236 u105 105) 107),(R u107 (R Z2236 u105 105) 107)⟩,Z3333⟩,⟨⟨(R u71 Z745 71),(R Z4801 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1674 1),(R Z5650 u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2458,Z7302,Z2458,Z2458⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1073 u117 117),Z5010,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1857,Z6057,Z1857,Z1857⟩,⟨(R u52 (R u20 Z2681 20) 52),Z7583,(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩⟩,⟨⟨(R u7 Z314 7),Z4327,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5307 u117 117) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u71 Z2019 71),Z6831,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7743 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z553,(R Z4575 u117 117),Z553,Z553⟩,⟨(R u62 Z1520 62),Z5544,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2264 u43 43),Z7004,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3382⟩,⟨⟨Z787,(R Z4842 u76 76),Z787,Z787⟩,⟨Z1735,Z5693,Z1735,Z1735⟩,⟨Z2489,Z7388,Z2489,Z2489⟩,Z3663⟩⟩,⟨⟨⟨Z88,(R Z3990 u76 76),Z88,Z88⟩,⟨Z1105,(R Z5052 u117 117),Z1105,Z1105⟩,⟨(R Z1920 u117 117),Z6727,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2781 62),Z7607,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4402,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 (R u74 Z1328 74) 90),Z5438,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨Z2057,Z6858,Z2057,Z2057⟩,⟨Z3104,Z7804,Z3104,Z3104⟩⟩,⟨⟨Z652,(R Z4694 u117 117),Z652,Z652⟩,⟨Z1590,(R Z5584 u120 120),Z1590,Z1590⟩,⟨(R (R u109 (R Z2344 u105 105) 109) u125 125),Z7210,(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R u109 (R Z2344 u105 105) 109) u125 125)⟩,Z3445⟩,⟨⟨(R u65 Z845 65),(R Z4883 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1758,Z5732,Z1758,Z1758⟩,⟨(R u57 Z2518 57),Z7439,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3715⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4044 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),Z5240,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1957,Z6784,Z1957,Z1957⟩,⟨(R u63 Z2834 63),Z7655,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4455 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1381,Z5471,Z1381,Z1381⟩,⟨(R Z2162 u10 10),Z6912,(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨Z705,(R Z4744 u76 76),Z705,Z705⟩,⟨Z1640,(R Z5613 u117 117),Z1640,Z1640⟩,⟨(R u126 Z2388 126),(R Z7252 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3531⟩,⟨⟨(R u90 Z910 90),Z4925,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u107 Z1799 107),(R Z5770 u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7482,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u52 (R u20 Z983 20) 52),(R Z4988 u120 120),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R u52 Z1834 52),(R Z5850 u120 120),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2669 52),Z7534,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z288,Z4227,Z288,Z288⟩,⟨(R u20 Z1183 20),Z5275,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u7 Z1990 7),(R Z6808 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),Z7715,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u74 Z484 74),(R Z4504 u120 120),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1484,(R Z5518 u120 120),Z1484,Z1484⟩,⟨(R u107 (R Z2241 u105 105) 107),Z6976,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,Z3341⟩,⟨⟨(R u71 Z751 71),(R Z4820 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),(R Z5660 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2472,Z7334,Z2472,Z2472⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1077,(R Z5017 u117 117),Z1077,Z1077⟩,⟨Z1866,Z6345,Z1866,Z1866⟩,⟨(R u52 (R u20 Z2685 20) 52),(R Z7589 u28 28),(R u52 (R u20 Z2685 20) 52),(R u52 (R u20 Z2685 20) 52)⟩⟩,⟨⟨(R u71 Z319 71),Z4350,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5420,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2030,Z6838,Z2030,Z2030⟩,⟨(R u57 Z3022 57),(R Z7751 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z4654,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨(R u63 Z1557 63),(R Z5548 u120 120),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u107 Z2271 107),Z7017,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3388⟩,⟨⟨Z799,(R (R Z4846 u76 76) u120 120),Z799,Z799⟩,⟨Z1743,(R Z5698 u117 117),Z1743,Z1743⟩,⟨Z2497,Z7402,Z2497,Z2497⟩,Z3675⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4002 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1112,Z5210,Z1112,Z1112⟩,⟨Z1931,(R Z6754 u28 28),Z1931,Z1931⟩,⟨(R u62 Z2789 62),Z7614,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4414,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1362 u28 28),Z5448,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2074,Z6864,Z2074,Z2074⟩,⟨(R (R Z3119 u116 116) u122 122),Z7818,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R Z675 u10 10),Z4702,(R Z675 u10 10),(R Z675 u10 10)⟩,⟨(R Z1603 u127 127),Z5592,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2348,Z7218,Z2348,Z2348⟩,Z3452⟩,⟨⟨(R u65 Z853 65),(R Z4887 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1762,Z5736,Z1762,Z1762⟩,⟨(R u121 Z2547 121),(R Z7447 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3732⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4071,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),Z5245,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1963,Z6789,Z1963,Z1963⟩,⟨(R u63 Z2843 63),(R Z7689 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z368 71),Z4462,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1390,Z5492,Z1390,Z1390⟩,⟨(R u74 Z2180 74),Z6923,(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z714 7),(R (R Z4748 u76 76) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1650,Z5633,Z1650,Z1650⟩,⟨(R u126 Z2394 126),Z7266,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3574⟩,⟨⟨(R u20 Z922 20),Z4952,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1818,(R Z5776 u120 120),Z1818,Z1818⟩,⟨(R u52 Z2619 52),Z7492,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3808,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z964 u84 84),Z4964,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1823,(R (R Z5783 u117 117) u120 120),Z1823,Z1823⟩,⟨Z2655,Z7500,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4099,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5255 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1971,Z6795,Z1971,Z1971⟩,⟨(R (R Z2876 u120 120) u127 127),Z7697,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4474,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1424 90),(R Z5500 u120 120),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u107 Z2223 107),(R Z6936 u28 28),(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z723 7),(R Z4774 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1655 u94 94),(R Z5640 u120 120),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u109 (R u107 Z2428 107) 109),Z7275,(R u109 (R u107 Z2428 107) 109),(R u109 (R u107 Z2428 107) 109)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1044,Z4997,Z1044,Z1044⟩,⟨Z1845,(R Z5860 u120 120),Z1845,Z1845⟩,⟨(R u52 Z2674 52),Z7548,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z293,Z4248,Z293,Z293⟩,⟨Z1197,Z5298,Z1197,Z1197⟩,⟨(R u7 Z1997 7),Z6814,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7727,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z499,Z4530,Z499,Z499⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5528 u117 117),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2256,Z6991,Z2256,Z2256⟩,Z3359⟩,⟨⟨Z774,(R Z4832 u76 76),Z774,Z774⟩,⟨Z1720,(R Z5669 u120 120),Z1720,Z1720⟩,⟨(R Z2480 u64 64),Z7348,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3919,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1097,(R Z5038 u117 117),Z1097,Z1097⟩,⟨Z1871,(R Z6533 u28 28),Z1871,Z1871⟩,⟨(R Z2743 u61 61),(R Z7594 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z325 71),Z4362,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1276 121),(R Z5428 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2044,(R Z6844 u28 28),Z2044,Z2044⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7771,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z628,Z4666,Z628,Z628⟩,⟨(R u63 Z1571 63),(R Z5569 u120 120),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2280,(R Z7192 u28 28),Z2280,Z2280⟩,Z3427⟩,⟨⟨(R Z807 u76 76),(R Z4857 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1751,(R Z5705 u120 120),Z1751,Z1751⟩,⟨Z2502,Z7414,Z2502,Z2502⟩,Z3691⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4030 u76 76),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1123 u94 94),Z5223,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1948,Z6763,Z1948,Z1948⟩,⟨(R u126 Z2818 126),Z7627,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4424,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1370,Z5454,Z1370,Z1370⟩,⟨(R Z2081 u120 120),Z6874,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 Z3191 62),Z7827,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z680,(R Z4716 u117 117),Z680,Z680⟩,⟨(R (R Z1628 u28 28) u64 64),Z5598,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 Z2367 62),Z7240,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3470⟩,⟨⟨(R u20 Z877 20),(R (R Z4895 u76 76) u120 120),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1788,(R Z5744 u120 120),Z1788,Z1788⟩,⟨Z2585,Z7457,Z2585,Z2585⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3827,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z971 20),Z4977,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1827,(R Z5840 u120 120),Z1827,Z1827⟩,⟨(R Z2661 u116 116),Z7515,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z268,(R Z4111 u120 120),Z268,Z268⟩,⟨(R u71 Z1167 71),(R Z5264 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1975,Z6799,Z1975,Z1975⟩,⟨Z2888,Z7701,Z2888,Z2888⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4490,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1447,(R Z5506 u120 120),Z1447,Z1447⟩,⟨(R u107 Z2233 107),Z6960,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3321⟩,⟨⟨(R u71 Z739 71),(R Z4782 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1663 1),Z5645,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u109 (R u107 Z2438 107) 109),Z7296,(R u109 (R u107 Z2438 107) 109),(R u109 (R u107 Z2438 107) 109)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1060,Z5005,Z1060,Z1060⟩,⟨Z1851,(R (R Z5869 u117 117) u120 120),Z1851,Z1851⟩,⟨(R u52 Z2678 52),(R Z7578 u28 28),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨Z297,Z4319,Z297,Z297⟩,⟨Z1222,(R Z5303 u117 117),Z1222,Z1222⟩,⟨(R u71 Z2013 71),Z6822,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z7737 u28 28),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u107 Z538 107),Z4547,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u62 Z1510 62),Z5535,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2260,(R Z6996 u28 28),Z2260,Z2260⟩,Z3376⟩,⟨⟨Z779,(R Z4836 u76 76),Z779,Z779⟩,⟨Z1729,(R Z5689 u117 117),Z1729,Z1729⟩,⟨Z2486,Z7365,Z2486,Z2486⟩,Z3647⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z3974 u76 76),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1101,Z5045,Z1101,Z1101⟩,⟨(R u109 Z1899 109),Z6720,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u62 Z2774 62),Z7601,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4379,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u90 Z1316 90),Z5433,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2053,Z6851,Z2053,Z2053⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7798,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4683 u120 120),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1582,(R Z5578 u120 120),Z1582,Z1582⟩,⟨(R u109 Z2325 109),Z7201,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3439⟩,⟨⟨(R u1 Z817 1),(R (R Z4864 u76 76) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1755,(R Z5713 u117 117),Z1755,Z1755⟩,⟨Z2506,Z7422,Z2506,Z2506⟩,Z3710⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4039 u76 76) u120 120),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1128 u94 94),Z5233,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1953,Z6780,Z1953,Z1953⟩,⟨(R u63 Z2827 63),Z7652,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z361 71),Z4450,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1375,Z5467,Z1375,Z1375⟩,⟨Z2157,Z6908,Z2157,Z2157⟩,(R u126 Z3201 126)⟩,⟨⟨(R u74 Z691 74),(R Z4724 u120 120),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1637,Z5606,Z1637,Z1637⟩,⟨(R u126 (R u109 Z2382 109) 126),Z7247,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3524⟩,⟨⟨(R u90 Z907 90),(R (R Z4901 u76 76) u120 120),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u107 Z1793 107),(R Z5750 u120 120),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2605,Z7469,Z2605,Z2605⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u52 (R u20 Z977 20) 52),Z4985,(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨Z1831,Z5845,Z1831,Z1831⟩,⟨Z2665,(R Z7522 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z285,Z4199,Z285,Z285⟩,⟨(R u71 Z1174 71),Z5271,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1984 7),Z6805,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2935 57),Z7712,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u74 Z473 74),Z4496,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R Z1471 u61 61),Z5514,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u107 (R Z2237 u105 105) 107),Z6970,(R u107 (R Z2237 u105 105) 107),(R u107 (R Z2237 u105 105) 107)⟩,Z3335⟩,⟨⟨(R u71 Z746 71),(R Z4806 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),Z5656,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2459,Z7306,Z2459,Z2459⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1074 u117 117),Z5014,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1859,Z6081,Z1859,Z1859⟩,⟨(R u52 (R u20 Z2682 20) 52),Z7584,(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩⟩,⟨⟨(R u7 Z315 7),Z4330,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5308 u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u71 Z2021 71),Z6832,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,(R Z7744 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z555,(R Z4579 u120 120),Z555,Z555⟩,⟨(R Z1521 u26 26),Z5545,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R Z2267 u43 43),Z7005,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3384⟩,⟨⟨Z788,(R Z4843 u76 76),Z788,Z788⟩,⟨Z1739,(R Z5694 u117 117),Z1739,Z1739⟩,⟨Z2491,Z7391,Z2491,Z2491⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3991 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1106,(R Z5054 u120 120),Z1106,Z1106⟩,⟨Z1924,Z6750,Z1924,Z1924⟩,⟨(R u62 Z2783 62),Z7608,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z333 71),Z4403,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5440 u120 120),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2061,Z6859,Z2061,Z2061⟩,⟨Z3107,Z7807,Z3107,Z3107⟩⟩,⟨⟨Z654,(R Z4695 u117 117),Z654,Z654⟩,⟨Z1591,Z5587,Z1591,Z1591⟩,⟨(R (R u109 Z2345 109) u125 125),Z7211,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3446⟩,⟨⟨(R u65 Z847 65),(R Z4884 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1759,Z5733,Z1759,Z1759⟩,⟨(R u121 Z2535 121),(R Z7444 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3725⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4055,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),Z5241,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1960,Z6785,Z1960,Z1960⟩,⟨(R u63 Z2836 63),Z7663,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4458 u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1386,Z5488,Z1386,Z1386⟩,⟨Z2173,Z6913,Z2173,Z2173⟩,(R u63 Z3229 63)⟩,⟨⟨(R u7 Z707 7),(R Z4745 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1641,(R Z5614 u120 120),Z1641,Z1641⟩,⟨(R u126 Z2390 126),(R Z7253 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3533⟩,⟨⟨(R Z913 u84 84),Z4930,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u107 Z1805 107),(R Z5771 u120 120),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2611 u122 122),Z7485,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u52 (R u20 Z986 20) 52),Z4989,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R u52 Z1835 52),(R Z5854 u120 120),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 (R u20 Z2670 20) 52),Z7535,(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩⟩,⟨⟨Z289,Z4235,Z289,Z289⟩,⟨(R u20 Z1189 20),Z5292,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u7 Z1992 7),Z6809,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),Z7717,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4506,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1485,Z5519,Z1485,Z1485⟩,⟨Z2242,Z6978,Z2242,Z2242⟩,Z3351⟩,⟨⟨Z758,(R (R Z4823 u76 76) u120 120),Z758,Z758⟩,⟨(R u65 Z1701 65),Z5661,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2475 u64 64),Z7337,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3884,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,(R Z5018 u120 120),Z1079,Z1079⟩,⟨(R Z1867 u116 116),Z6357,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u52 (R u20 Z2686 20) 52),(R Z7590 u28 28),(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩⟩,⟨⟨(R u71 Z320 71),Z4351,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5421,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2035,(R Z6839 u28 28),Z2035,Z2035⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7753 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z599,Z4655,Z599,Z599⟩,⟨(R u63 Z1560 63),Z5549,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u107 Z2273 107),Z7023,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3390⟩,⟨⟨Z800,(R Z4847 u76 76),Z800,Z800⟩,⟨Z1744,(R Z5699 u120 120),Z1744,Z1744⟩,⟨Z2498,Z7406,Z2498,Z2498⟩,Z3677⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4010 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,Z5212,Z1114,Z1114⟩,⟨Z1936,Z6755,Z1936,Z1936⟩,⟨(R u62 Z2790 62),Z7615,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4415,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1363 u28 28),Z5449,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2077 u120 120),Z6865,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z3120 u122 122),Z7822,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z676,Z4703,Z676,Z676⟩,⟨(R Z1604 u127 127),Z5593,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u62 Z2360 62),Z7222,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3455⟩,⟨⟨(R u65 Z854 65),(R Z4889 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1763,(R Z5739 u117 117),Z1763,Z1763⟩,⟨(R u121 Z2548 121),(R Z7448 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4074,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),Z5251,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1965,Z6790,Z1965,Z1965⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7690 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z369 71),Z4463,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1391,Z5494,Z1391,Z1391⟩,⟨(R (R Z2183 u105 105) u122 122),Z6925,(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z716 7),(R Z4749 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1651,(R Z5634 u117 117),Z1651,Z1651⟩,⟨Z2401,Z7267,Z2401,Z2401⟩,Z3575⟩,⟨⟨(R u20 Z926 20),Z4953,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1819,Z5777,Z1819,Z1819⟩,⟨(R u52 Z2620 52),Z7494,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3809,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z966 u84 84),Z4966,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u52 Z1824 52),(R Z5784 u117 117),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2656,Z7503,Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4103,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),Z5256,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1972,(R Z6796 u28 28),Z1972,Z1972⟩,⟨(R (R Z2877 u117 117) u127 127),Z7698,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z405 1),Z4485,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1427,Z5501,Z1427,Z1427⟩,⟨(R u107 Z2224 107),Z6942,(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z725 7),(R Z4777 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1656 u94 94),Z5641,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u109 Z2429 109),Z7283,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3873,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1050,(R Z4998 u117 117),Z1050,Z1050⟩,⟨Z1846,(R (R Z5863 u117 117) u120 120),Z1846,Z1846⟩,⟨(R u52 (R u20 Z2675 20) 52),Z7549,(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩⟩,⟨⟨Z294,Z4314,Z294,Z294⟩,⟨(R u20 Z1200 20),(R Z5299 u117 117),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u71 Z2007 71),Z6815,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2955 121),(R Z7733 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4535,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5529 u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2257,(R Z6992 u28 28),Z2257,Z2257⟩,Z3372⟩,⟨⟨Z776,(R Z4833 u76 76),Z776,Z776⟩,⟨Z1723,Z5670,Z1723,Z1723⟩,⟨Z2481,(R Z7356 u28 28),Z2481,Z2481⟩,Z3642⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3935,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1098,(R Z5039 u120 120),Z1098,Z1098⟩,⟨(R Z1893 u45 45),Z6581,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R Z2744 u61 61),(R Z7596 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z326 71),Z4363,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1277 121),Z5429,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2047,(R Z6847 u28 28),Z2047,Z2047⟩,⟨(R u121 Z3048 121),Z7777,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u109 Z629 109),Z4667,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u63 Z1572 63),Z5570,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2282,Z7193,Z2282,Z2282⟩,Z3430⟩,⟨⟨Z808,(R Z4861 u76 76),Z808,Z808⟩,⟨Z1752,Z5710,Z1752,Z1752⟩,⟨Z2503,Z7418,Z2503,Z2503⟩,Z3692⟩⟩,⟨⟨⟨Z163,(R Z4031 u76 76),Z163,Z163⟩,⟨(R Z1124 u94 94),Z5225,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1949,(R Z6769 u28 28),Z1949,Z1949⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7633 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z342 7),Z4427,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1372,Z5457,Z1372,Z1372⟩,⟨(R Z2082 u120 120),Z6875,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 Z3192 62),Z7843,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u74 Z683 74),(R Z4721 u120 120),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5601,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u62 Z2368 62),Z7241,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3471⟩,⟨⟨(R u90 Z895 90),(R Z4896 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1789 u43 43),Z5745,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2592,Z7463,Z2592,Z2592⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3829,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z973 20),Z4979,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u52 Z1828 52),Z5841,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2662 u116 116),Z7517,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z269,Z4115,Z269,Z269⟩,⟨(R u71 Z1169 71),(R Z5265 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1976,Z6801,Z1976,Z1976⟩,⟨(R u52 Z2897 52),Z7704,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u65 Z424 65),Z4492,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,Z5509,Z1461,Z1461⟩,⟨(R u107 Z2234 107),(R Z6961 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3322⟩,⟨⟨(R u71 Z740 71),(R Z4799 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1666 1),(R (R Z5647 u117 117) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u109 (R u107 Z2440 107) 109),Z7299,(R u109 (R u107 Z2440 107) 109),(R u109 (R u107 Z2440 107) 109)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3877,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1070,Z5006,Z1070,Z1070⟩,⟨Z1853,Z6037,Z1853,Z1853⟩,⟨(R u52 (R u20 Z2679 20) 52),Z7579,(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩⟩,⟨⟨Z298,Z4322,Z298,Z298⟩,⟨(R Z1229 u84 84),(R Z5304 u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2016 71),(R Z6829 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7741 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z540 u76 76),Z4566,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u62 Z1515 62),(R Z5539 u120 120),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2261,Z7001,Z2261,Z2261⟩,Z3378⟩,⟨⟨Z780,(R Z4838 u76 76),Z780,Z780⟩,⟨Z1732,(R Z5690 u120 120),Z1732,Z1732⟩,⟨Z2487,Z7383,Z2487,Z2487⟩,Z3651⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z3975 u76 76),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1102,(R Z5048 u120 120),Z1102,Z1102⟩,⟨(R u109 Z1902 109),(R Z6721 u28 28),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u62 Z2777 62),Z7604,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4380,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 (R u74 Z1317 74) 90),Z5436,(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨Z2055,Z6852,Z2055,Z2055⟩,⟨Z3071,Z7799,Z3071,Z3071⟩⟩,⟨⟨(R u109 Z644 109),Z4687,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1584,Z5579,Z1584,Z1584⟩,⟨(R u109 Z2336 109),(R Z7205 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3441⟩,⟨⟨(R u65 Z840 65),(R (R Z4865 u76 76) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1756,(R Z5714 u120 120),Z1756,Z1756⟩,⟨Z2507,(R Z7434 u28 28),Z2507,Z2507⟩,Z3712⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4042 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1129,Z5235,Z1129,Z1129⟩,⟨Z1954,Z6782,Z1954,Z1954⟩,⟨(R u63 Z2830 63),Z7653,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z362 71),Z4451,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1376,(R Z5469 u117 117),Z1376,Z1376⟩,⟨(R Z2159 u10 10),Z6909,(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u74 Z696 74),(R Z4734 u76 76),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1638,Z5610,Z1638,Z1638⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z7248 u28 28),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3527⟩,⟨⟨(R u90 Z908 90),Z4923,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1794,Z5768,Z1794,Z1794⟩,⟨(R (R Z2607 u116 116) u122 122),Z7471,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 (R u20 Z980 20) 52),Z4986,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R u52 Z1832 52),(R (R Z5847 u117 117) u120 120),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 Z2667 52),Z7531,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z286,Z4203,Z286,Z286⟩,⟨(R u71 Z1175 71),(R Z5273 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1986 7),Z6806,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2937 57),Z7713,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z4499 u117 117),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R Z1472 u61 61),Z5515,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u107 (R Z2238 u105 105) 107),(R Z6972 u28 28),(R u107 (R Z2238 u105 105) 107),(R u107 (R Z2238 u105 105) 107)⟩,Z3337⟩,⟨⟨(R u71 Z748 71),(R Z4811 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),Z5657,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2461,(R Z7322 u28 28),Z2461,Z2461⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1075 u117 117),Z5015,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1862,Z6289,Z1862,Z1862⟩,⟨(R u52 Z2683 52),Z7587,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u7 Z317 7),Z4342,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5310 u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u71 Z2022 71),Z6834,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7749 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z564,Z4582,Z564,Z564⟩,⟨Z1553,Z5546,Z1553,Z1553⟩,⟨(R u107 Z2269 107),Z7012,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3385⟩,⟨⟨Z794,(R Z4844 u76 76),Z794,Z794⟩,⟨Z1740,(R Z5695 u120 120),Z1740,Z1740⟩,⟨Z2493,Z7398,Z2493,Z2493⟩,Z3671⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3994 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,Z5208,Z1108,Z1108⟩,⟨Z1925,Z6751,Z1925,Z1925⟩,⟨(R u62 Z2786 62),Z7612,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z334,(R Z4407 u117 117),Z334,Z334⟩,⟨Z1341,Z5441,Z1341,Z1341⟩,⟨Z2067,Z6860,Z2067,Z2067⟩,⟨Z3116,Z7808,Z3116,Z3116⟩⟩,⟨⟨(R Z673 u10 10),(R Z4698 u120 120),(R Z673 u10 10),(R Z673 u10 10)⟩,⟨(R Z1601 u127 127),Z5588,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),Z7216,(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,Z3449⟩,⟨⟨(R u65 Z849 65),(R (R Z4885 u76 76) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1760,(R Z5734 u117 117),Z1760,Z1760⟩,⟨(R u121 Z2541 121),(R Z7445 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3727⟩⟩,⟨⟨⟨Z194,Z4063,Z194,Z194⟩,⟨(R u7 Z1139 7),Z5242,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1961,Z6786,Z1961,Z1961⟩,⟨(R u63 Z2839 63),Z7677,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4459 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1388,(R Z5490 u117 117),Z1388,Z1388⟩,⟨(R u74 Z2175 74),Z6920,(R u74 Z2175 74),(R u74 Z2175 74)⟩,(R u63 Z3230 63)⟩,⟨⟨(R u7 Z710 7),(R Z4746 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1642,Z5615,Z1642,Z1642⟩,⟨(R u126 Z2391 126),Z7260,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3534⟩,⟨⟨Z917,(R Z4934 u120 120),Z917,Z917⟩,⟨(R u107 Z1808 107),Z5772,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2612 u116 116) u122 122),Z7490,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u52 (R u20 Z989 20) 52),Z4991,(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z1836,Z5855,Z1836,Z1836⟩,⟨(R u52 Z2671 52),Z7539,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z290,(R Z4239 u117 117),Z290,Z290⟩,⟨Z1191,(R Z5294 u117 117),Z1191,Z1191⟩,⟨(R u7 Z1993 7),Z6810,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),Z7722,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4508,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1487,Z5525,Z1487,Z1487⟩,⟨Z2253,Z6979,Z2253,Z2253⟩,Z3352⟩,⟨⟨Z768,(R Z4824 u76 76),Z768,Z768⟩,⟨(R u65 Z1704 65),Z5665,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2477 u64 64),Z7338,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,Z5019,Z1082,Z1082⟩,⟨(R Z1868 u116 116),(R Z6493 u28 28),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2735,(R Z7591 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z321 71),(R Z4355 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5424,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2038,(R Z6840 u28 28),Z2038,Z2038⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7759 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z620,(R Z4659 u117 117),Z620,Z620⟩,⟨Z1564,Z5566,Z1564,Z1564⟩,⟨(R u107 Z2274 107),Z7026,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3422⟩,⟨⟨Z804,(R Z4852 u76 76),Z804,Z804⟩,⟨Z1746,Z5700,Z1746,Z1746⟩,⟨Z2499,Z7407,Z2499,Z2499⟩,Z3679⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4022 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1115,Z5215,Z1115,Z1115⟩,⟨Z1937,Z6757,Z1937,Z1937⟩,⟨(R u62 Z2792 62),Z7622,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4416,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1364 u28 28),(R Z5450 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2078,Z6866,Z2078,Z2078⟩,⟨(R (R Z3121 u116 116) u122 122),Z7823,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R Z677 u10 10),Z4704,(R Z677 u10 10),(R Z677 u10 10)⟩,⟨(R Z1605 u127 127),(R Z5594 u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u62 Z2362 62),Z7223,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3456⟩,⟨⟨(R u65 Z856 65),(R (R Z4890 u76 76) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1764,(R Z5740 u120 120),Z1764,Z1764⟩,⟨(R Z2556 u117 117),(R Z7449 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4079,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),Z5252,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1966,Z6792,Z1966,Z1966⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7691 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z370 71),Z4464,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1392,(R Z5496 u120 120),Z1392,Z1392⟩,⟨(R u107 Z2220 107),Z6926,(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z719 7),(R Z4769 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1652,(R Z5635 u120 120),Z1652,Z1652⟩,⟨(R u63 Z2409 63),Z7268,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3578⟩,⟨⟨Z954,Z4954,Z954,Z954⟩,⟨Z1820,(R Z5779 u117 117),Z1820,Z1820⟩,⟨(R u52 Z2623 52),Z7496,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3803⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31186 ok31186)
