import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s41131 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162439) (lf 90117) (lf 90117)) (node (lf 2617548835) (lf 9150611967044938924060) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 1035953265466703962) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13134604257418382426180) (lf 7674593214670058078230) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 79791760605864921497911300) (lf 3375481) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 33538393350157) (lf 8412580083304722071596) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679437) (lf 7969687068957837836296) (lf 1679437) (lf 1679437)) (node (lf 7315742765) (lf 8191246169420499304480) (lf 7315742765) (lf 7315742765))) (node (node (lf 5436088337) (lf 900825487650652224) (lf 5436088337) (lf 5436088337)) (node (lf 1507492) (lf 9150548930943806783542) (lf 1507492) (lf 1507492)) (node (lf 6107603027) (lf 8781623031379431981064) (lf 6107603027) (lf 6107603027)) (node (lf 974935) (lf 8781623053369664536624) (lf 974935) (lf 974935))) (node (node (lf 10404098780955983101962) (lf 7895981168451274506268) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 141300197744825) (lf 125357748158536) (lf 141300197744825) (lf 141300197744825)) (node (lf 8120901719) (lf 828744804740546580) (lf 8120901719) (lf 8120901719)) (lf 3244303))) (node (node (node (lf 1204359) (lf 3178833) (lf 1204359) (lf 1204359)) (node (lf 10773348921001831055364) (lf 1053942375476805672) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1646665) (lf 666609718516678668) (lf 1646665) (lf 1646665)) (node (lf 13208400242012121219142) (lf 7674728322658879438870) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 42334217805837) (lf 3359103) (lf 42334217805837) (lf 42334217805837)) (node (lf 792728653582860428) (lf 9150503889449974857772) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130306155323589) (lf 7231862342004387381256) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927759) (lf 7674728330355460833316) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812127763) (lf 13690830859) (lf 1812127763) (lf 1812127763)) (node (lf 135802505339063) (lf 109964048269376) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311307530389) (lf 8781316788803793485836) (lf 119311307530389) (lf 119311307530389)) (node (lf 206716307144792) (lf 999917876880851032) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 88521223397525) (lf 7527136358968959959068) (lf 88521223397525) (lf 88521223397525)) (node (lf 5570617411) (lf 8486466156383682871372) (lf 5570617411) (lf 5570617411)) (node (lf 52232909905995) (lf 8191075026037589147668) (lf 52232909905995) (lf 52232909905995)) (lf 3375389))) (node (node (node (lf 2483134469) (lf 3473755) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952419553286) (lf 954875276826345512) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 119311039013063) (lf 5534689829625983565832) (lf 119311039013063) (lf 119311039013063)) (node (lf 135805189808295) (lf 999900282681540634) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7527046286980775231620) (lf 94567328481320) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702699) (lf 128654404042796) (lf 11879702699) (lf 11879702699)) (node (lf 5302214727) (lf 7305703361494888349704) (lf 5302214727) (lf 5302214727)) (node (lf 17248936113) (lf 909828290939273254) (lf 17248936113) (lf 17248936113))) (node (node (lf 14295474325) (lf 1106010) (lf 14295474325) (lf 14295474325)) (node (lf 136352328261814) (lf 8634031095177303195712) (lf 136352328261814) (lf 136352328261814)) (node (lf 48934106488855) (lf 6493974566855176880140) (lf 48934106488855) (lf 48934106488855)) (node (lf 1941725) (lf 7969930297422576746566) (lf 1941725) (lf 1941725))) (node (node (lf 2214846491) (lf 9150485866255372320796) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 117661971955796) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832738461) (lf 972878684514615316) (lf 14832738461) (lf 14832738461)) (lf 3457321))) (node (node (node (lf 1105927) (lf 3457383) (lf 1105927) (lf 1105927)) (node (lf 1333091880732491784) (lf 16643981352) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1663051) (lf 5903633718300100444168) (lf 1663051) (lf 1663051)) (node (lf 13355938164705535475754) (lf 7969786161343779700768) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1302663) (lf 954857684640038923) (lf 1302663) (lf 1302663)) (node (lf 26941055115281) (lf 109963377180726) (lf 26941055115281) (lf 26941055115281)) (node (lf 8781650092566125297862) (lf 7453367386077380771848) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 811091) (lf 999900283755282474) (lf 811091) (lf 811091))) (node (node (lf 7896026205551422750854) (lf 774704900767809564) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575599) (lf 7822338331533634011208) (lf 12953575599) (lf 12953575599)) (node (lf 118211661586583) (lf 855785093665898508) (lf 118211661586583) (lf 118211661586583)) (lf 3350935)) (node (node (lf 14966579355) (lf 963856088204754972) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289221) (lf 8634112170965712289876) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181475939) (lf 7453178242589612261398) (lf 7181475939) (lf 7181475939)) (lf 3359031)))) (node (node (node (node (lf 286731) (lf 3293511) (lf 286731) (lf 286731)) (node (lf 6644097059) (lf 954857684640038952) (lf 6644097059) (lf 6644097059)) (node (lf 118210990497987) (lf 1117019159478976602) (lf 118210990497987) (lf 118210990497987)) (node (lf 13134604257418382180388) (lf 7305703369191469744150) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 109960357789828) (lf 3473785) (lf 109960357789828) (lf 109960357789828)) (node (lf 90673421238059478307651596) (lf 7527172396562072010796) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388872717) (lf 6493974564656153624584) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941739) (lf 8191291205416773091360) (lf 1941739) (lf 1941739))) (node (node (lf 11879456909) (lf 963880280480464968) (lf 11879456909) (lf 11879456909)) (node (lf 12349374612) (lf 1053942375477100598) (lf 12349374612) (lf 12349374612)) (node (lf 14295916691) (lf 6051198665889813790732) (lf 14295916691) (lf 14295916691)) (node (lf 7986667575) (lf 936856486981271620) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361555) (lf 8486276978811053899804) (lf 10537361555) (lf 10537361555)) (node (lf 141300197695665) (lf 8486529204579442917448) (lf 141300197695665) (lf 141300197695665)) (node (lf 8120901705) (lf 7969669061156398088212) (lf 8120901705) (lf 8120901705)) (lf 3277077))) (node (node (node (lf 1335435) (lf 3342673) (lf 1335435) (lf 1335435)) (node (lf 11611185285) (lf 105559156588584) (lf 11611185285) (lf 11611185285)) (node (lf 48933703852103) (lf 5682227753418909384712) (lf 48933703852103) (lf 48933703852103)) (node (lf 15504007367) (lf 7674755344256643710998) (lf 15504007367) (lf 15504007367))) (node (node (lf 81000834017453136398098442) (lf 3473791) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1062946280693858444) (lf 8412670155297269645356) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130305886822541) (lf 6272640657369000624136) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943823) (lf 7969930278730879074340) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403111059) (lf 963886877550231636) (lf 10403111059) (lf 10403111059)) (node (lf 105015642742935) (lf 9150485886046581620800) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510599237829) (lf 7231799293808627335180) (lf 121510599237829) (lf 121510599237829)) (node (lf 136905775325369) (lf 7969876249829001691198) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 121506572230805) (lf 105563585773596) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161584323) (lf 1035940071327088716) (lf 14161584323) (lf 14161584323)) (node (lf 12765570287955624935450) (lf 7231871355800711905300) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3195173))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 819750800901554310) (lf 1117004865827602472) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13490512009) (lf 6124985639985762959368) (lf 13490512009) (lf 13490512009)) (node (lf 2040039) (lf 7969732118148251156512) (lf 2040039) (lf 2040039))) (node (node (lf 385055) (lf 116557292929064) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 9150611975841031946284) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 882806691161735176) (lf 7449731143) (lf 7449731143)) (node (lf 15906513073) (lf 1071957877524906022) (lf 15906513073) (lf 15906513073))) (node (node (lf 3691175955) (lf 15301927012) (lf 3691175955) (lf 3691175955)) (node (lf 12752076954) (lf 8486466149786613104704) (lf 12752076954) (lf 12752076954)) (node (lf 103367511432038939215151126) (lf 7453205258689818394636) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 210014640652350) (lf 8191291228506517274698) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 2080595991) (lf 112160655638556) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853827) (lf 14227816532) (lf 117111478853827) (lf 117111478853827)) (node (lf 6376087631) (lf 7969876226739257507860) (lf 6376087631) (lf 6376087631)) (lf 3309867))) (node (node (node (lf 581639) (lf 3457387) (lf 581639) (lf 581639)) (node (lf 11745468587) (lf 7527091331768779194412) (lf 11745468587) (lf 11745468587)) (node (lf 99739700883462732043010058) (lf 6493929528659879837704) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411962059) (lf 891813892027105312) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695903) (lf 11543085067) (lf 1695903) (lf 1695903)) (node (lf 11215908654132681342992) (lf 918834385582129206) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1513254010252525584) (lf 8781532959386884407304) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2023635) (lf 972878686393663536) (lf 2023635) (lf 2023635))) (node (node (lf 2214780937) (lf 954848888546983964) (lf 2214780937) (lf 2214780937)) (node (lf 12819292335) (lf 8486421118188385828936) (lf 12819292335) (lf 12819292335)) (node (lf 9076798002144061571270) (lf 936849886958714892) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178761)) (node (node (lf 1318945) (lf 9150548916650155622428) (lf 1318945) (lf 1318945)) (node (lf 7822338331541218279556) (lf 1117010363385856086) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504023779) (lf 828750302432985110) (lf 15504023779) (lf 15504023779)) (lf 3309887)))) (node (node (node (node (lf 548899) (lf 3162443) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 1026915279751708712) (lf 11476983971) (lf 11476983971)) (node (lf 118211393151171) (lf 136354743648356) (lf 118211393151171) (lf 118211393151171)) (node (lf 15906676933) (lf 882806692101259286) (lf 15906676933) (lf 15906676933))) (node (node (lf 221195) (lf 3219847) (lf 221195) (lf 221195)) (node (lf 97318390292621) (lf 8486403088396713525292) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301387) (lf 7453205256490795139080) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941733) (lf 8781650066171335786528) (lf 1941733) (lf 1941733))) (node (node (lf 14026940553) (lf 1035937874518523976) (lf 14026940553) (lf 14026940553)) (node (lf 34638307581975) (lf 128655075131446) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 828743704692031500) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 936857586492899398) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888236565) (lf 7822239228152575868956) (lf 18143888236565) (lf 18143888236565)) (node (lf 1153027620231119024) (lf 954875277229064268) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 136903762026697) (lf 7305604288900155785236) (lf 136903762026697) (lf 136903762026697)) (lf 3293463))) (node (node (node (lf 1597603) (lf 3473749) (lf 1597603) (lf 1597603)) (node (lf 1026915284114751620) (lf 918844280247222312) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120437257) (lf 6272523563778688778248) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 6125039693076896153626) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552868493) (lf 117656804573195) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228259887) (lf 117659287601196) (lf 4228259887) (lf 4228259887)) (node (lf 8707854109071898132620) (lf 7453232278088559411208) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407411994831) (lf 7305676356389798494246) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1220629) (lf 1026937269984591883) (lf 1220629) (lf 1220629)) (node (lf 1107989974287311014) (lf 8486421113790339317824) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 990910679573217476) (lf 8191029985643268849676) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16711884985) (lf 7674737355146901635140) (lf 16711884985) (lf 16711884985))) (node (node (lf 121506840682637) (lf 9150449837458353291292) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235342531) (lf 128656551526476) (lf 15235342531) (lf 15235342531)) (node (lf 6241869909) (lf 7231889370199221420052) (lf 6241869909) (lf 6241869909)) (lf 3211559))) (node (node (node (lf 13221568645) (lf 3391845) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 1117009263874179112) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564270277) (lf 7231790284410349322248) (lf 14564270277) (lf 14564270277)) (node (lf 1876169) (lf 828753601639006240) (lf 1876169) (lf 1876169))) (node (node (lf 1187979) (lf 1105960) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 864791190053584950) (lf 16040452263) (lf 16040452263)) (node (lf 14966989007) (lf 972878683709308936) (lf 14966989007) (lf 14966989007)) (node (lf 17248690353) (lf 8191237165519779430438) (lf 17248690353) (lf 17248690353))) (node (node (lf 84023517546408279781031942) (lf 15704342535) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362575901) (lf 1035933474257322048) (lf 4362575901) (lf 4362575901)) (node (lf 122610110881991) (lf 828753600296828940) (lf 122610110881991) (lf 122610110881991)) (lf 17249018049)) (node (node (lf 6375596055) (lf 9150503880653881835548) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182403) (lf 1117009263874228308) (lf 125908377182403) (lf 125908377182403)) (node (lf 14967029966) (lf 7969885233938512265236) (lf 14967029966) (lf 14967029966)) (lf 3457325))) (node (node (node (lf 1630343) (lf 3285391) (lf 1630343) (lf 1630343)) (node (lf 15772016811) (lf 8633895976193365557292) (lf 15772016811) (lf 15772016811)) (node (lf 129206509478091) (lf 7453160220494521352200) (lf 129206509478091) (lf 129206509478091)) (node (lf 1071986469458690250) (lf 999900283084193824) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1140957193) (lf 900819990092513334) (lf 1140957193) (lf 1140957193)) (node (lf 12953460911) (lf 954863182601158710) (lf 12953460911) (lf 12953460911)) (node (lf 14027448521) (lf 8781541966586139164680) (lf 14027448521) (lf 14027448521)) (node (lf 958565) (lf 7674728336952530599984) (lf 958565) (lf 958565))) (node (node (lf 5972959253) (lf 1035913683047612444) (lf 5972959253) (lf 5972959253)) (node (lf 35738356260897) (lf 8486457146985404858440) (lf 35738356260897) (lf 35738356260897)) (node (lf 9076798002144061472918) (lf 7969876222341210996748) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3178765)) (node (node (lf 106113677910173) (lf 1053928081825939484) (lf 106113677910173) (lf 106113677910173)) (node (lf 8412670172896167501956) (lf 136353804124246) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15772475619) (lf 7674566193072293806102) (lf 15772475619) (lf 15772475619)) (lf 3440961)))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 918834384642424872) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 8634112179761805312100) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1062975421309026468) (lf 999900282413105174) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1269899) (lf 3441021) (lf 1269899) (lf 1269899)) (node (lf 130303739125901) (lf 112161729380396) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871749) (lf 8781370829800298774536) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676909) (lf 7969759141945038684196) (lf 15906676909) (lf 15906676909))) (node (node (lf 7674638256168252833928) (lf 954875276826345483) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437512784544503578646) (lf 9150639002936354357302) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 102762974726246480931749908) (lf 7453151215494289850380) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2039929) (lf 936859785516154954) (lf 2039929) (lf 2039929))) (node (node (lf 51129505521677) (lf 8412535038512355262492) (lf 51129505521677) (lf 51129505521677)) (node (lf 1597507) (lf 8634031101774372962380) (lf 1597507) (lf 1597507)) (node (lf 1117012018962530504) (lf 7231844334202947633172) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3195163))) (node (node (node (lf 1409359877) (lf 3424599) (lf 1409359877) (lf 1409359877)) (node (lf 56628540153895) (lf 13422362664) (lf 56628540153895) (lf 56628540153895)) (node (lf 12101460473106039078920) (lf 7305541231908302716936) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 131407143526599) (lf 7305631313796454940698) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112711552966797) (lf 85767946993675) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468971) (lf 1035922479141044268) (lf 7449468971) (lf 7449468971)) (node (lf 5436465227) (lf 8781397851398063046664) (lf 5436465227) (lf 5436465227)) (node (lf 2105583) (lf 8781442903887011250214) (lf 2105583) (lf 2105583))) (node (node (lf 117108525670547) (lf 14362001419) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526455) (lf 954868680159297600) (lf 12953526455) (lf 12953526455)) (node (lf 990910679573102740) (lf 7231817308207136849932) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 761917) (lf 8191327254005001420868) (lf 761917) (lf 761917))) (node (node (lf 990879889489084556) (lf 109961632350236) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1613893) (lf 9150611993433217990732) (lf 1613893) (lf 1613893)) (node (lf 6241820701) (lf 7674638249566820237332) (lf 6241820701) (lf 6241820701)) (lf 3326247))) (node (node (node (lf 11074183301) (lf 3539301) (lf 11074183301) (lf 11074183301)) (node (lf 26940786647049) (lf 136347495645224) (lf 26940786647049) (lf 26940786647049)) (node (lf 119311039013001) (lf 7969660047360073564168) (lf 119311039013001) (lf 119311039013001)) (node (lf 1925227) (lf 8191102054232423186464) (lf 1925227) (lf 1925227))) (node (node (lf 1695889) (lf 126453166161960) (lf 1695889) (lf 1695889)) (node (lf 26941189365801) (lf 9150449851752004452406) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040714443) (lf 7305766411889671651336) (lf 16040714443) (lf 16040714443)) (node (lf 958515) (lf 7969930279830390702118) (lf 958515) (lf 958515))) (node (node (lf 819742003734659206) (lf 16643981323) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362592287) (lf 126456722931776) (lf 4362592287) (lf 4362592287)) (node (lf 119311441649815) (lf 7969759128750899150860) (lf 119311441649815) (lf 119311441649815)) (lf 3195139)) (node (node (lf 12819112095) (lf 8412670146501176623132) (lf 12819112095) (lf 12819112095)) (node (lf 125908377215173) (lf 136353669906516) (lf 125908377215173) (lf 125908377215173)) (node (lf 122609909481630) (lf 7969930269934786052116) (lf 122609909481630) (lf 122609909481630)) (lf 3211569))) (node (node (node (lf 4899020805) (lf 3359091) (lf 4899020805) (lf 4899020805)) (node (lf 26941055131685) (lf 7822284272944942678060) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634004080183119200394) (lf 8781325793804024987656) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1071985919098699946) (lf 7969876233336327274528) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 2214731785) (lf 12214919222) (lf 2214731785) (lf 2214731785)) (node (lf 12953460881) (lf 9150539923744552026166) (lf 12953460881) (lf 12953460881)) (node (lf 14027399313) (lf 7969930263337716285448) (lf 14027399313) (lf 14027399313)) (node (lf 8121147495) (lf 7969885249331675054128) (lf 8121147495) (lf 8121147495))) (node (node (lf 1261056275651919880) (lf 7084324429206577840156) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1441187619047604256) (lf 8486466154184659615816) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 66526426882133) (lf 8191327223218675843084) (lf 66526426882133) (lf 66526426882133)) (lf 3293453)) (node (node (lf 105563922088092) (lf 128653330300956) (lf 105563922088092) (lf 105563922088092)) (node (lf 56630687899719) (lf 15301640282) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772442787) (lf 6493992586751244533782) (lf 15772442787) (lf 15772442787)) (lf 3547567))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 8634112140179386712092) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768226848774) (lf 1053967664244621402) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13134604257418382426148) (lf 7969741119849947774998) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 79174032212100) (lf 3408249) (lf 79174032212100) (lf 79174032212100)) (node (lf 59926672416781) (lf 8486367059599694495788) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388921925) (lf 6051252706886319079432) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315693645) (lf 7674755349754201849888) (lf 7315693645) (lf 7315693645))) (node (node (lf 5436219409) (lf 12886007872) (lf 5436219409) (lf 5436219409)) (node (lf 1507476) (lf 12214550582) (lf 1507476) (lf 1507476)) (node (lf 6107619411) (lf 5534689831825006821388) (lf 6107619411) (lf 6107619411)) (node (lf 974903) (lf 972881985465417790) (lf 974903) (lf 974903))) (node (node (lf 85232590831888008332066826) (lf 774704903854850076) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691323553) (lf 126457259802696) (lf 106115691323553) (lf 106115691323553)) (node (lf 66526426865737) (lf 7231799298206673846292) (lf 66526426865737) (lf 66526426865737)) (lf 3260687))) (node (node (node (lf 1335431) (lf 3211601) (lf 1335431) (lf 1335431)) (node (lf 11611185315) (lf 1116992771199516712) (lf 11611185315) (lf 11611185315)) (node (lf 44535120453701) (lf 101165808132128) (lf 44535120453701) (lf 44535120453701)) (node (lf 13208400242012121219110) (lf 7969876227838769135638) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 80999653353768227677749252) (lf 3383707) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693907620) (lf 7896161321232462676012) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912724033677) (lf 7305649318299359805448) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927727) (lf 7969876235535350530084) (lf 7449927727) (lf 7449927727))) (node (node (lf 10134659219) (lf 13691347020) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 8412616123096857378880) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330785989) (lf 6051207673089068548108) (lf 121510330785989) (lf 121510330785989)) (node (lf 17249018103) (lf 1071975470918910040) (lf 17249018103) (lf 17249018103))) (node (node (lf 88521223397517) (lf 7822284264148849655836) (lf 88521223397517) (lf 88521223397517)) (node (lf 6644359235) (lf 9150548943038434689100) (lf 6644359235) (lf 6644359235)) (node (lf 52232909840411) (lf 7305649324896429572116) (lf 52232909840411) (lf 52232909840411)) (lf 3391773))) (node (node (node (lf 4630618117) (lf 3490139) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 112156226453544) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027399367) (lf 5682263782215928414216) (lf 14027399367) (lf 14027399367)) (node (lf 9076870067985174806694) (lf 7305793443383040573466) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 253969) (lf 100059182333963) (lf 253969) (lf 253969)) (node (lf 11879702695) (lf 136350985551916) (lf 11879702695) (lf 11879702695)) (node (lf 6375989323) (lf 7674638242969750470664) (lf 6375989323) (lf 6375989323)) (node (lf 16040730801) (lf 936849888703545382) (lf 16040730801) (lf 16040730801))) (node (node (lf 14295408773) (lf 737291) (lf 14295408773) (lf 14295408773)) (node (lf 12819194011) (lf 9150539929242110165056) (lf 12819194011) (lf 12819194011)) (node (lf 47834326425623) (lf 828750301761896460) (lf 47834326425623) (lf 47834326425623)) (node (lf 17181802716) (lf 8781587036667273412678) (lf 17181802716) (lf 17181802716))) (node (node (lf 2214846487) (lf 7822338307344378200092) (lf 2214846487) (lf 2214846487)) (node (lf 97926090784102505085681668) (lf 8412679184486756958292) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 121510263619740) (lf 7305793440084505690132) (lf 121510263619740) (lf 121510263619740)) (lf 3522857))) (node (node (node (lf 73735) (lf 3359083) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 1117018059967332392) (lf 1400875) (lf 1400875)) (node (lf 58829174317131) (lf 6051207670890045292552) (lf 58829174317131) (lf 58829174317131)) (node (lf 13355929156955920744490) (lf 8191147090228696973344) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1433735) (lf 94564040146955) (lf 1433735) (lf 1433735)) (node (lf 35737416572945) (lf 8486403093894271664182) (lf 35737416572945) (lf 35737416572945)) (node (lf 1712209) (lf 7674728314962298044424) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 7674737340853250474026) (lf 679987) (lf 679987))) (node (node (lf 2214780949) (lf 864776894657396764) (lf 2214780949) (lf 2214780949)) (node (lf 12953575583) (lf 7896125307828606435400) (lf 12953575583) (lf 12953575583)) (node (lf 135804653068487) (lf 882806691430170636) (lf 135804653068487) (lf 135804653068487)) (lf 3449251)) (node (node (lf 12819095703) (lf 117658213859356) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311429) (lf 9150621005030519259220) (lf 125907840311429) (lf 125907840311429)) (node (lf 7181492323) (lf 7969687076654419230742) (lf 7181492323) (lf 7181492323)) (lf 3424567)))) (node (node (node (node (lf 548875) (lf 3342663) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 963864884028997672) (lf 11208532131) (lf 11208532131)) (node (lf 118211393167559) (lf 1117021358502264922) (lf 118211393167559) (lf 118211393167559)) (node (lf 15369789637) (lf 7674638250666331865110) (lf 15369789637) (lf 15369789637))) (node (node (lf 109960827576454) (lf 3506553) (lf 109960827576454) (lf 109960827576454)) (node (lf 90673421238057828838834188) (lf 7822320301741961707564) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132458639373) (lf 828750301493461000) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906726117) (lf 8781587015776552484896) (lf 15906726117) (lf 15906726117))) (node (node (lf 14026940557) (lf 109960223211592) (lf 14026940557) (lf 14026940557)) (node (lf 1499191) (lf 1116992771199811638) (lf 1499191) (lf 1499191)) (node (lf 14430134467) (lf 6124985642184786214924) (lf 14430134467) (lf 14430134467)) (node (lf 16712130791) (lf 972885284000301124) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671579283) (lf 8633850931400998748188) (lf 10671579283) (lf 10671579283)) (node (lf 141300197695649) (lf 8634103157169387765832) (lf 141300197695649) (lf 141300197695649)) (node (lf 119311441764553) (lf 6125012668180596998164) (lf 119311441764553) (lf 119311441764553)) (lf 3162391))) (node (node (node (lf 1597579) (lf 3375445) (lf 1597579) (lf 1597579)) (node (lf 15369347237) (lf 12885426216) (lf 15369347237) (lf 15369347237)) (node (lf 44535120453641) (lf 5903588682303826657288) (lf 44535120453641) (lf 44535120453641)) (node (lf 15504007335) (lf 7969930271034297679894) (lf 15504007335) (lf 15504007335))) (node (node (lf 95117487743109) (lf 3506559) (lf 95117487743109) (lf 95117487743109)) (node (lf 1433647) (lf 8486457131592242069548) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 828753600028393480) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943791) (lf 8191327236412815376420) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161207443) (lf 116554273030155) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322647) (lf 7822338327135587500096) (lf 135802505322647) (lf 135802505322647)) (node (lf 121510599237781) (lf 7453160222693544607756) (lf 121510599237781) (lf 121510599237781)) (node (lf 17249018073) (lf 7969885257028256448574) (lf 17249018073) (lf 17249018073))) (node (node (lf 121506572230797) (lf 8412580074508629049372) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235326147) (lf 1053954470105006156) (lf 15235326147) (lf 15235326147)) (node (lf 12765561280206010400794) (lf 7305658332095684329492) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3227941))) (node (node (node (lf 9463472261) (lf 3342687) (lf 9463472261) (lf 9463472261)) (node (lf 1035923583015338118) (lf 116554273030184) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311039013061) (lf 6493920521460625080328) (lf 119311039013061) (lf 119311039013061)) (node (lf 1892553) (lf 8191093047033168429088) (lf 1892553) (lf 1892553))) (node (node (lf 647199) (lf 116553870016523) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 9150638997438796218412) (lf 12819226795) (lf 12819226795)) (node (lf 7449862223) (lf 891813890416492552) (lf 7449862223) (lf 7449862223)) (node (lf 2105553) (lf 7305793449980110340134) (lf 2105553) (lf 2105553))) (node (node (lf 3691241495) (lf 15301640203) (lf 3691241495) (lf 3691241495)) (node (lf 1392794) (lf 9150548936441364922432) (lf 1392794) (lf 1392794)) (node (lf 122610110882003) (lf 7969714092754625363980) (lf 122610110882003) (lf 122610110882003)) (node (lf 210014640521278) (lf 8781650096957661364312) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 4228112411) (lf 8412634117704157593628) (lf 4228112411) (lf 4228112411)) (node (lf 125907571876035) (lf 1026937269984641108) (lf 125907571876035) (lf 125907571876035)) (node (lf 6376087583) (lf 8781532965983954173972) (lf 6376087583) (lf 6376087583)) (lf 3326251))) (node (node (node (lf 1122439) (lf 3506539) (lf 1122439) (lf 1122439)) (node (lf 11611234467) (lf 819749696221659180) (lf 11611234467) (lf 11611234467)) (node (lf 99740291179273090748661770) (lf 828744803935240200) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411962027) (lf 909828290536620064) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695919) (lf 1026915279751708683) (lf 1695919) (lf 1695919)) (node (lf 11215908654132681310224) (lf 112162400469046) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1513254010252492816) (lf 7674737322161552801800) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1859795) (lf 999900284157935664) (lf 1859795) (lf 1859795))) (node (node (lf 5972959255) (lf 85767947091996) (lf 5972959255) (lf 5972959255)) (node (lf 12819292319) (lf 8633995070778330677320) (lf 12819292319) (lf 12819292319)) (node (lf 8191327264458147414166) (lf 999900281742016524) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3227913)) (node (node (lf 4362346527) (lf 10469720092) (lf 4362346527) (lf 4362346527)) (node (lf 8412634141899923931268) (lf 125358687682646) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772459235) (lf 7231844335302459260950) (lf 15772459235) (lf 15772459235)) (lf 3350935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195211) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 1053936877918584872) (lf 15235080355) (lf 15235080355)) (node (lf 127008023044291) (lf 128658296356966) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906676901) (lf 891813891356016662) (lf 15906676901) (lf 15906676901))) (node (node (lf 352267) (lf 3375485) (lf 352267) (lf 352267)) (node (lf 130304007577771) (lf 8633977040986658373676) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323595) (lf 7674566185375712411656) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941709) (lf 828753601907441700) (lf 1941709) (lf 1941709))) (node (node (lf 11879587985) (lf 1053952273028038728) (lf 11879587985) (lf 11879587985)) (node (lf 65424633159703) (lf 136351656640566) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632900) (lf 7010429357724455305228) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577781943) (lf 972886383511928902) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888236557) (lf 7896026204447548293148) (lf 18143888236557) (lf 18143888236557)) (node (lf 1153027620231119008) (lf 116561923440716) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1117012018962530504) (lf 6125039689778361270292) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3424537))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 954873077803057192) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 6493884492663606050824) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781959) (lf 6493974574551758274586) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293049477) (lf 1105931) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449485359) (lf 9150548925446248644652) (lf 7449485359) (lf 7449485359)) (node (lf 8707854107422429315212) (lf 7674593206973476683784) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1076488969238724782) (lf 828759099599880230) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5704491029) (lf 1035944471588290644) (lf 5704491029) (lf 5704491029)) (node (lf 1107989974287310998) (lf 8633995066380284166208) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 990910679573217428) (lf 5903651734897633214476) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1153058410315055288) (lf 7969885260326791331908) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 121506572181645) (lf 7527172387765978988572) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161633475) (lf 136353133035596) (lf 14161633475) (lf 14161633475)) (node (lf 6241869901) (lf 7453250299084138692628) (lf 6241869901) (lf 6241869901)) (lf 3227943))) (node (node (node (lf 10000375941) (lf 3424613) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663461) (lf 1117010363385823272) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502109321) (lf 7305577260705321746440) (lf 119310502109321) (lf 119310502109321)) (node (lf 16711983305) (lf 7305658338692754096160) (lf 16711983305) (lf 16711983305))) (node (node (lf 1187975) (lf 327691) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 105565330604086) (lf 16040583343) (lf 16040583343)) (node (lf 16040730831) (lf 999900281473581064) (lf 16040730831) (lf 16040730831)) (node (lf 1153052362329948336) (lf 7674737338654227218470) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 118208171532435) (lf 15704580202) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094009373) (lf 1053947873035239488) (lf 4094009373) (lf 4094009373)) (node (lf 135804653084887) (lf 7453232280287582666764) (lf 135804653084887) (lf 135804653084887)) (lf 2105537)) (node (node (lf 6375858207) (lf 7896161312436369653788) (lf 6375858207) (lf 6375858207)) (node (lf 117111747322053) (lf 125358553464916) (lf 117111747322053) (lf 117111747322053)) (node (lf 122609909481630) (lf 8781541973183208931348) (lf 122609909481630) (lf 122609909481630)) (lf 3506477))) (node (node (node (lf 1122313) (lf 3309935) (lf 1122313) (lf 1122313)) (node (lf 15771984035) (lf 9150404810258172526636) (lf 15771984035) (lf 15771984035)) (node (lf 129206375243971) (lf 7674521149379438624776) (lf 129206375243971) (lf 129206375243971)) (node (lf 1071986469458690218) (lf 7969849211738563002400) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 2214731789) (lf 954863185621057590) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 116560447045686) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027432137) (lf 7674755336560062316552) (lf 14027432137) (lf 14027432137)) (node (lf 958549) (lf 7969876242132420296752) (lf 958549) (lf 958549))) (node (node (lf 5972860937) (lf 1053928081825529884) (lf 5972860937) (lf 5972860937)) (node (lf 35738356162593) (lf 8634031099575349706824) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076798001593970114710) (lf 7674737324360576057356) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195149)) (node (node (lf 106113677893777) (lf 1116978477548650524) (lf 106113677893777) (lf 106113677893777)) (node (lf 1630279) (lf 8486529212276024311894) (lf 1630279) (lf 1630279)) (node (lf 15504007363) (lf 7969714098252183502870) (lf 15504007363) (lf 15504007363)) (lf 3473729)))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 100061598367784) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466154191170060422) (lf 9150621013826612281444) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 7969849206241004863510) (lf 1892455) (lf 1892455))) (node (node (lf 1400971) (lf 3473789) (lf 1400971) (lf 1400971)) (node (lf 97318390243469) (lf 8412634126500250615852) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 6272631650169745866760) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906480301) (lf 828759099465662500) (lf 15906480301) (lf 15906480301))) (node (node (lf 1204243) (lf 963882476215304203) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503480342) (lf 7527172407557188288576) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 102762974726248130400518164) (lf 7674512144379207122956) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1693419988264583256) (lf 999910180299456586) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 85837127663781805736280084) (lf 8633895967397272535068) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4765294659) (lf 9150539935839179931724) (lf 4765294659) (lf 4765294659)) (node (lf 136354006221000) (lf 7305631310497920057364) (lf 136354006221000) (lf 136354006221000)) (lf 3244315))) (node (node (node (lf 2483101701) (lf 3359067) (lf 2483101701) (lf 2483101701)) (node (lf 56628540137507) (lf 1026930672914726952) (lf 56628540137507) (lf 56628540137507)) (node (lf 114912455614661) (lf 7453115184498247565320) (lf 114912455614661) (lf 114912455614661)) (node (lf 127008828350631) (lf 7453205266386399789082) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 6346382602072256233604) (lf 10470088732) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 1116987273641672748) (lf 4228243495) (lf 4228243495)) (node (lf 5436465223) (lf 6494019600652427411464) (lf 5436465223) (lf 5436465223)) (node (lf 1958097) (lf 855785095410728998) (lf 1958097) (lf 1958097))) (node (node (lf 14295408787) (lf 1026938369496236043) (lf 14295408787) (lf 14295408787)) (node (lf 16711622839) (lf 116561118134336) (lf 16711622839) (lf 16711622839)) (node (lf 1761367) (lf 7305604284502109274124) (lf 1761367) (lf 1761367)) (node (lf 1711431637323710524) (lf 8781623064364780814404) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 990878240020267148) (lf 8412616103305648078876) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 46734412161093) (lf 8634112166567665778764) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241755165) (lf 855785094202769428) (lf 6241755165) (lf 6241755165)) (lf 3375401))) (node (node (node (lf 13221666949) (lf 3359079) (lf 13221666949) (lf 13221666949)) (node (lf 1333091880732508196) (lf 15301640232) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14027399305) (lf 8191020976244990836744) (lf 14027399305) (lf 14027399305)) (node (lf 61030076801099) (lf 8781397864592202580000) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1302667) (lf 128652189450280) (lf 1302667) (lf 1302667)) (node (lf 35737416622125) (lf 7527172402059630149686) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966972615) (lf 7674701293364533772296) (lf 14966972615) (lf 14966972615)) (node (lf 974947) (lf 8191327237512327004198) (lf 974947) (lf 974947))) (node (node (lf 963857191810515078) (lf 16644137080) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228309039) (lf 128655746220096) (lf 4228309039) (lf 4228309039)) (node (lf 135804250415255) (lf 7453277316283856453644) (lf 135804250415255) (lf 135804250415255)) (lf 3227907)) (node (node (lf 14966595743) (lf 8486457122796149047324) (lf 14966595743) (lf 14966595743)) (node (lf 117111478853765) (lf 8486529211176512684116) (lf 117111478853765) (lf 117111478853765)) (node (lf 122609909481630) (lf 8781587009179482718228) (lf 122609909481630) (lf 122609909481630)) (lf 3244337))) (node (node (node (lf 2751602697) (lf 3391859) (lf 2751602697) (lf 2751602697)) (node (lf 26941055131661) (lf 7896071249239915102252) (lf 26941055131661) (lf 26941055131661)) (node (lf 1053955576194228362) (lf 5903651732698609958920) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1941613) (lf 8191237162221244547104) (lf 1941613) (lf 1941613))) (node (node (lf 3288473609) (lf 12214255627) (lf 3288473609) (lf 3288473609)) (node (lf 864788446912544912) (lf 963870381855916086) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 941365585509941392) (lf 8191291192222633558024) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147479) (lf 7969903263730184568880) (lf 8121147479) (lf 8121147479))) (node (node (lf 1261056276323024904) (lf 7379472334386467536924) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 1441187618913386528) (lf 13422510152) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 5973401685) (lf 5903633724897170210836) (lf 5973401685) (lf 5973401685)) (lf 3326221)) (node (node (lf 105563922088080) (lf 136349911810076) (lf 105563922088080) (lf 105563922088080)) (node (lf 56630687883331) (lf 15435874394) (lf 56630687883331) (lf 56630687883331)) (node (lf 8634112179769926238370) (lf 7674584207470803320854) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178821))))) (node (node (node (node (node (lf 548869) (lf 3227975) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 900814488306286632) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 1117018059967332442) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13134604253569890156580) (lf 8191102048734865047574) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 900799099506311300) (lf 3424633) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90671650296583557193433100) (lf 8633941012189639344172) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535388921869) (lf 6125039683181291503624) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693613) (lf 8191264183819008819232) (lf 7315693613) (lf 7315693613))) (node (node (lf 9731940489) (lf 12885426187) (lf 9731940489) (lf 9731940489)) (node (lf 12349374612) (lf 1026920777310224438) (lf 12349374612) (lf 12349374612)) (node (lf 14430150867) (lf 5682263784414951669772) (lf 14430150867) (lf 14430150867)) (node (lf 7986798679) (lf 891820490707484740) (lf 7986798679) (lf 7986798679))) (node (node (lf 10404368998033136959498) (lf 94568469331996) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 141300197744801) (lf 128656283091016) (lf 141300197744801) (lf 141300197744801)) (node (lf 5973385289) (lf 7305586274501646270484) (lf 5973385289) (lf 5973385289)) (lf 3293455))) (node (node (node (lf 1597575) (lf 3244369) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 900825483422728232) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964805) (lf 5460866824533992112136) (lf 48933166964805) (lf 48933166964805)) (node (lf 13208400238163494748198) (lf 7674737329858134196246) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 81000833945388945089052676) (lf 3408255) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693907596) (lf 954857685043019820) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510062301325) (lf 7674584199774221926408) (lf 121510062301325) (lf 121510062301325)) (node (lf 13503516619794991923246) (lf 7674737337554715590692) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10403094675) (lf 1117004866834595916) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 8486403099391829803072) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330785941) (lf 6272568601973985820684) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130777) (lf 1071978769453793374) (lf 16712130777) (lf 16712130777))) (node (node (lf 121506840682651) (lf 7896071240443822080028) (lf 121506840682651) (lf 121506840682651)) (node (lf 13356277955) (lf 13690945612) (lf 13356277955) (lf 13356277955)) (node (lf 12765570287955625001034) (lf 7674584206371291693076) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3440925))) (node (node (node (lf 2483200005) (lf 3539291) (lf 2483200005) (lf 2483200005)) (node (lf 127005338427555) (lf 13690830888) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270279) (lf 5903624711100845686792) (lf 14564270279) (lf 14564270279)) (node (lf 1892581) (lf 6125057710773940551712) (lf 1892581) (lf 1892581))) (node (node (lf 385035) (lf 109960223064104) (lf 385035) (lf 385035)) (node (lf 12819243183) (lf 8486529189186280128556) (lf 12819243183) (lf 12819243183)) (node (lf 7449731147) (lf 7969786148149640167432) (lf 7449731147) (lf 7449731147)) (node (lf 1941713) (lf 972878685722574886) (lf 1941713) (lf 1941713))) (node (node (lf 954848892909928580) (lf 1138778) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1556650) (lf 117660629778496) (lf 1556650) (lf 1556650)) (node (lf 52232641372183) (lf 7231844329804901122060) (lf 52232641372183) (lf 52232641372183)) (node (lf 7449862207) (lf 8191327255104513048646) (lf 7449862207) (lf 7449862207))) (node (node (lf 4228128799) (lf 7896125283639350624284) (lf 4228128799) (lf 4228128799)) (node (lf 97926681079912863791333380) (lf 8486466160781729382484) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826911) (lf 7453367392674450538516) (lf 1826911) (lf 1826911)) (lf 3195179))) (node (node (node (lf 188423) (lf 3391851) (lf 188423) (lf 188423)) (node (lf 90068884478223274941366282) (lf 1117021358502264872) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979623499) (lf 6124994647185017716744) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355938164155175485482) (lf 855785095008075808) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1695879) (lf 11543085063) (lf 1695879) (lf 1695879)) (node (lf 91880723694654925561987088) (lf 9150485880549023481910) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12396576851988690042896) (lf 7969876220142187741192) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 13651122103079349665842) (lf 882806693846089776) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1543675913) (lf 900805692213231644) (lf 1543675913) (lf 1543675913)) (node (lf 106115691372719) (lf 112163608428616) (lf 106115691372719) (lf 106115691372719)) (node (lf 122609976533143) (lf 891813890684928012) (lf 122609976533143) (lf 122609976533143)) (lf 3514795)) (node (node (lf 14966579351) (lf 8412679153700431380508) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182341) (lf 9150639019429028773972) (lf 125908377182341) (lf 125908377182341)) (node (lf 6913024067) (lf 6125039690877872898070) (lf 6913024067) (lf 6913024067)) (lf 3244351)))) (node (node (node (node (lf 286739) (lf 3424585) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 94564040146984) (lf 11476967587) (lf 11476967587)) (node (lf 127007486189767) (lf 126459138850916) (lf 127007486189767) (lf 127007486189767)) (node (lf 15369789605) (lf 7969786155846221561878) (lf 15369789605) (lf 15369789605))) (node (node (lf 1138699) (lf 3539321) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307602444) (lf 109962706092076) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939107644646129676) (lf 7231844327605877866504) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726093) (lf 8191327234213792120864) (lf 15906726093) (lf 15906726093))) (node (node (lf 10805715081) (lf 13422362631) (lf 10805715081) (lf 10805715081)) (node (lf 34638307680279) (lf 125356540198966) (lf 34638307680279) (lf 34638307680279)) (node (lf 14430134419) (lf 6272559594774731063308) (lf 14430134419) (lf 14430134419)) (node (lf 16712130775) (lf 999906881764573252) (lf 16712130775) (lf 16712130775))) (node (node (lf 711654513434574986) (lf 9150359765465805717532) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 141300197630113) (lf 9150611991234194735176) (lf 141300197630113) (lf 141300197630113)) (node (lf 136903762043093) (lf 828747003763834900) (lf 136903762043093) (lf 136903762043093)) (lf 3227927))) (node (node (node (lf 1335443) (lf 3391829) (lf 1335443) (lf 1335443)) (node (lf 125905692565637) (lf 1026926274868150312) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964745) (lf 6051162634893771505672) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577847527) (lf 8191327228716233981974) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293082253) (lf 3539327) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719403) (lf 8634031084182186917932) (lf 3288719403) (lf 3288719403)) (node (lf 8117504253868195217548) (lf 7231871349203642138632) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911055) (lf 828755801064947750) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161240211) (lf 14228185172) (lf 14161240211) (lf 14161240211)) (node (lf 135801968320663) (lf 112163071557696) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307415701) (lf 7674521151578461880332) (lf 119311307415701) (lf 119311307415701)) (node (lf 17249018041) (lf 7969930293024530235454) (lf 17249018041) (lf 17249018041))) (node (node (lf 88521223348365) (lf 8486367050803601473564) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624729795) (lf 125358016593996) (lf 13624729795) (lf 13624729795)) (node (lf 12765570287405265141786) (lf 7674593213570546450452) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3260709))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981061849222) (lf 14227767336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027399365) (lf 828743704423596040) (lf 14027399365) (lf 14027399365)) (node (lf 16711999689) (lf 6272640670563140157472) (lf 16711999689) (lf 16711999689))) (node (node (lf 647215) (lf 117656804573224) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 7379562420672666271798) (lf 16040452267) (lf 16040452267)) (node (lf 14027448523) (lf 909828288926007304) (lf 14027448523) (lf 14027448523)) (node (lf 2105521) (lf 7674728331454972461094) (lf 2105521) (lf 2105521))) (node (node (lf 5838725143) (lf 15436144742) (lf 5838725143) (lf 5838725143)) (node (lf 12752076954) (lf 12885639232) (lf 12752076954) (lf 12752076954)) (node (lf 119311441748167) (lf 7969732107153134878732) (lf 119311441748167) (lf 119311441748167)) (lf 210014103650366)) (node (node (lf 6375596059) (lf 8486421093999130017820) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289283) (lf 1035944469373599828) (lf 117111747289283) (lf 117111747289283)) (node (lf 6376054815) (lf 7453376399873705295892) (lf 6376054815) (lf 6376054815)) (lf 3391789))) (node (node (node (lf 1237127) (lf 3162479) (lf 1237127) (lf 1237127)) (node (lf 129204227498147) (lf 100067101294636) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291233317385855918090) (lf 7231799291609604079624) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407411765419) (lf 936849888300892192) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7600842271574581133446) (lf 1026915282369413164) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11215908654132547092496) (lf 8412634131997808754742) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 114912858317001) (lf 7969885227341442498568) (lf 114912858317001) (lf 114912858317001)) (node (lf 16510632146) (lf 7969849220534656024624) (lf 16510632146) (lf 16510632146))) (node (node (lf 5972877321) (lf 10469310492) (lf 5972877321) (lf 5972877321)) (node (lf 864796144030826654) (lf 9150503904843137646664) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9076798002144061571222) (lf 7453340366678639755276) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3293449)) (node (node (lf 4362346525) (lf 1026906483659063324) (lf 4362346525) (lf 4362346525)) (node (lf 8412670170696942895236) (lf 126458199326806) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789635) (lf 7305631311597431685142) (lf 15369789635) (lf 15369789635)) (lf 3375425)))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 1106053) (lf 1106053)) (node (lf 15235113123) (lf 1116987273641295912) (lf 15235113123) (lf 15235113123)) (node (lf 127008023109831) (lf 136354877866086) (lf 127008023109831) (lf 127008023109831)) (node (lf 15369543845) (lf 936849887629803542) (lf 15369543845) (lf 15369543845))) (node (node (lf 614411) (lf 3391869) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 7822338316140471222316) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 7969714090555602108424) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941677) (lf 7305658340891777351716) (lf 1941677) (lf 1941677))) (node (node (lf 14027071633) (lf 1053952273296474184) (lf 14027071633) (lf 14027071633)) (node (lf 11437260579116744491030) (lf 9150611981338590085174) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 102762974726248130400632852) (lf 7231790286609372577804) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577650871) (lf 999907981276201030) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944730714125) (lf 819740900128636956) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027620231053472) (lf 8412670172889455689804) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 119311374647496) (lf 6493974571253223391252) (lf 119311374647496) (lf 119311374647496)) (lf 3490073))) (node (node (node (lf 1089541) (lf 3539285) (lf 1089541) (lf 1089541)) (node (lf 56627600613411) (lf 963880277192015912) (lf 56627600613411) (lf 56627600613411)) (node (lf 48933703852041) (lf 828739306377019400) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781927) (lf 828750302701420570) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479093893) (lf 954848888546885643) (lf 112710479093893) (lf 112710479093893)) (node (lf 3154468903) (lf 11543461932) (lf 3154468903) (lf 3154468903)) (node (lf 8707854109071898083468) (lf 7969741112153366380552) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958125) (lf 7305703377987562766374) (lf 1958125) (lf 1958125))) (node (node (lf 10182981046450943836164) (lf 1117009264881107028) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1107986675685179542) (lf 9150503900445091135552) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 972894631594852500) (lf 6125012663782550487052) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 893021) (lf 7969903274725300846660) (lf 893021) (lf 893021))) (node (node (lf 720662262378037388) (lf 7822320292945868685340) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235375299) (lf 8486529206778466173004) (lf 15235375299) (lf 15235375299)) (node (lf 6241869853) (lf 7231916391796985692180) (lf 6241869853) (lf 6241869853)) (lf 3260711))) (node (node (node (lf 11074117765) (lf 3457381) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 737320) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490495625) (lf 7453151213295266594824) (lf 13490495625) (lf 13490495625)) (node (lf 2040009) (lf 7453232291282698944544) (lf 2040009) (lf 2040009))) (node (node (lf 1302673) (lf 125353386082344) (lf 1302673) (lf 1302673)) (node (lf 8781505959783715651750) (lf 8412580088802280210486) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13893198023) (lf 1071957875511640072) (lf 13893198023) (lf 13893198023)) (node (lf 958563) (lf 7969885243834116915238) (lf 958563) (lf 958563))) (node (node (lf 118209782145171) (lf 15704342539) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564735) (lf 1116998268757950528) (lf 1564735) (lf 1564735)) (node (lf 122610110881943) (lf 828755799320117260) (lf 122610110881943) (lf 122610110881943)) (lf 3162371)) (node (node (lf 10805829787) (lf 954848888949997596) (lf 10805829787) (lf 10805829787)) (node (lf 125907840344261) (lf 126458065109076) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967029918) (lf 7674755343157132083220) (lf 14967029918) (lf 14967029918)) (lf 3522861))) (node (node (node (lf 22541129293829) (lf 3342703) (lf 22541129293829) (lf 22541129293829)) (node (lf 8633859947400709554314) (lf 7379562415175108132908) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129206509461699) (lf 7969669054559328321544) (lf 129206509461699) (lf 129206509461699)) (node (lf 1071986469458493610) (lf 7305793446681575456800) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 3288473613) (lf 954863182198259723) (lf 3288473613) (lf 3288473613)) (node (lf 12953460909) (lf 8412670160794827784246) (lf 12953460909) (lf 12953460909)) (node (lf 114912724066449) (lf 7969903241739952013320) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023543) (lf 8191237171017337569328) (lf 2023543) (lf 2023543))) (node (node (lf 5972959241) (lf 1116978477548240924) (lf 5972959241) (lf 5972959241)) (node (lf 1441187619047702576) (lf 9150539933640156676168) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1777753) (lf 7969885229540465754124) (lf 1777753) (lf 1777753)) (lf 3244301)) (node (node (lf 864779649745649808) (lf 125354795368476) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 56629748359235) (lf 8634112172065223917654) (lf 56629748359235) (lf 56629748359235)) (node (lf 15504007331) (lf 8191075027137100775446) (lf 15504007331) (lf 15504007331)) (lf 3506497)))) (node (node (node (node (lf 1597573) (lf 3457357) (lf 1597573) (lf 1597573)) (node (lf 10773096719422698307588) (lf 12214255656) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8486466157489772093574) (lf 9150639028225121796196) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 61029808136231) (lf 7305793441184017317910) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1663115) (lf 3506557) (lf 1663115) (lf 1663115)) (node (lf 130304007577741) (lf 8486421102795223040044) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793849485) (lf 6493992579054663139336) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 7305703376888051138596) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 112156226453515) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 7822320312737077985344) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510599237843) (lf 7969660049559096819724) (lf 121510599237843) (lf 121510599237843)) (node (lf 206716307161204) (lf 972891881070067792) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 85837127663781805736280076) (lf 9150404801462079504412) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5033730115) (lf 117661435084876) (lf 5033730115) (lf 5033730115)) (node (lf 136354006204616) (lf 7674566191972782178324) (lf 136354006204616) (lf 136354006204616)) (lf 3277083))) (node (node (node (lf 4630585349) (lf 3391835) (lf 4630585349) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 1053952271081603112) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119310502125765) (lf 7674476113383164837896) (lf 119310502125765) (lf 119310502125765)) (node (lf 135805726941383) (lf 828753601236353050) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7526974222789667537028) (lf 10469212171) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468967) (lf 125355869110316) (lf 7449468967) (lf 7449468967)) (node (lf 6376005711) (lf 828759097586614280) (lf 6376005711) (lf 6376005711)) (node (lf 1958065) (lf 882806693175001126) (lf 1958065) (lf 1958065))) (node (node (lf 10537312389) (lf 1035945571099918422) (lf 10537312389) (lf 10537312389)) (node (lf 136902151184567) (lf 8412670166292385923136) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232775721031) (lf 7453178237092054122508) (lf 52232775721031) (lf 52232775721031)) (node (lf 2105581) (lf 7674755370644922777670) (lf 2105581) (lf 2105581))) (node (node (lf 990879889489035404) (lf 8486403079600620503068) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55530505183301) (lf 9150621000632472748108) (lf 55530505183301) (lf 55530505183301)) (node (lf 14832804045) (lf 891813891221798932) (lf 14832804045) (lf 14832804045)) (lf 3408169))) (node (node (node (lf 13221798021) (lf 3408231) (lf 13221798021) (lf 13221798021)) (node (lf 1333088032240467976) (lf 15435874344) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14564270217) (lf 8781316786604770230280) (lf 14564270217) (lf 14564270217)) (node (lf 61030076604459) (lf 7674611234566125731872) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433739) (lf 819749699509993516) (lf 1433739) (lf 1433739)) (node (lf 35737416622121) (lf 7822320307239519846454) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040714439) (lf 7969849198544423469064) (lf 16040714439) (lf 16040714439)) (node (lf 974931) (lf 8781623047872106397734) (lf 974931) (lf 974931))) (node (node (lf 963870385950048390) (lf 1035953267681312868) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11732417495893667069982) (lf 136352327729216) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122609976631495) (lf 7674638245168773726220) (lf 122609976631495) (lf 122609976631495)) (lf 3252619)) (node (node (lf 10671579287) (lf 8634031075386093895708) (lf 10671579287) (lf 10671579287)) (node (lf 125907571875973) (lf 8634103163766457532500) (lf 125907571875973) (lf 125907571875973)) (node (lf 1859683) (lf 8191327227616722354196) (lf 1859683) (lf 1859683)) (lf 3309873))) (node (node (node (lf 4899086345) (lf 3424627) (lf 4899086345) (lf 4899086345)) (node (lf 24741897609229) (lf 864785692495446060) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053954476615417994) (lf 7305604282303086018568) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7315742821) (lf 7674737335355692335136) (lf 7315742821) (lf 7315742821))) (node (node (lf 5435957257) (lf 1026920779659116598) (lf 5435957257) (lf 5435957257)) (node (lf 3691405347) (lf 117659958689846) (lf 3691405347) (lf 3691405347)) (node (lf 1728595) (lf 8781587002582412951560) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 7969930285327948841008) (lf 8121147447) (lf 8121147447))) (node (node (lf 1261056276323008520) (lf 7527046286976412385308) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 106115691389105) (lf 1053952271081750600) (lf 106115691389105) (lf 106115691389105)) (node (lf 66526426882121) (lf 6124994653782087483412) (lf 66526426882121) (lf 66526426882121)) (lf 3162383)) (node (node (lf 105563922071696) (lf 8486529180390187106332) (lf 105563922071696) (lf 105563922071696)) (node (lf 98530627489893313900199942) (lf 15704342618) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876069) (lf 7969732112650693017622) (lf 1876069) (lf 1876069)) (lf 3195205))))) (node (node (node (node (node (lf 155659) (lf 3260743) (lf 155659) (lf 155659)) (node (lf 3422871587) (lf 918828887084204072) (lf 3422871587) (lf 3422871587)) (node (lf 113812943986883) (lf 1053968763756265562) (lf 113812943986883) (lf 113812943986883)) (node (lf 107598678076771388835266596) (lf 6494019608349008805910) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 900799099506311300) (lf 3449251) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90673421238059478307651620) (lf 9150449846254446313516) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 42336231399437) (lf 6272613635771236352008) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 7969930276531855818784) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715085) (lf 954873081225707592) (lf 10805715085) (lf 10805715085)) (node (lf 1343636) (lf 1035927976699183158) (lf 1343636) (lf 1343636)) (node (lf 14295916739) (lf 5903624713299868942348) (lf 14295916739) (lf 14295916739)) (node (lf 7986798647) (lf 909834889216999492) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671595675) (lf 8412490002516081475612) (lf 10671595675) (lf 10671595675)) (node (lf 106115288670369) (lf 136352864600136) (lf 106115288670369) (lf 106115288670369)) (node (lf 8120901717) (lf 7674521155976508391444) (lf 8120901717) (lf 8120901717)) (lf 3326223))) (node (node (node (lf 1204363) (lf 3293521) (lf 1204363) (lf 1204363)) (node (lf 15369281699) (lf 954868679756480552) (lf 15369281699) (lf 15369281699)) (node (lf 40136939708425) (lf 5534653800828964536328) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911075) (lf 7969885235038023893014) (lf 16040911075) (lf 16040911075))) (node (node (lf 81000834017446539126980612) (lf 3441023) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062944631225090188) (lf 116559775957036) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121509793800333) (lf 7969732104954111623176) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943847) (lf 7969885242734605287460) (lf 16040943847) (lf 16040943847))) (node (node (lf 14161191059) (lf 1117004867103031372) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 8633977051981774651456) (lf 135802102669463) (lf 135802102669463)) (node (lf 117112149942421) (lf 6493929530858903093260) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130745) (lf 7305793463174249873470) (lf 16712130745) (lf 16712130745))) (node (node (lf 86322065875085) (lf 864776896402423836) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 1026932871938129996) (lf 13624713411) (lf 13624713411)) (node (lf 12765570287955625000986) (lf 828753600833699860) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3490077))) (node (node (node (lf 4630683653) (lf 3277151) (lf 4630683653) (lf 4630683653)) (node (lf 127005875298467) (lf 1026932871938015272) (lf 127005875298467) (lf 127005875298467)) (node (lf 119310502125705) (lf 6051198663690790535176) (lf 119310502125705) (lf 119310502125705)) (node (lf 15504023753) (lf 6493992592248802672672) (lf 15504023753) (lf 15504023753))) (node (node (lf 385031) (lf 109955994943499) (lf 385031) (lf 385031)) (node (lf 16040468655) (lf 8634103141776224976940) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 8781442887394336833544) (lf 6375989319) (lf 6375989319)) (node (lf 1941681) (lf 999900283486847014) (lf 1941681) (lf 1941681))) (node (node (lf 1237015) (lf 125351037190155) (lf 1237015) (lf 1237015)) (node (lf 1556634) (lf 8412679173491640680512) (lf 1556634) (lf 1556634)) (node (lf 65426780905495) (lf 7305631306099873546252) (lf 65426780905495) (lf 65426780905495)) (node (lf 210014640652382) (lf 8781623065464292442182) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 6375612447) (lf 918820091930968092) (lf 6375612447) (lf 6375612447)) (node (lf 112713432342723) (lf 9150548947436481200212) (lf 112713432342723) (lf 112713432342723)) (node (lf 6376087639) (lf 7674728321559367811092) (lf 6376087639) (lf 6376087639)) (lf 3244331))) (node (node (node (lf 319495) (lf 3441003) (lf 319495) (lf 319495)) (node (lf 10994736874783047434250) (lf 7379517379178834346028) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 58829979639883) (lf 6272568599774962565128) (lf 58829979639883) (lf 58829979639883)) (node (lf 130307900137643) (lf 882806692772347936) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1433759) (lf 11543830572) (lf 1433759) (lf 1433759)) (node (lf 11215841098488869093392) (lf 7822338321638029361206) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396576851988690042896) (lf 8191237149027105013768) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023651) (lf 891813893100847152) (lf 2023651) (lf 2023651))) (node (node (lf 5972877333) (lf 918820090991149084) (lf 5972877333) (lf 5972877333)) (node (lf 106115691372703) (lf 8412634141893413404744) (lf 106115691372703) (lf 106115691372703)) (node (lf 135804653068439) (lf 909828289194442764) (lf 135804653068439) (lf 135804653068439)) (lf 3383707)) (node (node (lf 14966841503) (lf 8486466129995403804700) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172896167502018) (lf 14362034262) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6913024035) (lf 6493974572352735019030) (lf 6913024035) (lf 6913024035)) (lf 3277119)))) (node (node (node (node (lf 548883) (lf 3490121) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 11543085096) (lf 15235063971) (lf 15235063971)) (node (lf 127008023060679) (lf 128658162139236) (lf 127008023060679) (lf 127008023060679)) (node (lf 125909316706469) (lf 855785094336987158) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 106507) (lf 3187075) (lf 106507) (lf 106507)) (node (lf 97318390292645) (lf 8412616112101741101100) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082885) (lf 7305631303900850290696) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726061) (lf 8781623044573571514400) (lf 15906726061) (lf 15906726061))) (node (node (lf 11879456905) (lf 13422878792) (lf 11879456905) (lf 11879456905)) (node (lf 30239992635415) (lf 126456051843126) (lf 30239992635415) (lf 30239992635415)) (node (lf 963886882651390098) (lf 6493920523659648335884) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16712130743) (lf 1071964475802632260) (lf 16712130743) (lf 16712130743))) (node (node (lf 1286173) (lf 7379517370382741323804) (lf 1286173) (lf 1286173)) (node (lf 869299194036617376) (lf 9150639012831959007304) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 136903762043081) (lf 7231817312605183361044) (lf 136903762043081) (lf 136903762043081)) (lf 3277079))) (node (node (node (lf 1597587) (lf 3424597) (lf 1597587) (lf 1597587)) (node (lf 15369281669) (lf 1116998268757737512) (lf 15369281669) (lf 15369281669)) (node (lf 48933703852101) (lf 6124949611188743929864) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911047) (lf 8781623039076013375510) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479126669) (lf 9060024331) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719399) (lf 9150539918246993887276) (lf 3288719399) (lf 3288719399)) (node (lf 8707800064226900869260) (lf 7305658325498614562824) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911023) (lf 7231889380094826070054) (lf 16040911023) (lf 16040911023))) (node (node (lf 945840594210685075) (lf 14228217940) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 855785096552431766) (lf 8412634137495366893632) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 121510330671253) (lf 7969669056758351577100) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303956054201) (lf 8191327250706466537534) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 121506840682645) (lf 8633941003393546321948) (lf 121506840682645) (lf 121506840682645)) (node (lf 14161600707) (lf 126457528238156) (lf 14161600707) (lf 14161600707)) (node (lf 1810525) (lf 8781397857995132813332) (lf 1810525) (lf 1810525)) (lf 3162407))) (node (node (node (lf 11074084997) (lf 3375461) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981531652230) (lf 1026937269984591912) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912455598217) (lf 7010429355525432049672) (lf 114912455598217) (lf 114912455598217)) (node (lf 2040037) (lf 6494001599448057430048) (lf 2040037) (lf 2040037))) (node (node (lf 81605370723245044590002182) (lf 6040125451) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 7822284278442500816950) (lf 12819226791) (lf 12819226791)) (node (lf 14027448519) (lf 936849886690279432) (lf 14027448519) (lf 14027448519)) (node (lf 1712305) (lf 7969876236634862157862) (lf 1712305) (lf 1712305))) (node (node (lf 5838921751) (lf 15435874315) (lf 5838921751) (lf 5838921751)) (node (lf 4362575917) (lf 1026926274868363328) (lf 4362575917) (lf 4362575917)) (node (lf 119311441748119) (lf 8191093036038052151308) (lf 119311441748119) (lf 119311441748119)) (lf 2105593)) (node (node (lf 4228112407) (lf 8633995046589074866204) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311491) (lf 1053958868151517268) (lf 125907840311491) (lf 125907840311491)) (node (lf 12913148743045081579550) (lf 7674737328758622568468) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3440941))) (node (node (node (lf 1368199) (lf 3244399) (lf 1368199) (lf 1368199)) (node (lf 15772000427) (lf 8412535047308448284716) (lf 15772000427) (lf 15772000427)) (node (lf 99740291233317385788735498) (lf 7305586267904576503816) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 129207851638955) (lf 972878685319921696) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187857) (lf 1053936880133685292) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 9150503894947532996662) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 8191246156226359771144) (lf 14027448525) (lf 14027448525)) (node (lf 991349) (lf 7305793455477668479024) (lf 991349) (lf 991349))) (node (node (lf 2214764553) (lf 1026906483658653724) (lf 2214764553) (lf 2214764553)) (node (lf 1581121) (lf 116561655005256) (lf 1581121) (lf 1581121)) (node (lf 9076770979996205891734) (lf 7674728317161321299980) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3326217)) (node (node (lf 4362346513) (lf 1035913683048022044) (lf 4362346513) (lf 4362346513)) (node (lf 8412670172895966150788) (lf 128657222615126) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789603) (lf 7453205264187376533526) (lf 15369789603) (lf 15369789603)) (lf 3408193)))) (node (node (node (node (lf 1138821) (lf 3293515) (lf 1138821) (lf 1138821)) (node (lf 1017906985415508131) (lf 900819985864507432) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 7896134315035445444742) (lf 136355146301546) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307497435301) (lf 972878684648833046) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1155211) (lf 3416479) (lf 1155211) (lf 1155211)) (node (lf 130303739125925) (lf 918828888023990316) (lf 130303739125925) (lf 130303739125925)) (node (lf 121509793849541) (lf 8191075019440519381000) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906676941) (lf 7969741127546529169444) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027202705) (lf 1117002667811340360) (lf 14027202705) (lf 14027202705)) (node (lf 11437512784544503578662) (lf 9150620988537844842550) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 102762974708232082422267924) (lf 7305577262904345001996) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1117028512710705334) (lf 1071965575314260038) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 18143888187405) (lf 100066027552796) (lf 18143888187405) (lf 18143888187405)) (node (lf 1153027619828400288) (lf 8486457149184428113996) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 136354006221012) (lf 828750302298767380) (lf 136354006221012) (lf 136354006221012)) (lf 3522841))) (node (node (node (lf 872488965) (lf 3359063) (lf 872488965) (lf 872488965)) (node (lf 56628003282983) (lf 109957203165224) (lf 56628003282983) (lf 56628003282983)) (node (lf 12101460469257547055112) (lf 7231754255613330292744) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15503777959) (lf 7231844337501482516506) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552835717) (lf 963856087935844363) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243499) (lf 1026915279752085548) (lf 4228243499) (lf 4228243499)) (node (lf 1695823) (lf 8191102041038283653128) (lf 1695823) (lf 1695823)) (node (lf 16040960177) (lf 7969786164642314584102) (lf 16040960177) (lf 16040960177))) (node (node (lf 10537312403) (lf 14362402902) (lf 10537312403) (lf 10537312403)) (node (lf 1107989974220062870) (lf 7896161332227578953792) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 990909030104334484) (lf 828747003226963980) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 892989) (lf 7969930296323065118788) (lf 892989) (lf 892989))) (node (node (lf 990879889489084564) (lf 7896107269240841109532) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8338874188302428700867) (lf 8634103159368411021388) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6241820749) (lf 7305703368091958116372) (lf 6241820749) (lf 6241820749)) (lf 3309863))) (node (node (node (lf 13221601413) (lf 3506533) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663433) (lf 125351037190184) (lf 26940786663433) (lf 26940786663433)) (node (lf 14564335817) (lf 7674512142180183867400) (lf 14564335817) (lf 14564335817)) (node (lf 136354878750920) (lf 7969741125347505913888) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1433745) (lf 125351036780555) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 8633941017687197483062) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 7231979435594699227144) (lf 14966972619) (lf 14966972619)) (node (lf 958547) (lf 7969903258232626429990) (lf 958547) (lf 958547))) (node (node (lf 118209782210711) (lf 16644104312) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592311) (lf 125357211287616) (lf 4362592311) (lf 4362592311)) (node (lf 135804250415303) (lf 7453250294686092181516) (lf 135804250415303) (lf 135804250415303)) (lf 3187075)) (node (node (lf 10805829783) (lf 116558702215196) (lf 10805829783) (lf 10805829783)) (node (lf 112713432342661) (lf 128657088397396) (lf 112713432342661) (lf 112713432342661)) (node (lf 14966964382) (lf 8191264177221939052564) (lf 14966964382) (lf 14966964382)) (lf 3178801))) (node (node (node (lf 2751537157) (lf 3482023) (lf 2751537157) (lf 2751537157)) (node (lf 1417261) (lf 7527136367765052981292) (lf 1417261) (lf 1417261)) (node (lf 927853687049044106) (lf 8191029983444245594120) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1062978719843958954) (lf 7674728328156437577760) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 5435957261) (lf 963870384875814966) (lf 5435957261) (lf 5435957261)) (node (lf 11879686289) (lf 8634031089679745056822) (lf 11879686289) (lf 11879686289)) (node (lf 14027432081) (lf 8191264170624869285896) (lf 14027432081) (lf 14027432081)) (node (lf 991351) (lf 7674737344151785357360) (lf 991351) (lf 991351))) (node (node (lf 1261056276323024916) (lf 6715389547731715719196) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 1441187619047702560) (lf 117661166649416) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 48934106603593) (lf 7969930265536739541004) (lf 48934106603593) (lf 48934106603593)) (lf 3260685)) (node (node (lf 88521290514576) (lf 126454307012636) (lf 88521290514576) (lf 88521290514576)) (node (lf 56630151028807) (lf 9150621006130030886998) (lf 56630151028807) (lf 56630151028807)) (node (lf 15772442819) (lf 6272631657866327261206) (lf 15772442819) (lf 15772442819)) (lf 3522881)))) (node (node (node (node (lf 1138823) (lf 3490125) (lf 1138823) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 1026920777309929512) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489704943750) (lf 666607519493423112) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 65427854647335) (lf 7453367393773962166294) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1155085) (lf 3539325) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 8633995055385167888428) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301381) (lf 828752500516749320) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449960551) (lf 7969786163542802956324) (lf 7449960551) (lf 7449960551))) (node (node (lf 1812111379) (lf 13691314252) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 7896107289032050409536) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311307530437) (lf 8191020978444014092300) (lf 119311307530437) (lf 119311307530437)) (node (lf 1693419988264583256) (lf 999913478834339920) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 85837127663781805736230924) (lf 7379562406379015110684) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5033746499) (lf 8412679180088710447180) (lf 5033746499) (lf 5033746499)) (node (lf 52233044189259) (lf 7969714097152671875092) (lf 52233044189259) (lf 52233044189259)) (lf 3326235))) (node (node (node (lf 1409392645) (lf 3440987) (lf 1409392645) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 1117002666804314152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512069) (lf 7969624018563054534664) (lf 13490512069) (lf 13490512069)) (node (lf 131407143297191) (lf 909828290133966874) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7527046280383705464964) (lf 10470121500) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449600047) (lf 126455380754476) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 7231916385199915925512) (lf 7449747535) (lf 7449747535)) (node (lf 17248936145) (lf 891813892429758502) (lf 17248936145) (lf 17248936145))) (node (node (lf 117108525670533) (lf 737287) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711688377) (lf 8486457142587358347328) (lf 16711688377) (lf 16711688377)) (node (lf 52232775720983) (lf 6125039685380314759180) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105565) (lf 8191264204709729747014) (lf 2105565) (lf 2105565))) (node (node (lf 1302559) (lf 8633977032190565351452) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 9150639015030982262860) (lf 55531042054213) (lf 55531042054213)) (node (lf 14832803997) (lf 936849887495585812) (lf 14832803997) (lf 14832803997)) (lf 3424553))) (node (node (node (lf 7231862348606289805445) (lf 3424615) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1333091880732508168) (lf 15704342568) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 7969930299079227113608) (lf 5682272789415183171592) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13355938164705535475786) (lf 828759099197227040) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1695883) (lf 900814492534374444) (lf 1695883) (lf 1695883)) (node (lf 35737416605737) (lf 7896107283534492270646) (lf 35737416605737) (lf 35737416605737)) (node (lf 16040845519) (lf 7305793433487435923464) (lf 16040845519) (lf 16040845519)) (node (lf 974899) (lf 7969786166841337839658) (lf 974899) (lf 974899))) (node (node (lf 963870386419851398) (lf 1053967664244621323) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953575607) (lf 9150611986836148224064) (lf 12953575607) (lf 12953575607)) (node (lf 122609976631447) (lf 7969786150348663422988) (lf 122609976631447) (lf 122609976631447)) (lf 3318163)) (node (node (lf 12819095707) (lf 9150539909450900865052) (lf 12819095707) (lf 12819095707)) (node (lf 125908377247941) (lf 9150611997831264501844) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913040483) (lf 8781623037976501747732) (lf 6913040483) (lf 6913040483)) (lf 3326257))) (node (node (node (lf 4899282953) (lf 3252619) (lf 4899282953) (lf 4899282953)) (node (lf 26941055082509) (lf 105564659515436) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053955576127045770) (lf 7453178234893030866952) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315742797) (lf 7969885240535582031904) (lf 7315742797) (lf 7315742797))) (node (node (lf 3288604689) (lf 1035927978913873974) (lf 3288604689) (lf 3288604689)) (node (lf 12416491669) (lf 8412679167994082541622) (lf 12416491669) (lf 12416491669)) (node (lf 5839167571) (lf 8191327221019652587528) (lf 5839167571) (lf 5839167571)) (node (lf 974951) (lf 8191327243009885143088) (lf 974951) (lf 974951))) (node (node (lf 1269787) (lf 7822194192156302082076) (lf 1269787) (lf 1269787)) (node (lf 106115691389089) (lf 1117002666804461640) (lf 106115691389089) (lf 106115691389089)) (node (lf 5973401673) (lf 6493929535256949604372) (lf 5973401673) (lf 5973401673)) (lf 3211535)) (node (node (lf 1335331) (lf 8634103132980131954716) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 16643981402) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930162274341) (lf 828753600967917590) (lf 59930162274341) (lf 59930162274341)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p41131 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18dc20e477f819e204c3bf50d3870e07ea7afc6ef1ebd410e82180cea0470ad481150d1822e433a409c8911025433e04d82c101d911ee04e847aa19b018c067877d111e1da404080032049432e17b80eca193044c0fb50c784aa3d9a23fc09d08fd431603782c301d9430e21884e4a183072c0488121217f0c4482250b1a16211fa85ec037014d42de12b90b6a17312e4031839f217142ee03190b988560ffa85bd0a720451e063c080cea16b223c859c82109cd42c601280ec8f031e043b580808f0f1e1c06750af8a5a1672856c76b10491d76031875ca1571df406750a984ee0b9a812d025047d429e7dc82eaa14b050429b487b912e21ec37250a38ed61f6a850c37305d5406607380e12031410e82182408fcf21c43f3509f84ee0bea818c013019e40c43ac509d82460c0a84dc8490f9142660e2908ea12f2084275509580da07942aa815a8fff21fc3ff50938246409a405c7eb10151ede3db80cea1231dfc0675033819e40cc0c0508f897a3df606784eb1efa1df2846d07f06f540ee105903aa1171dac3ba507380de41ca844cc0108ca2ed2843d07104b61f0444450718dde41c2842c34f05be0dea3b1c7630f7d420e41487eb0ef54206084829b05f5416604b81090536416283fc8850fe11d7e3af8828a0fb0864183507b8586092283cc71d20ef1cec441889711291f0643b87c0a0eb03540709048a0131bbc28085870b6240223b2c765106541ce1619018a0e31bdc38e506f914a20f644b883c910b221c44247858f0a033a836c13106051c7e37786f70e3e14042d888830a2a20b644b882ca03b041c80e506b84620c1a834c4df0bad1ebe08287aea04f01b40f19026a0cf013c7e0506580d6044422d808aa0c7081430e8242a0c321fc3d9476b90fe1daa041c1050105417e1b782eaa08b0194067904502a1417608a81fa8ee722443b9505ba03e0b9a7b4c74b11431cec7b488a08ecf213c3b388a10e95416602a80baa0a322443e25043a0861eca81ec06720a11ede3be888f0ee11ebe04b804b01751d86405875f819e1d843c347578f5e1edc3ab875f0ed2202481e48058f02033a3aec0cf0efa1e043ab875d0ed2201481ed03d0101415e1cd80cf07fe1e0482ac87f1009414e3db884910114146102823ea09f0e7c2a28404a09b013c7c1504b81460b943b988910fb141260268082a08f027426680ec8f1b21fc3c650458f1a410e43f8780a083033c3c282e90fbb1d7c3ee503f9ef21b4a81ec00507fd407604b81ad20391e2e447878aa0770b3c037831d04911e76438879ca07310ec1f5502da05a1eba81bc2cf066940d644787ae8f3322443cc4801911e2002819c799206322443bf502f81aa0bea3dac12302b11e3e3c788710f6940b644787689f3302747cc502b8ebe1eda814c8a510cb225c4325027863e0562812c7b7019e1d7c3c2445388a60222811c20504794086172901f819e1f5c447877ca03b014c05d501b80de0b3c80cc20b049102260358088a02f01bc167820b0495405603f8a149ebb1bdc3a48f5d0e35113e028844ea02704340414f5f8dee3d7a808c3d3201f16f4298500d8b1a1cca805c2130dd9402628a88330e3e1d963b2888aa00f02bc25a50058df21c6a801c8810ece2284800c6f70e953ffe16b83749ffb1c3c19d87329ff71c3c3a8833d0e653fe67ce80328fdb1fb43b388a11fe93fde106805504613fc6282858d1fe13fd6381874a9fe714142df8ff1828214ca3f0c8a30fc11d8e3b187f09fdf17047f6c6930e853fae19d830290fb21f4372482f910e20ba41dc83b11461e823cac7650f293fa602c8230905720ac7f3c8a310753f9608982fa9fc720ac41bc8a3106d3f861ca8fdf85f20bc40764fdd8d6a1d0a7edc02d005e17ea7ecc14f0a913f5e16482749fab16f434b83df09553f4e3818357062d3f46379857709fe144a7e7c019005e0fa27e6cd7104fe3bca7e5c20d06953f261a3834b1f8f026c10682cb04e93f162b2855d025d3f0e035810f01053f06035845d01113efe39f81f903ee07641c84571875a15c27dec09d09aa0eb423f4fbb8c521bb27dcc7af111e1f5a7dbc0d501b2175a7dac0d901d207da7d9c07108321c4420b408580d604340424fb1900e3ebe438878e9f5b01c426a8fab88323ea631486330dd93e9e04d834a9f4b076c2eb4fa381be03940194fa18de218247cfc73b10a6221c44c4f9d841e1bb27cdc07109aa105a7ccc4d708fd3e5e38685d09f2b1cc42ce4f9389be03b27c8c1270a1d3e3e37386eb0ad93e360ed85d29f17075c0fb4f89821a3e1e03580829f0b04340358453010907f6091814483f307f406a81f89f0701ac22d80869f0301ac08780869eff01ac22a80869efb223c4104571813a135423b456b8ae21ba42b54f7b83b607da7bac09d074e3dd22eac4cf00e210ec1d284188ba3175407485d09ef3076c7bbc4d10bad113e0358111089e02127bac48f099a11da7b9c50b0a1a3dbc1804f718e760dd444a88970fdd3dbe117822700653db62e087429ed71cec41d8f699146224a7b3c6ef0e3a180c7b2c88310a3225c4284f638b6611942d54f618dde1bdc321869d1ebf1c743a48f5d91023d6e45188a09eb31bbc37d85810e3d3d5e096818c9eab1bbc37e871e9ea7141c28480329ea3084416482509e9f140c2d24f4d8472096a38dc6ef0e35) (ReplayFast.packedGroup 6 0x17c433851bb85620dcc3c287e906b946e607a84870086029a8dbd1b51df210cc77751b5884e10b477951b3809602f28d8c12921b146be34d84b2a35b043c7bfc0511efd46ae0ee8158a2970e942b2914aa35303dc0218489014d469e027845d010d1ade35b8742a34b043c8c7510f83ae0e0c0fd4f498bf2443a79fcf3f097a131c79e4f3f9e9212ec79f51a3805e049c20f86390c7a1bb28d0c5fb0dd9467e04b81baa33b16fc3a1519b87620ebc3765195a03a06b4029829d2329466640583fca067024c15b9032a32f4144133502da05a08fa8cad13703f2464e1c68742a323133c20c518f88b6022a8c6c3890e85462e162811307060bea8c4c5010b49461e830823ca30b40b411e51838ea60e4a8c0c43f083145fe25e884ca2fb01b40f180eca2f707940ac51798d9a1d0a8bbc68d0ced45463449150a2eb1aa433a5173a04e45c600c8f86a1f712fc3be46d180da43ea364c6d10d921d0a8b7c0eb09f545b62de8742a2d7072c0c051698d2a0a9a8b3c36301d9459616281e721d53e4e0f38f92a2c717c433b51618b161414808515f87360ff28aec6a901d9456e29d815aa2b31a943f587b8a2af056c0178416a2ab430c1f6515386561bb27c9c2d31f2545462f58676a29f1a2433b514da26e44ea8a5c4db082d45260f385daa28f12240524f8382223e0a8a2c4550111450e2de8532a2831cc41a0513f899e105a89ec4cf09f544ee36586c50e8544e614f8742a26f042c0d984a5017944d61d283e8a26700c41f5512d909a1e1c3b4880b225944c63068230a25f3e74118512d810244ae00283fca25315140a851278aaa057a892c3a5083d1f1607d82ad012609ec01b87c4a2471dac040512189ba447e1d28418a23b013c7c3511b909a441a88cc39b07fd445e0f187b4a22b1fdc39d50ef874a10fc1f650ed8c2a0fb2873c11503ed437639d87f706ed430e1d583a90dd9430602a829f095202fa85ec1cd109942ee169836ca16f01347c3504b855e094c07a804104fe412a855c11509f542860ad90638e2a0cc2827d05307fd412e047904aa093023c873502580ce4092821c06720853eae0388faa9f7f130486e4fad855e42da3abc0690ead3e9e1d68fac914703f4861489f897a13aa44ec2b12141226e15d90c0912f01a483148958986413a448c5c11f7d223e2df8fbe910f02647d3487f80e243ba43ec07121d921de25d90ba90eb023c85e408180c60202302c6f10c09181e3788606830302440c0423d80ce08f2053c08f014d09960498264830702440c1418581220612200c06908010ffe03483fe8147023c051446b812a11aa1fec06907f910160348404880701a4201424380ce090a11fc067047d0906033824082a301940a84469812a11a2236c09508d9029604780a48153023c05445178de6145a28dc6f30a35146637985188a2b1bcc28a42678126099a237c09508dd1c76377871c8e431bbc39045138de6144a304c6f10c11180637886008c071bc4301487380da4122438c88710f9217e443885e9073221c41c480d910e20323f1c8870fc51efe44387be8f27221c3c94853910e214a436c8971129206e44b881a8f9b225c3e647a3912e1e8a009c87f00251eae43f87aa909b223c8554755911e1d52408c88f10d91fe644788108fef1fe43fb47d58ff21f523e1c7f90f851e5e3fc8796908721344214833909a20ca40fc84d103d203e426880e8f4f21343d3486990ee21a2430c87710c1207643b881c90ab21dc42a46e591461b92431c8a310c5216e451885a8fd71fac43a484b8fd6212a414c7eb105121264248872908f21c4423475991221d623fec8910ff91ea644887a88e77227c39d4899913a1cea44ac8950e75224e449873a90f3226c39d475b91321cea372c8790dc9004e3ad80128eb31d6400947558eaa004a889c1cb056e0d72811c0672045435626790d4a0f701bc83d4ff18b7e3fc2806c70d20193f5e04d8fd688ef027423b40c1812e030205fc097017d0926037824888f3027423c447d813a11f2128c06f04a10936037824c849701bc125424f80de093a13ac09b04e91066038841882b301b40ac415f80da057a0b0c06d02c1022e035808a817b025c05e40bb812e02ea0aec06d02b9056e036815a810f01ac0434f5781323d5a0c6c0990319106e038841a883b01c420e441780e2105a7cdc3ad1f353e060278f80a09b04448264f8580a23e127a8c06f1ea144460eb87b580da1ed2887c5f700651f4643b87d0a21b1ae43a150d980da075c0ac47c98d360a8a3e2c2650f8a1f2444888490fb21de417280a306de4362809c06d03ae404a885c25305cd442634d84aaa20f2084274510584f2087220fc071083d440e34782a48fd321243f447e58e7e0e423d9c7b310fe1f9240cc7eb1031440627984aaa1ff023c07a827f0082028a87ec09903c243aa871c06f21c543ee0eb80eca1f3082c11850f7881e15ba87ac2cd0d651e0e035804f010d033e3c180ce8107012c0358082a1e7013c7c450f1809e3f0a877c449010d43b608b84cf01d943ae08b90e989a203b2873c7b7014d404e8098158a1cb01b40ad90138032404a3c4c8710f11438e318824aa1c30dbc0fd50df8126411285ac8010ed11df606790b50ef9437603180950ec242e286dc799100543660c781f4a16f018c85b50d78a76176a86ac06f0886)) (q (ReplayFast.packedGroup 6 0x17629b1c0e501c2034c035936303f61d4495185d919a54d8e9b1806d00d64da6668816b18d53bae9ad8eeaa6cb4d849b28c4d00da01ac9b3c16318d54d96036936126c701ac6455361a6c205a40b78d80a6c3365c0b28de8a6bf090c3c78150a6bb31cc0b18c56a6b7039407085d6a6b31a2c23c4e1582ca38529abc1691ce14d3e07280d30d2613ea775d34f0e623bac78f933781a6039427d86cf112244ea775c73126a64cdc36788d126ae095c775535780d6334a9aacc7726aa325a9a7c0e501c2163c2ec934ea6ab058c62d535381c2034c037806d00d632dc70281691d8e39649a8c33f03f54d3e39884571e3d4d361ab8ff526970dd49a4c7f711594d1e0b4816f1b0d4d1624f8742a6871d0c2df85c107d14d0614782faa67f0504181533d80e201b40358e13199605a47344e9b84ae095474d533b84560c0299cc06f00da0cd299bc06d00d6385466781691cd94cd6663861d19814cce22e808aa663197413351bf838a46fa997c2af20491d5e3ab823ea65b1bac10b532b83ba15640ad5329873610941fe532784024c9615e823ea5f71394891d1231049012e02592fa88a701442295323803a009401580311ea614d2990c7ff10294c7e7d18418a63b137420c531b8c6e4a4298cc0e901b207ea98bc0d901ae1aca98ac49b26270e9c23b5311856603d4402481788d61a944248816a61f02ec7b680bea61b168c0c2530b839204840a8530980ca07443c2530786fe0d12982c50b26070ed43765301856a090a97fc2c30522084413a52fd839e054297dc105010d0b86034861d012a197410282e122b208fa170c2e10f9709943e587eb0d490b8617092b9a5721a9297cd07f0e414bde41787f08cd3136433483b508f14bd64348840a5e7056c19b52f180de092c01480eca5df220c4288600907720ec0ce52ed8a0a4bae38a86eca5cb1a0c97252e9809a0222973c5e10c014b961de8600a5c7076492952e1877e483a96fc741037206dc02980bea5bb1c542b452db82760c1a1eec69b01720a921e5c3cb07ba00ca96cc685069e086c16f828ca5af0d5c93852d580ae03028b1c09d0136458a969c13106113c5e7878cd5084e3c5a968ccab1d7a109c75f52cf8d3e188a816d02d01014b3610d8608a59704c428a52c98b1e4a8a694d2c91a5a120c69452c9890a121c71052c78caa1652962c8830e394b0e2e084b09b1b1a743a448ef9b2e36340c98d1091db027404d86830cfe23b48a888eea583025c04d92a58d324a9295fc09701360bd495452bd8e820a9295dc097013216fc0a081baa1ef1c4487b52b990921e1295bc5e10c054ad63ad88850e414ace2808514a56313fc2bd8514a55f009c00b8144a55b119433152ab8c4e1bb2954c69505494a9e4348660a54b08ac15348a191421d223b2c7650a294a8e3868732a3db47b43ad5213a426144a950c6ef20ed4a7e164821104954a761619290949f015c05f4a41949e29041de8a32a537136c7d552998d021a7c43688a525094a5e10a86eca52b1bb410a834aa527024c1568784a523082c125528f80ce08043aa5181874a4602946c4c5073e1874202528b8c3a100a944c09509862132943c0f501fe30aa10ec25504020872942c6ff0e914a0e089928183b203b293fc11324fb076c076527b9e1610c478e527989ba107293bc2c104ea49d63448670a4e73d9438e5271869e0dda92fc06d24bd49be2f08606a4db01748aa526ba4a603b404c834aa4d312142418d14a4cf07640fd52659a3a05b46815263a0de169a930c6790d1a11da92fc0710ad50c6e08a81071a350c5618a86df063536be15782b31b5d497601b84850149496e2d18468a4b310d42188e228c7f18fc12852578f3a1ddc0525255858a0db2929c09b059603b2928cfbd0ae2493e3468672a49b0b3c124524b80ba00ca924c5f3248f1c4c37642f385e61a6c922c0b10549490e156820304f20992920c0eb01b2092c00d8086a47f07740948160a47b154426d841ca43b135490e523b8cc248e61aa923784c60d1214ec29d021202fa91ac393035e1d0a919c35f068948c62e080b9037948be7ad8746a45b177c301522b90b6213a914c7510e85489e37b9008a44b0bd41cb5223824a0632910c2cb06d9487e3448742a43b0eb420c521b8d2a1d0a1f8c85310cd0f9e1f3801d07e148663a78742a42f042c05f521580ae126c1d383e8a42720cc44c481d903a1232908c88320e1476e33e91daa41f20b442886010dc2144a906c5b707821232905c5c70b5948263488742a40f08ac183520587be14da901c7150ae5480638a8332a3ff141429a431986ae0c628fec87910d2198a8fdc5050a6547e64418720a3ef0f7c30c51f584de0d2a8f9c5eb0ce147c61aa8346a3df20cc445871aa3db20bc28a47fd8ffa208a8f5c8830e3547a63a98742a3cf04fc29b51e58bde17b401950cb85de432a8e9c5b123a541fe83f8376a3c7050418351e184de19ca83bd0770e35477e1378344a3bb083413a51db812a024c8ea51d9910a219a8ebc8850e3547562f08662a3a714042d551d180ce202482a902b100a002411f51cf812a131442651cd812e041c07651cb874a10f420b51c980ae02f28e3c7731005357607e80f101f635728e2c3ff216b42d404051c383b604548744fb180ca151444a8fb102a147060cb80a2a37f0ac41b9835ca37b) (q (ReplayFast.packedGroup 6 0x316a9dbc421215d4e3e17f937da7322342869c30f0b1e255c869938f26f90e862c783a0a6fb1084038806f00d63c447698ceb215e0c4a869c42101ca034c012801509f60fa42968c5b21a615f449b936b0e2a1c449b950d38842039406984fb004a00541f4852d18b601c40358daf99da3c4c189c2ff0626313a62dc07100de3b549be8ed2989f3a9c21a8ea4861f0c3c038806b0dca314a623c1691b350c3e372830e983f095c46846e580fe23421d1c31111f10c4e12a88d0861f163c189806b18b60c3c1d0c58912ad0c3e29d806b18b2152c2a9806b18b201bc624806d1882307c626842100c222cc4ab8daf18ae235425d83a30dca0c3c62e83a10c361af4625806b00de3124468865704a6185462343a191660e844a646e581c2034c0358101020631148698c4a874701b40358c4101c2034c0e781c3189e4dfc62243a180d601bc624806d1882307c030830f25563172189c06b0842163c9b7859b18b10826035806f18920af41578c5d0d7a312a103c209040e1b92187c61d057a201482a8405001e0e8c1d0904506260c3c38d86e511014ed662c842918ad36be21080e501a613ec9a7806b00de31240368c4100e2314c030859d0b3616f429d8505272614dc622848f0946070c62a8c25012a130407986cf0d76312c62e8daf0ec24a329d9c5d70ad54ec6210806b276233e435d8d00a763163c035859d0a5644ec17f8ca4a75f178433e8602a75b01bc0358cb5215e32b29d5c5bd27494ea637586e70add4e9e2de913aa74b008400a8f6d02894d6e9ad8cfaa7471b1c8bc53a1855e01843c2902b029208f26b7c0e101a601bc73b8ecd1b6a07dc1c381ad06de063c778904b1add4e7e2ce939d8a5644ea9cdc5df0c014e669cc825504b23b643678eb6a7333a5c75482570d9e3a7a9cbc71126d54e560fd849f23d14e4e8f48db4a72316f48fd4dcb8b5e44ea6dac0e11b63034c0fd4da981ca034c27d86cf0d961aec037938f1b52372c6da80fb04ae36c49c88dc49b6301bc6d4861d057a13240368d8301ca034c27d8481269e038c07080610042008c04a839f102e196432e8db104ea09dc82d8743039217040c68d8ea723124489d538f893e44ea9a2c6cb26894e360b48e66a71705a473753899e2238e62138f089a8f009400a90ec9a7734ec71c81951a8d34ee0cb81911a75390e793889b1c854e1e3088742a70b01c40368ded02ca366a902c5050b7a48129c1c6f70e8d4e0634d80b909694dfe1bf81faa59b108496653718a3e164a9b6c5bf214937d607280251be94d961cf8468a59b163c2ce493d9c2624f2963cc29188a3094621c193188530a66148c2b032a31ea614c197032230a2709c025002a1a4c30883ea9c0b038406981fb0c9937d6349868908f124f6294874292134d4c66548fd8022000c8e248f78d0a4b32479c4311c39163e702858e91e301ac66448d580e2235421584311b852356038806b1193314c2118c508c9b01b403593648b1f1934398893d0b1e232446a842b086201c40368e131e0a05942968dbc91ab19342c78591121d2326326873100de01ac655864d0b1e16442c688d511e2232448448d58c9a163c2c6873100e201ac47b88c90c9223fc1fc8cca9193053c326873100da01ac635458f9bea163c3268655004a005449e864f07da1cc447988c500d6232496388d491e7193c3248025002a0fb4038806b11e623f49b682391992332c2118910a6db01ac47892c7877e33222c7c64d0b1e4b1a479c8f31191163e49e8df50c9e19343988025002a163c1f6936d11e2231411c8649122105260a5814920614db60389353885610c47824df58c9a1cc449e8df50a76163c9a9936d00de009400a8ebd0c9e0fb29b6c0fd01c2034c038806f00da10c401e8dff1d7e05a40b284bb073639446d383fd03ee06b4401818f1aa21dcc8a353638ed220041fe535380de01ac6555339a38e0292775c025002a18441f64df5a6a6039407085d28c9b37d49ad80e101a607ec775864d00da4dc47164eeb8c9a01ac9ad8cfe9d6b05a473f464d91a219346fac33f26c51936326817502da37d2702c70f06764ce26fac0e101a607ec0368e051be9193675a893d00e201b4035937f06764db46378429121e1934775537f80d64d6c669536d81c2034c0fd806b02d6381464b4eb59d6a3816702865512653ad6037806d00d64db274ace9504b23ad29bec07100de01ac2148435195d25764878577126d23f647e823912b94dee129825519894de6038806b1a02187467650a3a1460b9a499d36f26d624ca49ed35b12794dde1aa8336a6eb37f465381691c91380e70181691cad4dbe49b857f121d4dae038806d0a0a15ba499c92d0b0a243a479c933047223ca775c8f904722532702c0e501c21c342ec493da6d60cfc7758e0500da38b449e936f01c2034c0fd937182d23a32702ceeb127a4dc4702936f00da038406981fb02ea37d2702c06f00da4dc4702936b067a19249b9c8f9129a08e44685371927a3bac0b6936f80e201b40358cff18ee1504677493d80da3bac038856b126d23de46688f70472192449e536d996e05b4702536b80d64d6c6698eeb26b601b4038856b1e423c5470c842d0a821954484536381ca0384069806d26c64db40b681751c324dac6f4536da6c6039407080d300da3c8470b81691cde4dae0fd87512546) (ReplayFast.packedGroup 6 0x1ad46fa8275017e3cf47a18ee30f8a35ca466c7ab04120c4c0bc80711e0a370c4668c4e8f8b19743e24c4f80e23cc439884bd01fa01b470e84210b3614ec6278169061d313e038806f1d9601b470e80e101a607ec0fb837f0342390a466c07104121eac78283131b86108462347ab8856109c1048313084201b462788cd0f5605a46238e208f57311c3d54c4f884201c403693891c224cdc9c64c478e624e7a466cda91b8d1eae6b782ff1d4108261898421004a005410483e90a5a0fac372c615060d082621088cd06261b94104423b80da01ac0e381d118c108860b48d0684130824035822108420ee40bc806d047615146208da91b0d08ee10481790442131c466842107720c4c037806d0f5636a46c38dad03a2311c68d84a7093612a46ea839f22f236e404a82af04ae03ec030880500f241549d08405001a08ec8224c4788420ee46d48481006e03c46238db90d8e313c8c6806f1b5a038c069806105f61af413b8ddb057a4122627c5291f29311e078803700de36b403080150046095c15783f72092369413b861504611eae03584c700da315c62087ab091e128c0e88c55184a01ac0378c4900c21aec3678c5d18964a3482a931084132334189820907be24a62108f948f57023c04a8c2509363152104c22108560c4c0bc8481098e1084012801507da14a4035820900da31040e880e500c2384c9c98c45020213a44109289109a31540479315184908860bc80711252311c6e7807100d6314c62d806d1b0a074425e80fd00de36ac2108061004a005462788050f0e1eac414822107d6120427442218bfa18546d1803b04aa08041104c5b80de01c46d582af057a36dc35e8dd2989f0394038808f012a345c98a8dcc988f23341898421004a005429686e507d124a62108e13119a0c4c07280d309f6127c372807100da36140358c532726311a372d0af0e5e1b92466c92922760c4c038806b119a14b46268dbd085636fa466c421119925763a1872b0b3924a621083130a5223366a3830087eb0fd466584331e090fd6216842519910c4e18983f502f2171492f842101ca034c27d849f119a4dbc038806b18b237442138dc8919b0fd43a084210626039406984fb0e7e4eaa189c3f502f201c465090d3119a3b741898c5a919b171492f842100d623344ae842d085214f421289290a5e338a466c5c524be01bc0368eeb08563b6471582ff0a8a3aa412a88cc9163038406981af03ed0fd60bc93a32276434c1fa8edd1dd6171492f91b487eb32842e2925f00e201b41fa8c5b116210d47128ef70a7e48ba458c07118b601b477c8e2705fe313c9dc8eb487eb32842e2925f00de01b4263842d08563b647158efd05fe07442a280fb04ae3aa4458807904024cbc1fa93a0a45f095c46651b588424dba869c07121a646d46e884351b9d46d6216842b1bb1434e038806b276a314a650c0711942434c2168f1d88563c72869cf13207b10d47884eeb8b8a497c036806b18ea151449b4edd8b8a497c038806d00d633b4637853f126d39d610290249b5f0ad481e4cf3a00641c2663ce130e853286038806b199633442148cce87ef0abc100827f2092029c1fb877520c208fa60fc253265d1b9629693a50a5a3baa30fccf3090e30f22c7c5b12565150e17f8ea4874705a473e43a19cda10ac734430f9cea10ac73b41798dca163c4ab83a3129a0e842ba86f90e36222c3ca8daf11660c3c210806f00d6187c2ce852b02f205f42a18423183e44ec6594c1f88460fdc1fa806b0c3a4ec40248c1f0d764d6a60fc201038601ac67e86cf198e03fc12993a08a87163c4ab894d0df21c6c4408f5b0842150c9d6461f8b1e255c1d1894d074215d437c871b11023d6c6d7806f00d632ac2a1c61d0e8d0e8e1d0858f061e1084857830f1b5e0e84372806b074633242118ccf0c8a25241df939d12590e8e18783a10dca15d42c784210b3a14ac1d193ad00d619144a488d105fe328410d825311ce32fc28bc69522f10e8e1d0858f061e36bc372842308421674295806b0c8a25241de891f0d264e4c8f48903028244ec45d81ed19250e866d7830f01ca03841d183a1085610b460f8517129a4e5c2ec806f271e3c8228bc42101ca034c03783f90a2e24dc76c936b09f64d3c24786bb0dce19c476e869f12a50e861d18daf01ca0384037806b074233fc65a8517129a4e5c2ec45178b1e255c30f861d0e3648bc44043a39b5e163c4ab806f00d624b42c190d3196a0e8c6728423077e33e48da8948874701bc2c78957125a160c03590d3196a01b463a8daf00e20ee43908883110220b47ad851709fa1b742a189370ade1c541d1874aa36b1aec32293791299434e2c78957125a160c6d784210856307c6a3806f26f9307e213842b00de3cdc76786cf183e46d26d7c58f12ae01c4037806b1b5e434c4968583259a33b476a8f3308623d043678c1f1df1434e37290d2a76f1c5419b50d3861e434c2958daf00e201ac66f93bb12920ef448f8693276d4eee295807100d61a449dbd39323d2323c48181ed028222ea869c07100d6434c1d08ceca1a736bc21080e501c2034c03883a11e8a3ccc2188f4109f616f429885050ba536be187807100d6434c27193b70a5a316c1d08daea7730384069807103ee07ec0c781ad06de412c6ba53b789c6163c4ab807100d624b42c193b71b5e)))) (q (q (ReplayFast.packedGroup 6 0x65c63984fb11aa0fa445d8529037931ce071804500da01ac11d8c27032e07a409888bb183f17040de423b80d60114036806f18ca19340bc8421183e23546398cf109761cc49d1895718d20abc11d806b00da01bc6328421004a00541f5861518c6094c468423b890222cc08081e900c2446c11d81c519e5307e21080e501a6311c27d48d580da2354213842b1c411eb62de8536808b038c0b28044843f087c3904045808a3284071864d02c61eb249ec42319f51eb639884210b3604c421080e501c2034c398859d0a0a14dc2df85bd03ee13ec6c3404581c6058c022472f8c8a0fb2022c64d19421cc421080450b3a36fc49e404599421934022872f01c51e262d885010a251cbe398842100d60594649859d0a5244ea1fbc4fd0ae5087e44185b10a0236b2022c0e302c6011209ac201183d01160bc84bb0856108465080e3023a1934098806f00d6005401183f70e5e3214615873119e24e8c2cd859d1912144415781350902126c2549205192202541cf8045190608c432b8743052a186c35c8c871932197440b404582f210ac035806f190a040c25d80e3023a01149479106826b01ac0378c8501a6009400a83eb017e02f42fe861504ee063c64180450402094c10f87ad0f1204d2397c0e101a6009400a81f71b7e1cbc1f483eb125314a49c3472f8b82331a1fbc1791942193449483f70a5210843978dbf198d1cbe294842b0842009400a872f07d618446de472f813e138c2108e1309610fde65080e302f219344948529007e108408e8db91b8612041ef80f7013e023c25d842b084201bc036806b002a008c3a1872f0b3614ec6df8c8527463224157875307ee4504118830b0e2a0a94822833703920d0c63d43f780d632240378c8500c20fdc6414dc3884236e465081790c9a24a4294842b0e8636f46dfc38b1b6936f600a8421004a0fac04f806b0c2a4e8c64182a9191209fc4734db981ca009400a849926b20faa1fbc201055e094c62783f70eea052c8c34db786fa0db26a9c08f012a354a6d6c82d0a2532860718165194133f68da80e501c201c403693b29943038c0b3806b0c9a05e4071842101c2034c0b18c9519fa33942118cf9194207ea6a3c6971ed932861c580e501c2034c27d934f194133f603580e302c63254326842101c2034c012801503ee07ec1c593430842384a478c6e9066d1936071806b0c9a23c40b2816719a123c6326817900da01ac635842d1c2d193607181310c9a01ac0bc842100da23c46358427085638446a38e1491e3038c0b28cfd00d6038c098864d02f210844788423266e333a67ec0e319fa4b4a6a3c0e501c2034c9a7939509f533f607181311c0a005421080250c2a0fac6a38529004647a434d823099e3009400a84a719e123ce7928f1b0cba3b820bcc8f301c605e40b2807100da05cc71348f3884223cc0718cfd0262368c1834dab89520faa6d1c025002a351c30a852907d61a4c9c948f382f2038c67e8da302ca23ca6d4c30b228123ce038806d11e638926d1c6c50d96368a6d2c0e501c2034c9a781f709f617049c94da38842039407080d30e8613ec2e081f699fb038c0bc8cfd02624e1267ec0e302de05e2678c52907d133a63b980a2988f129489d420984aa3a720bcc07100d6038c0368ccb18de0824623817898b7065c62d4c7d812608143ac4c5b81e60292623c07100d601b4637811d084203940698c471b6a0e2c62d8ceb09f64d3c7b64c5b9b6a01ac038806d18de0dfc66c81cf00de32bc1c38cc1055e0c44623810318b6411444d808f18fa068c61c4c5b80d601c407280e1097a175c6774c4781c2034c0fb43138dd614da104c06b00e2038c665853b00d601c40368c6f08420384069936f19da166c0b19351191d05e60b18c8e81c70c4c10480e302f2108407280d309f61cc462387c58b3a166c1d1c5bd0a0a14da0bcc0e3074608240bc807100de01b40358061002a31346658cab18d6332426381d10a8a0e6c35d86cf1e2e32f430e8405101631548a68c3481c70e8c104807100d6038c6658cc90846333a071c20907461f1418981790b8a1084038806f00da01ac030873118b616742cd88b1047614846c385730e22038c6748cf119be32bc67584cb057a040445993bb12920ef488d4ce984120e8c3e283130e62108445881790b8a01c4036859b0b3a14842b9871101c601bc0358cfd084632b46d18ce899fb01bc0358cb319fa368e30e894c81c7039407186b30d1244326c3c07100d635be6468c930846323a62dc3a304121f1418980e101a607dc21081411f29315604782af01ea1e1a3d5c2af0f552356036806b18da23362118c728f8b01ac46a8c568f570ad465d43a386261084038806f0f56233421883a31d7e36ac6238ed287471f141d187ab0626108462a8c5b00e235bc6238d9a9adf039406986cb09f60384650cf6d03ed316e3d5842100e24cdc7344c558f8a10843d5831303d24cf4038806d188e05a46c247c58746233421887ab00e21f146e748b18a5616723e2c06d00e238940b48e7d11624e4a2a1c7110ae50e8e46684310f5601c43e28c5507460804362854298ab01c43628dce8f8b2334218820900e21b149c443a3919a10c43d580710d8e1b1477b83a304ae1f121d1c07100da0e8c7124c4f84fe029a3e2c0e301c2034c038801500461b1434486930d2a) (q (ReplayFast.packedGroup 6 0x2fa627f8be8a85f16e4a1750078b82401aa1ac3c1105550ce0d582a6a70317bc9c054318b622ff2909c3c1242550be2d889eaa85b01741f65421907a21948e994210cc950ae34f86ff0e8d50a62809212a41f0f04907542784363d9a83bc34f20ed22661a78898a84b16c42db8ba4a843098ca10542386964f9c0c6542182fe0d2aa0fc26323a9507609a8d0aa7eb4fd442b541b90b62202a0cc5df0df23d9a7ffc3551ffd505e3898334a4271bcc9094835813e067a3cbc8350f2e05f2a0ac3550689504e0f69084a8231be438e540f8cfe503a40fc3c10cfe1bcc44c875b267a207c429848d04fa3b72981c3b32605503e43c886928192e26324865517112a6e33e8a9aa81303ac06c9408a81b178c34f865ea817045c17d4bb786be0d1a54fcbb70d0a1a0c54f4bb7958e1a1c5db4a9b8d0219fc54d540985f64fc2a03c6190ca20fa2a02ceb513ae16ec5c9540380aa02f2a00c35706ed4ffe33f867d17594ff633f867d17714fee08580bca7f323549fbcf650e414fd6419851aa7e7483c8fc53f1899a136436953ef8b0e475a9f6c09f05514fae0c6834aa7d319f443653e786d60d1260dc6f70dfe306a9f2c34b27c70d140ef818ca7c3178433e93df9f3e180a825d04b0ad54f763888642a7b7171c2d253d98e02171c7b453d788fe133425a53d58b122e029e9c0e906d94f462e38beea79f07b49e451e78b7a0f848f353cd90ce214c97353cb8afa2fba48bc045122d24060228900a7930d5c7aa4913808a244a9e3c111010d4f1634f8c0087ab0f5497753c389ea03b29e0c3550e954efe2858032a11b423438d51d58cfa47529dec17f23a54bd638183570e914b162f186f910f64b12930c70d0ad11b5e41988568dab498436a86d70cc64bd42d55261912647f47f392609ed73dac8e9535ba6b6229a9ddc58317094ee637586e70ad14ed619993b383ba04a40c6514d8dee453443353b182fe0d1a9d6c73119154eae7c3845ea74b1c3498253a18b8e4d329cfc033273b1434376482b8a02474c4158512a72f1fdc1ba53958b8e2fb29c9c50d02aa480a9c7d13b09694e36081877ca4f749ec66853898cfa2d5a9c3c13320114e1607381faa007400c38d46658bc61a7c3325381841a18628f7d1ef0a254df602e84b4a6f30f5c25a536f90d222a43a44f55a0fe3d529b5c3e3045a18629adc88520e14d660ea80eca6a30bd46fa534f87c612d2908c86d24214d162f093438dee3d9a483c045120d4cf633e85e123f94bee07e92fa902f131440b42e1855a0b82819c1cb2065374626c8dd0a66f04340455311811e4c42995c10305d53ec60e88fb0a34713748d14fbf81fa3efa7d6c0fb1f593b7633e8edca21f07546d64d878d1e361a627c113221d24ce2ba8932808301046274c5580ce315263ec06718f94c360e6930c843b00ec10e528b89924a2a8a3c0f7228d4a0e1629282a38300fc8e0520b8a06482a992c101113d227607f889c912f0ae444b489580d22252709c05d1c25376e25c8dda9b8707846e1530183c2063262dc03f18b54bbe2e09380a44b1d4c91252d383ae056a937c67d24dd4b36094932aa50f03ec943463f85a218fa959c3571fe946ae09491aaa2e7043c8b9528f821e21fa43ac0f110e947ce34591f29a5b18ac69648ed8d0e23b289bc053226d499e30e8756a4c31b842d5522f89be0b3407651b589b615448e551b386860e528c3c091012a13f42d58942a29b221438e510784160922869c8530c05412e96e9110a063162c2984fd784361a149164f958586093a7a1c20b04993cf68cd91909e4b213400583fc9e0b49843394ef981f61d5a775c37f24cd23f61c38daa8eaf23f43ab4ee389be079c2eb4ee1840a4c0275ac5b11d693b761e0926e9d6b16e42db89c69d431c54389841a9d3b0d2c1478fc89d2b0f041df8a30977b2f8c1e08bbc9c87080415d823c9c2b04148d94e13851e1854708c20d0461382e37690c31c0b17d40194dfb874a44fa6fac7530da5376e1ce848308d1374e317931c9ba319b423f4dcf84223f5a104ce9504ae08226e6c10d2665370e26b85d69b7b04a48134db98d1a17dc23986709b6b1a5417d4dad834a06326d5c11303f5369604e806d065a402c37683b50065368e0f1836c9b0f09bc1514d2d8dce1bac8058cfd8586092a67dc05701751ff6217848901ee12ec1cd87fd2652415441284e48ffb10bc244804301ee15ec1e187fd09c933c60488121039240c2663c57b0b022f62650c10f266531ce045808901b224a600e841691ab1a0c300423b8df2177c977871c82f31a0c7b340e38c3a4c92022c0e501a601b42108179008a038c11d842d084e10ac7118e2b1c264d1427d464d82de37ca11dc06d00d633f463a40e380da01ac022864d02f2108407080d300de009400a80e3047631946308da51b7e36d40fb88d506de0e1c0c78c691f2a368c2948c630e86412c3088dab184d08ee036842101ca034c0128015085608ec27d88d51be20fa41f58dbf125108ee2108427085631cc89d8421084e10ac639823b00da23546f884a91b7e1d0a639c0e101a601b42e08c7303ee37c2639c06d1b4a127c6f5423ba2761084215806d01c2034c03788d51c0237c46968da31b6a07dc9d18dfb06de063c8258e0a81c7038c0b781e9008a05e4071813108420394069806d00d6009400a823b184e) (ReplayFast.packedGroup 6 0x53b620383b6a9d720e42a454e9969e0d3c55b541f89b24c0c23f53c389da4f0a42bc5190dae4b9a407c7930fe110e642b880f087120c623283c10f1220ac418817f10d2507c1a54a9f80ba430c1f54a9b95362a7aa5acaf5029e2f0aa4bca7d043628a2a07d473069600b4a07545f9fce213aa10c137035251cc1a5940f8062143c94b53ef8de24f829dec3c10f121b5c30453bb8ada15bc26d85d69e6b0cfca744d7187763cdc79a84851ae1207640e8840a70316142bd8b76a5ef4bdc28d48998d022262962c0e909f53f4616f873b1ee21f541aa9237050d36fe2858f6e8dbf142c20483b68b3f171c49b421f8ca2167c5fe8fd10b3e087c6df8b8517ae160c3908883105a1e241dd86df17613f462cf864f182d167e10f859f258a5384a5b8dbf16f62ad44a08bc90d0252d42c187211106220441688651eb6527c5fd86df179253445d283bb1fa2144c5f384fd28b14b162cf864f17fd41de28586eca00b133423d459f843e167c36f8dbf299a40145c9846528be41da802d4cd0dee36fc802858323ae20fc43388a7293e1a449c0817f29a619145d750058dee36fc5b28691270205fca6993ef107d167e10f859f0dbf1d4c6a3459f8c9e36fc5d98b8717b211941dd8691270205fca65882a843f193c6df821f17b22a9c5eb8bc916761bbc340834f0c8a2f542cf945e843f193c10f8d470d2e170436f8c1716b62ff456086f727760d3c36591d70e42297c3f8883f11060b7c41683750f120d541dc93bd068d1b7e327821f0dbe2ad45ff86810c8a525c5fd46df8b621bcc34b8d470b8253ac37b86450d961b7c53f8b2116b21a042c191d710ce229ca4f46df8a0216c4379940f0d022a3455f8583200a220c962942123de1b7aa07c5b10de653b42c1940f151953b637b85b12542475c1a78867114e527c55f54eb95862d74340834f112619147ad8863293e3052a07c34f24214ef62558461277947be23083b90955087e3278dbf29a2533410f8bd9154e2f5c59d86ef069e224c431923b20ef19145ea421fa99a36fca68864f20ee087c60b8b5b17622e1456093bb077647ba83bc6f316f62ad45a6907717fd087e37994cd1b7e534432794eb043e2ecc59690771531087e37983bb281e160c10f540f88ca2b0c5ae834f0c8a503a83bc6f70b0641daa75c6f3299a2c845b28a8d069e1a4444993811fce05fca6954e99f920c02a73c86529cb3d6ca4f54e39fce169aa70c13d045e0c1aa6fc3b90f11537618e8344a5bf488406a81d925bd48861a59221068d2de637f8b78a94f2bcca53850116054d3616f934ca953135c23c538186960d1c1659380a5330834a5447558eaa1fec1e2523ba5321a7c2f1923aa9a35094a6854db8d3a37d27f0c187034a3f82a6cc3bb2851535e5d994c317fe3d8c60b54d5836e06ec08380bea9a714047b15381a70209d400d803107d153465c985b31791533e2f49246a99b533433f8681153153365d88687158152d62f785ed296947be1a794288dbf1b8c36f91eea69f170434b80b5269d532e2c28b868f671ecc1ae54c98e22175c2ae84df0c85531e2d88bfea98b0b7c1ba54c397fe14045ec54c197fe2f642d88518a97f2bcc2c18ae0a97b16c45a6482b8b6220aa2bbd4bf297a15daa5fcbc117b215f45b754bd8af2160c5bb54b7813200a4a3954af822a401a2bbcb870aee2fc29c5ce17271633429a5cbb706be061c0ad832e9b7f42941f283d107be16fc0a08303233e0c1c30b82270e8652bc6df94b4a14b42942df934aa14b16fca5b8505214952eea558347297307640db54b78ca216fc2cd81410a710d2604c809b069152d601994b3831251caa58c5810b122dda2e9c0d90ba552be8cf81bd036e293c0c480d30065467e04c919ea95b17bc10b54ab836e06ec08381faa7af4f5c25954a9858209d2a53cb0329262bac4498fe71ec552961d38478a9473e8c06d85d6a94317bc376549f8bc61a7c91d92849e1b3c6c78684871ad552760f98394a6971a4490c4749a6961d22a4dc5a50b8e2d12a4cc5050b1a14c2a4bc5e30d3e41c47af888306aa219491b86608b3f41c490888811eb6167ca15549583ce0d1aa49cb030b662baaa48c17f0b554f6e28193daa5e71c3c1a283471b9e061c0c492f2a91f1f3c3f8837506f60d540f48345037a098c04f8288a91b0e9c23e52618a0a498241cc839107d522e0d0818ca913014c05d548785be297aa42c9ff0d0a262a930c58d24c1520e5ff85b31765520638985f50dd951fe0298109017551f62e38bf0a8f72ffc2da89faa8f3373c1a2546b8dd61ba4a355423a84604941a554758b7a51d2a3bc3571ed151d605a83e1096951ce1a58347059609d2a38c69328df16f48f4546d975a16cc5fc546b848e190aa34c5c717d5519e1dc8536a8cb0ee49395463874e518602d83eaa8bf4534a06540f9766503c60a545d8dde4ad2a2dc26b054d516638886eca8af0b7c52d54558cfa1a044c3545386d20d12a28c9fb0b762eca3f6c7ed06ed513e59685bb135151362dd896ca8972eb42dd89f490bf219c42f8622a89340040bf91f0a88f0d5c7b8544585be3dc2a21cbd3154e3f5c52654418d3e50348149284a87f1c3c3765381a70209d29a8c69526a150f65e485b513ad49ce33e927325cd50ee0f49270a7f30ef49fc5439a81a40a4a1554378d0a21b2a1ac5b12869))) (q (ReplayFast.packedGroup 6 0xc1c10c8bfd1f422d6c9098b1114be3d9c83886e111062204428883711ee0ee429b85390a0a15d45f785c71fb13e860a0830704321a142df834f290e15d48fd853927960ee45c283d3176216cc7d05487869e05042df871b110a521ca4754b3a90200ca9bbc8371eb6140c2e385490e96051c9bb54a78bc219f444c860729271bdc0a0830720df08647b348998c0e1bdc44c8bd720de161c38d8883105a2ff43c483c1279a2ec2837c89915821a145eb86070de2161c5608b5b069e2f5ca1892b49133181c37b889920de517e2c38aa6a0df50a42c38a4c91332264303867d0dee1c6c441882d2926517c183821920dd517e37b813128bd524e33e943920de2a9c10c85b10a024b2c18348998c0e1bdc44c54798b8e2ac2a33c5c72891517e8048a4c9133226455a52b7879a14da44cd43914a921c628291fb0a6e162c418c05d07d61b5e01882308c0f0b6c36b8141060e3f245ff82190b7e305c2f08957159652dc4388bf128fa1c0441885750a7214cc1dc805d0c0e3d4c427820d1eb64f041a2483185b6305c56586d702820c1c7e4887117fe05fc10c883129064f345ae86d702820c1c7e482db043205fc5ff8c17159621c441887390b7e2b0c95b8a6090e3050418382190b7e17844ab85050a6e0ee402e8607109e3d6c431949f182a1c44a7c48318dae16fc0a082db182e17845618acb0de22fc4a3e85030e0220c493188990b4e2d7441f921310e20c3458954578e3651264418881107a3d6ca2485a6a87319f410d906ea853178433e9426a0071bdc80153f7a7ee180aa10c537077218229a6c34f2699503e33e906ea4df49bc232884f1fce16a244cc6f1069e22643ad884310a6169c93784fd28cd4e862c591faa56f0b7ca478853256d3d8e02e912e9dbb2d541a78aba906747648ea46d7843e0b6c60893a105b6305c56188330dae08647e4817f279a2ecca6b945f1db91b5ea61830714c204c410d93cd17660f0476e86d7298120ce16d8c1715862b2c9d086f116ba0d3ca638bff29863d8c44c873b10f2170442187d510aa20cc10c8fc924de05fc1dc83bf23a62e1c2308693220120ce378889910660c1c0988a610a2a146496c94cb0772027c27992f38d2612d2909d21325e54f8628585f328b14d2e285924895971a1433e8acaa5e748cc1af83391b9e4bcc38a934aa79b1d4c7f753a185b62f629cbd08309c94cf63fc8770a4e3086442347658eca1c8291dd3cd0cc13da67b48720a22b040c159905a850f086c1434aad8d0a19f4556506f8e363da67b292b69ec7305c5ff8ac316ba2ecc1a795029e6b0d04181493f869e4454938484786820c02422c5c70a06053c418481f8782207a418d4eb0b4d207e1df8b6485b73cd410f82db103e20c44178bd290630b6c10f94fd175a2fe42d98abd16ae0d3c60786810de6224c431923b0c92303240fc2db043e53f45d68abd181e2c3440f8bd317f216cc2328b57069e1a04a858ff102fe2fac36a850304c63d8c52d8345108a0b7c1aa9396903f0b6c10f8abd16ae303c5fc9457103d20be19d933e903f0d3c34086f30b62511a231c35706e90b6e79a82db15821a143788b5b069e53f45d88bfd0b66224c7f3846317ae3fc4a858bef02fe140c2e385a688c71bc41a786850b661d6c417886d0fde14041e094290a3204c40b8830325ae0cec58842dba9fa41bc7f88f3505b62ad454c8aa71062161432a8a8c85b75344378846305b60cec180821927c10b6e23194d10a7619f416d881f0caa540c5b283bf0b0a50a240fc53b05b61bc4a68867d10f2215443687ef16762e4c579846506ae195499e837516de09e4a824463aa0e19549d042dba9a219f43788b4d128624fc5d28b032a322f241a7881f0e063da423195011ee203fc0f582db019e211c2e753a1869e543c2c28b20a5e751e4198506f9e6a41ba931c7010a06171c931874aa5bf11949ed5213805a52ca837c67d0de253f483785af0b7e53fca89834f1132484c42192df0e1e0ceca108302a5bf0d3ca53817f281e3f243938300a0df53f496f950b028205fc18183070676086497993a1156a2a645368ab108ca171c905906f25654e861a794392a2a524ca8885b305be4e845ce5515869e19f4378889910f2210c42a926f077214dc27e8f632a2e169aa1cc34f0cfa1bc45d2951914aa0b7ca478f7106ea214c3f7926f0f9a122c96c52f38cfa2d345a28b2d0b8e1194a1c864916b14b7ea7e821f2a264bcc96f5513956a2a64a8a8aa6a5bf53f4a7f94d10cfa1bc444c834f1086486490994a702fe4b7c1a354a7a9a2224c7ad94a72a26534c95995178b8e2e72a89d5171781484ea688be717922e9427f857b242553fea898b3aa5e71c3c979833b06d6503c180830303120164a7f551986ae2c0aa8bc5c725655456558857b1061544e5a2857b2a1d544652285b314a9543e5a688311659543605a8c1eaa1716fc0a094baa1630274858550985be2932a83caa7069e2cea814c58d23f53cd63a8833f1e6a0c0c0d481a10e861b1c1cb474d8cc240a43a65505877a49baa81c465103d41f6098907caa030d3c88a92d6a9ff056c87c8334a9fb1704a7a54fb8772181aa7cc189013205047058536a9ef07641a3536fa6de1982a7ac693243119862f08660a52b4a54a3954f39f3e4b9aa78c28b0faa2162953c8790bc24a9aa77c2390c45) (q (ReplayFast.packedGroup 6 0x351e2618f3e92674c5c6fa42658cba0992489c6eb0d2219cc8a886a912230ecc23b448da42a12342df81410a6e14e4282859a918b0cd419881e302b512363488911242a538404b848d118a08ac30c83070dce17b42f78137126600ca488c1ad0362068ca5d48c5891a532c3489215043e17ac30c848d0aee538404b907111061f3446280bf01a603544809221034e3cd2480cdbf25d5231611382190d22087c2f594e1012e027c6a386b90ce636e413188c51ede0624aa3448da9c21a4490a8645012e1234a5b822b0c323fd418385ed0bde0a441348137035a00cc7d1859d1226011448b890112221acc34f9532891b1a4490a8097043e17ac30c934902fe06240d581a3034e1d0c36686b90ce647cc13183431b86123448b8f6f1b72377e5ae8ac3069e53445d98b8717b22ffc34394d894331bb42ce83271c363cbc3a28dde891b087c8f98461060608642f58097013e1c8444187cd118a3dbc6dc83b30e42220c40d87cd0096027c46f848d143253443908883107a526c55a91d3154d526e390888d0fee1bbc1a794c5256a1a1c522448da9a229fc5968687091a39ce59083bb16752866a6886ef06ae29b41a792b5050a1a1c16f8a1891bf1bb4a688721110620f497583271ce62d3459d85012935231646f88c512020d3ca965349a69206b40d894baa6931a4490a821f0bd618641a583470596420432283550096551448b95490d3a543c9a495369b7f54646df553796ba54dc1a78ac2aa6f54dc56155458d22485410f85eb0c320d2c1a382cb21020d540258721111a1fdcaa295492a971a747af5549844e17aca708691012e47ccaa380bf242e4f54369873f0b3a06dc09b82ff1ede4e2c1d99152aa8f17046dc9527036d551646f88c51202550e1a794c49feb0a8c1a586cd03561d0a58bc74b1fea2c5a774ccd11dd2095c76245d381aa174a5fbc70117ed55062878127060554fe167824aaa7b0b4c359553b89b61062a9cc5750ad615da739c59d1c363cbc3a295329c37337473981691c354286850832eaa6f531453055358b3a4e2a6efcddf1a0205947174f2f9d1a3cbc1b98efe9e4716742b54ef799863bc42138ef687430e846454f039e063c843a28f2297d30b6c5f48bd0aa673a3c78083731ebd54be9f8847aa42b48541e883df0b7e025ca998a4f01a605048f1952f1edd54ce90a822b23c554c609c952f831252ea90ad2152a5e087c8f986910c2a44340d98306aa5f015c05c83e90c2a0c0418390c3034e0d1c1908340a91f3dbc09b8302902f197440b4e9b874a4c7a64fd48f193e3a6c749552d85be0a12a95c3352a5304ac3765527826e00caa92c0e9083153fe2ad854f0dd951b6a3694caa91f523ca7f552389a213eaa90ccc10a8a31a2462c0451189547e168824aaa3b161c5b754cba9962f62a8dc5130f1213fc5f3548f84b2094c6554b4ba91e2d2aa8cc715273954562df8f53006604e429955139dc6175c2e881e5276d544611582a8aa1f4a1460a52c381724b0aa85cb5d2a0b2cec2c18b20962f1bfc58b55039e063ba41b98e6eaa032f042e38bc8a9ff3acc74d8cbca9f3016c86183e8a9d706c43a154e38e1e0cc2a6bc1270dd9196e37b865aa35f17048d754c396422d345ac8b450b8e0fe478a54c194c208e460a54b7a70617ac347826f0ce6351c36083dca70717ac347826f0ce619dc26c8477074e08ac30c535ba6b64e0a8b3c3571eb92cde1b09166963f2cdc2c28b1e966f2cdc2bf8b1c96972d2c5a1548f8b0e523a58fc57b163d529e37b9272a91f160459b4b4b8af62d2aa43c3571ebd51b62c3858915152a8e2c385811545124e24987429c4314042d888369c3b47741a24839955e15ec55947099c4231b42158e1c8b4b1c2428184650b66171c6e788390b49515e2b7917b0ad1237e02288dea873098ca1c4bf78dfe2fdaa1cc4610cc54f5606b80d506d94f2e1d2841a8cbf178432f52cb82823cd26e7c5c71b9d3f6637b94389f9b16c42db8ae8948750a45214dcf8a063f6244cc3b904750c361e0830c89d3420c274487b9f9a3a8a41bd4e31125196e38087031601181e4098822861b0efc5b642db8a02140c5e3421f843e0b6c3038c11108a0c34965946d0a9316045f5916127a90c36303821f108a4b2c5fc85b3175a16bc6078abd0d02252416d8c1102820c1c7e4817f0dee1c6c441888110ca3d6ca4f8c0d061a2fac282871123ce53e2186cf5b181e2af43408865293e303441b883d0dee1bbc28185c7241615243a593830cb60d5443d8345061a373c44c8b0ca597181c10f884524272f4c2d88bf8914f16fc2994845908a181c10f82db1822229c2df8575028247ec8ebc58117d5229e4228607043e0b6c60888718b0e2f4a433c34f05be511a422c21f0c0e0b6c60886f710ce2fe46078abd0d021bbc0a083071f924ad40bf834f16ae484c4388b0d108a2faa433c607043e4f2c5f58bd317f20b6c60886f7181e2af434086ef23ae20fc43388a70eb6527c1a78c0d16ae1c4438d8883105a4b2c0bf94d3279a2eb29e5c607043e2f4c5fc850105b6304437b85c728ad21c60a08303060e16fc28288710a6e479c118820d068a4c1c1c081bd09523db2965cfc9252a0c1c27e92caa6ef16cc5d851018e221bb4702c5f31c093e8634983d32201226638993768c0f181c37b88990b7e529c56081410d0a) (ReplayFast.packedGroup 6 0x19f432f46618cfa19827d0c5bd1f414b9ea17943ca5a71a6c9b551f78cfa4b9a07ac69723ed010607a8040a38303cc8e051bb82464b4a0a4c065029112be0e291ba895b12bc3a084aca0a718749469053048150de30e904f01c5501e0278ff8a73b1bc4a1b538f8de221b29c2c5b30eb53f3e02d8fcf0289013602680869c4f39fc67681691c4d4d9e10c8608a0ff41fc38e5365858e49fa9b0c4e127ba17429a7c097013a12ca962c155242f15bca9d856ca42b055419a51798986168c9b2510d86421bb240bc39f102d41de374812e9b632c9434f8b269b1305bc0b18c6897ef1bdc5fb448d899a13ea012c025091a1a4411582a9054e4b046c4830104d6538418386cd026e1d0c1a094f90bda36c40194f3b8b7e54c40194f0381ae4e1274cd47d17fd377e0ec81b49b4700cc0c483469aeb1c5483b4907a62e1b4a422c34703b24882012c64500490fa60de81b9026e0fa2012c0251b6235d2012c025108a123410f8db11b460f3c6af8887120d36c6022890e804b0094a6580251b12542ca6886ef28da161c1a792110d0e2e4a6d1c691271d35de9b08c8b26ce3132012c0251b1221142468141037606f40ea8db10c8a35d634888450282467c6ba8d59091a06f40dd8d891aed35d629b86eb1ae935de0ea83e523c6089ca478f6f1ea6545409483410b364c6438a84190bae15ca6bacd590a6e18642848f6e9ab30f442838536926b1a9c33949178e224e721f4c0990065009610f8025122e221c2468d89108a53846af86910e86241c1f4913b096a377a1f4c3cf07d20e9c35c91f2920f53842f58691006609cc886867291bf45e47944025843e1914012482b813a485a012c721110620b442286910e8617ac246913b0d7219cc04d8025096a4d3c6dc83b90c2a241c183813704e600ca012c5eb0d2221143a186b90ce647cc89d8d89126a1234a708d590c2a16748f980251abe538413891f3243a118494f809b0e4222343fb85eb1ede11d41d986ed1d323b7c6d1871701123cec415835506860c840dc943b298520aea688721111a1fdc37783471e0605fc17f88df105607a41a7837b210a484414186871aee35d42118a309e7745e478583211e51368e2f589011b453b7e2eb8dc32929368e2b58da31e060bfc86c81bc9d3347cc90e8721110620b474c8a99151a0eec5534e999e663cec9628ecf0c3a2ae26afc189026e06ea6acc691242a501a6a6cd4d1dbe357c13e8e9e9a9b353413c827f1ab135366a6827b1d314e2e7558d7904fe3bfa962c789154d242e26885d8920f241c0228789121520aea688a7f10562cb28bccf390e8a3cea7f2c0eb298924d6422869122f121162df89351b122114a8581e9299641c444687f728da161c739d085149924d649a8d890b8216fc6ef4935926a087a6b8c23916a124d642281a51b121cfc348834706960d540ec82711fca07ec08a954b0da5249602880889227035496248459ce636242e085bf0b5e1cfc24688450bd6526c48994e106020c0c04481a9026e16741a3834b013609c4a43836b0bae249427d80d3120215dc0ad938a924b026c1aa949b0d221b4c08c86150d3a19b4929917d00e254e47ae8b87126a35c449254878b3a1a449ea8da309f61b4c34e938b2a16521ca6554bf86aa3d7a50cc1dd02b5244e39f8e730b5e2114322949b0bd636242df848d0d2252fca70808929f20bfc48981b5068a02640c3818904e24a7c2eb952d01da240408c857702b60cdc37485eb0b8216fc35d91f308c2237e50c88df16b954b62ce806d00e254e432654f98b8216fc30c830729f206a4a6cc321068d52fe6c48340a90f521ca5f502f81ce40ba739cd890b8216bc24688450bd653647c08e73058a0bec06880d301aa4f544808913060604dc0ad85bf2a1f15dca9a550782d2385a489c5eb0b820bfc19081b50dda0d0c4894e738b7e16746c485c10b5e2114a6c8f810bd60d1404d82c105f6034c06a8347031206a41818341120215dc0ad864c90571bbc34392b5069e541c5a68e73105553662f586910c321af48f98673074e0b0423b94c581b20bea6c4c7530d2246746c451478086451a6c4c7530d2236243a154b799a237040b28e169b1336240d281af26920c0aa4dc6910d524fc48f9534986fe0d1a96ec5d725b93bee8d5864c9b13362411593489daf3b5c67a82571df54d262d78d890ea61234422949b0aea15dca658587269245448f986a9296e0bfc1c9839706c63b8c17c925f219d52de4438753036a0d0c4838fe0a93716bc4228d890ea612342ce822f01124d248f9949b05fe1af41cb549b836a0c0c0c381890672056432653498b3a17ac2e087530c8a4d2417f813707260e5c1b0836305f2526c012c02501ca11daa4dc09d1ede11d493553498b8215c40da8303030e06246e1833902b215ac38b86ed0766143a6c4c7530d2236243a15217874e00ca6c4c691091a37246c45215874e18626c4c5c10b5e1a443228301108a538418383390bd6501c2ce81a90c32430c1d383a5068e1c5c8f990931e5d19363268d9f18b205a46c44f3f949a08e45ea4f2f9dc615aa6e4c2f505511236246804b0d2247a49e694e10b7e06cc0d881ab060e0c0c1a3822b06fa0d5490b8df50c2a1a746e4464d9c36193463a4e1b82c6059464a4dc98b3a3d7ca658dbf17b22ecc1dd8b869b7f39e4672816f1b91))))) (q (q (q (ReplayFast.packedGroup 6 0x16ec436559d85220b141a581df01d9566e4d485b51699566671b83d3296146ce8d982a4ab2f136423b5377a6ee2ff2acac09b013a4542ac9c26f1b0e564615381090179563e2f7822501e956364fc85b517f9562e180830300b255f2ac4d0f1072d3d967b28604ab0f09bc919558581620aa23fdc8010ff5128e25191c8a67303dc45984852671560e1068bbea9e719f4a7955818dfa41fa80fc103203d1ece15d83110f660902abfc713066d55f61378273046153be38394eeaaf70a8c7ff8344aaf302b41545577a0360c02abac21b275d55ce2a88f9aaae30ecc23f556f86620cd40f1952b25da056a752c21906013296652842d1d4944ce00d9132aadb014c0604ef388623bcaab5c5bd07be14c2ab4d51900654d9626f9364aacf0eec2db868327e552560f094949d730ae415a82ad1d7155860e481c118c143a62df90e8a6430e7423593210789554e02d8530926b17c449a5507aac2541caa955658b7e14da818c5052061558e35391bcaac3065caa94d35832e064469a555f8dd20cc2933c4c924cd55760788080aab707140808786aab3133c20e4e378b7a14e26a2c1e50bb534e669c81950322351269ccd39032e38da6c8cd911a2d362e6c58d0aaaaf00740434d919b36064c6c84d8b9b16064c6c955559a2a342c68b84c904020e6c2129436aaa7350c0c88d36aa0f065471a49158cba24529b4c2ff072d38369b481752a0d318e631817502d23832631d55318d10c5e6318175062d554e0b58cc498c7329c0b58c629c133834634842d1c11554601583eaa4df16cc937554f89ae4c4aaa6c1c5200531060b58c40aa930844871554587560faa6f1d545190205a46f155478c561bb221dc43b1bf555160ba816b18bd529626694a4aa6b0064a9a5539805e0064346868b07d554de017818c9b1307940af45cd8b9a36246254d73897e13246b9501f8566407c9955535805e0faaa99c4bf04fe4452a98c1631a21408604982ad04f24082a96c1e51eed548610882c9049153e6091907502b15386a5581d7036d28660948a18a98b04340fd54c389aa0eb420f549ba1f2523e19c948780b20c0aa36d1d107fe50f60058011204950be21484e4a8030e9ca54459f8d16167a9b9c73d05454d5e34a82a2a66b048c0ae530185a2093a95ac1e302bd03862c380e0a14703ec8518080a54f12e4273476589fe15e43b247478df21a7c3a347978f2e146a918c4d708ed2a8e1a8940090732a8c41c51298b7a12d2874cf530a61431e9f886a90ce1425e1aa823306613fd643088a89f3f1a749a84ef98a1a15ba70cc339060524ee115893a9c030ce41804dfd85ea372e3a983949aff1bbc2dd835125692efe02e882a92af1bc495349538d2a47a24a6c06d068e04a40194949855e3be24a0cc1d0d062efa49bd1c3099e15a2496c27104d2087a48fc10309cd243e0d3818c8f03018c3c04903a0160932460c09b012e0a8446048f98c6e46023efc10305ce139c41487de91cf12ec2a0932891a3044403581e721d122ee04d82c901d922ce260839f07f91f8609493008eb70e143a146a183a244a22e6c16f02d235fa2cfc5eb0ce50c5e0b48dfc862b03ec04042fd8be2478211bce1926ae334a0a4c66d08f103967cf88d481c316e4950406199561874665404591a201844ab80450caa243a030d42f129a239c496890300c20b5c37c871d111a1fdc44188650d2a011448786511292177c07082fd0d3e0dd44a9873706a23d9c45d821904de3fd415340e19ebe0d541a2826304de19844a94061808a243c328894911ce50bc4a686f90e3a220c41685df01ca0384a1e8149062a08dc0bc891f09e601844a082fd0bae4d6c918859e846f01c4035825304aa4cd2030d42f129a0c5411b81490df224b438e888d0fee22047ad8883105a240c4738045121e19444a485df116601c4036806b1ebe1a843a5861d0b8a48c449b85cd00c20dd4a908737218d0186038806b00c20b8c12b884d212e33aa18ac149008a243c328894911ce50bc4a686f9125a1c7444188811eb6222443087c1105a240c2ef88b300de01b403086230c4a132417e86a30d3e1d2c4a985c51b0e48c410c89371ece05e412d85cd0a8a1cdc17183152236380218ac045121e19444a4942f129a1be438e88850dde13cc48f86831b961d6a17ec355068a1a7c1378952829324b448188f906ae50bc4a686f9125a240c38c871d11021f8447c937311122184022890f0ca225242ef86250c46132444187c110a222cc037806b062e0c5417e814904320d0464f41498c0a097412d839b007a0b741718148a87b011448786511292239ca17894d0df21c74441869d0d2a497c4a99427a6d63d7a496c8e7285e2534022890f0ca225242ef86f90ea60bd4496869d0e3a3d7c444835510c20e44311833926e5497e33e885110ca48b492f8660925b239c022890f26a213cc022890f0ca2252448f868311ce1d4c34a942f129a177c37c80d3002a08ec7b383c1043224b43a18dc90b7e02f292fc21904c60a8a473d42f129a011448786511292177c37c88e70d0a509a918c045121e497c2c5892d0aea01b407080d300de1c5419a894120121e24098813307820ce445d891f03f648c2a1dc6ed0a420c1aa17c0450c96243a9b5c35523bd478634791e0a6570acc9954d478b8a351a49ac689126946be05c91ae8cbf) (q (ReplayFast.packedGroup 6 0x56a7bec10100d212e404a941d1a1e55247be8825100a071c0e181c11a3e340c68281292b92425468e541da83a347c8d692691a2a043c08084b919423e1c68e8019285e209482a88b311ce14ec681960983ca056aa0ed1ad24d2040425c84e5104a4154459853d194234727bec4b9020201a404a9549283a347c0e38f7ca83b4154459853b283a070c0e08d0314323412a0ed54900d2025425c8101109a208482a941d0202581eae48d1ca83b12e404a845d20ce3424a0e8d1708a6022c68a80d501b2108c86b88b2a83b48f430d86372839552615582ad055e0acc6868d0b2a923482b02c4231a2a01442108088abe7094c10082af097601a408180d909be136468f8d19012a57cc68381c7109a2084b0284231efe3452b02c4bb09ca3dfc93455f3812a12ec0348f852be6202482a902b100a08f40e881cd0616340c8d88d04ac033e14687810304b200ec040876f10525802b01cd0f04b2040c159929f05ce09e46865601896e57b2affc10d063630947c28259007657baafac37d1a2144160b08d029f13082c18348d1898e234468f4cf1a1ca342c157810d00d237347bf8d1d1a2a0e6c8798f890116342401a845b0402094c68d84bb0206239c6788803101234143d4902b047a0c446899105231f0d0c68650e59ae6348416886310496006c7c44d738d3a463c6818d732bea343a6b9d1ad1a2a13248728dcd1a3a4ca4404902b021a43c40458f871a12006c6b982c30c96092a6b9cd0b057a187410082431a220c446b955f783b236aaafac10d1efe345487284c91b9a022c68e842108b64ca4afa8d1aa31f0434afb918f1a3557de0eb95f71a1e57f66d595fb870e3442afcc06b218a433c6858c9b1a1957de69084c921ca04347bf8d1507363e141fe95f5a0aa2094af655f39166439629d8dcd1a3a150487240858a760214af890e59a06075c87255f18a7615147c68d1e810b14ec07484df1a3e14f42a28d1d1a0611740ad8019010957be07e8080abdb040c2754f85885610a42118c251a3a3e1468a55eb8cda1aca885c2792215204608188111042132421584eaa4870c8c68843598cba0ab4049924304f241443ec909106b20ba23e5c2b90f9557a616082fb2bcf0a3c18355e5863a344273ac0931ce9578e1a18d04a86f094c12b8d09184a41363f0904d1a351f8615e861d0992040caef8c2520ce43cc68e8d072b9210a4412882720aa21241ff84030d4a0e641cf94370a7a196468c8d1f09ae1f8423c55e18c3a132482a906107fe004407155df82060af412b94a58856499a247c48f2949234626084bb1a32346c04e88d0abbb123c68a55db8cb21a92aa7c2af00ce40943c2905b03fe081442482771a1a1a941a1865928e552a635284810cb211e28cbcdbd1a2140b6000800920591f860f481c30382340c6828c1f0fc13e662408f991a26072c6e18d049f33135c06180c92a7a196433684e71a1a465c411486f89763e64437881120aa20841ff891f07361204aa78d149f3306fc15984bb0d4a19647cc83ff20aa209448f84812952370c0178d05039607246898d03065205627ccc3991f31576644b8d10a86f002c1598103097601a47be5173905213aa827c1e302be05642aa80191a3a10a42168d1b1f06309263ed5b12a79225e44b8d0721b204a468281cb1a260dfc9ea8eea912f07048d58d0480eb132430e820501260af4033943707fe095c401880920aa343c8158897061601d4827880480eb03e403a8d0718fa046c86c504fa35634140e081cb1a0e35ce68981131dd5326ead38421235a3454224845b1a2e35cc30e839b209e46b468a810f01260af4033861d112e13241cd830b2026341c68891731a26022c210845b07fe326c68d55d7882e1594aeac7451a3d574e30e839b09921012882c20322094aae31692aaaa3b10fc6e94f37aa3a33942158f36aa3b108c2138cf8a997532c2c4951caba30c04181950780b205126fcd41128361892477d50711dd35ee2ab854d0dd9158e2ae85632015349e7378c8b02da37a2312c5df0c49348e0b6817302ea35ea13ecd2304fa09e46934d239a4609ec6fc55cfa8be2b0aae6c7150ad9572e2e084aa9b8f49a46e34dd5ab9637542438d1aab9712242418d18a24703f489195bcab9312ec21484eaab8f132c42655c580ba0fbaae1c4832b7a1974ae0c823102611aaadfc30b112d56f624192a6ab774a7c94e82a6801f003c1fe55b99ca237fc0b48caaab6f0d2c0ef8344ab6b1a1c43655b382161294a9155b18cd60d2aad7ca2b03da25b24e9c111009926dead789d30b0a26daad7c57f0af626d2ad6c687051506660cc92d896f31c045bc55ab8d062a22ad4c34f06a225eaad3c10f0115569624b954eab471414a2c494589fe15e428a48bf8d2e568a1f4c5010266145200fc01f012e00ac00b80290b5e25141f488be928b16d44a255a38b7a0f7c9a752a987b240c28b4c9230b662512719c097013645a26c8c0970136440a6a0c69b1ed934fe6ca8d41032a38ca69dc09701364aa264ec5030b4d310e0ca8d3e9867310c6224c319a763642616cc31193a30b413c8c32993b09ec13e8c9c9973027404d914e995332a432e8cb8a1b714b41f64cbba0aa0ffa64dc80b2ab5225644a90db261930c66188c9b04fe32eaa7dc4fd0dc253ecab255a18d2a4862189c5bd07be0c4c07a559f8cfe) (ReplayFast.packedGroup 6 0x1874685929d1f2a3424185803b0102239c6818545001e1a823aec0930572132488a80692aae1e148158787101610ac3be875d2c1a100c681853b11ce342cadf815ea22b01a4aab878520561e1c405842b0efa186c43b960d08060044681853b02be0c2c121960aa0af108c82b426585720992809c0851a0e3df468c84d7013a1df48098d0f021e431435e8d0b0c3a3482809c61b222a419c68482531a16022c04480d7202544560428d07283a58b4aa4861b010a341c7be8d190976555c034806b222a58fc68696431a42187494f8d0aac8719b498b511589ae027425d955700d21df407691151a1618746908f93059a344c6868373204144563be88bb05a23434690809304f24452b1fc09304f2416ab18c111011558b68338d089f1340ac770477d9f1230943be84212cad3e263be96551a36596468b80e9086234548c0862f2c6234823bed6551a361df425e8d1f03ca076c6818d072c5a595468d877d0972346425e8d1f2cb2345c7c48d1d088e55ca7c4d6551a361df425e8d1f03ca340c0ed892982d6341a3c1c4810ae11df6b2a8d1b2aae1df4b218d072c7e30944948d1303c6340cb2d96551a36555cb2c8d171f12342c0df80d502d6347422387832b4e342409a8d0e9253595468d95570efa58fc612965b2c86341c7c48d0b00ce06fc15d89291a0607948478d1e92533e2468596551a36555c15d96591a2e4d7c29d89292cc305ac68e565bacaa346caab96591a2e3e2468580e9012a02440628d191a0a0eb40ee81df03c2340c6898d1f26be14ec29f8417088e3472b1fd6431a0e58fc0488d0503ba5922b1fcf891a1658c4690965b055e58fab2dd6311a42595468d95570efa3e2468581bf219a095cb1f564d8ab2340ab21d6551a36555c3be8f891a1606fc04281d503b230946828d1301220aec86682572c62343cb20c6bd1a41555e07e81012c851df630d96591a2e1df461284492cb2345c07480d52aae10623bec61b2cb2345cb2a8d1b1f12342c03381bf01d25934b208419243a0e9468c809524d21df2b26cf891a160aecb265641acb65902b2fd1811a29596eb2c84451a2d5966b2a8d1b1f12342c03381bf2cb2340c0f181dd03ca075c6898d051a3e341c15d80910202596c612842b211d596eb2d9656acbb108c8af565bacaa346cb2c8d0303ba341404881bf1f12342c03381d71a0e04040f18d130576079468f8421211d5966b2d8d0702d23094b2c8d1d01aa4ccab2dd6551a3612ec7c48d0b010a07540ed81d9184a341468f8d1301fa151444d5659acaa346c25d8f891a1615040b58d07010a07540ec8c251a0a344c07e889aacab5954612845b2caf0354045564dac9a344ab2ad6312ca71aec690565181f6593e3678d0eac9b07640f196491a0d591607f80fb2c87341c0428c249f13590c9218f88ac87590cb228d02ac97579468956478c6e092ab21d6431a4258c46125643ac86035400d8f872c8e3094b24c1691a05591e1088d0703aa07641a6492981d203542238929010d59160428d0701aa05ac045845d1a39590e07390e2ac833474932817503ae341ab18d63102d2340c0f18d1303ca5752b1dc4c9099612fc2628d171a3e346c68c84412ae558c668381d91a26076caea560d8a8a100a7c4c0e71f120922ae4c6cf1a3555c6a9080931a1955561858248a66f03f43c053299e0a55c2872c4dd083d1b4625d82c308564ca4872803b0da14ca63b4880107fe186c94f824f06520d12872c42b01fa12ec03482c32bde2864682809111ce186c31883ff1a42415487283291a260afc0e58804a1cb0924016815c91cf0b0c94e824f2c1a3422368cd091a220c8c839445582261b42101c4b9073a11aa0b0c0851a0e04041f9842108ba115468e8d152aaa5724024c0490736040425d8069104a20a482a88e726520ffc681853b0a7a186c68f929f03ca343404982030572004c3c3811b2c620582809c01b04953736aea8d209ae71d146904cf18e8a344a042d3371a2e35cc690963f1ae634846e68d1d010a12ec35d8d1a810b04347bf8d1521ca342c6b98d212a9202149948cf11012340c8159013061658ea99bc449266d58eeb1d8201047a094cb1fc6bd1a1d58f61698dd309ba00ac076563ba1e63422b1cc2d11a4203ac07387452baf176c68f44139a4212fc081861b055603ac29d840f0826340c03281cf26be342c164863b1a1a4a4c42486a50cba494468c535f839e0194188910b100a4114830800d0485442e003800926bd3ee608182ab059e0b2c6858d0d0fc250dc6848daf1f72442a209c4132bad4cbe0498205026a4cbc68482570f063092b1bc2ab05860b146858d13040a0c44985c2430f1e4c2ab1ac087184958ce150827904b22812b18c1c3038a58be68183291a250b9e156827905cd58b60b48c24ac57043cb14cc252c4f044c110562582d2588e0ac8d02ac4314ec2a29104a36307440e681c71a0634148d88d06ac3f159468f561d809e342412995a71a1d586e224808aac33112431b92410831585e00b809d01a23464043845b1a3611247be8d16ac2b01ac08780ec856f024c15b8804a1a30abc15a8d0f21a23432b09c4d30bb1584618d960f897612e425f8d171a32348431794c2ac1b0954b05cd110646342a925d0c3249550be0e78d110646340a7bed6051ef950760df81c30382340c68285550252))) (q (ReplayFast.packedGroup 6 0x4a4682812b005e225c0678d17018e073468f85678aca3ea420f40c7804e00843be889701da413c683831b0ace348422a8d0f097e4944077866b1a26031c68581291a0a02443ec954ea09f033c68b85671a42009c010877d112e03b4017904f099612fc68f8d1b0aca13e489f47d9819e345c3ec8d19112e04a46828091002600bc30d94c308323f1421091810886112468f8d151a36158c612504f825234140e080910026009c010877d112e03b407780c71a16019c3c38829019e345c3ec8d19005e413c30d94c308323f1421084431a3e4c9468d504f818e342c03381291a0a0244009802700421df444b80ed01de1e1442487d91a32159c690802f2bb611fa067c5671a42494401380210efa225c07680ef0cd6344c0638d0b00ce04a468280910026046c30e84c9283a341c0e080cf209e4744812879d1a3e004420285c7030950760778085063647c67c2926718491f662b38d21098a009c010877d112e03b407780c71a16019c0948d050122004c08d87d91a2e50747e291f11a3d50762b38d21098a009c010877d112e03b407780c71a1604a4682801302365074aeb47d98ace34840638d0b0c3a51aa2b3c129025651b42b395b10dd9159e44b877d025219ac689946d2a8e34649288027004203b40778d050026046c195836d06de3f7c68782eb0fb21e649868d1f0ace4522aa3c66d069551b644b866b1a2604ac955953ca8d7494401380210efa225c07680ef0cd6344c0638d0b02523414009811b0982507468f904f0382341c042831b1f0a1d5c612504f8122410ca36830b209d5076033809123e1494601380210efa225c076866b1a26031c685812b005e494468b8fab0892309412b941ca4a3009c010877d112e03b43358d13018e342c9288d21286e50766878d11063e0df49ea5251818e342c44b812b2556494468686b30d7a1aec3368d0f1a36346412b8c25010a3df468352518252098c1a548978252438c44b834aa3e30734067879d2619469626b8d18a1c7555c68d90e32ca23092871d5571a36021468380ff234a343a44bc66b1a26438c688831f112d438e25b80c71a16019c0948d050122004c00c80cf0f0a20143ce902b109241548688d2123e213542668d171a361874871801101c650dc68795db005a579c13a50e3896e03641ff887721c547c60948d050122004c25b80c71a16019c067879d21a23484402905501b2046c00c8d19261a347c26d84d11a2e346c30e839f21720ffc871cc250842021a868c11b09be13640668d1e90970084013877d01de555c07684d31a351e6e09484cb0992131468f8d171a323f14a61466b825247c2063d243018d190631d86410dd9173e3be815f08df1c44aa3446d805a092a063c02d0491004e00982ab005a031c12440cda61a3462063c013018e348415f964a819310acb028c24818f004c155802d21c5004e1558021004e00b43be8d0b055e0ad46878d0d0026031c8658274818f342c15a8d0d0576344c1a1802f004e008400c8013057a3484016866b018e347c8a4850d273e159c09740c79a160ad468682bd1a4219b468c86590576344c1a18d05055e343c3be80270556004cb0a8c2500424a0c68390d11a360334064811b0b464c343cf8819109611bc23685cf073e49a429d8d17239603160ba8d1c8027342c15e8d2109b2346426e8d17073e137c68f802121a2346c15a8d0d055e343c15d8d13019a031c062811b068634142d1930d0f361e7c40c846f1bb6196468a8e9d1a120804009803b235a3092868c2bd1a421df426990d0a32f074c44b831f1a2542b685695eca22b07440e681d31a0634148cb8d128f071df40ad456380c612f4aab884d1042228c3c191148573056c6814213a83a158c68f82131af6347469082111a1a00c400d82b9083223e42108d1524a21d7e25f84e31a32375488a865d073a570215ccd211a1a0ae4049955701b213542058d190cf21974b1a85cb897e018c21a8b7d09d6172c3af541d8062107ca6190e5083612dc68c8d21283a342c1088d0d0cba112421f8c251a2a49a41ce95c11145507625b941ca11f071c847541d8842112421f8c251a2a49a41ce803d11464bec411825510263424235820d26531974686530b888644fa953d46b2901369615e85450c3a4c2a6c4cd0b0c624a7a65dc4bf057e201218ac2570629012668b84211976186c30e8d0b08ba4a7468e8d0900924c9265dcd17073612ec21083ff20aa209499242b79a2a345c1cd84bb00d2027421095570efa135c35e8d21254e341c6c4806b021e585486290cf058a342c6868d130c3a071465d82b69b13027426b86bd1a424a9c6838d171a2a1084271877d184a117c368861b0c3a342c94e82c3218a34b402f929f1f2a092c01680312c564ca46d28d028da30e6c25d806907fe05a44058d111a0615543688d891432342c18f8d05057a344c048955aa54f1df4afe5115aaae138c68c8dd5254d404e26e877d058e585400b928e9f5f555c033845d08a6345480984231a3e231c84748fd85a6239e3be8db68ebb1d7468586cf286e343a3aec39b0992109430d83ff20aa01a42ba875d1a1e03ec12c8d0924ca40ec1918d132a42225c15b8d0c8ebb05d4683877d11f9003e00781d3038e344c68395f50efa36aa007c42b2aae132403482b90126033c42687871f5e1da440591150eba) (q (ReplayFast.packedGroup 6 0x59140718d21019e342c03d8d03010e345c3be82d3059a344c68683110c72131c8348d1e81c7033c685807b1a06072404880871a2e004c30e84c901c6081c6879645026a11b461283111936344a103c0e301d6021c68b80cf1a16187403d8d030efa0b041628d0d1a260814b1b83111b4a0e2a071c0871a2e033c685861d00f6340c08d8021004e1df407180ef2aae03b468d84d1099a347c44a8d1881c7021c68b84c9019e342c30e807b1a060724048806500261e143c3902b101611b41038d0f286e038c008814f0809081e03d8d03019e342c2368d110622344c10388e688db021c68b84c900f6340c0e48013012201943c3880b0f0a40ac0678d0b0c3a410c12194370022080468783ff1a12108403f8f811849081e0438d170992033c685861d00f605fc68181c901220194009811b18420c2c09784fd03021e143c39045208640ac4058547286e090c0088201040e0ffc3dd807f04c106060438d1700f6340c08d8021004e1df4077955701da346c26884cd1a3e3ec468c40cf805a0604067964519fa343a067c17f030212bc016846d05920b3c1618d0d1a26343c067863888db060423644af810e345c03d8021004e1df425b84c9098e348468f82d101da0d76097850d0ba506060168181059e57941244181a1c6186c689862b0c62159c0438d171a42132403d817f20ee340c0e4809100ca004c08d80190042009c016877d0f0e4114405853b0a8a150468f8d1d2c72060468790eb20f6328468d9247066630947a987312172166468c8451056d060630d8d130c6234843158567010e345c264807b1a0602440e4811b002601943c287e921221e64257835d0302341c1b7818f03f118e603d8d030122072408d801300ca1e143f490910f3245ac889818f095e0dbc0fc8d068acf021c68b8d21099201ec68181c901220194009811b005e00b43be830b0fb2343cb2282492a4242443c380eb0f32202c782847f1a320e7c98684050717435c68f4087871601ec681814b00f6340c1c589291a1634441888d130c82309431f80870c360c2c009877d1936159c6db8d0e8acf021c6a286390c7a137400996450c7e186c3208c2504ae39d4686807b1a060e2c1888d13005e00640108027005a0d0c9cf8d05082e02442b34d458026591431f80870c36190461282571cea343403d8d0307160c446898d212a9e0244af14c9b858a0b2c6878d0d2c8a095c73a49298c6e021a320c4490032022231fc07b1a06006431f8c251936022231fc4b7010e0e2c185807b1a0600bc00c8021004e00b43be926502d258ec6838d210c7e18f431c8d0b0622344c16980ed273e584229fc4bf0c5e3482206cd1324a63432128c07b1a060084013877d22ca045c68990c50622342a043c02f010e106403d8d0304a2326c6124251805e021c6a28418810f0e2c185807b1a06006401680eb01b2094468583111a2634446e680871dd621fa1c5c07b1a060194009811b005e0e2c25b84db09aa133c68f8d191a36074404a95570f0e4114414853b0a7e3474206841b084210f4ade8d14881b0e2c26d8d1f00f6340c25b81d1099e346caab811b0026135468c8095208a14fc68e853b081a3444398859a871700647e286411a360e2c9e38c248717190468d8fc500f6340c3be81691a22341c18d905d09f607dc1c58fee8c8300bc7e2841700f6340c3208d1f0aa23474494904f184924a604289288c83555c0178fc50832186c20b850d0a7601ec68180130236074425e9045221619046854d4580f63512866d0cd0101449e12b8315219b000c11e504f80f641362a892649f8b01ec6e6cd03193630946a2c44524c9326e04284472cc2341a3c7c78f1dc1225e07696152c5121fe1108c248fb30b0c01695548f37136c26e8dcc8b9f136c26a8d1f0b4634620e5d045019f0c2c12640c783f6341a03dc0c700f63484166812905a60d3203dc0cf018e04a468280910256004c0e58d0f0586173c03d879b1f52345a3cdcd0b00ce132484895572b9101ee2e787b1018e072c68782c31a16019c0948d050582343410280cf0122004c3cd90910fb2345c0718c9b00f630923ecc0c70396343c09482c51a2603ac017841f1f8a57522e7c0c70396343c1608d0d0586342c10280eb002600bc82882670cb2197423f8d188397072c6858d11025600b419185cf0499072e06380d70032072c12b9437184a21fc68b41cbac8a033c06380eb025234140488013005e072c68f84cb0fb2309409a8d17112e186c2248418912f021468380672c8a1e143ee8e751a1a0b2c44e8d12826b591430e8135209a34223ecc0cf00ce04a468280910026201482a878520561df43ec8d170c3a038c82180110616101429d815e8fb3033c0948d050122004c06380eb025600bc33584211f5519ae86687810c3600f4b2f41cb805e072c25f84c91a36345c2b2930a8397019cb2280cf018e04a468280910256004c01787850fba40ac0e58d130cd63094042889d1a0d19ae0678067025234140488013100a031c075802f0efa19ac68b861d2bc2410c216830b224e3472335c565083e105c30d8567884243320e5c0eb0596343410280e30ace345a067c0c701d6035c0948d050256004c0178021004e030c0e681c10396347c6838d131f26021494182cf1a4230946878d0b04ae159c68b9267085a34742aa8d44818f) (ReplayFast.packedGroup 6 0x860e392888027021c68b80cd1a0a004c26384c11a3e370c68c401380f6340c01080270efa038c68f80c3046a348426f80ed0716004c1218d068027094406182351a4204d40718d1f030201dc0e58d0b010e345c03d8d0300ca004c0108027010a4d947c28c251a1e44b41fd8809101640ac3b7814b224d0fee0438d170396342c7c28027004208d469080e31a3e4d946878251010a30944a4861b00f6340c009806500ee030c0c08135225a137c01788b307fa34640088f9908ed094611a8d210396342c0718d1f0042009c1218d07010a4d9461282571a1d090e03d8d03003205a42368c24846b01ec6818019046a343c1218d0702d23f0c61242438486030c0718d1f0042033468282351a1e43f468d807700f6340c0e58d0b0302004c0438d170c3a4d7c6898027010a49fc1c18f85184a135c7f2928b04aa34644048d0910920a3c99486a48487030c0718d1f0042033468282351a1e43f468d80871a2e072c685861d030201dc03d8d030026033c0e18d07010a47c211ac0871a2e072c685861d01c6347c061818100ee01ec68180130042009ca1b80cf0386341c04291c3184a577c68d40c380ee072c68580871a2e01ec6818013018608d4690861d26be344c16282cb1a1e3434a1b8fb91b5e346c3dc880b251a574c68c8f751a29030e07580770396342c0718d1f010e345c03d8d030236030caab96451a36343c12882c7058205446908d0d0f2218747c4423580ee072c685807b1a06004c08d82d3059a344c68681cf0622437a03bc0e31a3e1df429d807708de060203bc0871a2e01ec681853b0396342c0718d1f0042009c03b81c3039e341c68980850a8e309469082352386346caef8d0f24fe0e0c98c423581d63e3203bc07b1a06053c11a8d13010e345c03d8d030a82347429d81cb1a16038c68f806500260084013877d095e348409a96130a8e3e4c84882431a361af41fd811900ee3eba11ac0871a2e01ec68185411a3a14ec0e58d0b00ca004c18884af1a4204d440290910ed6418412183f907f601dc72190cd09a6342203bc1cb1a1601ec68180650236006411a875900ee3f04612424380f6340c0098065100a418482a81cb1a16021c68b90430486004410083ff1a1201fc26944af8ace072c68580e31a3e033468280871a2e01ec68180650026008430e84af100a410c82a9061286e090c6878011040243f41ff8d091a3610ac8788c24895f038c68f8021004e1df404a8d1909ae12ba2b3c0e31a3e1df4237c0eb0bb5072e0e58567059e344c0668d05025a11bcb1c41cb81c6347c2b382c91a1a024c00982c31a1e591403d8d03059e344c0e780eb023600b43be90d70395159e0668d05025a00b4124824b0c56491a2a3c4df1f19150e26b8f8c83030084013877d01de555c07684d11a35038e01680e31a16150c167955501c6342c2a182cf00f6340c0e880871a2e15140668d050026046c0c090450126463a0c0c02d0301150e0718d0b005a344c2a185472c8a343c16181818302186c12545479a26021c68b811b00f6340c2a181d10a8a004c82281351ae5150e0718d0b061601ec04385c5019a3414096802d049a09242a1963881c701ec68180e3062218e468940e381c6343c0438d170a8e348430e856700f6340c0e885450026046c0c0910b208918e60718d0f010e345c2a38d210c3a159c3be830b1b6e34422b3c0871a2e01ec681811b05820b146868d1306221e3c350454781c6343c03d8d0303a2021c68b8545019a3414009811b0efa0b1c4258135208a151c1888d071a260e0c089818903e904d601781348a8f038c68782c7109601ec68181d1010e345c2a2801302364114a98830b062223f468940e380f6340c00c80e3184a0214683846d82d63f0468e435d8c3a50dc06740e3ac8a01ec68181d1010e345c2a28013005e095c067861d1a42038c09ac093012a34346e88d1881c701ec681801303a234440438d170a8a046c822816924ca0c2c1888d071a260dfc8a040cfa3a250f420240cd810e345c03d8d0300ca004c04881c9019e342c0718d0f019a591430d81351a3e1514263878710165834202842100220e6c8128d1504ae24946124135804e038c687813500421df4b22846d01da01ec0bf835c89a7419c61240e381c6348403d8d030042009c3be82c71096225c236c0e31a4201ec68181c90122021c68b8065002612dc26c84df09a61e1c68c8d1f1a36202c23640cd81c6348403d8d03039202440438d1700ca004c68796450a8e1e1c40580cd09b2137c2698d191a3e346c236c39f0a8a03241fe40cd82fe0d2c03d8d030efa05fc83b80e31a42343c09a846d019e342c1888d130ace347c013802101da59140e48013012201942a390910f32046c98b866d0199159e0138021005e00640168c7d273e45222a3cd0f026a038c690817f010e345c01080270efa12dc26080ed1a32551c98b446d9a1e04d40438d1700f6340c01080270efa11b46898547096e12ec468820701d9151e687846d1a2659140718d2100f6340c0e48091010e345c009811b208a14ec2a28d1f09be4522236c1352c8a038c69080cf1a1601ec68181c90122021c68b806500260084013877d08da424444d87990a76151468f90d1095f174c076446d810e345c03d8d030042009c3be84b7097603b41c5cd1b0222081e18d887e826b)))) (q (q (ReplayFast.packedGroup 6 0x348432e88da802b593c68d8d0f001e01c40248c250efa433c70984d51a2a346401e84312245003e36781611a2e01dc0248c250efa346caab842b0976003c68c90b920aa209400a8d0d0136431468586bd09ce348493482bd0ac6384c12a8d08802b005403a40c386165764681407584c6003c68c8d170092309468d842b02c21df403a8d0b1a5a0b0c97880c3218a19e432589151a4101d613180770092309485c880320a2081435e8d21068a0994162909e80470c2c1889104802b098c688837d0689003e0b0877d013a43146858d1b1a2e01dc0248c250d7a348415e856304aa3424688800f05ea3f7c1be8023002a01b468982311a060c44322833911fd003e35e8d211a361b1c36687430092309415e856304aa34242378d0d001e347c688842b00ee1df4ad28d15073601d493286d1018d11be160934082c3345c03b8049184a12dc9d1874108de131435e86cf1a42346c0b08d0b2b76192c32285db1a32135c68f800f2bd234322edc049184a10acaab90b920aa2094ade84e71a2a12041f385292c0d058613b84b70092309415e856304aa34241478d0d001e08140b0456380923094aab94a4898b0bd4237c0770d7a34840248c250d9e346c7f280130efa13146858d11070e341c2379624898b012461282bd1a220e1c1be8d071a2607147df8d1909ae575215bd29d20e61914a4d41618f96347c32e91a4819310acaf74077ab9201dc35e8d210192342c30e8d170c36058490e8d19098a025403882bd0092309403180130efa555c15b82c1219e0bec26d828f1a3e342412a82010ac62014830823d1b560c2c2e5d6251a0d158e0e393191a0d0adeaab80770d7a34840648d0b0c3a345c30d8161243a34642628095057a01246128d0d040a19741098d15074a460420d953b01d63f9468f8db504ee19d413285cb21363474984964c84271314218839d2b85058621080c91a161af469082bd0efa01c42218445087e346c68a8213219e05846868d1f012609420b0c77d00e2433c6868049184a186c0b085db298505863af8d1a80ef0324685861b0d7a0bc4690861d1a2e01dc0b0421389b6135468f8d19012a09420b0c77d02c2136c1094077809230942228d1d02ea01da128c43f1a2a10840248c25222a158a109cd1f2bea33c20b0c07101da00ac20c40c98c361df416192f10d8e0324add8fe481934a747008f94810b402c1254049819234840248d170892374c00e80888093032469080491a1e55248328d1b2aae021468387591a06070c03284bb02d6347422e892520ce345468484230426201482a81610c82342c1298fae8427024c4638d0d04a63622064c0491a1e021468387591a06084cb308d1720ca346c1288d0b286e0322109d0651a3612fc34e80491a1e5524aab87591a0611241098d0b056e024c04a80911a1a34646828f9b243a14ec30d935f0686344a15bd0651a36555c25f87591a0601940248d0f2a92021468381c30892446c24082b70ae2346215bd0651a36249493442138892419468d86372c32490410983b1083a35d41264049810a341cb0b82b70092348215bd0651a360214683877d20261e4468b8f7d1a310126ad391ad1a2a419468d80851a0e112468b80491efa347c15b8d188eb31d648328d1a8eb30214683877d0eb2343c08796170f1e1e443ec8d211a3e135cafc478f810a341c68c8f7d0f1e345a3ecc7591a1e46b468a80851a0e585c3c1877d0f2234843ec84490ab24a3c1d68d1d2c3210bc51c961d1a151f663ac8d0f235a345408780851a0e0124045479189b20b1cb0a478380261e0a3c7c7591a1e043cb0d47598eb2345c224808b18e6022406c8561003a3eaa3acc7591a2a014602891448eb30e6c21184bb1a22021468380130efa056c0ac90270a760c2c68983fd100e1f9c8df46418976108c88c425188ba02146838f7d1a3212ec650808b08a602240b08d0f01ae036468a801b003a202482a82b30846092c4248825123e186ca5440c99a2e032468587e1060d032622e80c90fb641540b0c4bb0116114c04480d71a2a006c211839b0496186c1ff40c9810a341c995889d06de344c688831d228101ee68b80d91a1601ec68486411a42577c6128161011501ee15780692aae12dc06c80130efa1f8469084d909be346468f8095073e032403d8785109a2014815876920aa0ff4b10853d0616347486691a7184901ee009877d038e07446838d03010a01ec61288b31012202c815876f04a24332320c2af05ae136468c84df1a3e032404a9557096e57cc612803b2c021e0431fc1c71a0d18f669084df1a3e01a4aab84b7041608446848d0d055a58fc8d8863983a2074cb17453f8a7e13742a3c2132c8d14fe29f877d25e115062a084db0a8e107c2edc56524c9159eaab82cf05920b446898d0d1a42073c0498cba8a8f150468e84352aae00c41cc83a5075a345468c84b9253e547c68695c31a411506222923c8a7f3e54269c1131a0e12be688846f86465922236c03b01de05d40408d0704b2044c68743fb855e004c3be876b20c2449c932825186160562121d64509d508d612b82af2c8a018c30d902d0a7e21320e5cd1d0566591421681811a1650dc93341819e860c8c9324135885a10cc68b85d51a29038e2f58618819b53fc0ad40c385a218c49784087874a547203dc0130efa456a03bd5fb1a0d) (q (ReplayFast.packedGroup 6 0x44b48308003029e08f2011c0151a160124612800f04ae0abc25d964508561d5c30d95df1a420fcc03d8013040a008c68982d300ea01dc681917d013234140e68d1f212a54f41fd86590f8e099a03bc0130efa07240e18d051a0e1ae435a8dad0e8501d600a8d0b040a024c25d8049184a10ac00782af04ae591403180130efa201489690610a7608f40a782b8804700546858205012612ec0248c250856003c15782572c8a018c009877d00ea201489690610a76008c11e407589760124612842b001e005468582af04ae004c3be81cf1a0600d411e87b9206a1da418a800502b614ec8cc4035839e030a00ac00f2c8a01246128063002601bc00a80dd05560b4416482cf1a423434689809300ea346c25f80771a2e10ac1228d090416204401a861b0c6a1a943a2865d1a3e3464925886f20ae345201ac049184a003cb22801505a20b2468680751a3601dc68b842b048a342416b80350efa3d0c2578d071a22060439886570d2237d40fd4077806a01d468d8015059234341688d2101d6003cb228049184a23e431b8d15243a084c68c4035802a0b44690800f00ea346c1648d0d01260b3c68982ab2c8a01246128421048a3424066803504a2345a01ac421097e59140248c25006a186c7a181610092309401e8d1508a2072c181403580ee00d2066c049184a003cb22801505560b246868421048a342410580751a36024c06e806f0026094468b80cd058618d492542518092309431b82510a82347a066cd15009230940078d112c8a00541688d210592343421082451a1201d468d84bf01d6018c1f9839b08be03347a184af0646341c681856720aa57c41fe40cd8092309403180130efa186c3158877019a41542b38d0280eb00541648d0d05a2348400796450092309403a8421048a34241638d110886115c2268d171a3a34543ae81ca858f0aac1648d0d059e344c07596450efa0b1c17387d7113a0bac683836f20b90b9e049964500923094031877d109a074c2eb8d1e858f0b4469084c904f3110c68b424580760964040876d0fba0b9a03ac015059234341688d21001e01d468b863721aa464490e83b11a3219e432e82451aea3d0a122cd0d05ae01246128d090542096413c4075848a01d47ba8d1880eb00541648d0d05a23484122807509920b3c689800f2c8a01246128063058e0d6468442c78c2a3d0c7f58656858701bc0248c25002609646848d1104163d0c192924a848b01246128d15084e01d400a82c91a1a003c16b82451e8658cc68442458092309468a8427007a01d400a82d11a4213241648d0d01260b3c68982ab01d6003c12282591a1234440e587310f8a13ea122d645009230940b0d42f0f0101d600a82d11a4213241648d0d01260b3c68982ab01ba01bc00796450092309430d86350c5609140b08d19056a345401e839b084e01d48e242b5926a123a0b0cd211a1a024c16b8049184a118432e839f0cf201d451e84271a2a058468482a104f309e450941618026492a03ac61b099259140248c2500c6004c3be82591a1234449258d15084e1d741ff8d1d20aa033440281cf1a050056037800f2c8a012461280630efa005468d90471a3202540b08d1700ea13041cf82590d7634246888d21252240ec8838323064a0acc30d862b1a26340c37681cf100a41541ff8405084210b4213853b1a3a3454398937082c3005468d806f0efa133c076802b0c6e110c8c84075802a346c037877d08c201d468f84d1117603b468686bb1a42197435d86c50cea236a03ac0151a36003c009877d0d76348403a82b32c8a01246128063239e1f5c009877d018e341c2579624818f0acc82f905c80eb18e40e89622802b003c0248c250efa005468b84bb00ea186c3188d21056601dc01a82591a123444408903b220e0c8c3528d131a0619643a281cf1a3e3efc68c84d7216100d6b228049184a032401a8005007a00ec43b8d151a12202430a820b0fba42a4118407789760124612842b2c8a45cc3b74075802a345c00782d7009230943be92911a1200ec12c80c90eda1f74b01824b0c7a4bc200ac6370a8e18dc3be84dd25e1003e0248c251a1e003cb278d1b002a342c16186370a7d0056b278d1b1a1e003c038877d018e005425f84b91a423464163809d01d9005668796411a1e01dc00a8d0d056a593c68d9557009230940318161012620148308ee10616031c007807100261df403a8d19013a03b416282fb9a260996188962280eb343c03b80151a1a0ad4b278d1b2aae0124612806300ea058606380151a1a08146888d0f001e01c403b877d01960d14162837d01da1af417d809d1a4209dc68c865d0f95031e00a8d0d056a01246128d112c9e346caab8d0f001e01dc03184b709b6135426e8d1f1a32348403a919703a2340a03ac65d01264ae200ac049184a005468882551a12593c68d95571a1e003c03880630efa433c2378e1309b6135426e838706fa345468f8d191a42341c6898431012a0af484c4015ac9e346caab8d0f001e01c403b877d1a2201d48678015096e136c26a84dd1a12347c68c8d210402025499382bd2056058481240759a22593c68d95571a1e003c038807700923094031877d1a1a024c15a8daf2056031c03a80ed096e136c3c28d1f02c3465c9848d0280eb343404e88d900ea3462063c2c5068901d6314862f0cf2) (ReplayFast.packedGroup 6 0x3c077884d0ed2036406980d10026138c00a8d0f0232344419280231a1200d6aff88f91a2d008e105924a802b003c02484d31849000618580111a06344c0e7800f01de03640248c2524ca05a4683831b0226343c12b8015004634548e58d17085601d40008009230a0c52011c03d018e10c43c08769001240d411e4015802208cc9db4011801e03bc0248c2500c6004c3be87830a76004408b81131a36341c00a8801004658940ba84af1a223474685831f0ab2344c68b81c5057610ac7924023801e004408b8d1b0f0612ec25e961f1a2d0056410800f0022044c6838049184a031400780110226341c08b8d1b0f06012461285590aaa345c68f842b264900463c180111a2e156468e8049184a008c21a80151a35008e3c180111a2e159468f85590092309468780351a16003c07783fb104a005444f8d1a802b1e0c0088d170ab234740248c25001e04540ba8d068023343c01a8d0b055e012461282570f0614ec0118769100240d400a8071018608fc008840080e31e0c29d80230ed2200400a8d0f006a342c1578049184a003c12b90350026346c08c84bb07fa004411e830b21b1005601187691a1e00d468582af0f0614ec0248c25085610b468d8d1d0186155400a8d1e8047004c3be81590092309468780351a16095c3c1853b001e03bc06980d100260c2c38a80231a3e157c2aa8d1d085a11b40408d09007a3e749258d1480470abc0248c2504ae003c2638023038e341c18d8f850192449c00291990f71008e00780ef0092309403180cf0186346c2158022806b004c3be924302b1008e8968001019100562638801001e03bc0248c2500c6100c202842b00160c6c31f884c801f008c68b80cb001e136c88a8d1e801f032c0118d1700e20054685800f009230943be80351a06073c0e18d131a0e494c686814b21c23eb201ac0350f0501de1d28416806b032c0118d170092309401a8d0303a2413468f403580ee346c01a80231a2e0054685800f009230942ac8d1d086a0fec4128242819701dc68d80350046345c038800f002a342c1578049184a095cb2280130efa04d468680cb1a2a00f421880c70f021da404a8009206a346411e84d50616494c17d40cb826a343404d80771a3600d40118d1700e2003c00a8d0b055e012461282572c8a018c3be83a50196201404a8d1909aa494c0768d13059a058430d8413205a10847cd41618046345c04a8d1909aa4602065c1351a1a026c03b8d1b0046345c038800f0efa032c0b0841924a603b420b8d13059a104a0b0d06100923094031800f2c8a00d400a8d0b055e008c68b84d51a320254848879904ae136c68f92890fae0bac1b780eb026a34343be81611a260db41858343047a341400685cf03090586011879b1a2d04d603b8d1b006a008c68b800f002a342c1578049184a095cb2280630126081473a9293100a186c84d876b018e34541d280cb243a4c7468c93311a41032e0248c25001e0054685825700ee346c3b580c71a2a008c68b8421087a0fea063c03d086257ba03bc6bb0046345c26780710092309400780151a16095c3be80c702c2494c6868077102a41840a5902280ef032c0118d17099e04d430d8419073201dc68c8d210efa01c4063816124a6343432e803508d6120489e413580ee346469080231a2e133c3be8071018e05849298d0d0cba00546858035001e0abc0248c2504ae45646d740c780ee346404a80231a2e133c01a8071001e005468582af0092309412b96450efa031c73a81810819031e00780151a160abcb2280771a3202540248c2500c600d469091cf0fae008c68b84cf04ae19ac065877d0c36556409a8d1d0ab2340c0b480c71a0d060601a800f002a342c1578049184a095cb2280130efa410c185826482c3344c267877d039e074c6818d1f0aca1762065c02304f101de0118d1700ee008c68b861b0886032c68980231a2e3e6c01a800f2c8a005468582af0a764d7c6818561075a133c7d540cb8046345c1d684cf006a01c40248c25001e005468582572c8a1df49298d0d08864c2c90e861b056a36bc9978d15206a00f43b48315086634742ac95731a06074468f40778886487201ac049184a00d493280231a2e01c43be963b1a4201dc68f84bd0986346c68c8441208e1abc90e4077ac7634840118d17236a154468a80771a36110403dc62f24f101de0248c25007a032c0118d17001e00546858257097210c4af78d190ed208d4a6140358046345c009877d02b6159468f84bd0996594c68d402380261df401180cb00ed008e009877d00460c2cb11807b004600d4689877d0386341c9bf8d1082970c2c009877d0296588a011c07b0046346c0248c25001e591400a8d0b055e095c06186bb1a421d5c2138d1504821ee43f580cd20a63464aed848e819b004c3be853b029a0ae203dc0130efa01de03b915b00f5030e30e965280f7030c26084c71a3201ec68f40c38046346c00780151a160abcb22835d2ca501ee0118d1b09a20124612807b0842109caee84fa80f7008c68d800f002a342c1578049184a095cb2292672ca501de0118d1b2ca6003c00a8d0b1a06008c68d82af2c8a1df4264835d0a7615144858d1e80470fcc00780151a160abc0248c2504ae59143be95df00f610ac25d8d210046343404d82cd01da01b46818077115e01d603188050f02))) (q (ReplayFast.packedGroup 6 0x1c44282856891771bbc90848b38bbe53ba457c5b902661d9244fc5832acd090e1218f4084a31d4c128489d90a220b430187352561226e388856e912f178c9674895838e553243fc70d10df2444376485f8ca2009242bd38116de15fc5e0478380b6436a13ec78304fa3492425c5e928b120662b7812328ad20461398216859f0ccc19a82cf0109093ea90824f059e0d12404d521068a0d2c167880783be0db2400c33b06011fae1f5872721851fa619f83008fcf14ac90c47e18e5a1d0a3ecc5df06b10eae28291fb0a62016c1f5802f07560e942b4856f03ca4bb40ac40e38d16038a3e5c751067e4b223e3c5dd0db63634339479f9fbe372a3cecf49229d1e6e3a9921e8d8305a40b58c3e8d6f1b0435b47918c624c023c7c35306a229fa163c4d7058d1e2e671848519c11dde6948e1e8ebb1d743bb8a468f07027c13e8df704fe381a3c0d19b082d1df600d802d02891dde520875d077628ea3b4c13d026e38123afc05b22a91d7674a8a40880b131c2a284048eb315c422f8757899a11da368c44322791976213865c8d5f130c92d46a1819212ec9b1466b80b201540dd465da16a22ca31fc3c110ad18f609393be8c7343d4a9e83448bb71a3c91445cfa49252ca2e5c74f2019159e8f2822b040d158e02993fa8a8f04940ea818c8a87041c2a0c053017914fe8cd841a89a71a1c3418ab689a319dc15384d92629131626284d11912095472744d184b2094c64244c59c8e320c12b8e448983010c079819324ae060a257c02d003208c2247c04f011111b6347826f054d11ae1da847c88d316f4a7a44138d0619f45d5440d8cfa255a200d3c518050fee0f6958087171a9c17e435d8d5645721acc3c111a90d3639f84b48637523c700431584520bee09e830685cf0c04900822902aa00ca168c1ed25f10b2636e85b923d90b1e1d3847e858716e409991ec856b331c15a858717810aee2c38bd48573027426b927c856b331c5f84279a96e09e46c0817318d509e60b681671899099e374833284cb50342f1885e8497039c125425185ea0e42122ccff1a021d1466e42439e6e10c4676406f8bee35d2011c06f004509067068d26847b1414ab542358a5e0c1a110c137240d084e1e98e36840f1a6430c42058a06519a0e9c3572a85072e0a09565038b0c1c1dc9366830b0d3c9ce41818d1e09bc33b416186420e041b6414b8446516a09ac22902860c1a069c0331ea60f34ab240cf81a652bc08a8bbf09610336346869b043d032ea638bd8818b1cfc39e84ab0966030e08580ba80f307541818125291501d63798e2080e31a6c9614049865e0cc41a68715143100d625e81d31099005616992808027042402a80bf20b217048f49080802304944874005897a03dc24285a303061e7c3ce88190eee11a400280a4801f1cfc0de400d83be377a003c10122fd000e238868d237900060088d03009230941108001001e044caa48d0e8003000406184bd1a3e000c68b801100923094826960e80070044681800f009212ec10340018006342c0008d1120760c1a001c0031a12080400380130ed240d411e8001001e03bc0248c2500c6052c006884c8027000c6848049184a00ec00380111a06003c07780d9010249940b484211a0e0c6c06380c91a2a345c8e583a5001315347d54003800e0044681800f01a60124612801302d2341c18d80090ed2031c68a80030f724184815880b002a024c04a8d0d2b06346200ac049184a003c0088d0302d2341c18d80c71a2a49940778063100a4c240668d1f236a345c215912b0191000e003800f0022340c0248c2502d2341c18d80090ed2031c68a805d00060004688837f24ca36a411e4003809230940638d15001e034c068801303fe000c01980c9074a345a004c001009230940088d03000e003c0778063206a0034426814b0392408c004400d81260244004d5e31a19001e0088d03001e01246128257019500060088d03001e012461280cb00020124612800704b2095c0388d090416342a003c00f01de012461280630022340c68981cf000e2014830878d109a1da400080d9002a34540048d0b0622410c89380750186186c03c800d01924bf468b853b2249002600080111a06344c0e78049184a018c00780ef000e21343b480151a2a035c009877d2c4a341c88380351a11001e0008d130022340c00780d701a6004c04980950012343468c80071a1208345df8d1500e200543b4903500ea441c6854075862208f2038c00f01ae012461282570492342a00ac00f00923094009877d018e0c6c2e54007800200446818d130092309412c80071a160c444614007aae200060088d031a26003c0248c250002342c03880c51a2a01d400980931a1a084404a8d19001e034c5df8d09000e0c2c0088d0301b2012461284e3002a343c08c9265006a1da43c592fd0a76472c68b86a10a86347a01ac00f01b200d2062c0111a06003c0248c25018a032eb138d0e818b01c404a8d19012634340088d03001e0124612807501962004108800f01ae4a7cb2380c4819701246128431001e0364410929f0c561c4c376891f09022442038c0111a06073c00780ef01ae01246128063109a20143b49055018600540388d0f1a2a031c12c8d0926364a44062cd170c361902061c0111a060e2c007407586360882038c0111a06073c0248c2500c6) (q (ReplayFast.packedGroup 6 0x465e2dc85b113d9463e1a3918594320cda8c1c2b1006945fe0918334a2e754ac462516b86ce03b28b2c50b21ad45760928144a2b73d4c81140c588e603123e3c3550f8d456659b8344a2931a74a5f5145869e22ea8a0c31523ea062483c512d86a64e72895c68311752dee5bd91278b8e2dda891c0b90b8206e288cc58715b941362e0904ca0ef41dc8de5115a7660cda889d19b1f55441e4879106a21701747a951078b7e3f02882d0db1f9120ee41d85aaa207213c4318660a203141486b4f699ea614ca752cea51ed13c664dc85bb16c93c2629b83070a12141c783c229044600ca318c6310c4e55ba724c0d901d207d26b4c1bd00ae0a726b3c16d02d2398412c8e48987735a43c5c78b090a120c6b1478b9e0e12246b3461f8f16187c2418489187535a66b48f19090e3c22069c5bf017206ec0c4919f062a0c1c11180d2a1fb318c73050efaa4a1ed2875ca1929c143a67fc8336a1c709fc50250e183be52e286fc77d060d436e0c69223095e0c1a714c21b1fae0b7c42c87c31e9901160228e289bef01146fb4ee1808a3b82727c0451c9d349e0228d269aeb01146ba4da9808a36a2509c04514251e76022879c8acf01142b342b9808a0ae2173c04505cd18f6022863c9c0b011470250d7808a44023b4c0450ed1173e02285ce8f3f01143cf435d808a0d7286ac0452c79411e0229046a1a301149254bbf808a2efa00ac0450029034e02280d2a19f0114ace50cd808a4792865c045273d431e02290e8926f011449b50c5808a4d926d1c0451b453cee0228f3a905701144154901808a240259bc045166d42f60229514a17301149e14ce1808a3382705c0451c150f2e02283caa16b011497150b3808a49aa858c045250542a602290caa13f01148e64f93808a3e4a7efc0451fbd3dbe0228f6e9ee701147b940ed808a03b2019c04500653d4e0228f52a1372174a77509986a2420e0f6837aa103286419950799e9247824cfd5a9133e0d4c53a50779f36190a82fc6852b55415e341867d16d5414e10c93aea0a30c7c95a504f91a247aa81bc587206d413605c91af03761184a48504988c212b281dc69b01720a9a81cc6fd1bf540de46891f8a06b09cc1a24b8d80a60154183430d96ea0c345c6502d8dda3d260228f48963b0f0458e502b83aa06840fa5025863a5482811c3cd201d407e1c195f6a027011409e9526a017048c0ad4ff9aa52056a3c5c78b186d3fde2138ecc87870e6c1e14fe18e7e0e5a7e2c1a526913f0e7558cff04aa3b6a7e0d21f043d0e061c087429f7f1a4c8f44fb98b0e04cc6da4fb18df237ea7d7c2ff0c993eb62138e7c9f331cfc3694c2d8fee550a13ecc2d1a9a05b413e4f8d89760ff27c4c685127d3e1605f81b49f0331840b38c449efb0504788451b8b0e146a7bac0b90d360aa2072c6830bbe03927a0c59708bd3cde2138dec9e6755f41a245e7a0da163a2f2c5e50bcd3cc612c8cb49e4b09cc1a54f118b7e14e21f8c3f10cbd3bae4f585c713c53b8604c93589dbf12fc80f4e9589aa244269ec08f012a34f273ac4c90805393e9d48d749c8f1bc43798bde9c8b12e424284e52106029a721c719056938a67a985369aeb35d4ab444938922124a694c3b32491349e3758d268eef34a43bb8d2b091238a2710c35706a24372674cce91005387e25f84ea9c37129c8e44e13830213648f04e0f9eae1bb262fd56118f6070c62f4e0d8d1e17e413686729c0f09bc8814dfb8dde41e20a4c4d9029137e668491c7235137de04d922e9bbf024485e40218972040401090b29ba310ac4a44d8d9b1a3e3a6e7c4bf271937360f181d7230640ba6e5c093055a20126e4c53b1b7752c45c34db784de167a6dac5b707824fd41ac4cfb896233ec2554ac99b6a2ee43438ac89b6b1a143418aa095972b2c5648681183936be37894f29b5b26e42da8b7a9b570e94a9d4da9806617e49764017802e55426d2c4b9264135ce07b8d729b3f05540974d8daa764ea26c4c05d0c2a43ba3f6c3570fd9360638a9037240135ce24284b92091351609992269a4f04bc7024d258df237e2690cf5b2509347e2c38b929a3b2f4c33e8bd69a374e245ad4d199b7639940b18e0e9a2f2d6c0f689f89a2b1a2467190e50ce1344e2de8fec91a31a0c46843e98b620fa244bc6ff112d3446263960c9a1f076c0fd491f897e247a686c689218d342e24182029a1312ecb2e4d07852a3fda682c5bd256d340e17a935699fb00dcaae4cf18d2a37222a1c1ad0a8533ae22c89d28a8f06842a34ce38d12558a251c10b094533863a98fe099bf1c54982406b80d6501a64dc4d71dbd2c5e8008b16990719f49b74c7d89be544a3a6c67d0e9931ae3808dce989b1a0c9de42e189920b82612c1671c35308633e923a94833e6c6fd84b0942701647fc40138536004a037c4c30906376c30388a280db01b404d820d0246016401982cb03c647743da806f02b5255e0f0812503520632494c2cd0cda4772121c2431e6e10b4214842519c5090e1218929086610bc67549299e6210d466f424384863cca484c9091e2124561d29038875716341d5490f8d2a46723aac1331b3d179e2ef85e70ea9242e2228dd291ff04cc3cb48fd8b7e40c221cd2e5077a10e247cc0ad0231239e012865691b7091c10b48d98de647b246ac5dd0c0123462db920e85871bcc16148c7881e) (ReplayFast.packedGroup 6 0x25e69748306928b25e49e7943712f21c641a0894526761bf438d888d0fee515437e871b111a1fdcad792d712c125e638c8341128a50dc7aa933b12f1225e11c8896935b4d9c1808303287a51ca4bcc719068228ac4bc859d13522c8459d807f026633449748dc092f325e437e871b145622243e08a7f0d020d4c590807f135a513ca2e49ad81ea0864322825d04722d624bcc6fd0e36220c4408f5b10ca25e43408645135951560e98984a87b08bc8ae5437928a1c640128f558ca22516a1b8945287a4b0c4c3871906820c041818b5700b23d54708941485a30d44168543da86e251438c834103f24b0c851ce6f0d2a09dc18083030452419c6458e171ca242342cb859d028a14ec228844508ae04947338e691cda3a7401e839b0d42095c72f508d8a5614b43a1913b1cce1b34736803d1cbe10c412b90a29c2f406ca908344928b087ca1b943d289a1c641a08847062a0c0c1118137128a170489d8b9fa5de20ac0384945862a1c641a08887108e088c98a8303026e04c437e871b110620b44a2850b21ae2e7c2c7908d18012e7e8468bda928b0c0c09b81310e32165c0ae8e17296a2e7c4a28beaa89b1c64965543da86e1c641a086fd0e36220c416933f167a0c0c098858f169d50e638c9270a86f1c6437e871b1106214493893aea85f2cac2328b38935b527c4d653d184320ee49e8542186a20d3c4bf4f8582be48fc99a80d503ae3e12a0ec351069e25da07ac0f5117e48ec18953cf86a24f3aa06cd1b033d159e96d81350acd4b0e4fa81ed16ad24de07589368317009c0c54d8d8bd236328a0c8872281034e0a080d29c3f040c70f42b785ea0ada723d2bb2585343e08a8d0e9a7b024469e4d058dde391a268c5071a09033e2688672815f02bc06743ab8e1a0eaa31fc6830c7d099634f82649b9f0acc6e750cf812e433a49bc0df126d501e37594c899c3221c67046a188561a8232ec03d0cb9001e0e38006800b073400253f58d1e564a933c2bd24cd1ece0e787b2929b0d244a6494984ae25222b3d2c10acd4f4681d9439235d346e68b867d13ea07b468d53c7a66a0c0a53dc78f1351269653d835313494f1653c8353134526869e289a106a629da9e2c34f06a225f2542d3c5150a0d4c4d753c5869e0d444c553c38c5e15aa9dfc1ed15454ef6861805b07dd103e388840f0a0a162ca2b4b9fa96a16dc576814f173d007e06880db03f6007a9dbc887060604ec88053b584320bfca1053a39eae48829cfc8871c150b1e7de82c70ae54e569ca85b90b6226529cacaf10b6a26429c6d43117ad4e2681c8b0ca70327e42dd8bb0a6ff14c49bf8538a023103c3888505103247fa109c5bd07a64044109934f26ff141c27f50f3a1e656225a5c34f169541361dc904ca6e327d41a98abca6df2aa41a989d8859327d41a88b5681c31bbc16480e0950316fc5405367844e437a846c69f22cd231e2c588c6906b1c6c846888305ae1e8c41a82a8a6cb16d45c85363a6c627742db89cea6c716e42dd8b9895ff160457f535f8b1647fa851c2af214542ee0ef90baa6b30f6c02c8538a6af0d14adb836ca6831c641a05331868e0d140c3892d01d94c2611480ab055149069ff8c0e9c631a549208d029b1742a414795b683170d141a38269031603b269ac56d087a15ca621cd8b1a6a310c71849aba61226aa8f6c58715e52a0e9ca8bfa950305049d049aba3da27624c3c987150226aa4c4ca8313120d3c4d64a8386a20d4c541497392ce19fc4b95105a20a0c02997c711081e162c282881927414ca68098306a62b404c18141e783ce078c2b541f183e20e52986c9970b762baa985d44d14894c262dc85b713954bc618092f106054c162c389d6a6035154a4252fd81ce09d45ee52f1895e541a5eec36306892ab65568aa90d022f7285ac893114a218ca4f4bb593fa16ec5da41b78312368c0dd834b036e02b41c2931921694b962d98bfaa5c7490415152cf820e0a92962c3e507a200ca961c5bf028235648f185330a123dba544d2c3151219fc54952c38d021a1c5b552b98d3645b295bc10b28052a061a98a8095cf2bc42d98ae69c3b039c1b18e1ca563048cb0452938b3614d2947c06700414a3655385b115694a2e0848540a513535c0a2528580aa01640de52838a1a492a940cf530a6149fe5d785b717a949f634c9510a47717b491d526b8dce0cda934cc3b146149962f483e52389496e2da85bb175149462c592510ad9495e2f59518a4a729f41a989a6a4a3079c9dd524b8e2a4b12921c1ed13ed4906a0182a4a47b3dbc2f68900a47717bc27f4d8d8bda3632917c4f709de03b2908d21d232212b24c3c34f06a2261a844c5870b022f1260cd0891831483e341867d177547ee0989226a3f30f2485e51f18062007411851ed8b762e528f5c5050ae54796a348bf8a09746ec19745d58b16141481893a10baa412a8f0c3391c02526c19851d1867209428e7ce01063608c28e6d057066947266838306a38f4f445fe51c59ea6491a8e1c3512b3d46fe27884f901d946f61b4836b01d946b634a82a8a13b28641a35057863e42740ad44ff828613fa5c5d1ad20ae2e2a840d081068d0b261a882c8a363567c9c289d4a35b415c33f8b66a34f554c29942c982660b228d2c35f276a2eda8cfd5d10efa46760aa8e4ea33316d410244ff827600ca161c4ff0585)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b6261ccee71dca109c65e4a37987228da36bc6d707d947be839901b072147b6017801d02894736183947300b645728dbd1b704ae470e76784271da946c606b80e703ed3fde1479298987b1c4c19883670e2647323c0c63323363e8c3c04a37987a32ca2d2ca17146a28dc2d28a3087e30fc49d74c3d995a108c6574c39987210c42158eca98733fdc7694c37986e30f42118c38a32f10741215039997e108c6604ca9995232c2712c431084e3892184c05b00ba0c2271cccf9198a4cac6804909921240e471c8cce8aff15fc5f8503da07a333c2148ccaa07b10b481e5167a5d2123c184511989fe0c0a851c14f14a53c2e524846514b139ce7398f0aa11b053c589504d8b7216c44f95039a6a6108c6645009812e02742564fd58862399a7e6c301060601640fe4ea58c760cd2739ccd1084e3c4a719d3ad1929385e86692ec9ac3506c38e46218c420c4a6acd2e5175d2cf692d89cc94e316cc2dd89ea8c4322fc1ef85bd0d2e35649eb8055008a563c05d80d9021611fc7ea45e38e7229c49b289c28a7b178c34f942b0a7a188259ccb390b7616cc4c14b3992fa16d454b496992d616c44b449a3934616d459c465f90a221948fb91ef0cbd2c768cb8bcb0b6a2762588c5b50b66272257fc9f70b6a2fea57ec96d15f716d452a4af78b0e2cea573cfcd15cd2b7ea6184aa95af214441686010dc214622bcc579209d2b4e2c7878902624132567c09b012e0a9a4c9c5b9132529e62f0927327a24eba538c67f2361289e1de8b1c944338cc854957901d926b614a84ac93372fe42da89f4932f550c55e49938b62269a4c8d4c308bd25de36785630551226613583cb869656dc91142e384460c1a16ec3cb040d084e1098b1105ba084c17186fd0e3a22343fb8d17154627e2171c21316b50b7616e8587042651345eb421384260b742c4858711320b8c567911912ee19f43288af492ef26441a8939511750b8e44c82dd0b12084c2ba82e315a625dc11e899715c24c34575835107b219fc8088dfb0df22c3a4bbc5890b02194456f42e391320b742c48581042615d45698977161a265c57082e30cfa0d442d78daf1bf60ee437c9011161d25de2c0899312ee16d457d497786a22bfc33e88ba91330b74109944d23d90b8e5868afd15c219f4997903111322c3a109c2e304260b744cd89770dfa1c7444687f70b0e2a9c4eb81ed1ce5266e109821e92ef0b742c382e304261bf4a828a790d021c74441888110ca3d6c4bb949f0c8e2cfa4bbc6fd14f22cf4a148a2685c7084c16e85810b1225dc17186fd0e3a220c2ba86ef133608f4a6689ad151a2d941a7821f2b3e26e24d6c3d9255223f42d7903906a20d3c4c2499b95620d3c340821f1bf6237646e89e292ef1c6416e92cb0dfa0b8c38e888d0fee220c2c48581042625dc4cd8a8d25ae26e24cdd1611536266c4c3944b2711266e37e871d110649cc1dc90310b5e061481c8351130925de16e8ab123ae278c0c288dd8b6a2f9a171c2dd0b12160410986fd0aea1bbc38e888316422d148b08ff3165a29ecacf89a884270b742c388dd04262cec2c389d706a20b260f683572b01084e16e85890b02237437e85750dde25dc38e8883042608ac07a898b16ca470c4dc42138dfa1c7444687f704264efc4dc42138dfa0b24109916127fe40e42d7944b28ca40c2109c71d111a1fdc44186ef13c62facacf867d0bc23d9c5ce82190d36084c135957a85931c6439b82e3059125de16e85890b021bf45a28b21131625dc5ab498b84560f642b34977a2c22cb433f897691bb1bf446e49778bc250e47b349518e32211a46ec71911ba2516115884691bb1c6416e92cb0b0e21c468e82e38bc249c47b342dd8e320d0446e82dd14422b5c3908883111a20b43fb82e314e20b7c84c894513350b8e46e82dd15ae1c8444587950e320d044a8899b05a20d541808e1706060d1c11482e322b9254646e82dd0e42220c416871906822516181933f02622bdc2c78b0885bb25dc16e894512a2237437e871b111a1fdc68b9085279e262a4bbc8dd14bd254646e8b5a928b254416e86fd11ba1c641a08301060608a40988945028a04941a3835505a2277480489f092a3237437e871b11060b744d7882d128a2d041f48b52928b237437e871b05ba1c641a083010606385c445879505c704c413b86951a2e07e40be8e6f211a394216ec21f0e320d0499d88dd04ee25140c786fd0e3622343fb88811eb61c641a08977135a303c3418bb10b8202e452f895512a20d5c959916708c64f2426582d705ba0b8c0f481eb21220f740dc8773068602a46b049ada89a25dc46e86fd135a50c495049ad91ba2f5a4bbc7190682237437e871b1106214439b8739289a0c04181821902622f5c4bb90090c06300a4bbc883105a2374370851517ad251637e88dd0e320d04181813102822d048048b5291bb4d9c390888d0fee25147528a1d11ba0b7c84c899691bb25148518ea526ce1c641a09437143a1c84445879511065074377897703da567c53489ad11ba16f41ef80f5045e089c022813102fa194403f8a66a86f1c8444687f7143a29b416f8fd921322662851d3671d4a251438c834103f2428c0f68996a6cf25145694ea58e32217c75243d5804a13cc1ea4ea5928a1c641a08ea50cfa2c32752cea516194b5e0f692d69eab17a4ad14dc1891e) (ReplayFast.packedGroup 6 0x283a202c5db067e15fc2ed833f0256221c76686571dfa4b6c2028cf10b3614d42988143226e1e0412144058bb60cfc09588871d9a195c30d8efd06724b6c0ae836f0b3614d4298900f028613fc0608781255638141cc8243076e1bb42e886cf1226123431a90e701de329c772937504023c043d887b920c21ea440587db1e3a10147134f1d843a0bb4662440590f64e2c213840518e93b3634886190bda3b32789ca31140a28fc4b285bb1e1b0d4c45d4f01a64e08fc1578f009dfb141c766c4ff060d3ade66c842319b533be7a992928bb7459c2ed4c3d976e0d7c50c832e941340f475b45db8bb60c02479c6890d4e41da2edc8f302561d4c90f85db0a5e0c0a2edc12b11e61d4c689921f1b76176c1818143027614946778a09110e49c461e86450e2d30f632b8e11126928262cd8303028615fc61e8645141238967cd927923e530f687c8c3c99df1d4c677921e9c1f173c32b45db825623cc3a98d131b76487c324864f0bb64f1c67791f10836383c18187330486050c7cb8b7b1c2208dc7898fb508ed383e90f852b060533be17a9225111e041c7034c81aa421e442cf45db9c323fec387852b0a421bb47ce85db0bd6473a466ccef19551c263848e25119930f661e865696c3405c94e839091e723cc18048cd919a31ba479c12b11e6383c30a87531a2619146dd8ecc8983320463a8cf5187e339467f8b6118be32542d1812109813b36095859b060604ec2bf8a09083a03a47da815b048128262e882431411383e47986571c1e47c409587531a2636ec181847d028643e41188e111d9a0e5c2a38fc89d9b083c01482f90d8e1af48f485251f3a18cc9b091589b771d4c367891321ce0e5a479c6490ea6383c0958dbb0e66193c37491f108d20c0c20d814307d6030470885311f2e11f4766824316f623ca766c6cf1226439c15b4dbb9c1e04ac3928dbb0c9e08c40a1830291e723cc35e9317111e0ada479c8f31e1a2daa6ddcf9d0a420c0a2bfc57f1b7539ce80788bf1ea5383e1808e0f12670bd434a922504a207640fb81151265383e114822302560bd495f922504a23d4c0ec869503ee0454659d2ab1be915fea58857e96c3339461f848919f105b6762816d1bfd0fd61fa8e728b3332bc2128cac84f309e465984331d9909e621a842f195904ae6e08279025638042cc8b6106020cfc77f86a70cae1c5c2f580e31d520c1a5b0c59902560e1c1804599825638043a9827906020cfc2cc857716c20e548288e0f0d4e1c5c32b85eb1dfa038a707c2790256437c180875316c20e54828833f0b3215dc7008e97194e221c90f86891bea3c8432682cb0aee16642d78131226e33c41b18a0b245e3f3c071875d10f52d8613c812b21be0c0419f85770b3238043a98e97243e16bc367837d060e0d1c098812512ae051402d80e30cae338c7cd824316f63f0c92d412b84f204ac5b08339067e0e1c77f86a7269207547074eff8ea6487c3448df5022a3bfc24691f30cad2d86181812b0ea609e4344877d00b205140178f1d072207648738df50d4e547c8d1859516c243b41214f1d85ea3c72790c9350b3e195a78ec77d00b208c40a2864f0c8a183409294d7176e1c5a789d14f22a217e41184eff8d121a9c671848d1be93b9e70889609d6f3c4c78e8cd099df3afc2158ec296c7414484e4b6190ae3b9a49ecce7127a33ba504cb7b1e4125863398675013a3d2215bc33f0ea20e5a13cc27912f209e486f82b712c20c045b0930692c30adc13c90df1c021d4c5b1833f0b3215dc1839473026204940a280531d2e3a7c1ca8ca7068635344b08a090b72282a74fc2f106fa09d41a24e97a0f649341ca4ca79d2e4dec65382571d3d3a5e75b8f311d2d3bf63268ea980b64a22753cca71d5210ac7534ea3a73209542188ea29417285450587651411386e02d83ec96c709e418042b784f21d4c15b830106fe486c1838347024a443a15bc27919e24afc17a92251bfa254c183833f0b5e04c489b80530b3215dc9a881452346049c95593171f26386c1218b7b24b63aac77f825919fd09e6247812b056e09e4983820d16c346c413a4a3d9f6a105a316cfb523621aca13cc2b704f21a4497842798256165415b862d0ea609e41c881d921ce47a46fa85af060615dc09880590efa051436b82312346090c32290171dd2496a316c33f1df90ade13c812b045608a434a82b70cae47a42d293510c5a189c944830306fe4aac1a381d51ead169608a90e71f6a13ec0ea934911210ade34a82290456165413c812b0ea60cfc3248ffb0722405c0ec91e906060514017812508360fb48739351048654f498b834b09b2224415b8d0718762d842bd8b62856f3ba42d28a3c84f304ac17a838707060adc7e6832f25323bf413c80590efa08c4322860d0e2e4a2294cc5991dfb193c978412ba5424a6419f85990aee04ac3a9839520a21932707c6570e2e18347074ef39de63bf2959c29506954aa662393fa82574a8419f92991c320bd42bb85990c9a057409584af0c8a183438b86eca5434a647e68d76a5330bfc7e6922525e2193ca87448d8922123276cced9196949c602c8f9d0dda284c2f68230a4b728d45198765147d3b6676784311db13f567ea8e6c8daf185436b4ed39da632cc2148cae9da710b421a8ed2a38708e45b44ee79dd228e2772d1c3196932f665a8ed50856)) (q (ReplayFast.packedGroup 6 0x459401947098cae1c4467185f10ea6343443746b5a43a4c748f941958256141410b86b50bd61bb4115822f01820ce41f182ff067e14ec30a8753241234348ff85af0aea35ec2a9855b03290c463848311119305945058970862335bc0b188c8832b3d0c0ca837f236242ac77f9349260e3b840ea818d125203bc08d831116ca1dde50e877686231c2451b8a310622095c77b843108563bba188c93d186e351c0e8808f147a40e4157904506223adc66b4a3d9dee336c15890be9193232462b4a31948a287630f8165140b37546e38dc4832b1d4c1ca836106c642cc08c86bb1e420d0c0ca887d140a283e507816502de379412b8de6941f283c6ca82571b25283e2e6816904ae35f2502ca0f137121f65028f130d0e28c20cac87d0329283e62f8c29141e312a43ec07f18be202c6448c99191a3214647887d1855202e2e68a0f02c631dc6378c6518da31e461384c71015283e0008c4918ba3144629887d8992202eae9880b18a9065643e819512e2059479b8dea92e336642138d9a832b31ec64c8c45190a323c615819512e121f62e68a0b10fa283a505c16f02d2360c2138d8490fb21f40b18c2918de319463c89718c3a25c243ec00105060a04619945d12e91ad609583e3067e195a1f1c5f12b450f3e34486a71be9085e10b86b501ea437c3a986970e860cfc07a859d110e0ce409586450fd218641e787b107c6127c01986d3060e048c2b58ee320d2076c1ca47e98dd61b9c2f68d8d060e43bc40c46b58d6a0c1a3d8c69323d2127c04386d28d6b1d4c35a47a9805e0fb235ac6b5072a424c19f87a90b3a0ce486f8201042e221c09586570e221a4c1b08363277648bca0393c30da51ea6a388217842e0c1a10ed0270c99085e443833f025608742ce90af0286085c96d87b0843b1d4c3d48543067244448d8837f067e0874a6590df1f9e080465387e924fa038c13a8d4d141d1fa6653875d1e52388c7678311143908763a988870256141496d81430fd2433410e85310e8218623f4c14325b604ac443833f0f63440432b47a9867e1ec42ce814325b604ac28288870f511ec61ca83390f62437c100833f29963f3c849812b0f7236343edc6910c311ee6653875d1c4633940b48e788f63050c96d812b0a0a221c19f87a9a1ae1e023c8c58914c11e0632b92090a5e085a095cdc102551b06715925918e918d631983e7002e44cc0a091e3221614ca2edcd2f0d82352a175d035043d08de2e88b7b19fe38b40b28ddc82570bac2cd864f046e04ac175859b0bb653f41f345db867e4cfa175c2370256176c17546338b7e17041f345db867e193ca7e83030b4b05041f342eb846e1d4c09582eb004a176c0a091e30b4a14ca2edc12b004a08dc3a98fed07cd0bae11b812b0b7e170401283e6846f1d4c11b921f0256486c10f4237825616fc2ca8237025609263278024846f0bac18182eb049204ac2e085bf0e821d4c09b813d035e48d41cb9225058a0be435e86cf23e23844118850f12c200a47ce847d046e18cc20d42378ba2090c2708b7b22fa08da175c24905fe04ac5b185bf10ae3f14326424986020c1c3f486571c0204ac2df8857026206cc0d48cf1043e33c42e085bf0b5e09241be8346849324d4a908ca70eba21ec505412b9b8204aa100ce97236209220ffc91310f904ae2ed8887067e04ac0ff82ff05d615fc10045a58a0e0174202cd1307d50bae1138615045e33ba100c5db03fe0bfc3a9833f067204ac10082eb243604ac0ff820128e220c2175c6570b7a148c294953510624aac0ae82f526a2169432642018bb60cfc32b81ff0b36176c17f8887067204ac99185350a1208047838fc91c3a3d5a11ac7410ea640641058e9721ce1012100c6eb0dd224d4a9088f283ff176c19f857f046a04ac96d888703fe0f941e882eb006507fe11a81ff02564b6c3a985db110e0cfc32b820128e20c1c90f895323d2050c293852d15121b1c7058f130c6a329a11ac5db067e15fc11a46b586fe1ad211ac12b110e085c0ff820123d21b1c09585db067e0ce4a3889530ea6487c5448f130b3608d235ac3950a8e0d1a260d47325fa488a11ac531194e54841a58bdd1ead080609581ff0bb60cfc18381430cae4b6c443852b0a4a08049558cf125524d4210bc2171d9908062de86570ba22dec1838eab19fe050c29280c11c0a4aac6bc86ed1e9603c431a86331db63d1412a926683ff176c19f857f03fe04ac100852d060d08060ff875302560bac100823524350bae3a98d1322660c1c10ec52f241108060ff812b25b6221c962812b0bb6221c77e87531a2607fc96a833925b6057419f836f0cae186c260921f234e47a489d80330d8e1ad41d290c31d4e18d46538cbd04023c043d890610f521f6c71c8d5d043a353413a82ab05960bac70487b31dd91306095823503fd101683d87911be907fe2ed833f0afe176c0ff833f0b3508fe8518a2283ff176c19f8405042e195c095801b060e1d4c0ff8cf124364aa429292ab26a1085e34885ef0c3107fe202801b02561d4c68980c10bb600c418381ff06724b6c0ae833f06de195c30d85f50f02149490f91e9227611f436382430c6e28f420b82171db2329c1ca84db068613047798d5d055e429c11f47818cae17d43a98d13006214c437685af0c6a18cc12186cf0eae329c6718a61153622ec246c96d06a6) (q (ReplayFast.packedGroup 6 0x3447da90ab2362427c095830306021ed40238f732aee18542ae83cf0c3e0e1c03ec07d04f2095c667842f1991187e3c89268879f3ba41e7455d9f4e3e942b543cfa4f649a2023c0130ea60e5c7da90ab008d0e1e61d8b6480fb01f41c38433086a3bc21c3ccc3085e32fa03ecef31989011e3a98391072e076402386950d124412023c301060601640958df50cae189c38893b72511004e02393cd008e0cfc012807d070e011c009863307ce46340a08d68802701f419c833f0256011c170859d29960f3c17f82f1070e1b1c0098efb03690f3e183812b008e0cfc03e837d110e0bd41e74497843e0d1c0d4921e879f04f432b876905d621ba03ec04700fa0cfc012407d808e01f41f383898ea6441a03ec04700fa0cfc095859d05c314149b6407d808e0cfc1708657079e1d4c03e8395068e087c0d2921a80fb0cfc1708657079e011c03e862f26a2087a03ec33f0ea6195c1e7812b008e087c90d93510e1201f2170c047110e0cfc19c812b0ea60b84a4e8395227a548c9dc856b21b200b400c886f0cad0b861bf82e10ea6011c19f913b0cae1aec3628ce3071218dc368810b092e0bfc0da91b3043d125e09580471fe60cfca65891306720c1c3da87b88713338c1bf8047067204ac1c482ff20364f749d493b9235656cc0da4389808e0c1c89b83118552087a170c33f067204ac26689110cae1c4423b8571005e515a060c11f0009011e023837d07120e1c19f8339092e0bfc0608d130b3a532c3268261a3560d1a060c047067e04ac44384970aba089c11780c10c26463419c82ff06fa0e1c30f860d1af615d436786150456086416b859d0a0a1bb437a855b062221f432e826104b61a5c1708781137a08e44c747818d0e16bc82c821905ae0d1c0bf83530142000414687d30f4e05bc0ce4697952208e4533465d8f86223438d8b868c3f125c17f812b0aba18548ff80470c26170c8c6455d808e0ce424b907305fe0e241c3833f0256195c17a86c70d7a47a4257861f1a261674a65855d0dd64f742b0864c8c3f0bd435e86570e2241cc418861f0ec2190c2fa85f11d3d187e8ff85c28abb1c44376862928ad125e183855d008e0df41c48887067e0ce4095861f21be1e0434b918d0b3a191417a86bd0cba1fa424b927706891e06023812b067e221c1c4855d0c3e3f3c07190df05ea3a7a360cf0b14c9197632286c70fd2186230fcf550f0115761838047067e1af4367837d0cae04ac388861b07120e1c19c836f0f821974689859d29961d7c30f86eb0c8615742b082450d8228e49ba82551c051b063608ed91d461ecc79684311e511f0683d8d2d2b461df232ec047067e1b1c8f486570256221c32e47618c5235ea32ec2350b85187e3888fbb103108d696d821d8286440210bc3a51f65011e0958887042e08d417f80470c2618541158227045e0cfc06087c5043a1d846fa861f1f163dec05d856b243a12b230fc107095a24a4983421d846a011c19f812b110e085c117822701821d4c90483391e860bfc90294cb0c2a1f14309822b0bfa0e5430f8df505a63b8c10e865d017612b490e93f122fa15aa32ecee30902046498b849d0cb236fc32e803d0f8228e46d28ed68f8337640b78e868cbb331465a8cf519fe325467c82af251d08761218dd3005e087230fc7530c3e0e5211ac047067e1a4c3a98657042e0ce40958d130e86167411a865d0f8237d403e862f0a1a43642b581db280d1f0632e80470ec33ed48d884f71dc24d2232ec33f008e1d4c689859d0d261d0c32b812b072a19746fa807d0c5e1c26771850d204e15aa32ec753072a011c443861f89ee154e2778b368873187c0b98a0485c3470c56d42019f92387486d41958be221ba060c5e910dd011e0ca8217110e04ac02391b11f6a42ac100822f044e1834309886f0181080610b8887067e04ac32b8201044608a49a8862710dd08068ee930681831acc6fa407d8e8232ca023c439008e1d4c2e19208808f085c21c822b045e030430986150c1a089c2fe819505fe221c19f8339025614ec282804523fe1cfc2ba8d7b072a080437683551f8e154c2ad952f00fa21f450780470d3a1aec7ae861f16d9011e1708cad196e32c46178ca91892011c2618487264101f618886bb0e12283c4648a0b00fa37ac6f6865d1bdd1c261708c650ec23212170c2e118c231dc0e3870885c31d8464b81d105c11d860e1880a8873085c17f833f0ea60e5421c859d29961d842e1921a8ec312bc10e443982560cfc32b8711042e221c21c95352266434221cc12b0a0a0ce410b833f0ea60e5480d86570e22065417f88870a6e1d04ad192ab0c521b4c48984390032409c7bb91ea85c332246478c9119320b84643470998de31a46388c7905c2319a21cc7530a0a14dc3a0865725561b4c27195a30c5217743888f9d2a5e1c242ba839506aa186c10c853b06de440411892a904ee0a941a1812f1a7a051c21c8b8b0f82310c61892c71472095c69f80f9170e019c8018f5f112a131c73a82bd0ec11f064dd93f7138110e64b7893d00fe10e439088890f820974130928712e110e6500843913a125c6033872120063d7c444888b057a132c3e0879504c205ec44a904092df30c496384271a7200044b881931b1d24f64b7897327ee25d2384c5350dda0174aa24195832a0cfc09587090d16170c8f4486f922e) (ReplayFast.packedGroup 6 0x32bc1298cc0996f178c1834cb38c3a27da658cbb9180a119460e4ca9852212b263dd4c318f5322688193ae98f331e4a394c85a8e625c47ab4c7ba1ca19d263cc97121b531de1a595b721b531d67ce91a098e319aca6a4c6fa576050478483db079231b6171803294431a545104c699fae573a632cc65161930de5268587186d319e5ea904f175d3196579904f15d5317e25792da92834ff44a046fd8dfa37ea252c69501ae0bbc16592e3054a12943694c5d84361a5a62bc651002531567a1830098a7178492f909a98a34ad40af81d71bf903961e080e498970c04111911893c716044f14c49956602845d14ab18b022ac2621ca97209e2a924b4c9690b6a16e45254c3794b629148278a4c986712bc7734c318b022fba4abd45112ae512a207d2db081d30be13783ca98570b5c9f647678ece4eba186c769061930a623286d4943b1df450e4be5a68e4d725f1c26d0f012f468f68fcf0836090a5e1c59d29961932507c307110e283a5d3c6730cea17dc23b4b9d806618f4091856c834f0c1c8fa81a708d9178e9fa805308d917362e68d95191205946f340c9a6c63ad444188850bc500ee01d80c897370f4427f4b959d1e34040b48e2e96cf3a1c73f8e571cc2577c64a4b6580a605125a1c14322b613fa594c35d0ce50eee1dd83bf13952c3e09d81430066430c40f4ae58db61a5a555c5df0c4525fe4bf85b90b6a2a924c8c99109552aa62808bc28dfb1be437e8b0e92ff25fc2d88982818b221c0a184ff0d1a031254ac1ed13092a3e0f689fa95131a0c3428a9894ef1bd44fd4a3da8561a7c92f88a4946f2d0c1a78aae9463134c5d347d38d061a1453b47098e121f4c54342158796085450ed47312e2488a507d2db02863bf48164a0b992a39847478e571cfe39e4943842724cd28167cc84aa8fa71c243e949bb8dea26c24d1cb2915ca38844e0430f9ade0c3c2188fac93271a4c279897387a644a24b8c0e704ea56da4b7cabd069e2d5a4abd4191ab124f68d592211267078c1a348c9a92a255c91048bf879213fa458c52d10f9225690e91210ce1176e2ed937504fe43f2448ce791d0e10c464a46c78d8e513a43ed1ed1c35207e0a192808c3f21f440f861e90fb3c9c66b842d1e51207e219842519b11ade64586b71ccd202e07593d28fd32f9434f8be2876f1ba437383b68fa70d444c647b98f721a0c3428a948f83417c5b38687151d1e06ac882a28ed31da43c08bde8f732aa43438b948f6741345e885b513bd1ec64c989a28f030eec1df8bb88ed30ef41df8b9a8ea350849e2470986a60d3c4d846f583da2d72368c6eb19723d4a363c35726191ade2138e688d2f1bc49ef40c5879a03148b6465d9faa322a313d1ab222e0d1a30fccdd084e3caa20fc41f08bd157626e84d50cf10e3e825838e8aa732e46ba44df88e645da26bc4d70ce90f3e4ed835315550e460c3838786c60d1a15bc581173909e62b684450ae5004e6e0801283fb466c2b740478a9e0cd2009c047002607f43a9921b244a06bc18142498602088c98a41fd808e09240fe80130ea6011c1cb8303043e06bc90f41fd89be221c8f8804700260c0c809820f027a384435e86c70ce6087a095c81f16dd011e0fe804700263efc324812b05ea489444881071c0e24ca095c12b0c9e1d4480692f083fb011c009812b04f2380470c831b056e08ac3a992bf1a26195c38a81fd0ab906568b18194856f04ac13c831b1c32380402380130e2a187c282813b1f3a49c445f823084f3011c3498753070e221c13c87b100260e5c15b921d079e0e440ec90d50aa61b4a1e7c4f7020e12b215bc013060604ac0098047070e1d4c1cb82b70b3a4444180805907221c441e78f8f25110e1e0098303070e0bd40238279056e51fc26f80590d9e487436b84ac89bf004c180438780260c0c00982f5110e04ac38882b709bd09e615b8047002604ac3a98279072e0e441e7838706050f3e34987531dc640fa13cc01304f20c0a17cc6150cad09e600982b7110e0c0431386e702560be43a9859d04f23dec1c981e71fbe135c1e7462780260adc44382f50256137e18092f11ee649c437681230b3a363215bd471008d07f69448fcd1d49011e02380130256193c3a9900d03fa0bd497841fd80260c0c00980470c9204ac38682b723621d4c1c881d91f6a427c3278dbb201a1d4c1c8830125e20164499869526a20a9494483432b61011e009812b008e0bd40fe8e011c320c6c38a84df0c3f16747e692f11b1a4a222aec59d233d137e38a850525da3e748984387a2223c8a178c7111c0a190a13cc59d1f9a15aa0fec04703fa170c1c341fd84f2011c09582f5110e1d4c009850505e203a4180830300b204ec3da93b724e21b9c0fe84112232488c7e541fd83fa0f3c270856b0a561ada1e7c0e909be488c93a8e9c83fb135c0fe856a85e3004c181804700260bc417c888701da1d4c1e7839303aa0d1a1e7c04700260bd417882f9110e03b46e68383048214ac1c3c6c723d107f629581fc84f3011c17c86c90256004c18189130f6a22c489e95230ad5011e00987530256011c2ce83030602016429593b703fb482432b40478ea6004c1c8839703b207dc0688fb5236204ac0238e011c320c6c38a827903fa055419485052ade284c1d892dc84f31c5419a820b2636393a023c75300260e441cb81d903ee)))) (q (q (ReplayFast.packedGroup 6 0x4b6c18381430a0a173c07a8656913f0324468863f86a20c1c09887370476289c65b889f136a18fc8388883110221947ad949f0c96276a4dad03713b9227e44f85e10c7e26d42c493f8913f277444f89be91a3254438a8301060e270c46892db110e08745b38a438bde424c69f48d19386032439b823b15ee289c3908cb711062204521886511a23d6ca4f864b167d20ce0648307026208ec5138cb70796098c521863f285e20cc838463f878218fc36e927294872d0469689ae944f40dc3a849c392a20c1c38c80f51386141496d8143110e383a4e1c23b01921ce439b8a272a0a4fcc59d45798df615e228cc3c10a31032659c8d85138603244a890711176220c4409169270221947ad8307293e4b6c0a18b3d148622be34a8e05115e1e0259cc23b1b0a270c83888bb111a513c98587f7196e2724a098a9894871bdc5c885b52702290c59c4b918dee273c4b3942912f9270e6c2867d176232dc54440c99b0a270c064867d1732273c37b93871755270e6c28c43138622ec2da85b91721270e6218d8513863ad445d4c4381ea1a141838cb702621ee469786f7244e310a6c7d1df1ffe361a6c2ca712255360e32589ee81931bdc0644d7d8b76207a6bcccb71341254611d89509adf1a2407382cb165135a61158f32902317e44084d5d87be39ca6a6c02f25052b1e0f18ac6958b095c56248db8bea236a26fc5f709bd352e2839022836f00b40db4d3f8a0a4942318c7130c610b0e2bd82c2907716d441d4d258202423a057c5c1015d30de0138d8a95cb0bd471845d5918e1752563d05725692b1625d8dd08c7f16dc31f42658dfe0992300c109219d0eee30083bd0776270a0c0c1811c2611da507d4950bb1158e09b8306847708ec2b18cf10d3a3d7c1aa8dfd0a860c1a2b1c2f50ea61a543698a0f19e2158c1834a6d8da644dc22b8534942309e42cb4a0f99e20c1c0d9895292af192c4fe481f95ca37ea11dce010026192c11d46fda82a33ca246c3c10c1108ee37e80f50476478c985848d142108ee37e86f701ea1c64838888310a2004c44392db23c60c1c5368c37158a08eca148fd711ee086c1dc8f672062177437087172876207c4ab8c77150644b4139944913e108ee00991e320e222047ad888310ca2afc38c823b293e0ee481887171582283c1398c7694db1c648f183070286189c838888310a203d43a0873f0b5e352c29785250a5631dc69f8a6d1fae44b44fb4a6d957e41c44408f5b11062194a4f8a6d20e222244308719047222cc692869d07e62b047a4902d0ce231a438b4ac5986e41c44448861289622ec562835313fa266444b879b13fd2b165378ac5112e1e6c5634d4b81ea1c6439f85af0b7e31dc18386270a5e14ac69f8d47a6e222ea69fc143153609cc67c8f4909fe1c5c20486df18d3326c2b54c378f362a6a37ec6f701ea30dc838888310a203d438c86fd10e231a415d46fd8dee1bf418388870602087c00987530d12125c1be83628dfb41c444180f50e32501418381310dfa4c14438912d2b9d1bf6a0290711106214407a8d3f1a8e1ee437e9443079d351ea029071110620b428a88d10dc22a247b3821b153134fea028d3926e21bf269ccbad0d0e2af21b1c35506c60d847ae91bf29b534be2c387b899ff1c540aa850d2775336e0aa82ce998b03dc7224caf82ca37b21f2d59501c6495c1f240c98dde1c740648dfa841308246578ca297a31bac1674b9ba4662edc94f8b9a87a314141e8924b07cb0f9470b4b9ba7660cba457c26b23891c46976859a8acf09cc79d4325821e0aa2067c26f019d081e38890ca81eb1c6442f8645064a4b0438c8301060e315c4a88b670ace03d4328859d115e0d541b4836b063e0c84679922f25d247b466d82071b1a106c1218b7a915f0d1c8ae92d30dce17ba2b3c32518ae254438c88af0ca215d42b3864506022d9c1838fcf0aee081c38a8d8d063e17ba457c325060e315c4a887190602159c5cd82070ca2167497486e70c8a2d9c2e185ef243644ec18f86cd1b1a329c5e888ae97370c942b383070ca23f3a2b3c3070d324b0409a8567173609ac3c04b959d563b6c7468cff04aa56ba2f7d115068d0c9e2f685ef26510c96192871910bd0c966978325060e0c9c0718a1c864f0c04183877d064e47325b3d29f29b903862c380e0864f016c662915d29b10c961928307028604ec69f87da864b34bc1ec83e5124a221c180830717364b6c29785270a5a528470b8325064e48243668d38864f34bc1f283d1060e221c5cd83010a4e5284193832507b23a8496d8e170a5a14bc4928e0124121ae436686cb03f252c4ad78b67172934fe44390cc9a7352c46534d2f8e32315c4234d2d9f72161c36d904e94d31a0c3428a68948f1a0c3428a0694231bdc8388dfb110628449ce8683140d28465088687148d3456325801299f3487c292902c8eb31d643388d1519f1335e66b945c9a27430c63a4cf98d76117a67ac6bb0485230604b8ca7118133be85c84b499bb18a49d448c19a9a230266dc60b1d51282ead78a0a92af4c2ca25895704362ce266cd2ed0bf213fa66bcfb10575333e0a28fcd024e0b3a662c5eb1d52038a660c68f1e92026c3c04ab195622b0a659c4f308bd28fe04190f1054922be5198965146a22bc51f4197832e32ca65fd21d263a19d2524c9751492028450a4caf8412) (q (ReplayFast.packedGroup 6 0x2fdc3a54b1188e2572a09fc13f07b6559223ac475079253b2575c6eb22e52a768f38f3a94f705546d445399a9642f41f0813f0a7129068a183eb0a69030e02a80c289673e6c52084b294e34a5c3c04a6d94e22c445d24a69a82e048c4624a4788e246f2522d4bd1675290e3448b28802b258433b84d900291fee3fd83c2944f14346cf4a078136025c15249e584d60d124eecd2919c50b9e38a830104460c0c8f68fcd05ce276680b8334939f04dc5cf46b381ce03a435949c386be0cc24d5d1f9218d01c616489c30b820aec109871900e2350436486bf1b2236e44d540718592270c15d82130e3201c4239809d1355270e4e182c90576084c2e089cd8d96487a4e3c68d28ea26d436849c58d1a11cc1e395ca93870aec38c82c904261a342fe8f6d108e269435c8c32936b1a341e684732b9526ce2fc924e93570d0412449a58b8202d49be499f8b8202d49bc495183120d2a476c47300650aee164838911da004c16493cd0476086468f86832832192c15d48ed85920e2400982c9279a08ec10c89510d12192c37b871b110621444cf8a8905ea4afc476499fa45a319a4a8c2c9279a08ec10c86f7281e25444c0c6831761254616493cd002608ec10c86f7281e41c44418851245a25424becfaf0481259e23983c70bee1b7a27ac4f5200d22be1e98f7c906b3d4c81648338816117a3e9cdb9249e09cc01946d1a06a368a316c69f191118063428c5c8593180416482130e3230bc79a46018e320b2410985fd18ee0fee1a0958a877b09bc6c3846d068a202c300436384de4d5a164c3bd06c60b2400984f326a21a743258f5f06aa18b46fe43bd86c60b242fe8c7928e2080486f436380260b2427983fb077a0b24346875322da004c32590710da20d4c3e98363154d1f4e83883bd0026192c368835315691b464418851130a25b47eb89f68d8f2ad42da8984877b41c444182c91f7e004c2d784f3273a0ef41fdd351079f1a74a1343bd85923efc2de8aa7156a0d8e37b938713090b2616483630426032410c86f720e222047ad83bd0f8e3d9a1dec737019217f41de836304260b243e989c915d60fec5964363879e032410c83630e6e17f41de86f71ece17845d843cf8592032410c83630e6e1bdc83888331ecd0d8e064821906c6207c2d7879b115d0d8e2fe83bd0cfa2ec4009864b06c617f41de82c920e22914064822304521b4444488611106214433d801304320bd48f4875315d62ebc2ef94ef0c0a1a741dc8a6d1c0d0d8e33d85fd002603241648229077a248c5c982f50b0e0d8c6b442c98bfa032410c83bd079e20d44d082c9103e1b1ca279071111a30b454c42c98bfa0ef416448af819208649a29380906b17f468a83bd106a2a2406482191176506459e48358192086439b9419115d0f3e4b3930b140e291c78643bd879e20d41de483391023d6c3e343bd879e032410c8683283241c4441888d10a21fdc30483bd1066207c4c4864b133d20ce2dd944f26161b1caa189848f8f1a3c8ef826f0f8d0f3e1e788330192004c34182190dee50640bc85e112a3192c60948ed86c6477a1e7c3cf11a3080406443cf8f3616bc064821900261a0c37b9071117650640bc88830dc2214430483b907820f3c3258c772b160bfc9af8a8328922fea1e7c0130c960f3a3e9c22906aa35a2164c9a10d0a1f4c53482c912f922be54e83531399227e4e69387172d20d610988338192086437b81790bba18fe13791f5030256dca9b43bb8606562c1e54235a45a348442740c981ea03245d6819f846a08ec07a80c9033e1ce437b871d07760d444f2820513d90eee37b871d168e08145a7423581ea0324a2588bb033e19fc343823b019203d439a8b570cf61cdc37b8235060e475c961813125f220d41aa91df13fd08d606480f51579067e11a83bb033e18fc07a80c928960c1c96d88bb06a2221c4ff9071043a220c44094e713f918fe0cf8235060e04c406480f5135622ec1a889d9244e27b20cfc3bb046a032407a87370cf61cd433f8a9b13fe41c41838883111a04c43d187f703da4264615819e8777032411d80f50776254441992ed289618fc2f14833847603d406489ab196e178e4c388ba87770eec282895125d6178c31fc13525b633022f1c50525d617dc4768cd9060d0eee34380c901ea0eec65b87b91a8a2ada1ddc0c901ea276418391fb13d908d611d80f516ae032611d80c90e72178c11a8b2d06a227148388205138d08d6064823b0bc6221c1838d790e6e18fc1a889cf20e2220c44088651eb6527c4e682350bc6032411d87371af218fc1a889cf20e2220c43288811eb6527c4e688510bc203d41dd864b136518fe1838887166641c4441888110ca3d6ca4f8b310c7e08d4595463f8dee49cc1df864b1635178e4a880c9113e20cc31f92db060e050c2f188d1110e0d4439c873720e2220c44088651eb627e4a4f88af040a27aa457c8af13cd23461a8834f0e7223422f1c0c9060e20cc1a8834f113e1ce42f188d193023d6410289828c7f032431f883384762544064889f11a22d6c4198a7b110e0c1c0a192db0e721cdc8388883110221947ad949f134a08145a649a5915e2d22468c0c9060e227c39c823b0bc626947ac820524a5227e4a883070602227c28292db0286221c2e78b67136a23424dfc3b9294d26d638a8a4291a3254438c889f110e) (ReplayFast.packedGroup 6 0xe4c33581b5068e1cfc2d785bf03d20d54006837f1a0a46fc9108607063e1a744948f5f159210e449f8b5c872719340f3821f2b1624b432a864b253e384402a8059009e017400e80190432026c0bf8343030e46fc20f873f0b5e16fc0d283931c320e54670815905ae1e043ae8c110dee296c8438c65047230323aec78105762b243ae877c8f0315d441982b48efb48b45de86088ebb21643e18bb30eee11843ae8a590eb2096a3aed43517b11d666048b0b0472296221cc77715410e4e496809b030e46fcac586550c964a7c21c83410e2a1d7419b83930bba1d6456486971dba28dc5ae834f2b9e313455047598dee09847b344398d1219542cb8341143249ac3ac441f830e46fc34486550c96015402c804f00ba007410c91e9250a10e420f95650dd246141a0441f8caa192c2cb9319083d10e69d083410e2a0d0498c833708ee0e4c2ee875d0efa573c342860310aa2224838843917651df6a68877d15921a5c76e8a37189a2eca3bec26127ed1d7660894d104c225bc66b464d8ca2079a303d18b0da5079e0f380251c2201540f3821f0c0e009470880590cae47c42f88ce3002611dc7f28d0d2632003a303c21f0d1217043038e11139a2692303c1e7004909865448d38846f3c44170859a83cf193c7088059003a00647f5826103ce035c06a80d923ba562c32482370832056432641e780b2004c00e809b08de3fac3a7821f06061a2432482370da61cc4354931d06ba079c99842619c22098402c80191fd61d3c7f783030c9244f4a918913046e056430342619c2201647f58055003a035c08a91dd036a562c3248343232208dc130864d9f6e181e398856a89171a5417a82a51a064d4433a8495256d0a36378868710a21f3443688f709160a322edc21b144508f6282823d0b7a469c9c89161170e256c53092e900fe004c7f9813b03f22d745478c8b1c1e0d022ecc4b90c0e376a2d2d58b126912e625c8483114514fe5768357165d09f63268d2304fa30940b88c6084fb348c6208c448497004c1a08649046f221c00983410e9e09f4883859516c6092c009834104fa53f461383e705fe123c11b853f2276244c42b9221034a193211bc24b16c60bfc2478857046d09f600983410e62092c0098341184e1694234827d04960bfc2d28013068211a45b1848f0a6a176429f89132745176600981f9091e2dec2e88c788b4b2d8c12582ff091e004c2d243179cf239fc2138c9484fb54d4899872721a1092e12591e312f2004c1a08731060e0c5c125827d0a5e44ea13ec3170496004c1a08469122609f461385d921b6488218bc013049609f41a08c27060e050c29f84690fd5092e13e80130682309c12594fd12f20f9c42b8595062e244c0af913b0bb619343a6d3192155176e0d49220862f004c29f83408497092c183424d8d2a0c5a125c27d184e004c1a092e910fa47b43be841b049a176c0fc88570b2a14fc67a824b227644dc6538a0a8bb74ba434a85950a7e176418bcc47062d176634a89770a7d0c5e36782a884fb09f418342a18d2a0c9213ec5d900260d043a7827d2436309c99a92e90bb653f431981b310ae16542e88b7b05423f0c18b45db8bb2437c12692e900260d0439881f910ae17445bd8b948bb30c1c13e801306821d3c90d85bf25721a540a187812a42098c9748c2716f64b6c2d7872719f22e2c2ed85d916421d2e1ab8ae08bb307e43a585d905ae13149618d17147a490a3a5cb23164e36c43a645d996f21d2c45687f7213226e22d2c1f9136d09f6183827d184e004c1a085d929fa16922ecc27d184e004c1a088b110fa14bc23491330e4e2c3a13ec01306821cc4183827d23c625e4009834129fa309c99a831710ae093c0098ca7205e3f942ec8b7b1f850c5e5198a17146a1d740a7857b1c4509f6183801306822a3499a8c2704fa07e442b85d116f63a3475595af04364b0a13eca8d25d2004c234956d0f823c640fc85db062e54847ca827c8bb728ec4b28a17144a56bc3788e20862f4ba418b902f2446488218bc4c5062e176a665c5bf1e110a86a908f9505411ea600c87a899874c0c23b4cc1868a0b149ab432581060c940454c7992fa348c9aa4c6792e20634a394c6381ae45ba29fc2430e4e14fa613c0130c9e0d0218bc17502d60c5c631827f184d2c7e2148cc2936f193458f8d23136e07b47c04c5d9b3a324c0b28df0988726e40f68b20986b359461a84271ac530ce0318069199530b626584c91e2930ae00c9154911f223c7f04aeb8dd22baa609c77716d9131e75f84c71d8d17b61818059044e17b44804bf78c2a0c02125cfe50d9e465a073c70f04960c0c09d80e70601236e13588da975b427c1544ba5a53e54fc1a245ed8dd617b438a8cdb00652e6e96792e297333e745384b978e2a48525c8cfe30b1d2d864da8da896b748bc979421d82760872534c71314d12d263a9864b16c1270e38a89c287274baca7f856108bd0cbe19791bb07252d1e230879c8f5f1ebc4c84b4186be2ce65cd87132349092e59c83030496088c1804b3f949a16c452a4b3d8162046259ccb3d16720c14462c4af01cf231480b92910666039c0ad4b3d86020c0c09e813721f2231259cc77d0497092ca9f8b33a2fe2312125c3330662092c8054b318a9e454a595c69f0e6e08d491c8c8884cf055c0ed826724052ca6981847c9637))) (q (ReplayFast.packedGroup 6 0x3b240828cab0386031c761408183863b0c76384bd0102132c76083ad09ee3544082810919563acc15982ad08aa3b24756882502921dac063c0b1093624a475e8c9f018d13de76381c31d8612f427b877b1052115227bcec70102132c76084f71956043c75982b3055a3b24756866d1f7913de2658ec103863b0c25e87d71d66044c72884f702de369a3ebc3ad02d60acc15684551d923ab441281490ed6120467e82d910e91e2e0c98e3c89ef394403980d50f15132e0e18ec3097a0354265882310261dcc27b8eb30212044c0878d511ca232ac2428c5b1b4e1e2e0ba95b91d8a156480544f783863b0c15882b3055a3aec7648ead09ee376c2d18783868638f2265c16b03863b0c07784e5090a354408495ed1d6502060e18ec31d8e12f40408d51020a041c22a8cab00c639440e18ec3097a03bc4108ddf02ea56e471e92cd1d8911560b581c31d86110e07784ea8103070c7618ec7097a05ac077808f010237fc03281d1099502060e18ec31d8e12f40b580ef01b2035c06884431ca2043422a8cab1d66018c01b84e91d820eb43c18ddf1c7a1e2c85680808f1732ac0688c9f025246ac50c87150ab215847628a1302e6369a3c1c16b03863b0c077882109ca387c2448ec909ef021c75e44e9995600dc0318eb3011e070c76184bd02d603bc2428cc509ca09ec4108ead1bbe00d471e83431d75110e76381c7011e070c76184bd02d603bc22184cb909a208426584e4888705ac0318cab089224320b5c1c31d86036421084431d8a10d4217842919563af475f810f020a04341d280871d66354472884171d920acc0b58ec7038e3eac274856100ca37fa0b5c1c31d86110c7628435195610a475f842f1d7a10840868e51229605ac6ff44e983863b0c25e808f01de446c265c481090a15c47604443899610840e18ec301b213a4043807b0c5e3af42ac8551148a48746ff8ec7021e04140868ec10f16354c0328eb31aa2394422187710ff2001c68582ad0cb243d475644e98996036476484e91d7a46043b091ca89d3070c76184bf01de10c4655810f020a3acc6a8848909d2110a265c42103863b0c4668ebf0846249475e44438082419c749443b92523ab20e1c1c30d763b220e1c11119560454728843b1d8a070c7638403ab7205bc2aa92b11b4d070e21d8ec50386045c759869d022232ac031810b1aa2045472880d50996071c988905508ae100c9688111022a036406a95b90ab2455a201ccab1ca256e40b78da7201614ec2ac84031d7d10ee08881151ca205d465542f188863eaa172c0a704f60d0c75641c3822232ac08a8e51164610ec75f84c9022e3acc15981111956018c0858d51011e045472880ef0896070c17890910ee613dc17245d3a016369a27bc05d006e18543c191f104ee029c8e084811b4e14b451942e5811e32ac031884d0fae42443b98eb3193e0b9474942f1822a39440e385d31d8d070e08a8e5105e2071c0e18ec70aaa37fa178c43b1d7e132408b8eb305661a740888cab00c6042c6a8808f022a394407780d501a2424442687730fae0bc4adc828705ca153c2ad81551d263e7486842f188960444655810b1aa200dc08a8e51022e03bc0688c9f0c2a01743c1802f23e20bc413b8657014647046d384f70b1a063c7e7478387d61e0c2408c5b1b4d10ee088811508762cbc2ac95b8965f044465581151ca22c8e0ba8ec4948b32ac76188cd0862460475e42879ca232acadc816f0f6a369a065d4d125ce53f459f80cb20e222343fb88830f9a2cbc5228b2325ce1cd439c82df2a860d541a2885f04c60a1c9094b2fa9a21a4c5978c5724252cbe2d78b2f2452032a597cb3f164616bc37b94290f364e32591d4d11646032c9468b2f00e24b9c2d78a89910e02e46af831516722e7c1118a8920752ce627784f7237a4cc2597d2e707aa484a591c5af0e9e486c94643d58c9e0f52576c5bf02823c22550cee3193619d2547c1891abe4acc2b14a8984d609cc10f4a7b84d20a921c7c9cd06be48cc53d87151c320ce4700929f1fee0e3a53dd23306be0ce494f8330947b0d8c8ef82d3228128ee1c98934946f141453d95cc8f971f2c0094a3583aa53da03cc079108928ce30a83e6944b0e7424386af267a0292097c6eb025d288e5118a25192610a464a4a25885610b47434a239cfa323c21a8e7e942f3b4c65e479f939a087a201d15f08063c3c30e8ebc83e71e7c0f980ec939b48cc1398887142e2e9419c89cd2b15285e2f887132b0e221c1af833923c21bb47b9908094170d7c19c8b38939b17ac19c8e01120230f24dbc02f0062087c63349a58026084a417cff1105e092c99f40cf8d3217ac06780e292ef08ac07a496f8d3e19f411a495b8676092a4a4cb67231d24fe7538ca5086a10a465148f784de4faa39ec01306810b9607f827f21fe07b4172434d8e7a0d32456cfb70ad5228e9218b5890af15640ae4833869e51123f5c393108d193632687810e261df6326821f02820c1c10c92bb0446332c09a8f530772229c2ba86ed0bba1df23e1c6b91fb91f0644385ce8f030aec109477d9eca1c823aec097013a12c2326c93504e617c465c86070e261bb413783931df9181e15d944c887301741ec8e108727079c1c9869309e626943288e10883f18744a44393843e1a2432681e70caa384402a8059009e017404d958b125a) (q (ReplayFast.packedGroup 6 0x507c7644035813a3afc02d8569142640b401a84812801012e02581411c3501ee181807b1bfe01040c78d51000e00ec75e8f7f195600dc27180211ca246ec091805b0a76156c2ac854f06023e7475f88cd10564ce4760407b8082063c003803b1d7a3dfc65580211ca205946d381a11c7a07242968d51195600dc271845100f63afc46684bb00960f9c240803c80f732ac0318eb3011e021c6c48ec91d26327ca99404b9d66354430a86111d26327c15490e28083001c01d8ebd1efe32ac0108e51008211447c5816c8083001c01d8ebd1efe32ac0108e510082012c0b64041800e00ec75e8f7f195600847288041193e18544588da702ca37fc025c1d7002607d2020c0211ca2001c7bd8ec7097a00ec75e8f7f1956018c7598d51011e138c02088cd010e3b240fb81f9037e0dbc76f4041806e03dcaf789650eda1dbc3ee882909ce02840fc836f05d900f607b9397014900ee003803b084210c40458caa807735440108e51010200ec01e901f069100f60108e510096122407b8041031e00f2020c0211ca2012c24480f709ce20a40108e51203e3aec6558063011e43240df8787057e1af4764403b810232ac6a88eb300821ffc0408cab1d66354402080430076026c04e8ead1d8209ec662404189121dd440a882510ea010448f827704f63a4c7648ead041a24a416682751d821964101403b9d6632ac03184890086023c0108e5120aa1dac67e8c9f04b241b46d380590152031c75f807b222246ec38a803b0ac215647ce919b173901ee0318dff02da111407c8dcf1d92242c03d83b11af503e60e8814d1d8e15445bb40c79b4e0084728839b09760ffc1e18d09078a1c14288853b0bbe05148dd889d034237fc42e8e3d0392373c55540a99b4e018c017811b024604946ff816d1c7a07246e78ec912163afc1cd84bb07fe0f0c68483c50e0a1794555889d10b902066a88007011611742248ec50ffa3afa025c4bf097a3b248628ec68043001c0108cab009637fc0b190b71b4d01be0038f8680970084655800700de02a47618081000e3dfc75e8a190a764b3422e906719423afc0258e931d66354413f8df8815300848328caa81033b140b888731b4d01be0108cab000e01bc6d381711d8a45c42298ebd1c7a369c0c8909500e6108422c84471d86131c080808101063542039c007011501be0108cab000e21ca010c1e900e605bc0ba95b91b4e3b1409180211d8e02a42ac885702b6286453480e91c7a4494a61841d1d7a3b0422085a300de3b0a054c07303d256e40638933018e01cc0f481751d8a00842638ec7038e05bc6d395b9024603e4031828702b61c5429d854f29fe04346a8809700a6433404b8ebf06023e74683912f053643447568eb31d7a4b440548dca821b048c0ad94ff0a9e1c5471e8ec701f207a401b8193021a027c71e8301027a4cfc08781b9005602742e08ec1144a18341f78ebc821f3e7450990d1076a3af45128ec0821b01cc7e6852d0b164b444dc40c780e607a40ba8ec50042131c0b78da72b7203e40ee80111aa2031c0c793b2818f28642a791ab024601cc01b853b0e2a026475f83011f3a016491e90d1225e3af4968827719d2457a054d05522bd0206244803da72e451a01dc5510aca05b2003cfb7000d00d67598e930076422c02040219ca2100c655400b888a155c2a69112800f070c7618ec7097a05ac0408ebf000e35440108e51021a044c6558eb3006e002c760848509d2331416c92fa80170434655803702263acc00581c31d8612f40b580ef006a139497d8823193e1dcc43a827704f610ea01ac1c31d860364240848900690086047806903863b0c0b58d250016070c76184bd004232ac0878eb305620ab475d8ead08aa208c4098773007a3b041cf84850d5e1e0a01ec1c31d8603bc06b866d007a010474991dd04ee0d0c3c580a8807b12042448149074e3af2010c1c31d8612f40b580ef01b2008441284e5090212142448ec1006b4c4c75e402180e607a40b581c31d860354068905502ea56e40b782871d8a369c091900b0a761c542a78f8d0732284c180400b9d92002c759810f1956044c728806902d6070c7618021264a2094351816b01aa415473a8d110a7637fc0b785d28043394404781c31d8605ac692400b811e01a40e18ec3097a05ac07780d901aa0b5c1598e1f1a4a209441188211ca21dac3b9884d006a377c086803b03a23aec71e8cab09d237fc01b8ec102520b94240848902b23af419589111f3a2efa003c0811d7e01a4763816b03863b0c08481071d6639440038ec1012a002c76482b31a49002e760839f020e39440848eb3020a32ac03481c31d863b1c25e816b01de1a7401e8ebd00161204272802110460ac415688131d763ab48bc8782807b12f401e84b909064bec4128823004209643ff8813055a0f146448d0a80173b0404a81071ca20424759806903863b0c0b5800b1d5a0ab4692400b821204140e18ec3001600ec14a839325a900ee6558c9f00763a4a003c00700171dbc414800a800f070c76184bd02d603bc00384ea801705ac0e18ec3097a110a003c1071ca2041403481c31d8612f40b580ef104a208482a80c7000e377c00595b91c7a0ff429d8a18818f042475981051956070c76180d905660ab47648ead0cda031c23c839910ee186c31c40c782123acc1568ead0566) (ReplayFast.packedGroup 6 0x3cfc03480c7067e020662a800480e7123c1924069818e19245ea80fb17a602045538073043201a207dc64f018d03c607880f98c92031a078c0f10e9e031a078c0f100d2031c07c833b000903e694f9453252103c603480c704660cec0638655018e1c3c399906717aa29345b7859500fe193c06d806119aa1aec936890881b715642a68bd125d501a65798f431e7e0204553822b0452036c5268bd3000a031c5b7808900fe1cc40348cb481b71954063c0c717a62f6405282bb15e62cec1ab82c90f0202045538f5f0d3a4502063cbd9010225dc55340a581022a9c0638bd7014a2cec5ec892f019625dc5e98d1d0bc241c445d934306a208644eb8073060e0bec2b18bd50b9e2f2446d863d040a2f02063cbd9014a2cec0638081154e1a3c49780cb04de477c1aa907111763d7c446869d0fee36dc33a837517a60b5c3418e07172602c452340c781022a9c1a889d7079e4502054c35f23a102965ec8081154e0bd43a9921b00260ce47008b490fca270c1aa950119e5021e19e870f0026380432487cb0ca62312040c081167629340438bd3014a2f6415d86f7285227345eb40a581022cec051c6550025021e0408c571675020604080870d0a2f4c3288bd9069e009483889d7111a1fdca849082810f2f641a780cb11750206526834f0196193c3248bd317aa01ee2ef860080e72cec2fe861b00e62f64a088883110222344328f5b0fee01ec0d38d8f06a2275a03dcbd71a3a527a039cb3b17aa1d3c4008af31e7e01cc39b835113ae3fbc0d38b9317922f5c232826480e720045ea8b3b15e61c1c37880cb06ae01eca2388a105ae1a7c039407b8bfa0ef468e40739b0e2f5a037c34f05be0d5c3a440698aea2934a658b6f0c921d3c5ea8ffd0bbe2bcc11c870704ba1ef43dd885110b61814212862480c7009c016919c80af036c0f0812f0065012e3a1874f0b25010e00c91f5017500ee26782f0806b051402c830080433e8c2eb40098e9e4a8a003cd09008612243fd4005800e008472880051d8600d4655803b1d8a05b40b981d71b4e46ec8888715001207ec7fd94cb0a0a24dca3890aa801300847288035195600ec0b681d71d8a05cc6d39111024642840108e51006a32ac01d8ec502e6369c003816d03ae07dc0d08e3d035e063c0fd91bb22221c540048d51006e03c40028ec306ca1d6c8238ec11ef23b1c2ea8a251d7a12849de8617060100ee0048d51006a32ac0788063011e001476180211ca2001c02581f71ef606fc0ec81d71d8e3aec6ff803b084211042258ebf098e3af42a2839b07fa415440282bf05623b243618eb280770084728803b0097012c0c780091aa200d4655803701e2018c04780051d86008472886bb0d9e3b2475982b300ae028c3b887790fba0ba41b7905d1a1e06fcae38ec680af09dc13d827f1d5a079c749404b800a115c7614041846e167201ac0051d86116c03940098042394400481b1000a44ec76140098042394400381f7010632ac03180051d86128c75e80211ca206fc0ea81db03b2075c71e8ec71d7637fc04881651b4e46542a18eb30902125407d82b11d820e74261877f0d5d0016002808300423944003800903ee075c6ff81d903f2001465581651b4e094480e400980123afc25d8069000a138c0108e51000e063c0d681a30362369c71e811f006a32ac46680fd02ca05cc01c8dff1d8a075c0fd805700823af41cd804b1d8e01bc75d807b07fa14ec0af8aeb29c614dc2cb407b8122200c82a8799100a32ec0c182ab1d92168c84f84d91d8101be0d880390eb6313c1c28ac70a76156c2a786a1193e01543099139225d015e0e68ec7009715542e8404186de32ac07e809100821d6c8c98ebb1d6640cc1588ead266e327c30a8d068083015c00390c109523a4c527829d05323acc64f90211d5900d60418004801300140418005004239440048da7035a00d401dc01303f100d600280211ca200246d381ad000e3e2c655844502d900260108e51195605946ff81d702e63b142ac80091d7a111450c8e3d1f36455c76084db1d8e168c2ec4009800a008472880070012369c0b281731bfe3b140eb8559087a057c5758fa9279500261d281ad03ee03a40eb816d087a00248e540058042394451a804100763af4003800502da3dfc655400580763af401a80411bfe0084728800708a632ac0b28da7203e00148158346800b00d40108e51071a01046ff800700763af42298cab02ca369c80f8ebb039e01946a880f703ee063c0d092351c7a04840258ec7097a00148198ec11d5a199c149821e809703dc0478007236a3afc25d90331d5a0b046fb82b91d923b0415f87b724b9010601a80211ca201048dd8da700de32ac0b9804b1d8a166c0eb815f189e538a037c0211ca2075c0ad801900dd012e0108e51008246ec6d3803b1d7a05cc2288ec48083010401a80211ca246ac1a381d702b2009c1c1880b216101060108e51006a407c831403580763af46a880211ca2001c7bf8cab006e01040c7807b1d8a05b421a81731b4e46ec88880350a76337c1d28ec126723afa01ac0211ca20104003803b1d7a3dfc655807b1d8a05cc6d381a11c7a05b48dd91110e2a14ec02d8123086a063c6a8803700c63acc047804b087e3afc99c8ec1013a418c01a86eb0a0a157c5fb8ec704920c04ae281cd1c22120424c8dcf002a))))) (q (q (q (ReplayFast.packedGroup 6 0x4a65628128836f364c6cd8d95188a2b146ce41398b7a04e40db449981121a6c2de910101331d743648a0681131414924871508aa0bbc02b83eb011214dc09d86950131122653b92c31a364d0a044c5052492115402b87150e82022409d80999426026474e8a068113015c38a8b290b7e141492482ef07d6117422a829923fe15d404484890f82004c0fc8715004e055424a8337257a0d546c5841527261b3c2e2900308b20c3c6094489812e500c2e78fb71f524e4a22ec62b25d911562448a81091211742c587150a0a128429891a7079211549cf805722c20bbc38a850525da1a5424c44a1891211742c582ef00ae1c5428287410a5e2b3c9768899043a17ec00e83b103fa03f4a968fb7275511762c5916105de015c38a8505274211749af92ed114e1d041ed81e1159e440424c44958e2a05545138343066d1226183869525da122456782ef053213fc2fa865689134bb417782990be6195a177d20725da1a641158acf24750a6617786990912163428292ed1096183c567829885df1254814858d0e2a200444382ee892b12242c680570e2a14143a0873f0b7a16fc80692ed2186125424cc5fb18ea006c53844958e2a3ea43158cdd00c6409c2f744898b1a526439f8ffc83ff197435b8c6303fd11e604e88ec88eb19cc237d5970ced11761e4935e88b7006402e9565031910d64488435079d015e34787150a0a04d497585f90bd617dc237830708ba116c0aa8a2700ae370c834957d0ce911be28292eb0bee17e444384fe88bb141497585f70bd60f8c09a868f060e11740139393146e162cabe8cbe88bb141409a868f0e2a40b404d8d910d7a258222dd4a32059078622881550a1a115451387151a6a078467f445588aa055438a845b087e3be222dc45108a911668018a7688ab00bc22a813b1c35115628681550e2a11546c08b971096021222ac50d08aa533c6a64455867642ba229d4ff2401112e4f2821e8893339c76882571de9083610693e31f95110e6ee8e2d02c63a32151d5211f2a0a8a21ec15d18a200647c24359887a1124a9a913308850b061ac86e1058110f6282843d28ad110e2218e9a887b14340178019087a47fa224c50523fe15bc6d5856c888f1854936444380320074a928158887b1bb43058a4088773a54918856a885b17c431785710ce110962f88e950cda190a0dac1b5247e09f2202d13b04850f567728599086610b476542938cae1a9c790422da4824ffc4c04225844a15d438c8e43045a30c48eb8e4712ee278c55886811e1908b6618867d1c8615d411690711106214419e422d8cfa089445d89e30bc219f438c8e430aea0d4c558888726860864064830711322d0a112c2252962032c2ba858117ce16cc45782b6844b089446e857d1b5a4d6cac6869f04590896112958d11ba1bdc2be871d16f6222444088611eb60a4c116c64b15fd089620280cb0aea1c641ea9169084a479407a8225045a26ac2bf442587aa4ddc06587350bc2524a1eac405019616bc2ba83d501721a6c6a585810a924f5c4df8bee880b087c06585af0aea29b446e857d16f60f4c349899309e6192c3d7440388061b1c390888310a2563453680cb0e322bf4aba91e50c4203d43288143044e166c6ae44039dd6100c1a9945d0d02471a201d47915690ffe8938b7e87fb43c4858827c87df562c7fb41a1824a068401a43e7a0ce4ba418243df8ec63d321e8c50510310f3e4488c93086639da1e2ca1d060d0f0e19d86550b1a092a1deca9514fd0b3e194854b0aaa0b3a1d3cc39000a095c664430986020c2486180c680a3014497491fe873b1d04a19439ba5762bb21ccc70d21861d7c234946083330d3c34287cd03324e3a1c6c1891e921a341a290bb0ce50cae34188510b6e0f04195438584460aa21c1c22b10010d8e2c2806886931ba4282895b0e650cf67be81c582820712196c85106572b5c83e860886530cec073432586020bc62f685e912010bbe2828f9d161d01be381806e800f108c00342ed910e4562031c01900c50b96283847484cf076413342d98b7e14e2160c5b70a310afe06e8d6e857316fc63742b19972290a150c5b12311000e3588002836f009c0db429d8136159a14cc3d907a1039637880e485271bfc29e407d8aea01f2143c09b118109fe16984a484f74d3c67741fd8a1607f2132c6931409097602e86d6848b162c80840e186a2038211bc3310666082c0c9894c84671a7424542038cfa29e20fac86929c9079ead0874f147a477c1b186ab0949011e87c8047225d0776a608b1283ab123c15041cf9e863d4468141cd85ae381a0e4d1bd23bd0436416883d0219070e33f92ac837f08640bc41b19fae48ac44b41ad85de29ea020c04103f103160a080c4833f1a6c7ba8b650551064e5d28329065a4d2c8404191910e54d4868418386761c3c184915482eb4b6ca2b4173989227a20b8d08d17e1047e08f8a7282db12040cf416b916648ac9cd4165aa42406c151414d8c9e217a0a4c73d060104be34f88971fea4bd2094c16f195d04861ef83d30cad04260848906823f176c58a411b84323222089cba71016477a087c239000904362808ad282031be46b0862281fb466c2b440fb9e9235ba07cc46f198103c630f824511be109c7a287451e8d031e202942c80d3031c034833b06020864078406180c23352034caf301f2) (q (ReplayFast.packedGroup 6 0x4ec7a4821482db045c13b85fd0e32221c10f81d702d9077e1698f0483b7235497641d79502050499f82e1060e0d0441883cd07c212bc6d4419995062c6c1aa894882db1a1408b8141060e0864a0c82770c9a0e4c54186fc82cf24b49174117822e055e15d8277023b17f4700831b1c2248ca08bc117069e2bdc08b834f1456047408b8721110621441a78fd70c962d6208ec0cb0d0a1c6408e91452a1504763908117069e2c8444180cb0d0a4b8403441178dee032c3428dfa8223170434695cb096a02d423c40f78d0a03dc10d835315f622ea07bc18f05920d4c34282770bfa207c07b81110026386419c949b2686032c2d782c928321b6c38e888310a218241dc903114d22bfa07bc2c906a61a1440f8e0101ed04461a98685103e03de8388883111a1fdc57e959b03324212060c16d0432030434180f702220d4c6be411181ee05b410c80c112da26a41a782df20e20a3444140f781822614341816d043216ec3c7881e81832af43438481014f512c2f14065822a439c770838703f101363a981f103e500fe1b2916a800f001c0b581f8800f00841a0800702d600840ab4007800e077c0b580fd0042308c032804d17023c6401f82c90d06268a026c0fd28c602746a1816b004209dc02684cd09f604440ff86950d6e0e141d684fe809b14ec0268e6c80cb077c6a1800702d603f4010853b04ee39ac0538e6d090a00fc026c04d1cd210a46fc8e6f1162399a026ce6d01ee023c0608e670cba46a421787711cde01342ac855119424f546f48e711cbe3994032918281830e94a3040a79cd6077c6a1800702d603f401080a71cd244f408b93d502221a541548e651916016448a8e67090e14fc164913b16da2cd429584332a05029e73581df1a86001c0b580fd0042274c1f9913b0a5e399c35b8487007f2e041648b6c800f14ec01080fd02d6059c1a081f902ae365c0ef8d43018239a408e8e6b03ae0e7c01f82770a22001c73381db1cda03dc24280a70eea41547c691670741076e1a081f91226113c10440079a86121c0038e6d1226318c1b6818d1cca23bc29f82c913a1075e1a08151805a009c0179118823b00840b5816702ae07e41a081df018239a46a180fd0a76144408e802f2a6a1d5c73380071cd9047601080fd02d6059c0ab81f90682077c0608e691a8614ec288811d1cce001c7369005122623da08ed313291a03a447b40c182d607e407e80210a7609dc2ac85510ae2030489e81111aed03067358de91ce207446cb811d00ca350c01f80c11cda03dc6b984850556029c3ba878d02a20d6c4038d1882cf077c0b580fd004214148ff953502ce075c0c6821703ca076a10bc0fd23fe54d40b585050042077c0b381d702b10796405834683af03a4489931303b646ac0ab81d7068203064778d971cda39c46a18e35018239aa0edc56b042e15b20b3c16b004209140f281db0682055c6cb8e6f02ce37a2122c0fd0a0a175c26d82451136195a122c02101fa47fca9a917a83bf05ac01081df0a824f541228345052a0c02122c021068108260ac8d7683bf008479a416b828203f4009816a836f2f9462e416b804216fc81492ca82af29dc16492c2827304e4448842f079d054e49f8a1704a609546538b1f041104e621a8c8c82131a5417a8b9b244903f6443864b0272088c07e83c909fe4e8439f87410606141410c810915020f641dc91610042054c63a870d06820bd4369869d262e1acc57281f704c60e541aa81571ebe1b0453283f114c5055e7af8c151282055c65894411839055e610816b1631054e1378139044603f41e484ff27421d04181850507b600cc2c58a8122c2008423a81530682055c0db80d515c906de37393bb235656c20abca810915054e9d087410792458423a858b087e4ea49308153246241a433a4139860e221c54080fd07b60f248b084ff02721a3c5f141399502162c8b080210a0a0c0409c854101aa1ed40ab83410e1a4eea0abc021081e4c5c084935082730c0401092db01fa162c282843f28ae1c3467883408213113407ec58b22c20084282903126be1d0439f80fd0272281c0ab81090682312c2048819076e06dc22f91371c0e40120dbd11d29f222b20abd0310e8204e4503935f01fa1cfc2c582ff26d2312c879888f0812045422f413985ea00849af90310e7e03f40848341051e43c411186cf22c24d7c47e928b20621d042c5845f0ae2102420586bd187644645d38213124d042617f92c881fb1954010884705ea40c43a08acf11fa45849af873f004209142c582a91c2a44dc22f8409021203f427f4109855204242a040fd80621a3c2fc826d08e902269ea92e280af221c10680328043115402b82ef0112008438a85051f3a162c68990f702aa221c86840218b161c54282935f00b23e740108c75081203f40fe8fb72a5a447422f40218b16141487b88c7249205540ab802082531d4c487408985de022414c865681131154114845d093202245cb82ff08a90226976871508aa141492480892572126422e8155066e1a6c2de8b97070204e424780270bba0bbc14c80570a6e349c24a81df03f20554013869b0902186c10c8715058e514c244922f0962416405891bd082a1ab40db84a1094604a47458e5d1d0639f415e8816894732646488c8f190e1eac40b412982521732250ce4d1caa394c72d8eb9102d) (ReplayFast.packedGroup 6 0x1fd484241b583da00020b4c7d10fe642120b1c163043220044ac416392b21c3c0008351011e024c19d864f0c92253c0b186850bbe53c43014163811e024c46b82df050a1f3c3e887bf0fe6096c84b8374821f25640e28091012a000448289430b6a058c034810f0f4a1e843f18fe7241616a42d591871272171436e86e30e1a1634010856d11f6051c18c410f8002250c2da81c5120a0d44048808f021d058e4a181c5120a0d440488095011e14040f6883a8003000445e414d812202548e9920b116a008445b410f83da0672000c959038a023c04980010e1e3fac19d8801027a08dc1b5810f069600446aa410f8e1e0cec4008feb027a08dc0488095068606d471f4001829a087c046810f031205a4181830702c61c9c00041638b7e20bc1e18f7d26b210e41e48f49001f0d149ab880b03bd00060b48307021e053410f8001001e3c0c1c99356801f0c1c1818189127a0234007816303562e347a481bd068a45dc9ea80be837b341c34587e082c7025404781631a55003e183808d038e307c0de800f19861d04a0441c783124c0c7b78b8d1a0e1b441c6880b198500060b48307021e06240a6821f011a023c0008b8d1e9240b40e3930300661b440e6850e838f025404983931b6505a60878189030e24140a6821f011a02540478093027a00440e3902d03b6355c139863d02d1076e09e8189205a3d240a0930320261b447c881cd84e6202c1c6887e838f1c340b4c8e911f6234c49c89430b8e4d32087c93d1012053410f808d012202540478347108a0d2c91093d504e6071c09b813d202641d40b4810f1c7634cc23c80be821f1c2c4a780911bc61ca40874169812202549818de118fe05a471d41c7a1c200343a0873f171a4c3a0dac70f011a02440478feb026e0cec4008d3726063dbc683416382c635220a6d4fd039a071c0a681b5001a076c23d8cc31c0e1c3c92a41db9fd6202a0dac14d039a071c8ef846b08fa11ec1d980d9263250fc9d28b2906060c1c88e8729036907360a6808f038e02540498d571a7a0d0c1378d6d039a4c640de8d490b5e024404a8093120a24844a1895506e219fc36a41cd829a023c04a8d3d0126355c1a18d6d030e0234ad090a9034a356c6a483731209071e0a681c703b634f20e3c14d038e0734235847d076650fc405834703b706a4ad041cd89b245020e3c08f012611ec236826f05fe35520a6c1c701721d3c487814d1242073433f868323ea257a0e6c94b0196024404a808f128601a48e983c11039071e0d595a0838b028c4ac410f91f6043c469403985fe0ce445181f909021c642e88a831b4207142cd859720ce10841e98457088a144464b8e7b1d123a0401c87fb0c81071674695992111009e013802f189612ba0ccc4531662276207fc94f110e066460a833b10023fac387813100b2193c3a78655065208dc7fe830907ce172c80b8575000a0b3c19a8b970a9e53fc2ac8fcd142644bc81685dd076a53f4ad08277036606bc0d48e9d038a242435b8c3518721aec07f8f17185a07340e0c1c1038e39020e6cc39055e019c185909120861dcc12b83a7237233320e2c65517122dc46da8b68833306640e281e501ea076c1aa81cc83b706640f280f5038a3d7c34e821f0726167a0e6c39306890716838819903b6071452e82df157d071644687f7071e06644c481db24860dea0ccc6f7038a0734064821903e61c744418851275e22047ad8977033207fc5d08bf50f8e05e20ffc1f3038a073406482290446086444380211aea17740bc889f175107ce0e289770e32306c4fe819903e62fca0e6c1c512ee1bdc0cc81cd17e627f40f9c02117b64e1c60041cda0e222343fb88811eb61bdc34d81c503b6221c0f9826f0f8e477c9f3945306aa30bc7af83070d3a086433a8f6708e21cdc0768375016207320f9c977038a066437b81f314062fd40108be1270e301a0f9c1c520e2220c42881db0cfa4ebc10c8307026207fc01081f313b6489c4f741ff92ee06640e281db03e6279a0e2c1c503e3170454441c592ee3034838888310a225dc0cc81c500422ebc1958068837f1bdc3e381bf034d07165d08683206e2f140e2839a83cb2afc08b8c0c833341c40f2819917f6034c0658204833341c40cc89fd233230020ccc53b20e222047ad81db0e3207c48ef83bb064206620f8c1f10cfa27dc0f9c35115fe22ea0f8cc072332280a0f2d07103fe08240ed907103e6086429d888310a2079411281f0841330045da820483ff41c40f98229044614ec38c888703fe05047a985bf0a662a3c15c859a83ff49fc1028bcd175215e460041f3860e0324098814124fe08143b28bcc83e3483c9d7860917760ee41e08d7f17c20e6c50141e58a7641c44408f5b0dee1c643e391df06aa2c6c7af85c70d3a4504064821902f22ea20edc38f16b1075e137868f23be47d485d867482db0b2430380cb00e21e0416482bb022e1bdc38e888303ae05b403441d7947a2a620b6c68307820cb20abc2c90f020aec51e411782ae03de08b80f70bfa05b4838888303ae076c4f181e5030a2bf47ec958c83cb258c7ec89ae83b709dc06081db139231dc4c982731a0e031418341db84ee030438c859b1392221c2de8c7704e64dfc06283e11ed1075e0b682c920e2220c42886f7022e1a1413b92ed03b617741dc8f67043203241d188870286))) (q (ReplayFast.packedGroup 6 0x25c4a39812d024a062437683070c1e436a047c05f074a3a8400d808501b2135426780df0dda023c20d80db25da0cec1f6825d004a0f1206fc02d0036221c2fa90cd041e200432b408f803619148aa91330a461a4c10f8cfa810b006c1d28419082e5204282872e80bf0e94750808501b2106420b805f0446236a02fc0210056017c4258c2a810b0e94750808501d20dac9f3818b04d600aa042c3a5011e221c75080850696037c183920705c6017486887a9025a00842cd8a4081bf0d2c1d2888700b6049434a8033044602ae00882a6811f221c19d8feb07060924625887c810b221c13480ed074a3a84443826b0056017c376808509fe404c305887c810b00641d28307240e341c0898d130f520fac20a85bd0965017e4438163024e481c615402b910e00cc868805b060d007602f802f0762007401580311aea0ebc2e7841d01d2056c06c808b23361c3c00986570fb6166c2bf81fb12f9017e02f808501b210643b08416810b017c0d38085110e0cec75091bd0b3610542a68d7b0cae1834a50830709fe167202fc08506d6069c042831f1d42037c02f929b0ad9017e06f80ab0a1a069c042831f110e0c1c247923d00be1a54344827d043e023a02fc1a700be0cec32b8415010a004c0558307091e374c18f81c50e7e1b3413e808f1e0607ec84f94af295610b41a182a5043d0716183831f110e0ff436940ab834e0bfc37587db010a0da40d382ff25d21434282805f1ba60c7400988870676195c20a91bd01560bf4408901303f204e40daca7701ef4b0c07b83bc815702ac510821e8157051450e80ab215246b206fc1a700be021418f8013110e0d5419d8ea11f36105c20d8c7301b23ea467181fb0afe04e406f82ff1f22478c2928b0f14ee116446d840281bf07ec13e40859d42021420b841b01d218dc31490e8810b3a8406f85590a9a0cdc0da841901d6021206fc05f034e0cec00981c7038a037c20a86571a9a009472481391ede03d453b41c7811603640e2c1150831017e89f919100be04520dac5591af618ecabf41159f52158431b957e80bf017c26788872379034643785e90461017e89f805f0a1a00ea02fc1b501a2464489f81a700be00cc2e791010a9a045446d90df037f204410f411585fe088c08a405f834e017c114913f05fe03548c8833b1d4204546bd854d0be24a5422d859c822b44fc8ff80d501ae03448c886c5227648bc216821f0b85017e08a810b01aa035c0689631232244fc0d3833b00260bec02f821d0c8a48bc064859d14ee532c3b48e78836b18dc8c841a79d42069c06dc0db0cae106c20c80df0649036e750874f0c923ff406d841a834f3ea431486372a56557ca0b81e30ac2056a0cec689092611c485886d282f33d0c151416983da2d320b1c1351ea50536111824704da4cb2090c061243a47ca040c33f0c920202089c2971c2102be2e0801b003219ac94280af030e07ea087c34f00f502561a9807a8127225c42e886110ca22a4a4f40918c963052047c37f03f102361a080048003000444181b4800306d40b1816906de000438c810f011a023c423830723c6032406282732845023e04687cd02d2023c049821911d20d3c14282df11a502360b1826f021e05a41b780010e3202348ef91f5026a56dc0488847034e0c0496d83211eae40b2048c10f04460534181816323be0d54000897711023d6c41e816906de1c640898121000e0244000897702d20dbc38c800702c6023409a82231ea61bb42f8894f0df2177410c8179200224742e3891a812300044bb8091012a24ec90589468243058c04681351ea61bb42f880010e3204843d641138642044a0a6c163028230ba080c69d0201044e0b4836f26820002087c001021e053408989771261044e0008719029a044c48c80a500e10536089810f107a024404a91d3029a06740b1816900020234111822923be09bc1aa91f509be00cc0c488b90b0e0b420cec095012220f48e9891c829b058c13781a707960c1a087c83d012202540a6810f043206748e988e3012a024441e91d304321f340b4808f01260d3c14282df119d06763e68169011e024c470834f050a0b7c465414d8f9a05a4047814d033a238496c88ca833b053441e87cd02d2024404a808f23a6067496c88ce833b0254048883d23a6238a0a6c83d0122025449891d3128d044e00081690dde044c0ce85b7037e053407a88eb069e56d20a6c095012220f48e987cd0432053447141bf812a024441e819d23a600044bb8946833b1f34000893101ea08640a6897711c105360b4808f01260d3cad64113890222047ad881b0f9a05a404780930d0606740a688f525ea1a7408988e1069e0a2c10d88ca8227058c0b4836f0d1e09bc089414d9036067441e80010d0622047ad888502c605a4377892b270a0d3c1a888e1037e05320dec3b90735058e0de800102c625520dec955000245340de894f0c8a252a0dec095012619920dad071000105a64828c5702d1067604a808f0d0648320b4c001033a38040b4419d8ea606749198bb706360ce470c8e1107de341c14b85472365067600081698576252a0b1d07123b2476a087c0f500030714482810f11d200040f6816900020d44048808f02c606742da88ce82c71e9c3fa816902c6230c551800082d300041a88091011e024c16f81b502d20a2439a819d0f4e) (q (ReplayFast.packedGroup 6 0x3d4c10c801d0012007c1aa89dd060604c40148645170100a65bb802907fe2e3c380876680532ddc37d8225281e2dcc38f8b7c803f1c4c19980190416064a00ec0190e2a00741808303027a08dc1058887202e18ac437401d8e2a00640048303003a4cec01083010cae08a43159288803b0c0c00c8887003a0c0402c820b01a2405a00ec8870606006490081550602016491e90f880330c0c00c801d0e2a221c5cb80092ba255bc10e8143219a195a00cc01d0e2a0cc44438335172e00640048301060601b491e8293043d0076181801d001229a4473401d802e2ddc00480131b92166c0fc8c431cdd0066004830326760c0402c865704461c4ca0b83310246221c0f180331c0a4f847fc4009802e1c3c00c830326760c04098805917020864111801d066a048c443803321a24c0c00f80211aea4f8403481450bba3d248d78b8b01fe00249168575109e36d47ad8863293e2daa00fc70f06062ccc00ec0190602088c3248ba48033193c443870f06020c0c25791f100b2284c87c86eb0e1e1d3c3248733033245ca00bc01d0676004c00b8019003e00a424782ff0486011c0fc805f00b6012c53b8e370e42032c4408f5b00c201a4031920719ea44ec3228491007247cc68b84030e8d018e0098a770e42220c41692c3077e546a030c0470026007419d801f03f2005c01482ff00be016c53b8019091e090c03180610cae03dc9f086cf044608a469d803280c3007c00c80630052221c91e405f8afe47fca65404b803e006400b801d0052123c1218cf50026318c3678047256e07e417f805b2b5e012c322929107aa46dc61f8ced1a02065c62c404b803e005c00c801d0052123c19d8013008e07e402d8a770e42220c42882430d8a1b3c95b8219258603dc9d78229054a55f468b4047803e007419d80171efa532c00980190052123c12180610e9a33d44be952d063e03c2014c01f003a0cec00b80190052532c0238dc1060e090c025805f00c31704202405f8d9e009489d86c5061a44dc43d8ce505524052025c01f002e006400e80471b820cec183824305f6012c07a865719ea1b3c89d86c5254e44dc0ca8310808f007419d80292996007c00b8019002607e402d8a770046032434d8073008e090a02dc01700320c5c73c8e7f2c62108c743404b803e005c00c804b12f2090a025c019002e007419d801f0052532cb188047004a174400c8017003a0cec00f8029299658c40238307026e0bec32b871319ea1b3c02586eb0c860c74078404b8e261bb42e7862b050d011e00981f9062e29dc011824d019100a600f801d0676005c00c801323c60c1c0fc92e9048600a42bf831714ee4e9c06440298e2a14142b7952d0ad1007e00e833b002e0064009859b0b3a0b8401092ed03f2007c18392e90a56008c89d830e804729dc07a81b4803f004c2cd859d05c207e424782ff0f8a007c011830e803f244c00f40238c1a06d200fc2e10c1a195c86d83e31f91007600b80190026459c48483f50606007435b905d263207e485582670d2605040d7804a803b0c041818059002e00648b383f51212007461a8097003e030c0a0859505e200a200fc30122ce005c00c890907ea0c0c00e8c35003e4cec05c8022803f016489b810b280602fc0a0829f12b900760008303003e050404f801d01e60c0402c80170032459c1fa8909186616542ce87150c9e00a413b95a10c9206a436786bb25220b3c07f8c391e2e30b40e08061056601fc82d40298e2a011a00fc09f003a005c00c916707ea15d44848301002656bc011933b077a502c61c828105be0a0c32789bb0b36517400f82f080470c0c00b801922ce0fd4484913b0a564abc2ca859d25e21924173401d83d20c0418180170032459c1fa8909003a037402c801318c6008c2cd8a770b3a0bc401080f680471c3c2348649199d007618180170032459c484801d0352005c00c91672276242200ec1b90b82318a00bc0230c8a008c389801d0032005c014830500b6048c02f875e8053006401180170e26430c0428077005102163499461060d01de00c8023002e01dc365808480ef006400e8023002e478c191833b010a249400986cd060e42bc03b81532b5d0216183852f0e8500a670d8306802f026419d82ff00ba1c4c8618447153e021400b85bd0d724a9c11880291ed1026602e87132186111c3188027254e005c01940298042166a011c019002600a401186150c9e009407a8a7700ed023e7b18306810b017406340298dca008e32b833b0e9e060c80680e6803b00640098925003a0cec01180290cae03d4305802503f229dc03b8bc30e2209f203bc01303f224948578a23227614bc24f8fce805300a4011807723c61c4c322875e80ef01dc322887c80ef016c09d805f8a4e1f02014c3070047007419d80230e260be2011c01d06760be402e861522aa185400c802300ba43e411888310bea16f43e186428047007430a801705fe088c0c88163067600842cd9142802f01740148017046216f434d8098803b0074a0b88870602091c3898023088e4994013401d803a0ccc387805e803b007402fc2f9060100763878335202e200200cc01d00be00642fc808504e6157200cc05f110e0e94750802b003254e404788952a32471403b80032269023ea9c8019074a17c42f58cbf0f5255f496d405f874a3a8402f808f0056) (ReplayFast.packedGroup 6 0x19644bb8227293e3214a6780fe81e719643c086f70e3a220c42893af043219f44408f5b10ca20b407980c923c60bec1838131026e221ca4f80ff0b9e13f40348587284a1452079c6590dee1c74441885110ca03cc101821e81e7196403b80f30dee1c7444188811eb62194a4f8d8281e719643c086f70e3a220c42893af0432380403b818f019203cc2d788bb06a22d32079c69309e6197c34f80ef8c9603fa073c67f0cfa1cd439b87ef0fe21e8c4429071177228044c981ed033604cc5ef40e18672000c3a991e904a209fc1aa83671ebe46fc7cf40df84c202a406482610452221c341867b045a477c137835519e63d7c2e2869d0cea41e4070857127250346064821914da0344373871301be22ec07780e701e303044d040efa0e222047ad888310ca214407f922d293e303a073d1df04de06041b5802f27d5037e116863f04c10346068800301be1cdc11683bb0c96252437b835501c21a0c961907f16ad03866798eeb056e0b4459640df8006221c53680d101920864838888310a222ec06f8b2901c24ebc3018a850bba088c0b186ec81c307e42e8907111023d6c8f292c3181e3a143a3864b1831037e00180c9043241c444188510776192c4a480ff06aa48b406ed1e519e5036e51884d30d0a2a5a068c7190192001c2828715225e3d8c02c935f0005031e016827327c63c92061c30b04261c641a083ba80e727d49c38bf880232984055869506960d14adb888723d2004c3a982f500e60d848df82a50c964d440d5801128062e6c0848e15262e4da46de81b70c7e09f4334845106960a940d58e151736170c55080fd1d3211245d9848319ee375c0b78e8480231a548f4834b05ea0a940d58887068a0d84adb8013237e4d44325842100e648cc1b780ab045609dc24082f3094e00440c68f5727660bb41ae802f18ea12dc7da84dd147e1c5c0db85cd0a76040c2738825104e41543ee82e9055a0abc7588d091d5d02ae34a834b2b6e02ac18340bf878249ba059c39912b502b6264841e813321c408b945e80db02640368b8281371bc4342883280db000c57080b30d3e01b40568a390c9e2e0404d8c53025e0bd459040b3970a01b405680130006079a056c06d0c9e28e40568b810166043c54640b380262c82056c5af01364864036409b80da1d0432794f50d122e0404c8023147202cc056809b15b62dac0d88b68815b28e403680230132193c5c086f1002619ec05980ad164a219c57140ad816628e403680230c9e2e0400980ad021e2b32059ca3900da008c04c86950d1219ec5338a9101262a4a04dca3901361a543a0806d29ea193c2db85bb016602fc11c80ad000a2a2c1d5895a815b28e4036864f17021a240098e29015a2c9a05fc09900da2dc441789bc816701b40118add105e263a056ca3900da008c04c864f1702004c56681b11649026e03680130046202204cc64900d9025e05680b323be46f48fa8e1303123d2203bc0130006084a036c003170e269403b8b87000601b2046c347068a271c0c3816680ef000c0098077159a28e43228c81164a021611c808c80ef2e1c51c8977000641c444687f70e96550c546407386be0592036c16d1701019e04d809d22ed018e2da886c80c3032c5fc810d00d1017e16f83df03a5016e327806f1625012e2b98594808f124c369403985ee5612015c6510006193c62b894480530b349f895ea80471954001401f8c96000a00ec6510005006624789250c3100260a68162800300043c240038032004c001801d00120cec00b801f044a166c10f8c4303f2100c2e88e8c803f002419d80190026000c00e8225002e166c00f81f116f6174462181f91d19007e004833b0032166c00e89770cae005c5c081d516c6004c0018225003e193431a8b7b0ba204ac79c401f83f225f4064401d80120cec00b8b868033002419d8017170e005c00c8009067619145c0801d0bc219f49f088870e2a000c51c8013003e008ca6593f70052086417d88db040e158c7024029802628e45c0867d0bc2008c0ea872127ee220c445821910ca1e5418380c902621d7c2ce8c4303f20f2c64a817704c609546b386630d9e395c97f904880474d0c10d8a751516087c070897a803f221c38a850500421df410e9481252a0c1c4b884af0319007600b800317090066004833b0cae005c44380190c1a240200cc65701ea2e1a001c0090676007c0018657003a033c00c40038002007c38a80090676221c00b801327c217c41f1838b126a191467186a7122e4bac1398271006600ac5c6859d2996326c0118481000600a43218561022a0dac8de8b5b245e03bc39f85c1033a06d47438e571be63a3c746806703a20af487d4029803e0f8c004833b19c61674191863718d1008e38a843b0646109200fc0090676221c00b801316ee2d8c01187130be20e2c49a89dd19c6007c3768211204a0d1c09680330a1e050c77e8dc90b36370c5bd8a3b03f2110a011c00916c6005c5bb833b00262d9c32b8e2501fe00946e4859b03f2310c72b8e7f1be618742a28e8f1d1a1aa4507401f8be223ca00ec22f044e1834aca8d7480331c5400b80090676004c32b802501ea038c1f285eb0b3a532c01181f91d5227043aa8b7480130c04a4380190012405c94f8344801300641058887003a1c4c31586ed1ea6550400b80190416221c389862b0dda)))) (q (q (ReplayFast.packedGroup 6 0x4b2c061407f818641c444687f70dee266456a8351143e084c83f908526d629ba017cb0d00da1624390888d0fee00bc03f8357132e296a03fc01300da162438c8341145a459c03f859d19a100be00980c3147a084a011c02f00462d32017c10b0025008e08180cf0c9e0434011836f14ae2c14600802f01da04bc601402f819e008c6008a57021a2c143a7823906de00bc55b94e900de074c20087f10fee487c3f18fef0b5e3f4c06d86d90e75008e06780230136033c017811306de28f4584874f29fa56844878ae915e203940874113805e026c06786f1021a286c535834f0d0a086c7e885af29ea2b9c32a882e821f1924583410d8046033a085c655019d03961e085af0d3e03945958c210432098c1ce834a821309bc347834526ae202c1698ba68137295404d802f0212033c097874f021604344878bce821b033c084809b04720c2c30d8695005e05e42fe865500da568431981d5077e01fc656410b81360c2c017836f147904265fd81038c92033a04dc09b0b5e033c3a78fc1005d026e1ab8ab501362952080c6f11f11033e067810081db28f401740cf97fe05b407680cf17fe25dc081867d17f1040e5ff907111023d6c4418865019e527c00f80fe81db03b4067c0cf17fe040408b8ab4820300bc42f8bf8819f00bc06785bf00062a3c15c40cf819e07c401740cf82022ffc01780cf180604248a49140819f000c3258bff0202040c83888811eb6220c42880cf01fe2eac3ec8bce82072ffc081869d1ebe0d5408491df082504268ef8c02820700bc08191411805040e01791410825037e18d80df1c0104064bb8bfe81ef0bd44a9826f1c0e06ac1a540ed805e196410f40df86720e3c1af8713046d0316001824a816708ac19382210d320c0400b864705ba09aca568b6702f102169e681f11479005e0368013002e211a040c4ed162101e61df806c80a31a24a8c8d7504da0e1424e879c805f014432a802e80a302145ff402f810a01b40018013005e27cc52c8b550e7a01fc0f6916700f2322a017c02f0026000c03680c500a202044f68b05169e2f2c0f6807f0b0a04cc0be880f154502060178051002601b403f8081134e1ec403483bf0b0a04cc0b48796810301b4017805100fe000c0408995272a2bc40f683bf0b0a23fa040c08103da27aa040c35700da00bc028807f01021fb41bb85c50fde1fc44168793101a02cc4ea83bf0b0a10dc0bd83f3028e053c4f080cb0e1a0fdc28940b3805e01b41b1802f019601b4017805100fe02041ab83770fe21e4c0be81330026026c55281d503f238ca028c013000601b4062896b14ae28a45258969143607b41df858502664bdc551402f805e004c001806d018a1d3c32480df0786092c393834900a207e44f58169016647fc09c8f3d07a102ce39380b3011d037e8b3801300da07e44f58169191601fc52a402f910e1a5401787e701be088c01782ff091e03b439f8723161d03b60098003201a4cd4070c1f9048100be06280df01c208a41118f53091e004c0fc802f0a6a0c0c3938a9e805f000c1e1858d223200bc0ae8d7681c308a41118f5301c2450c1e1830281c303845a140df81be0c02070c72b2571037e96d80030786092c393872d0692515c95c83070286435c5cc919b263d031601580850c9e2aec52c865100da000c0098b0b16aa074c16f87f10f7e19143ac807f04bd024695f80e0810b1bdc44380850bfa0b248388003141622047ad8091018a1a3c8ef826f185e1f1c1aa836b06d20c1c7af8219147e1a747b3867503f2037c85c847101da0bdc59e40c5810a0b24838888310a2000c06280f70e6a48b407740f7810a41c44418081273a2ad2062c091010a17f463b8273059241c4441882d1416020410c949701920c1c09880c501ee22ec0c285ff0a362a9207bc969043625fa048c085059241c44408f5b1106219404880ff17fa03ce33e949e8123021400f82c8810b02440018013101202140618b04810b004c001864514aa2c0c07a821912ee0204079808505be2ad2042c719010a2d42079d071111a1fdc84384631ae102463288bf8810f09bc3e3810109150206043808102060d4c1a88091180a2d3c55b80f323be09bc1aa82331ebd03ce048808714ae1cdc601810306a22d3c5058b0501263454600409181e60204081835116aa0d4c55d809104de0042048c0f30102302c081835116aa282c5858a590e6e004c049809081e7040c1a88087059203cc18083bb168203dc5a940f3859241c44408f5b02060d441a98737067229f406780f316a5040e040808713da27cc16481031416269a081c34f130602044f9808713da41c44408f5b0e6e033c07989f0819f1bdc13787c720de02aa040c6490102028c4f7835116a1020605180cf010e1ce439b8081134e27b408789830046265404981e713e1020605180cf0e6e0d44040802315a2024c0f38b52819f28a41a8896a810f033c0438983069e315c4d340cf810e0d4c1a88c5714f9020638c86490102040a043c08712ee08ac99d80cf13e2302c1a8833f16a5021e084808706a2193c62b8b54810f042432789f281030d4c1a88abb141a29f40438081047229aa084c6590e6e01dc37b89770e3a220c44088651eb6527c323810395720d4c4f740f7a0e2220c4288219275e03dc4f6835114162d3a07bc73720e222047ad888310ca) (q (ReplayFast.packedGroup 6 0x8c8ef804923e901460078307026241c4441882d10a21c64011805105820292028d071110620b438c8d1f0b1e0292022c5bd269e0112023c69b110e0e2c13781c900ee137c65f84710d5213bc270402988e245d2007c00f20e2220c42893af043247dc1dc800b10ca000427980ab04c619848ea869d08c232a4132400f80e200040f8800f00e2002c004802313f21c646a280a4801f0144007800b09e6000400487190b2e011c0618028808f002c00084f325de30bc18340298c9601f4279869b011a0a541a684ad0052011a046cc7b147e117a03ec69b21e20a3c659893518f5014600584f3001e402400092ef00e20144238808d0012259c05d864b05ce1c5404c822905fe01f40198155144e370c13c4099860e067c3e4866f29ad023617b81c880a30004005807109e6003c80492ef0d3612ac25680b700a2416414880aa80a31cfc325871509e61a6c02886d30dd617e47a4951f02aa31f413c400f80160004038800f110e0f1c1eb8009010a07840a28c6c801f002c0048e4300e20ee48388883105a008c3c4871901190006000811d0575000608b800101961cd48388885001e1bbc01180f101c9000638c800102161a0c0b681171532261401186f7270e023607880a48003042c341867b020619640b69071111a1fdc441883d105a17f408b8719001e221c0118a9914fe23942e0808d06aa0dac1b4837706ea33cc7af922f03d607bc2e482b300022124352861b0cae00244cf8099014a01242c78131295502364439071110620b438c8347068a02340c48187125a09cc04c80a5245e537c088410b801e22ea081d0711106045c00786ef02064fa45604103843e032c0789071110621440649053270103d63dc8d2f07d103c6004800a81df192c00540e5a70a2a62024c17f03120d0c5a391d2801f41c4441882d10a203c439c8737001e1d442c38049060e086430186e10a2a04cc0724049910620b4098858f0045003e0248307001e1cdc10c800b283203ba024c137110e04f4078800f00920bfc07a8033026241c4441882d0e32008c081810b0b1e01a2085cb4b1071040e6ba85f7043d03d6175831d037d012609e800f0e6e17f418082190462083c1058e112832012407f83550e26520453494170ac23d82007c5fd0e321e041a083010606562c8f880590462083c00740f18e6e17f4005800902da045c838888310a203c48f18a81267e05042df833d04324ed487594fb0a3e03d41188c71250a2e340278187263241744888777153103d60119071110620f439c801b1c2243e410794d511e205fc1aa85ab043e1184aa5867881db1a0c24640e783b242c45d640e5822e261206dd2a50d360a9466080030012341416b834b02fe0d141aa8c1701b62d7c5008bdf06a216e41ba80e71ee1036e952869b054a0d1416b82a704320d542f093af10b2036c3fb89b109120de206dc67d254a1a6c1528cc1000600246828345058a221cadb90b9069605fc153814b109e3d6c7f3886301e6305438980db04f612c4868846103c2008c3d98be90b55036e42a85af10f20d445ae40cf8026000c1a040c388e626b426f40bb8446437a05ac5271c3502b600983030342211204fc24308be01b2040c6f700ff4e1c011400b8006002a00ac0030013195403f814107a6033427a85bd269e002429b84d10dd6142404f8045002a02e410f80810da23c943e98b37217500569a78c1f27ae1b441398014813f16f41e984d1019a13d44cf80b52a1a13b49eb81bb030e3b840fd809b84e20bb203fc69322c21744004807f1d3251bc041c34114ee07e4738407f801205b4a38865100ab030c586400989e6015434d897301060f4c8b085bd0012264403f8591016e027c884934f08423c2409d898b013611e43e18e0c813717442de869b269e3c242ba910908c24bbc13b848101761d0c3e18fbf0d9a07e404d8a77192e3a047488e891cc639c426482b30fbe0bfc12c8e4a8137008c83886f7110620f404d80ad281e56347a78bee815b008c4cd8f4f17d5026e2de85d11f7e07e434d87430d9a1f0c10c9373253e026c9618c971d023a4473180ad1cb102ee01185bd0d364d3c78481311d322a0c8f28eeb20e216d444188510f4602ec04d922c81771cdc505940c813741c444188650b7a0864700921b03f21b349b98263253e475468b84c514bd002602a869b12e602dc04185bd07a64d3c8848f09013614c422f80091f79026e09d85210b9d015604d80cf13263e8423f80d900aa02ec8f194888177026c4c98fa1019e11fc06c830700ab015410f80ba819f26dc04dc09b07a61a344b980db0f5a014c067813b12c1036e04d86eb249e033e2de87c28137026c2de83d30d1a4d3c4b98273008a472402a831281370f4c2de868d09564d3c239827309fd01fe1e985bd22c2110456f407d8dd635d203bc68f110e477c13781c91f26135a00cc71f0045002e03f80f5045e01dc34585eb00261c64036809b1902185485286450016006435d86cf1f060d040fc800518721adcad788a304ae048200cc01300da0d0400c8908801718540368e250d6a487420891f300161aec35e91ff05fe4ba493d807d0f21026e04d806d0dee01a42c1871b110620b403685830bce008a04dc7190e7901fe0b6802f8136004c01780c3133207b403f402f80261c64965802e8137004c38c802f15aa) (ReplayFast.packedGroup 6 0x7640088695009a07ec98c810701ce381c005869504320e140c78d3b06aa00449ea822b00060c0c9848249000210844e780230bae11ec01b811527c225bc09340379e363c7c6698d6b08ce119401b803c809b076400894c4807f0764008905c807301b439e8a090a522422008c013002200e4137800a8073315c00082f50ea61a5401f84f30da61a7402682f3023600e2026cc5700021d4c17a803f0d2a192c09384f30da61a7492f885d009a0e5c09383390dfe04b4555404d807e13cc02680e905ea1d4c34a86d300ca315c000869d06fe0c0410c8c8904c60042032d3cd03ee37f2026c64b007e13cc9e682f50ea61a5436986592a7a37f435981f6807f02f49a884f9007e13c409c8dfd2362019201fc0bd0c96049c34a82f526a213c427c803f039e315c00092bf0ea604e46fe804d29d60b546788263043218b209cd2bf166d00fe95f803f23a102f632586590d3a4c5c62b800112a600441318c8904320c1c6788053036602f208dc263023500060008c1081b7000406d4135800205c2041c00101050046000801080b7000402d411f8002047a096c00103b904ae00081728253000453b412780023052091c00114910486000823c823b0004384411780020c3208ac0011d31044e00087e882230004565410f80021bd2086c001047d042e0008ac88207000416d40ff800251f207dc001290503de000947a81eb0004a2840f380022f1a078c001160103be0008bf081db00045ae40e580022bba06ec001174503460008b34819300045d940c3800225d2060c00113a102ee00089fa815300044c640a780022b62052c00115f1026e0008a6081330004557409180022b0a046c001150d021e0008b1281030004539407f800226c203ec001156501de0008a5280d7000450a405d800228ba02bc00113d10146000899c805f0004528400f8002277a005cc1700031c64007885f00a20004005800f005e1c6402b806b110e1a2442384af07260d149ab880b27aa0b4c15f80fb174e17e402e84f3022101ae0178689001e4f34443879b047612bc8f8839317ba11d41a2834b0dd61b9c1b081a5035601ac8df811906ba37d202bc051001e00bc02b93cd0f3608ec1c9834506960df40d4830280af0144000800f0e321fac0008cc080a30004007802f01ee28f2000c02f0d1200bc007800b20e2220c41e805700a201f4000802f001e41c4441883d00fe0144139957d0aa647946798355068e05fc8f1807680ff00bc007800b20e2220c41e805700a209cc44385f700fe12bc994407f8016003c443802f0bee41c4441883d00ae0144139803300fb0e4c17d4051a0e2220c41e802f0016003c1a5834502fe06241aa80231ebe1a74339867500a2258202bc88704de025c8fa802327ce381c0bf818921521aa470990790cea0146375813f08c2474c034400f80a200bc34480570122003c02b8977005e1a240289071110620f4005800123be09bc31f91f501a20eec190831f15421bac0bf827900ed015e0178689001e0324028800b00ae0c6c32891f11c2208c42fc847480af003c028800b0ca2008c8388883105a000402b80c101a203d44e540738ca247c200cce011c321d4ca4d832e801f002c004805120e222343fb800f00021c64039865110e2029455e8019258642145ab407380a20004005800912ee1c6437b807301490156075809a80a301440008055005e01f403f800b01fa00048ef835501b901fe007807f282222047ad802f00fa000404089990472021a040c07d00fe003c37b8023010208e4a0888811eb6021c017408180024e1c57a407f81de0004606407d800241c4441882d001601f400489f500d2008c43883e880fb0984000944b1a8d01de01180cb23ca169c64e8aa880af0004053402f80a2002c03e8077005e015c00080091536512c45d407d80ee00bc02b8001130e002c00488d080ef015c0008077001641c4441888110ca3d6c03e89ff293e255a03ec00100ae00bc03e86f700fe4dba03ec05700ee000458e88ba80ef00bc02b930101022ab200cce1902620062017c02f0002303a017d0711112218402b800f000201dc0178b0d112e01f203bc00113ea002c03b944b045a22ec1a880a916ad01de37b800900464e1c03440618c964c5a02bc21f000241c4441807701a6015c030407d8c96303203bc22d000241c44408f5b11062194607949f01de3032038c2f711f1015e0008575044a3fcc43840518ca2002a007c00b0002194452d4001801e01c4064805100ee14242838001026a015a038c071043201f2038c07120e20144000888310a21a0c0de860880fb478c028407782da01c43418051001e41c444188510396032410c8603245a177492380fe80e301c4028800f000201dc0948b2c80ef0b24007807114162cb2038c07106de084c83888811eb6220c432800f00a217f438c8001000e01dc6798bb101e603443268a8280ef003c02885fd0e3200041b7800720e222047ad888310ca20f44288355068e0d140bf826317624ebc079866104321d14064864d17da008c6ac8c9c80e30dbc00780510bfa1c64000800723be0d54679951700450146000815700a21c64052405180a201c4838888310a20864076800f01022722038d07111062144028821900d203b49d7800f1762014410c8001045201a4838888310a203b441e800f1246))) (q (ReplayFast.packedGroup 6 0xec019804d9fca0132024c04f0c920122027c58d23fe193c38680210a0a03f421f8f6302e901262c6939123fe193c386802106b1011e07487b5242d00ce5678b990065008600e8715004214140238143009244bc70080010042000c54085050e2a011c0a18049023a1bc428280210e2a011c0018a81028604ec02480f70012042c4498f5b10c6221c3e0902d024e527c0054049a25e2002023c71500421414001808f26bd00c642f801b80620bec10c801b01f6011c05980010d0a1bc4076834f1fa2026a01fc09d01e100c6024801b008a087c4438061006208c40ca830723c604c401f40498036011410f8049110e08c43448031805a00c42fc80b68093011c022821f110e0c1c18091e3108e04c409b8b671e9220442a9803f8b2e0ad400d80fb008e02cc0008685004601a42e880ff02063aac46c821b0169006e022821f110e00fc0248127003608c4994801709e62712024c045110e087c51d893519c609cc2399328807f011c06680af05f5006e01f80690046011c0228887043e02cc00086850de2006c01680311e4a09cc3ce86d102fe118402480b9107e0d3c4298fd700b900fe0238fef019a0114443821f007e14148f3804f0d7e02144da8b61005a2a72027d1e71b722a7414e89b2807f01142e0821f009e006c01685f90f8600fa027c009110e166c16c40478712011c15a80450f3e0e440af85970046174407f81351c59011e9e680450f3e02f439e8391110e087c34487530c96093c02382fb060e204405f84970f6a04dc809882b1e92102433884511e5d011e0238887072246fc3a9879b0d1212bc039839305fe0d14983834b014e06ac36986a906ba11dc08c804f0f3902fe10f8047110e0e448df87530f361a2417d83071022125c0d4813720260df41a58f490dbe19b436940bd808a087c3cd83032b1606a41a540b98b623daa05bc03304e611bc4b040b5869e0172059c0450121007e00f8126810b51d44da8f3b053a0e347924061808a1a2410f4045804602c40bf804501920184014800a80c301840008045010a00342f080b3108221a491b81c2816711949ed94d301de05ac03440b1801a0d1a022cd41017217043a7800d008a221c8ef844b151e0c541a38b9f030e48ba050c08101420392053c37d06050276a3b8b44812f07e41a082410a5a35da044c3db117e41aa042c5b30191016e327808100b6029a036c42300d901c6213806c80cf10ac0364065886201b2031c3f900d9018644380b280ab0ea405a404781ae0152022c6950359010e2fb82e4807f019c3e9403d80c642d201bc5b3185100a600691de804f004c094400d805200ac0068011006e0024055800301a656dc1a5818d0682009a01bc029008600ac000800d006e0d54008803f000e02ac0018219007a254415c403d80160324094896f024e1c4c59480230ba2045401e403f808a00a4021802b0002002c00680110d2a211c01f839b069608641dc8023022a05fc93780c8808b00a400680110d2a05ac01f4043805200340088043008a00ac0034045801a00a40228043126a049c34a8047110e0dac1a5938302fe00042ef80611c0e11b417b821906ba19d4230802301f604542d490d3107d0186014800d008a010c0238887012e018406c8cb704324e0c0008935024e0d5434a8ba70d3a08d2023c00d0052010c008880b03ae011c23b4061a80632da023c9350e2e4c0a021c0110d2a010a022c029001a004434a80610087002426f8065008e075c0428043035a4d5a021c0c7013a02dc24d8033008a049402140658d2a0bdc9224061a706000434180c8805300a4065800d06aa004444380ab069608641158229044605fc00080650312008c01980610212002c931896f024e4f84011811501ba02fc0794061801a02ac111888704520d2c0328189006608ac00095b7006e0d5434a8369000646fc51f8071237a101c0588089054a025c03040b18a160ea47a04089801a0d2c03280890352145a044c00d015608ac0008229069601940c4888700060d541818321205a0182032c00d069656dc014803700221a5401f83690006170c1e593b31eae486c18181610d9a4b8c15281051f6e284413e403f99820222014c00d00221a5444380ab2b6e0d2c115803f079606347ab830300520a940588065017a46f41a040bd9016000c886864b1fb50196006869500520a9405895b706960044055822b007e3d5c9d9817f110e008c1aa893515420ac41ae86e70cea118423891bd0cae09e408a81030b5a210c4558b16805356dc1a58011015600fc0c68695053630dc01480da807f0f740f88cc0807b1194742400d801a00ac000400d84de002c0068ff706aa00f400b400d81ce0044032826f06860b2c13180370d2a000c1b6880b0056244c00080bd002e0a5400681b902821cfc01f40bd801603d405e40e780220194137800b068600dc89180f7000600ac00080bd8cfa1bc407680bb010e043c710406584de002c1aa802b007a0002030c00b007b00f43258126807f002c00086d30d3a18e4610864b022d00f64b7869f0dfe08646418263015500de00895f7006e004401f803c809b1b4c26e809e807f076434a803f06da21140d181ac807f34ec0ec869506d2000c0fd931909f2041c0738e07054a0bfc1a194bb0e7e0184369403d802207e201bc01103f200447818d3b007e) (q (ReplayFast.packedGroup 6 0x7f4324921700121cb46e0800d0ad6027ca4a8f76801b00043248013000610646e9919101b203e4369400b8002001439380c5000e193c0fe8649242e0024286872d110e004c001830700160034055826b2436404c2e1400d80020c1c0028727018a001c32781fd0c92485c004850d0e5a3704006921f2276027c20c821f01d6437c13a93e4801b004c0018741119215ac20c91910099002e00080071fde53d40a288c900a648442b5400980aa111c18340059b8209040008013000602b441781f88003000401880050ca200740058007068215fc00640018036003c010802300021bc400580f7023a00441aa80090a06171c9d8883680130054007800b023a0004378802101ee1cec3ea8009000a001c03e812b25b201da008c00f0016047407b80210046005400480010de2001400393d9002201f200ac00b01d900260028007004603fc2e880150012002c0018082802b0014004933f000e0312008c10b01ee00043788833018603dc00081ed020100360058005000e166c00a400b81be00440058219000a004c32880090216001c68a803101ee049c000802301fe00347f3801702fe327403e8077012a015a00bc005002619440008d15024e001c004810b001608640068f5b0cb64f041a3400d909e48b2005c017000a001c68a8717110e004c1838143049e002c408883480170014003803100120c1cab6865102160574093800b004603fc2e8800d0246024c01c4017800a004c328801118bd00360008005000e34c46a7810d023e086c0a7807c800b00941808025001a1d4c00b91ef000a007c0964017801a005c008802706be0062013cc5700190096034800d0672005c04380ef198e165c09a802301fe17440138e2d004a4f3421e40278af62e446354025826602ea00fcd150019005e0068011002d0036006802b003e009404c8031002e02a4161807c804b00ac00f8027005e00c400b80250185009e0158029004e002c065801f00661bcc6828037003a029201bc06f0c8a044a019c86d112622944318fd1293e086c09386450001009e03480cb0056007c37988931fce009c671846100460a8400b80fe804f024409380cb003e00ac379886d0fde00a4013800100f6026a013c85f0ca2026c0139084805300a4015c031023900a6034801f0062005c03f82c3168900961618076803f007c010c0010d0a003c048401f803e00ac00b401f803e002c340802b0121007e32885930aee19440018013101219140938e25003e04b476a401f8ca2018c077401583f204a4737400f80220036011800d001e0054019400d81da01a4006834504c6011407b802b000200a4005867d016205fc01d840d0de201d43a2812921b9003e006834504c602c40bf802b000200a400585e1008a03dc00f802106a203040e1886b10864b7ca69800e803f0034019834504c602c40bf802b000200a4005802500021bc433e804501ee030401e801e804b19f401b402181ee03440e1886b10864b7ca698025004100ce0228033007703b41a880ba801f0084003800e806700ac00086f1016205fc02280f70052002c33e800d068a098c2f091fd006620dc07f80071126218c7ad8069293e049c32580791b5d00ce36e85030a02168401f8025800e01a2010cb4506a2015a00bc0310042005c322864b126a000c00983fa802f009462b8091004200942f58887002e08644808127013603b402f8086802f194400b4025804a02441a980ba804b000409380f7004a030c03d80a8804b0004093809101ee025404d402180420c04067864b0049008600580250c8a0004010811d01ee08649f7402d9f9200b44b8818c804b008408e8007024e009432881270016000c04d80330d020204097808c8067000c08e802500161a7c049805a804b002c07b8d05022221e40fa88928043001c009865104020c1c86f84c0800f0124019804302d6011c012803b00420d040fc8007025216f402090672276322c027806700ca39a47338559012d010e023821900660094000803b0042004c39e933f01ee04749f786570b4a002a020c033024100e60508050804b010c37286450d2200ec01980250086008428291ff0a6e1cf439f805d008201ac0308039091e022cad380e3120d0186832806080d70084019803b008619148ff85050e7a155c481812d000901868738d7680831cf406a93331aee004c020405d8086141429b91ff240a00ec01980210ab2017406a8913266600e202ec73d02a20562021c047007600cc01280430042141430686150a6235ec009834103f204a47338e6900da01c40278ceb1915013e1a081f9025239b2024c03b0025011e010803b00660522021c043004200ec009893c808700ec2958d8d0a5e1d0430c852b0b7e0bfc009916701c100b6016820c807719443258033001203f408580010b1600840938ff3008e00ec021800b1656024c08f40438b1603f44438c5f00121a2402191ff060e0f241ed8089041e02da021c689110e162c00480210286189c7a480b70812010c2b594950bad00ee01d806a808f00cc0008047006603f404d821b0121011e019858b1fe603dc00081270bbe002407e810b0d2d00ee1a980c280671954324858d00421c3402483d10a0a00cc1d28047223d00ce2c680a300421c3402483d125d204ec0a18ff10a0a526480787410e7e403417f919b1f56) (ReplayFast.packedGroup 3 0x2195400086490002001439883030602221c003882f0006002400080050e56486c7e0400980b206a47e5863d0b29000e00080050e620c0c0038137105e000c009893d06021c9439588870dda3e74509860d1fd2466c90d88c90095001e00080050e620c0418180590e4a1cac0098003000e0024376912f03ce486c7ed852b0069002637585212511001e000873106020c0c02c87250e56184c30687430dda147494440058026000c49e8001000a031439381fd0c92485c286800b000e1a54344821f0059001e000800b000a1c9c06280070c9e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41131 : (runProg 6 (evenMask 217) (s41131,get4 s41131 0) p41131).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h48 h63 h64 h76 h84 h90 h93 h94 h109 h112 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s41131 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),Z5045,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,(R Z5823 u109 109),Z1789,Z1789⟩,⟨(R Z2581 u52 52),Z7222,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨Z164,Z3858,Z164,Z164⟩,⟨Z1090,Z5241,Z1090,Z1090⟩,⟨Z1924,Z6775,Z1924,Z1924⟩,⟨(R u62 Z2781 62),Z7471,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4422,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z5479,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R u57 Z2089 57),Z6880,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7729,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z620 u29 29),Z4928,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1639,(R (R Z5687 u48 48) u112 112),Z1639,Z1639⟩,⟨(R u12 Z2252 12),(R Z7043 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3689,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z888 u26 26),(R Z5098 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1818,Z6029,Z1818,Z1818⟩,⟨(R Z2634 u52 52),Z7267,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z267,Z3880,Z267,Z267⟩,⟨(R Z1123 u94 94),Z5266,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1962,Z6798,Z1962,Z1962⟩,⟨(R u63 Z2842 63),Z7541,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4527 u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1374,(R (R Z5591 u48 48) u112 112),Z1374,Z1374⟩,⟨Z2166,Z6900,Z2166,Z2166⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7763 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z679,Z4980,Z679,Z679⟩,⟨(R u1 Z1674 1),Z5720,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2306,Z7079,Z2306,Z2306⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3738,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z942,(R Z5138 u84 84),Z942,Z942⟩,⟨Z1849,Z6731,Z1849,Z1849⟩,⟨Z2659,(R Z7359 u28 28),Z2659,Z2659⟩⟩,⟨⟨Z298,(R Z4124 u84 84),Z298,Z298⟩,⟨(R u71 Z1158 71),(R (R Z5294 u48 48) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1990 7),Z6832,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2913 120),(R Z7591 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u90 Z485 90),(R (R (R Z4622 u48 48) u109 109) u112 112),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5613,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2198,Z6935,Z2198,Z2198⟩,⟨(R u126 Z3207 126),Z7823,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z707 7),Z5000,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R (R Z5754 u48 48) u112 112),Z1729,Z1729⟩,⟨(R u126 Z2394 126),(R Z7133 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3512⟩⟩,⟨⟨⟨Z88,Z3789,Z88,Z88⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z5176 u48 48) u84 84) u112 112),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1871,Z6749,Z1871,Z1871⟩,⟨(R Z2741 u61 61),Z7440,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z327 71),Z4215,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1194,(R (R Z5447 u48 48) u112 112),Z1194,Z1194⟩,⟨Z2024,Z6857,Z2024,Z2024⟩,⟨(R u57 Z2945 57),(R Z7649 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z545,(R Z4904 u84 84),Z545,Z545⟩,⟨(R u93 Z1581 93),Z5653,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2230,(R Z6992 u28 28),Z2230,Z2230⟩,Z3328⟩,⟨⟨(R u71 Z746 71),(R Z5021 u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1756,Z5779,Z1756,Z1756⟩,⟨(R u57 Z2512 57),Z7182,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3649,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z827 1),(R Z5063 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1793,(R Z5830 u109 109),Z1793,Z1793⟩,⟨(R Z2586 u52 52),Z7241,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3862,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1100,Z5247,Z1100,Z1100⟩,⟨Z1937,Z6782,Z1937,Z1937⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7480,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4478,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5484 u109 109),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u121 Z2119 121),Z6887,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3034 57),(R Z7743 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u93 Z631 93),Z4932,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1650,Z5693,Z1650,Z1650⟩,⟨(R u12 Z2262 12),Z7049,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z907 90),(R (R Z5119 u84 84) u109 109),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1823,Z6715,Z1823,Z1823⟩,⟨(R u116 Z2642 116),Z7278,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z271,Z3884,Z271,Z271⟩,⟨(R Z1128 u94 94),Z5271,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1969,Z6806,Z1969,Z1969⟩,⟨(R u120 Z2854 120),Z7557,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4554,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1384,Z5596,Z1384,Z1384⟩,⟨Z2173,Z6909,Z2173,Z2173⟩,⟨Z3107,Z7772,Z3107,Z3107⟩⟩,⟨⟨Z685,(R (R Z4984 u48 48) u112 112),Z685,Z685⟩,⟨(R u65 Z1694 65),(R Z5727 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2319 u61 61),Z7099,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z964 u84 84),(R Z5146 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u116 Z1854 116),Z6735,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7407,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4150 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),Z5301,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),(R Z6840 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2920 120),(R Z7596 u28 28),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u12 Z496 12),(R (R Z4650 u48 48) u112 112),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5620,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2212,Z6940,Z2212,Z2212⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7834,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5005 u48 48) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1740,(R (R (R Z5761 u48 48) u109 109) u112 112),Z1740,Z1740⟩,⟨(R u63 Z2415 63),Z7148,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3806,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u93 Z1051 93),Z5211,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1893,Z6753,Z1893,Z1893⟩,⟨Z2757,(R Z7446 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4227 u48 48) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1206 u56 56),(R Z5456 u109 109),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2054 u48 48) u56 56),Z6862,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u121 Z2956 121),(R Z7693 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4911 u84 84),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u93 Z1590 93),Z5658,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2236,(R Z6996 u28 28),Z2236,Z2236⟩,Z3351⟩,⟨⟨Z758,Z5027,Z758,Z758⟩,⟨Z1760,(R Z5794 u109 109),Z1760,Z1760⟩,⟨(R u121 Z2535 121),(R Z7192 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3661,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R Z5067 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1802,(R (R Z5841 u48 48) u112 112),Z1802,Z1802⟩,⟨(R u116 Z2598 116),(R Z7249 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3868,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,Z5253,Z1105,Z1105⟩,⟨Z1952,Z6787,Z1952,Z1952⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7487,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4494,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1358,(R (R Z5490 u48 48) u112 112),Z1358,Z1358⟩,⟨Z2136,(R Z6891 u28 28),Z2136,Z2136⟩,⟨(R u121 Z3058 121),(R Z7749 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z653,Z4956,Z653,Z653⟩,⟨(R Z1654 u94 94),(R Z5709 u109 109),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2282,Z7061,Z2282,Z2282⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3712,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z913 u84 84),(R Z5127 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1831,Z6719,Z1831,Z1831⟩,⟨(R u116 Z2646 116),Z7294,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z289,Z3939,Z289,Z289⟩,⟨(R u7 Z1137 7),(R (R Z5278 u48 48) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1974,Z6812,Z1974,Z1974⟩,⟨Z2863,Z7571,Z2863,Z2863⟩⟩,⟨⟨Z440,Z4567,Z440,Z440⟩,⟨(R Z1389 u89 89),Z5603,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R Z2183 u122 122),Z6914,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u116 Z3117 116),Z7798,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z693,Z4989,Z693,Z693⟩,⟨(R u65 Z1701 65),(R (R Z5734 u48 48) u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2354 62),Z7110,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3776,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z969,(R Z5155 u84 84),Z969,Z969⟩,⟨(R u116 Z1858 116),Z6740,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7413 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4162 u48 48) u84 84) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R Z5435 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2012 71),(R Z6844 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 Z2924 120),Z7609,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨Z519,(R (R Z4657 u48 48) u112 112),Z519,Z519⟩,⟨(R u62 Z1516 62),(R Z5627 u109 109),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2220,(R Z6961 u28 28),Z2220,Z2220⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z723 7),Z5010,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1746,(R Z5766 u109 109),Z1746,Z1746⟩,⟨(R (R (R Z2448 u109 109) u112 112) u127 127),Z7154,(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R (R Z2448 u109 109) u112 112) u127 127)⟩,Z3531⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3823,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1064 93),Z5218,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1900,Z6758,Z1900,Z1900⟩,⟨(R Z2766 u125 125),(R Z7450 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z4322,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1217 120),(R Z5465 u109 109),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u120 Z2062 120),Z6868,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7707,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4916 u84 84),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1609,Z5667,Z1609,Z1609⟩,⟨Z2240,Z7012,Z2240,Z2240⟩,Z3372⟩,⟨⟨Z787,(R Z5032 u109 109),Z787,Z787⟩,⟨Z1764,(R (R Z5800 u48 48) u112 112),Z1764,Z1764⟩,⟨(R u121 Z2544 121),Z7197,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,(R Z5091 u84 84),Z864,Z864⟩,⟨Z1814,Z5853,Z1814,Z1814⟩,⟨(R Z2611 u122 122),(R Z7254 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3876,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1112,(R (R Z5261 u48 48) u112 112),Z1112,Z1112⟩,⟨Z1956,Z6792,Z1956,Z1956⟩,⟨(R u126 Z2816 126),Z7508,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z386,Z4515,Z386,Z386⟩,⟨(R Z1364 u28 28),Z5504,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2161,Z6895,Z2161,Z2161⟩,⟨Z3071,(R Z7754 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z667,Z4960,Z667,Z667⟩,⟨Z1659,Z5713,Z1659,Z1659⟩,⟨(R Z2292 u76 76),Z7074,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,(R (R (R Z5131 u48 48) u84 84) u112 112),Z926,Z926⟩,⟨(R Z1844 u52 52),Z6724,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2651,Z7300,Z2651,Z2651⟩⟩,⟨⟨Z293,(R Z4091 u109 109),Z293,Z293⟩,⟨(R u7 Z1145 7),(R Z5287 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1981 7),Z6817,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z7587,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨Z473,(R (R Z4595 u48 48) u112 112),Z473,Z473⟩,⟨(R u90 Z1421 90),(R Z5609 u109 109),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2188 u122 122),Z6924,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u62 Z3193 62),Z7812,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4995 u48 48) u112 112),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1712,Z5741,Z1712,Z1712⟩,⟨(R u62 Z2367 62),Z7123,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3783,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z982,(R (R Z5170 u84 84) u109 109),Z982,Z982⟩,⟨Z1862,Z6744,Z1862,Z1862⟩,⟨Z2719,Z7420,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z322 71),(R Z4172 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1183,Z5441,Z1183,Z1183⟩,⟨(R u71 Z2019 71),Z6849,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2937 57),Z7623,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4667 u48 48) u112 112),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u63 Z1563 63),(R (R Z5633 u48 48) u112 112),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2224,Z6978,Z2224,Z2224⟩,Z3319⟩,⟨⟨(R u71 Z739 71),Z5015,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1752,(R (R Z5772 u48 48) u112 112),Z1752,Z1752⟩,⟨(R (R Z2452 u112 112) u127 127),Z7163,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3546⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3833,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1077,Z5237,Z1077,Z1077⟩,⟨Z1920,Z6763,Z1920,Z1920⟩,⟨(R Z2771 u125 125),Z7464,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4342 u48 48) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u120 Z1228 120),Z5471,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u120 Z2075 120),Z6874,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z3020 57),Z7714,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4924,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5675,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2245,Z7031,Z2245,Z2245⟩,Z3378⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R (R Z5038 u48 48) u112 112),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1773,(R (R (R Z5817 u48 48) u109 109) u112 112),Z1773,Z1773⟩,⟨(R u121 Z2551 121),Z7204,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),Z5047,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1790,(R Z5824 u109 109),Z1790,Z1790⟩,⟨(R Z2582 u52 52),Z7223,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3859,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1092,Z5242,Z1092,Z1092⟩,⟨Z1925,Z6779,Z1925,Z1925⟩,⟨(R u62 Z2789 62),Z7474,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4442 u48 48) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R Z5481 u48 48) u109 109) u112 112),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u57 Z2095 57),Z6884,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7737 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z621,(R Z4929 u109 109),Z621,Z621⟩,⟨Z1640,(R (R Z5688 u48 48) u112 112),Z1640,Z1640⟩,⟨Z2256,Z7045,Z2256,Z2256⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3690,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z895 90),(R Z5100 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1819,(R Z6309 u28 28),Z1819,Z1819⟩,⟨(R Z2635 u52 52),Z7268,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z268,Z3881,Z268,Z268⟩,⟨(R Z1124 u94 94),Z5268,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1963,Z6799,Z1963,Z1963⟩,⟨(R u63 Z2843 63),Z7542,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4528 u48 48) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,Z5592,Z1375,Z1375⟩,⟨Z2167,Z6903,Z2167,Z2167⟩,⟨(R u116 Z3102 116),(R Z7765 u28 28),(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨Z680,Z4981,Z680,Z680⟩,⟨(R u1 Z1675 1),Z5723,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2310,Z7088,Z2310,Z2310⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,(R (R Z5140 u84 84) u109 109),Z943,Z943⟩,⟨(R u116 Z1850 116),Z6732,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2665,Z7370,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z304 7),(R Z4131 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),(R (R Z5296 u48 48) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1992 7),Z6834,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2914 120),(R Z7592 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u90 Z486 90),(R (R (R Z4623 u48 48) u109 109) u112 112),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u93 Z1487 93),Z5615,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2204,(R Z6936 u28 28),Z2204,Z2204⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7826,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u7 Z710 7),Z5002,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1734,Z5755,Z1734,Z1734⟩,⟨(R (R Z2396 u109 109) u112 112),Z7145,(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,Z3515⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3801,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R Z5181 u84 84),Z1023,Z1023⟩,⟨Z1874,Z6750,Z1874,Z1874⟩,⟨(R Z2744 u61 61),Z7441,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4223 u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1199,Z5449,Z1199,Z1199⟩,⟨Z2030,Z6858,Z2030,Z2030⟩,⟨(R u57 Z2947 57),Z7668,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4908 u84 84),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u93 Z1582 93),Z5654,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2232,(R Z6993 u28 28),Z2232,Z2232⟩,Z3333⟩,⟨⟨(R u71 Z748 71),(R (R Z5022 u48 48) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1757,Z5781,Z1757,Z1757⟩,⟨(R u57 Z2518 57),Z7184,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R Z5064 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1796,(R Z5833 u109 109),Z1796,Z1796⟩,⟨(R u116 Z2589 116),Z7243,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3863,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1101,Z5248,Z1101,Z1101⟩,⟨Z1942,(R Z6783 u28 28),Z1942,Z1942⟩,⟨(R u126 Z2803 126),Z7482,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4482 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1341,(R Z5486 u109 109),Z1341,Z1341⟩,⟨(R u121 Z2123 121),Z6888,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3046 121),(R Z7744 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u93 Z637 93),Z4933,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1651,Z5694,Z1651,Z1651⟩,⟨Z2270,Z7055,Z2270,Z2270⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3707,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z908 90),(R (R (R Z5120 u48 48) u84 84) u112 112),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1825,Z6716,Z1825,Z1825⟩,⟨(R u116 Z2643 116),Z7283,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z285,Z3885,Z285,Z285⟩,⟨Z1129,Z5272,Z1129,Z1129⟩,⟨Z1971,(R Z6808 u28 28),Z1971,Z1971⟩,⟨(R u120 Z2855 120),Z7561,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4559 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1386,Z5598,Z1386,Z1386⟩,⟨Z2175,Z6911,Z2175,Z2175⟩,⟨(R u116 Z3114 116),Z7778,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z687,Z4985,Z687,Z687⟩,⟨(R u65 Z1695 65),(R Z5728 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2320 u61 61),Z7100,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3757,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z966 u84 84),(R (R Z5149 u84 84) u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1855,Z6737,Z1855,Z1855⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7408,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4151 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),Z5308,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1997 7),(R Z6841 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 (R u116 Z2921 116) 120),Z7605,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4651 u48 48) u112 112),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5623,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2216,Z6942,Z2216,Z2216⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7850,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),Z5006,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1741,(R Z5762 u109 109),Z1741,Z1741⟩,⟨(R u63 Z2417 63),Z7151,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3525⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3808,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 Z1054 93),(R Z5214 u109 109),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1894,(R Z6754 u28 28),Z1894,Z1894⟩,⟨Z2758,(R Z7447 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z332 71),Z4231,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1207 u56 56),(R (R Z5457 u48 48) u112 112),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6864,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u121 Z2961 121),(R Z7694 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4913 u84 84) u109 109),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u93 Z1591 93),Z5659,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2237,(R Z6998 u28 28),Z2237,Z2237⟩,Z3353⟩,⟨⟨(R u12 Z764 12),(R (R (R Z5029 u48 48) u109 109) u112 112),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1761,(R (R Z5796 u48 48) u112 112),Z1761,Z1761⟩,⟨(R u121 Z2538 121),Z7194,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3663,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),(R Z5069 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1805,(R (R Z5843 u48 48) u112 112),Z1805,Z1805⟩,⟨(R u116 Z2599 116),(R Z7250 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3873,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1106,Z5254,Z1106,Z1106⟩,⟨Z1953,Z6788,Z1953,Z1953⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7491 u28 28),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4498,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1361,(R (R Z5492 u48 48) u112 112),Z1361,Z1361⟩,⟨Z2157,Z6892,Z2157,Z2157⟩,⟨(R u121 Z3059 121),(R Z7750 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z654,Z4957,Z654,Z654⟩,⟨(R Z1655 u94 94),(R (R Z5710 u48 48) u112 112),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2289 u112 112),Z7069,(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,(R Z5128 u84 84),Z917,Z917⟩,⟨Z1833,Z6720,Z1833,Z1833⟩,⟨(R u116 Z2647 116),Z7296,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z290,(R (R Z3947 u48 48) u112 112),Z290,Z290⟩,⟨(R u7 Z1139 7),Z5283,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1975,Z6813,Z1975,Z1975⟩,⟨(R Z2877 u127 127),(R Z7578 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u12 Z453 12),Z4570,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1390 u89 89),Z5604,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R Z2185 u122 122),Z6917,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z3120 u122 122),Z7799,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z696,Z4991,Z696,Z696⟩,⟨(R u65 Z1703 65),(R (R Z5736 u48 48) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2356 62),Z7112,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3778,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z971,(R Z5163 u84 84),Z971,Z971⟩,⟨Z1859,Z6741,Z1859,Z1859⟩,⟨(R u116 Z2706 116),Z7416,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4163 u48 48) u84 84) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R (R Z5436 u48 48) u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2013 71),(R Z6845 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 Z2928 120),Z7613,(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨Z532,(R (R Z4658 u48 48) u112 112),Z532,Z532⟩,⟨(R u62 Z1520 62),(R Z5628 u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2221,Z6965,Z2221,Z2221⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u7 Z725 7),Z5012,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1749,(R (R Z5768 u48 48) u112 112),Z1749,Z1749⟩,⟨(R (R Z2449 u109 109) u112 112),Z7157,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3533⟩⟩,⟨⟨⟨Z141,Z3824,Z141,Z141⟩,⟨(R u93 Z1067 93),Z5220,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1903,Z6759,Z1903,Z1903⟩,⟨(R Z2767 u125 125),Z7457,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z4330,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,(R (R Z5466 u48 48) u112 112),Z1222,Z1222⟩,⟨(R u120 Z2068 120),Z6869,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7708,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4917 u84 84),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1614,Z5668,Z1614,Z1614⟩,⟨Z2241,Z7017,Z2241,Z2241⟩,Z3373⟩,⟨⟨Z798,(R Z5034 u109 109),Z798,Z798⟩,⟨Z1765,Z5802,Z1765,Z1765⟩,⟨(R u121 Z2547 121),Z7198,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z877,(R (R Z5094 u84 84) u109 109),Z877,Z877⟩,⟨Z1815,Z5855,Z1815,Z1815⟩,⟨Z2613,Z7261,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3877,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,Z5262,Z1114,Z1114⟩,⟨Z1957,Z6794,Z1957,Z1957⟩,⟨(R u126 Z2818 126),(R Z7512 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z387,Z4519,Z387,Z387⟩,⟨(R Z1366 u28 28),Z5587,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2162,Z6896,Z2162,Z2162⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7756 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z675,Z4962,Z675,Z675⟩,⟨(R u1 Z1663 1),Z5715,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2293 u76 76) u112 112),Z7075,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z932,(R Z5132 u84 84),Z932,Z932⟩,⟨Z1845,Z6725,Z1845,Z1845⟩,⟨Z2655,Z7301,Z2655,Z2655⟩⟩,⟨⟨Z294,(R (R Z4094 u48 48) u112 112),Z294,Z294⟩,⟨(R u7 Z1146 7),(R Z5290 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1984 7),Z6818,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7588 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u90 Z476 90),Z4599,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u90 Z1424 90),(R (R Z5610 u48 48) u112 112),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2189,Z6925,Z2189,Z2189⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7814,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z703 u94 94),Z4996,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1723,Z5743,Z1723,Z1723⟩,⟨(R u62 Z2368 62),(R Z7128 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3784,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5172 u48 48) u84 84) u112 112),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u116 Z1863 116),Z6745,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2731,Z7422,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z324 71),(R Z4176 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1184,Z5443,Z1184,Z1184⟩,⟨(R u71 Z2021 71),Z6851,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2939 57),Z7627,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4668 u48 48) u112 112),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u63 Z1571 63),(R (R Z5634 u48 48) u112 112),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2225,Z6986,Z2225,Z2225⟩,Z3321⟩,⟨⟨(R u71 Z740 71),Z5016,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1753,Z5774,Z1753,Z1753⟩,⟨(R (R Z2453 u109 109) u127 127),Z7166,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3547⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3835,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1079,Z5238,Z1079,Z1079⟩,⟨(R Z1921 u109 109),Z6764,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨Z2772,Z7465,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4343 u48 48) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1229 u84 84),(R Z5473 u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2078 u112 112),Z6875,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3021 57),Z7719,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4925,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R (R Z5680 u48 48) u109 109) u112 112),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u12 Z2246 12),Z7038,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3380⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R Z5040 u48 48) u112 112),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1779,(R (R (R Z5818 u48 48) u109 109) u112 112),Z1779,Z1779⟩,⟨Z2556,Z7210,Z2556,Z2556⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3645,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R Z5061 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,(R Z5826 u109 109),Z1791,Z1791⟩,⟨(R Z2584 u52 52),Z7224,(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R Z189 u76 76),Z3860,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1097,Z5243,Z1097,Z1097⟩,⟨Z1928,Z6780,Z1928,Z1928⟩,⟨(R u62 Z2790 62),Z7476,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4443 u48 48) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R Z5482 u109 109),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R u121 Z2112 121),Z6885,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3032 57),(R Z7741 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4930 u48 48) u112 112),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1642,(R (R Z5689 u48 48) u112 112),Z1642,Z1642⟩,⟨(R u12 Z2257 12),Z7046,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3691,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,(R Z5115 u84 84),Z897,Z897⟩,⟨Z1820,Z6713,Z1820,Z1820⟩,⟨(R Z2637 u52 52),Z7273,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z269,Z3882,Z269,Z269⟩,⟨(R Z1126 u94 94),(R Z5269 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1965,Z6801,Z1965,Z1965⟩,⟨(R Z2848 u56 56),Z7547,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u65 Z418 65),Z4546,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1376,Z5593,Z1376,Z1376⟩,⟨Z2169,Z6905,Z2169,Z2169⟩,⟨(R u116 Z3105 116),(R Z7767 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z682,Z4982,Z682,Z682⟩,⟨(R u65 Z1689 65),(R (R (R Z5725 u48 48) u109 109) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2316 u61 61),Z7090,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3741,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z956,(R (R (R Z5141 u48 48) u84 84) u112 112),Z956,Z956⟩,⟨(R u116 Z1852 116),Z6733,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7398,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4142 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),Z5298,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1993 7),Z6835,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z7593 u28 28),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4624 u48 48) u109 109) u112 112),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R Z5618 u48 48) u112 112),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2207,Z6938,Z2207,Z2207⟩,⟨(R u63 Z3231 63),Z7827,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z713 7),Z5003,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1735,Z5756,Z1735,Z1735⟩,⟨Z2401,Z7146,Z2401,Z2401⟩,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3803,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,(R Z5188 u84 84),Z1046,Z1046⟩,⟨Z1879,Z6751,Z1879,Z1879⟩,⟨(R Z2745 u61 61),(R Z7444 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4225 u48 48) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1203,Z5452,Z1203,Z1203⟩,⟨(R Z2052 u48 48),Z6859,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7689 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4909 u84 84),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1584,(R (R Z5656 u48 48) u112 112),Z1584,Z1584⟩,⟨Z2233,(R Z6994 u28 28),Z2233,Z2233⟩,Z3337⟩,⟨⟨(R u71 Z749 71),Z5023,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1758,Z5784,Z1758,Z1758⟩,⟨(R u57 Z2521 57),Z7189,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3654,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R (R Z5065 u84 84) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1797,(R (R Z5838 u48 48) u112 112),Z1797,Z1797⟩,⟨(R u116 Z2590 116),Z7244,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z194,Z3864,Z194,Z194⟩,⟨Z1102,(R (R Z5251 u48 48) u112 112),Z1102,Z1102⟩,⟨Z1949,Z6785,Z1949,Z1949⟩,⟨(R u126 Z2806 126),Z7483,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4485 u48 48) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1353,(R (R Z5488 u48 48) u112 112),Z1353,Z1353⟩,⟨(R u121 Z2125 121),Z6889,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3047 121),(R Z7745 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z647 u109 109),Z4935,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1652,Z5696,Z1652,Z1652⟩,⟨Z2271,(R Z7058 u28 28),Z2271,Z2271⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z909,(R Z5121 u84 84),Z909,Z909⟩,⟨Z1827,Z6717,Z1827,Z1827⟩,⟨(R u116 Z2644 116),Z7287,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z287,Z3886,Z287,Z287⟩,⟨(R u7 Z1132 7),Z5273,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1972,Z6810,Z1972,Z1972⟩,⟨(R u120 Z2857 120),(R Z7568 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4562 u48 48) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1387,(R (R Z5601 u48 48) u112 112),Z1387,Z1387⟩,⟨Z2177,Z6912,Z2177,Z2177⟩,⟨(R u116 Z3115 116),Z7787,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z689,Z4986,Z689,Z689⟩,⟨(R u65 Z1698 65),(R (R Z5732 u48 48) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2321 u61 61),Z7102,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5150 u48 48) u84 84) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u116 Z1856 116),(R Z6738 u28 28),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2700 116),Z7411,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4154 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),Z5431,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2007 71),(R Z6842 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z7607,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z4654 u48 48) u112 112),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R (R Z5625 u48 48) u109 109) u112 112),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨Z2217,Z6955,Z2217,Z2217⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z720 7),Z5007,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1743,(R Z5763 u109 109),Z1743,Z1743⟩,⟨(R u63 Z2420 63),Z7152,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3528⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3818,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1056,(R (R Z5215 u48 48) u112 112),Z1056,Z1056⟩,⟨Z1895,Z6756,Z1895,Z1895⟩,⟨Z2761,(R Z7448 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z333 71),Z4232,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1208 u56 56),Z5458,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2057,Z6865,Z2057,Z2057⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z7701,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u12 Z555 12),(R (R (R Z4914 u48 48) u84 84) u112 112),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1604 u127 127),Z5661,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2238,Z7003,Z2238,Z2238⟩,Z3357⟩,⟨⟨(R u12 Z770 12),(R Z5030 u109 109),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1762,(R (R Z5797 u48 48) u112 112),Z1762,Z1762⟩,⟨(R u121 Z2541 121),Z7195,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R Z5071 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1808,(R (R Z5845 u48 48) u112 112),Z1808,Z1808⟩,⟨(R u116 Z2602 116),(R Z7252 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3874,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,Z5258,Z1108,Z1108⟩,⟨Z1954,Z6789,Z1954,Z1954⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7494,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4500,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1362 u28 28),Z5497,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2159,Z6893,Z2159,Z2159⟩,⟨(R u121 Z3060 121),(R Z7751 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z657,(R Z4958 u109 109),Z657,Z657⟩,⟨(R Z1656 u94 94),Z5711,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R Z2290 u76 76) u112 112),Z7071,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3437⟩⟩,⟨⟨⟨Z35,Z3715,Z35,Z35⟩,⟨Z921,(R Z5129 u84 84),Z921,Z921⟩,⟨Z1836,(R Z6721 u28 28),Z1836,Z1836⟩,⟨(R u116 Z2648 116),(R Z7297 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z291,Z4083,Z291,Z291⟩,⟨(R u7 Z1141 7),(R (R (R Z5285 u48 48) u109 109) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1976,Z6814,Z1976,Z1976⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7581,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R Z465 u26 26),Z4582,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R Z1391 u89 89),Z5606,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R Z2186 u122 122),Z6919,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u62 Z3191 62),Z7804,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z699 u94 94),Z4992,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1704 65),Z5738,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2358 62),Z7120,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3780,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z973,(R (R (R (R Z5165 u48 48) u84 84) u109 109) u112 112),Z973,Z973⟩,⟨(R u116 Z1860 116),Z6742,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7417,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4166 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1177,Z5437,Z1177,Z1177⟩,⟨(R u71 Z2016 71),(R Z6847 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2935 57),Z7614,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z535,(R (R Z4659 u48 48) u112 112),Z535,Z535⟩,⟨Z1553,(R Z5630 u109 109),Z1553,Z1553⟩,⟨Z2222,(R Z6972 u28 28),Z2222,Z2222⟩,Z3317⟩,⟨⟨(R u71 Z733 71),(R Z5013 u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1750,(R (R Z5769 u48 48) u112 112),Z1750,Z1750⟩,⟨(R (R (R Z2450 u109 109) u112 112) u127 127),Z7158,(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R (R Z2450 u109 109) u112 112) u127 127)⟩,Z3534⟩⟩,⟨⟨⟨Z153,Z3825,Z153,Z153⟩,⟨Z1072,Z5235,Z1072,Z1072⟩,⟨Z1909,Z6760,Z1909,Z1909⟩,⟨(R Z2769 u125 125),Z7461,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),Z4331,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1223 120),Z5467,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2069,Z6870,Z2069,Z2069⟩,⟨Z3018,Z7709,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z564 12),(R Z4919 u84 84),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5670,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2242,Z7018,Z2242,Z2242⟩,Z3375⟩,⟨⟨(R Z805 u76 76),(R (R Z5036 u48 48) u112 112),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1768,Z5807,Z1768,Z1768⟩,⟨(R u121 Z2548 121),Z7199,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3675,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z885 u26 26),(R (R (R Z5095 u48 48) u84 84) u112 112),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1816,Z5858,Z1816,Z1816⟩,⟨Z2632,Z7265,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3878,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1118,Z5263,Z1118,Z1118⟩,⟨Z1959,Z6795,Z1959,Z1959⟩,⟨Z2825,Z7515,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z389 1),(R Z4523 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,Z5588,Z1372,Z1372⟩,⟨Z2163,Z6897,Z2163,Z2163⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7759 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z676,Z4964,Z676,Z676⟩,⟨(R u1 Z1666 1),(R (R Z5718 u48 48) u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2294 u76 76) u112 112),Z7077,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z938,(R Z5134 u84 84),Z938,Z938⟩,⟨Z1846,Z6726,Z1846,Z1846⟩,⟨Z2656,(R Z7322 u28 28),Z2656,Z2656⟩⟩,⟨⟨Z295,(R (R Z4095 u48 48) u112 112),Z295,Z295⟩,⟨(R u7 Z1148 7),(R (R Z5292 u48 48) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1986 7),(R Z6829 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7589 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u90 Z483 90),Z4602,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1427,Z5611,Z1427,Z1427⟩,⟨Z2194,Z6926,Z2194,Z2194⟩,⟨(R u126 Z3201 126),Z7818,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z704 u94 94),Z4997,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1724,Z5745,Z1724,Z1724⟩,⟨(R u126 Z2391 126),(R Z7130 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3786,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R (R Z5173 u48 48) u84 84) u112 112),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u116 Z1864 116),Z6747,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2735,Z7429,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z325 71),Z4196,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1187,Z5444,Z1187,Z1187⟩,⟨(R u71 Z2022 71),Z6852,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2940 57),Z7629,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z543 u76 76),Z4674,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1574 u29 29),(R (R Z5636 u48 48) u112 112),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2226,Z6987,Z2226,Z2226⟩,Z3322⟩,⟨⟨(R u71 Z742 71),Z5017,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1754,Z5775,Z1754,Z1754⟩,⟨Z2507,Z7167,Z2507,Z2507⟩,Z3550⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3837,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1082,(R Z5239 u109 109),Z1082,Z1082⟩,⟨(R Z1922 u109 109),Z6772,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u62 Z2777 62),Z7469,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4346,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1250 57),(R (R Z5474 u48 48) u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2083,Z6877,Z2083,Z2083⟩,⟨(R u57 Z3022 57),Z7723,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4926,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1637,(R Z5683 u109 109),Z1637,Z1637⟩,⟨Z2250,Z7040,Z2250,Z2250⟩,Z3382⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z5042,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1787,(R (R (R Z5819 u48 48) u109 109) u112 112),Z1787,Z1787⟩,⟨Z2560,Z7211,Z2560,Z2560⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z825 1),(R Z5062 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1792,(R Z5828 u109 109),Z1792,Z1792⟩,⟨Z2585,Z7227,Z2585,Z2585⟩⟩,⟨⟨(R Z190 u84 84),Z3861,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1098,Z5245,Z1098,Z1098⟩,⟨Z1931,Z6781,Z1931,Z1931⟩,⟨(R u62 Z2792 62),Z7479,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4474,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R Z5483 u109 109),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R u121 Z2117 121),Z6886,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3033 57),(R Z7742 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u93 Z628 93),Z4931,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1649,(R (R Z5691 u48 48) u112 112),Z1649,Z1649⟩,⟨(R u12 Z2258 12),Z7048,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3694,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z899 90),(R Z5117 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1822,Z6714,Z1822,Z1822⟩,⟨(R u116 Z2640 116),Z7274,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z270,Z3883,Z270,Z270⟩,⟨(R Z1127 u94 94),(R (R Z5270 u48 48) u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1968,Z6802,Z1968,Z1968⟩,⟨(R u120 Z2852 120),Z7548,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4548,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1377,Z5594,Z1377,Z1377⟩,⟨Z2171,Z6906,Z2171,Z2171⟩,⟨(R u116 Z3106 116),Z7769,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z683,(R Z4983 u109 109),Z683,Z683⟩,⟨(R u65 Z1692 65),(R Z5726 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2318 u61 61),(R Z7097 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3754,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z958,(R Z5142 u84 84),Z958,Z958⟩,⟨Z1853,Z6734,Z1853,Z1853⟩,⟨(R u116 Z2695 116),Z7400,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4143 u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1165 71),Z5299,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1995 7),Z6838,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z7594 u28 28),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨Z493,(R Z4627 u109 109),Z493,Z493⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5619,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2209,Z6939,Z2209,Z2209⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7829,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R Z5004 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1739,Z5759,Z1739,Z1739⟩,⟨(R u63 Z2413 63),Z7147,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3805,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1049 u29 29),Z5210,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1885,Z6752,Z1885,Z1885⟩,⟨Z2755,(R Z7445 u28 28),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4226 u48 48) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1205 u56 56),Z5454,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2053 u56 56),Z6860,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2955 121),(R Z7690 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4910 u84 84),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1585,Z5657,Z1585,Z1585⟩,⟨Z2234,(R Z6995 u28 28),Z2234,Z2234⟩,Z3341⟩,⟨⟨(R u71 Z751 71),Z5024,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1759,(R (R (R Z5789 u48 48) u109 109) u112 112),Z1759,Z1759⟩,⟨(R u57 Z2522 57),Z7191,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3658,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R (R (R Z5066 u48 48) u84 84) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1799,(R (R Z5839 u48 48) u112 112),Z1799,Z1799⟩,⟨Z2596,(R Z7248 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3866,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,Z5252,Z1103,Z1103⟩,⟨Z1951,Z6786,Z1951,Z1951⟩,⟨(R u126 Z2807 126),Z7485,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4486 u48 48) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1355,(R (R Z5489 u48 48) u112 112),Z1355,Z1355⟩,⟨(R Z2131 u109 109),Z6890,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z3048 121),(R Z7747 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z652,Z4954,Z652,Z652⟩,⟨(R Z1653 u94 94),Z5703,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2276,Z7060,Z2276,Z2276⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z910 90),(R Z5125 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1829,Z6718,Z1829,Z1829⟩,⟨(R u116 Z2645 116),Z7289,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z288,(R Z3903 u84 84),Z288,Z288⟩,⟨(R u7 Z1135 7),Z5275,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1973,Z6811,Z1973,Z1973⟩,⟨(R u120 Z2858 120),Z7570,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z436 u89 89),(R (R Z4564 u48 48) u112 112),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R Z1388 u89 89),Z5602,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2180,Z6913,Z2180,Z2180⟩,⟨Z3116,Z7791,Z3116,Z3116⟩⟩,⟨⟨Z691,Z4987,Z691,Z691⟩,⟨(R u65 Z1700 65),(R (R Z5733 u48 48) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2348,Z7106,Z2348,Z2348⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3775,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z968 u84 84),(R Z5151 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1857,Z6739,Z1857,Z1857⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7412,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4159 u84 84) u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),Z5433,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2010 71),(R Z6843 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7608,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4655 u48 48) u112 112),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u62 Z1515 62),(R Z5626 u109 109),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2219,Z6956,Z2219,Z2219⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u7 Z722 7),Z5008,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1744,(R Z5764 u109 109),Z1744,Z1744⟩,⟨(R Z2423 u48 48),Z7153,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3530⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3821,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1058 93),Z5216,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1897,Z6757,Z1897,Z1897⟩,⟨Z2764,(R Z7449 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z334,Z4240,Z334,Z334⟩,⟨(R u120 Z1212 120),Z5462,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 Z2059 120),Z6866,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7705,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4915 u84 84),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1606,(R (R Z5665 u48 48) u112 112),Z1606,Z1606⟩,⟨Z2239,Z7011,Z2239,Z2239⟩,Z3359⟩,⟨⟨(R u12 Z775 12),(R Z5031 u109 109),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1763,(R (R Z5798 u48 48) u112 112),Z1763,Z1763⟩,⟨(R u121 Z2542 121),Z7196,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3668,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z859 u89 89),(R Z5090 u84 84),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1813,(R (R Z5848 u48 48) u112 112),Z1813,Z1813⟩,⟨Z2605,(R Z7253 u28 28),Z2605,Z2605⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3875,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1109,(R Z5260 u109 109),Z1109,Z1109⟩,⟨Z1955,Z6790,Z1955,Z1955⟩,⟨(R u126 Z2815 126),Z7497,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4506,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1363 u28 28),Z5501,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2160,Z6894,Z2160,Z2160⟩,⟨(R Z3069 u127 127),(R Z7753 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z663,(R (R Z4959 u48 48) u112 112),Z663,Z663⟩,⟨(R Z1658 u94 94),Z5712,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z7072 u28 28),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z924,(R (R Z5130 u84 84) u109 109),Z924,Z924⟩,⟨(R Z1842 u52 52),Z6723,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 Z2649 116),Z7299,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z292,Z4087,Z292,Z292⟩,⟨(R u7 Z1143 7),(R Z5286 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1977,Z6815,Z1977,Z1977⟩,⟨(R u120 Z2908 120),Z7584,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4594 u48 48) u112 112),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1393 u89 89),Z5608,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R Z2187 u122 122),(R Z6922 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u62 Z3192 62),Z7808,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z701 u94 94),Z4993,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1706,Z5739,Z1706,Z1706⟩,⟨(R u62 Z2365 62),Z7121,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3782,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z976,(R (R Z5166 u84 84) u109 109),Z976,Z976⟩,⟨(R u116 Z1861 116),Z6743,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7419,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4167 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,Z5439,Z1182,Z1182⟩,⟨(R u71 Z2018 71),Z6848,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2936 57),Z7619,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z538,(R (R Z4666 u48 48) u112 112),Z538,Z538⟩,⟨(R u63 Z1560 63),(R (R Z5632 u48 48) u112 112),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2223,Z6976,Z2223,Z2223⟩,Z3318⟩,⟨⟨(R u71 Z736 71),(R (R Z5014 u48 48) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1751,(R (R Z5770 u48 48) u112 112),Z1751,Z1751⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),Z7160,(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,Z3545⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3830,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1076,Z5236,Z1076,Z1076⟩,⟨(R Z1919 u109 109),Z6761,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z2770 u125 125),Z7463,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z4334,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u120 Z1224 120),Z5469,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 Z2072 120),Z6871,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7713,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4922,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5673 u48 48) u112 112),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2244,Z7027,Z2244,Z2244⟩,Z3376⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z5037 u48 48) u112 112),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1771,Z5809,Z1771,Z1771⟩,⟨(R u121 Z2550 121),Z7203,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3677,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z887,(R Z5096 u84 84),Z887,Z887⟩,⟨Z1817,Z5957,Z1817,Z1817⟩,⟨Z2633,Z7266,Z2633,Z2633⟩⟩,⟨⟨Z247,Z3879,Z247,Z247⟩,⟨Z1121,Z5264,Z1121,Z1121⟩,⟨Z1961,(R Z6796 u28 28),Z1961,Z1961⟩,⟨(R u63 Z2836 63),Z7518,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4526 u48 48) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,Z5589,Z1373,Z1373⟩,⟨Z2164,Z6898,Z2164,Z2164⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7760 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z678,Z4979,Z678,Z678⟩,⟨(R u1 Z1672 1),Z5719,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2297,Z7078,Z2297,Z2297⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3737,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z940,(R Z5136 u84 84),Z940,Z940⟩,⟨(R u116 Z1847 116),Z6727,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2658,(R Z7356 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z296,(R (R Z4096 u48 48) u112 112),Z296,Z296⟩,⟨(R u7 Z1149 7),(R (R Z5293 u48 48) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1987 7),Z6831,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2912 120),(R Z7590 u28 28),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨Z484,(R (R (R Z4621 u48 48) u109 109) u112 112),Z484,Z484⟩,⟨(R u90 Z1433 90),Z5612,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2196,Z6933,Z2196,Z2196⟩,⟨(R u126 Z3202 126),Z7820,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z705,Z4998,Z705,Z705⟩,⟨Z1726,Z5748,Z1726,Z1726⟩,⟨(R u126 Z2393 126),(R Z7132 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3510⟩⟩,⟨⟨⟨Z87,Z3787,Z87,Z87⟩,⟨(R (R Z995 u28 28) u52 52),(R (R (R Z5174 u48 48) u84 84) u112 112),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1866,Z6748,Z1866,Z1866⟩,⟨(R Z2740 u61 61),(R Z7434 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z326 71),Z4206,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1193,Z5445,Z1193,Z1193⟩,⟨(R u71 Z2023 71),Z6856,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2941 57),Z7639,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z544 u76 76),Z4679,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u93 Z1580 93),Z5641,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2228,Z6988,Z2228,Z2228⟩,Z3326⟩,⟨⟨(R u71 Z745 71),Z5019,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1755,Z5777,Z1755,Z1755⟩,⟨(R u57 Z2509 57),Z7169,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3551⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3854,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1088,(R (R Z5240 u48 48) u112 112),Z1088,Z1088⟩,⟨(R Z1923 u109 109),Z6773,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u62 Z2780 62),Z7470,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4350,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u90 Z1328 90),Z5475,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u57 Z2086 57),Z6878,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7727,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z599,Z4927,Z599,Z599⟩,⟨Z1638,(R Z5685 u109 109),Z1638,Z1638⟩,⟨(R u12 Z2251 12),Z7042,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3384⟩,⟨⟨Z811,Z5043,Z811,Z811⟩,⟨Z1788,(R (R (R Z5821 u48 48) u109 109) u112 112),Z1788,Z1788⟩,⟨Z2579,(R Z7217 u28 28),Z2579,Z2579⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41131 ok41131)
