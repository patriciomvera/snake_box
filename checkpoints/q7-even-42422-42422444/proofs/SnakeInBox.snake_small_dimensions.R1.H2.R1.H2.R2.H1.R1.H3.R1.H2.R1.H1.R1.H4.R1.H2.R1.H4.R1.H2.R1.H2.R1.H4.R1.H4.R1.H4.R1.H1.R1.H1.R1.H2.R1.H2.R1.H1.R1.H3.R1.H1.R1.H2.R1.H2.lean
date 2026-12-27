import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s38052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522861) (lf 8191264183819008819232) (lf 57349)) (node (lf 87046200935750735069642768) (lf 12482723864) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8486430125394151096454) (lf 8412724206189379584058) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15504007363) (lf 1044931879700398088) (lf 15504007363) (lf 15504007363))) (node (node (lf 79791760605869320014209030) (lf 3408231) (lf 909828291610361904) (lf 79791760605869320014209030)) (node (lf 3959808043) (lf 1117024657037197336) (lf 3959808043) (lf 3959808043)) (node (lf 130306155323595) (lf 8855473093253559795784) (lf 130306155323595) (lf 130306155323595)) (node (lf 61030076801099) (lf 7305631306099873546252) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 11879456909) (lf 136348770959384) (lf 11879456909) (lf 11879456909)) (node (lf 12550856883) (lf 1035927976698888232) (lf 12550856883) (lf 12550856883)) (node (lf 132506252353681) (lf 9150612004428334268512) (lf 132506252353681) (lf 132506252353681)) (node (lf 1657386792527724592) (lf 7674566191972782178324) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 50031738707987) (lf 14362402902) (lf 50031738707987) (lf 50031738707987)) (node (lf 1581121) (lf 102266795671606) (lf 1581121) (lf 1581121)) (node (lf 6510321755) (lf 5903624711100845686792) (lf 6510321755) (lf 6510321755)) (node (lf 3350935) (lf 7674728322658879438870) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597573) (lf 3408193) (lf 7305703376888051138596) (lf 1597573)) (node (lf 1335331) (lf 1053947873035026456) (lf 1335331) (lf 1335331)) (node (lf 128106595147973) (lf 8855337980866691924032) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474179749) (lf 1044943974328483848) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1155085) (lf 3482023) (lf 909835988728627270) (lf 1155085)) (node (lf 4093992997) (lf 102265050841116) (lf 4093992997) (lf 4093992997)) (node (lf 5436465227) (lf 9150566957436944203852) (lf 5436465227) (lf 5436465227)) (node (lf 1062978719843958954) (lf 7453277316283856453644) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 12013707411) (lf 109960223064104) (lf 12013707411) (lf 12013707411)) (node (lf 1396180759362289686) (lf 12885426216) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1761367) (lf 720652914447876108) (lf 1761367) (lf 1761367)) (node (lf 1007735) (lf 7453367392674450538516) (lf 1007735) (lf 1007735))) (node (node (lf 8043618171440365453450) (lf 1053962168901124186) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5033746499) (lf 9150485880549023481910) (lf 5033746499) (lf 5033746499)) (node (lf 52232909938767) (lf 6124994647185017716744) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244303) (lf 7231844337501482516506) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409392645) (lf 3375437) (lf 7305703377987562766374) (lf 1409392645)) (node (lf 1351717) (lf 1080976068271767576) (lf 1351717) (lf 1351717)) (node (lf 58829174317131) (lf 8855401031261475225664) (lf 58829174317131) (lf 58829174317131)) (node (lf 128108608643271) (lf 828743704692031500) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 385055) (lf 3219847) (lf 1044949476315889738) (lf 385055)) (node (lf 7449468971) (lf 8855301932278463594524) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 131955757547606) (lf 16040714443) (lf 16040714443)) (node (lf 16175177957) (lf 1044946173620207628) (lf 16175177957) (lf 16175177957))) (node (node (lf 1237015) (lf 1053942377691824182) (lf 1237015) (lf 1237015)) (node (lf 136902151184567) (lf 1008918473160097832) (lf 136902151184567) (lf 136902151184567)) (node (lf 999917328870719638) (lf 909818392448942118) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147495) (lf 7231844335302459260950) (lf 8121147495) (lf 8121147495))) (node (node (lf 88521223348365) (lf 864776894657298456) (lf 88521223348365) (lf 88521223348365)) (node (lf 11953832472922519257092) (lf 9150639002936354357302) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 122610245099679) (lf 6493974564656153624584) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162395) (lf 828759098794573850) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1105927) (lf 3539291) (lf 1044946175365038118) (lf 1105927)) (node (lf 88859811120685952419553286) (lf 1080983764853276696) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129207314768067) (lf 117661166649416) (lf 129207314768067) (lf 129207314768067)) (node (lf 128108608659657) (lf 1044917586317459468) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1695903) (lf 100064618266648) (lf 1695903) (lf 1695903)) (node (lf 62126769446953) (lf 8855419025868775440412) (lf 62126769446953) (lf 62126769446953)) (node (lf 101553901350691461298487312) (lf 136354743648356) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507192090799) (lf 6125012668180596998164) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 18143619768341) (lf 1116998270033264704) (lf 18143619768341) (lf 18143619768341)) (node (lf 4094124061) (lf 1053959967663112232) (lf 4094124061) (lf 4094124061)) (node (lf 50033349713947) (lf 936859781019861066) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007677) (lf 7453250300183650320406) (lf 1007677) (lf 1007677))) (node (node (lf 10805829787) (lf 119852807553048) (lf 10805829787) (lf 10805829787)) (node (lf 56630687899719) (lf 9150503897146556252218) (lf 56630687899719) (lf 56630687899719)) (node (lf 123709890896033) (lf 6272640657369000624136) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227943) (lf 1044926383752790048) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548869) (lf 3359031) (lf 1071984265401319456) (lf 548869)) (node (lf 123705863954589) (lf 1035930175722176536) (lf 123705863954589) (lf 123705863954589)) (node (lf 1646665) (lf 9150611983537613340730) (lf 1646665) (lf 1646665)) (node (lf 8634112179769926238370) (lf 909828288926007304) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 900799099506311300) (lf 3391851) (lf 7453367408067613327408) (lf 900799099506311300)) (node (lf 129204361715875) (lf 900805692213231644) (lf 129204361715875) (lf 129204361715875)) (node (lf 114912724033677) (lf 117661435084876) (lf 114912724033677) (lf 114912724033677)) (node (lf 109412288176133265261609002) (lf 6272631652368769122316) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 14026940553) (lf 900805696709787676) (lf 14026940553) (lf 14026940553)) (node (lf 12550824083) (lf 900822184887795752) (lf 12550824083) (lf 12550824083)) (node (lf 8855446076609906966672) (lf 8855491123045232099428) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192074417) (lf 6493992585651732906004) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 85232590957988797898440714) (lf 15033491552) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1441187618913386528) (lf 9150422830154240180278) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6510321693) (lf 6493920521460625080328) (lf 6510321693) (lf 6510321693)) (node (lf 3178761) (lf 8191246163922941165590) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204363) (lf 3547567) (lf 909828290805055524) (lf 1204363)) (node (lf 3422871587) (lf 13422362648) (lf 3422871587) (lf 3422871587)) (node (lf 128106595147913) (lf 8486421113790339317824) (lf 128106595147913) (lf 128106595147913)) (node (lf 1044961022799544484) (lf 8191291192222633558024) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 5167620109) (lf 3391859) (lf 936859785516154954) (lf 5167620109)) (node (lf 4094042149) (lf 8486340029205837201436) (lf 4094042149) (lf 4094042149)) (node (lf 5302214727) (lf 8634103159368411021388) (lf 5302214727) (lf 5302214727)) (node (lf 7315742821) (lf 909828289194442764) (lf 7315742821) (lf 7315742821))) (node (node (lf 14161207443) (lf 1138728) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 1080969471201902632) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232641470535) (lf 792716006044074006) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007715) (lf 1044946174157078548) (lf 1007715) (lf 1007715))) (node (node (lf 18143888236557) (lf 1053965467436007520) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 119858981978166) (lf 14161584323) (lf 14161584323)) (node (lf 12913148743045081579550) (lf 7305586267904576503816) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3178773) (lf 1044923084815204378) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630814725) (lf 3211601) (lf 8781442903887011250214) (lf 4630814725)) (node (lf 6778298373) (lf 15033171992) (lf 6778298373) (lf 6778298373)) (node (lf 99739700883462732043010058) (lf 8634085138372831739968) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 128108608413863) (lf 7674512144379207122956) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187979) (lf 3441021) (lf 1187979) (lf 1187979)) (node (lf 1450159) (lf 8412634117704157593628) (lf 1450159) (lf 1450159)) (node (lf 1712209) (lf 126458467762266) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 6051207677487115059220) (lf 1957999) (lf 1957999))) (node (node (lf 47832447049751) (lf 900822189384204346) (lf 47832447049751) (lf 47832447049751)) (node (lf 33539064422427) (lf 1080976068271767592) (lf 33539064422427) (lf 33539064422427)) (node (lf 8120885321) (lf 101166881873968) (lf 8120885321) (lf 8120885321)) (node (lf 7986798647) (lf 6125057705276382412822) (lf 7986798647) (lf 7986798647))) (node (node (lf 720662262378037388) (lf 1026906483658555416) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125907840344261) (lf 105565599039546) (lf 125907840344261) (lf 125907840344261)) (node (lf 8265145767599913156766) (lf 7453205256490795139080) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326235) (lf 1044943975536443418) (lf 3326235) (lf 3326235)))) (node (node (node (lf 581639) (lf 3318163) (lf 1044931881982099498) (lf 581639)) (node (lf 1035923583015338118) (lf 1053965465221333016) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058123378647646346) (lf 126457259802696) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136905372803301) (lf 6493947545257412608012) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1140957193) (lf 196615) (lf 1140957193) (lf 1140957193)) (node (lf 105564995960976) (lf 8634085118581622439964) (lf 105564995960976) (lf 105564995960976)) (node (lf 132505178595533) (lf 136355146301546) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194287) (lf 7231817312605183361044) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214797335) (lf 13422911560) (lf 2214797335) (lf 2214797335)) (node (lf 12953542831) (lf 1035947767908483112) (lf 12953542831) (lf 12953542831)) (node (lf 104576584816600607743361050) (lf 5903588682303826657288) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14020074998952721350716) (lf 7305703369191469744150) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 10671579287) (lf 131948911853592) (lf 10671579287) (lf 10671579287)) (node (lf 98530627489893313900199942) (lf 125356808634426) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709957996704) (lf 7453232278088559411208) (lf 123709957996704) (lf 123709957996704)) (node (lf 3375401) (lf 7305703374689027883040) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 286739) (lf 3359035) (lf 7453232293481722200100) (lf 286739)) (node (lf 123708011454621) (lf 900825483422728216) (lf 123708011454621) (lf 123708011454621)) (node (lf 5436416071) (lf 9150639005135377612858) (lf 5436416071) (lf 5436416071)) (node (lf 13134604257418382180388) (lf 7453367386077380771848) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 106507) (lf 3244399) (lf 8191246178216592326704) (lf 106507)) (node (lf 1053937981793255562) (lf 1008892084880736284) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 130305886822541) (lf 126457528238156) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900334283) (lf 6494001588452941152268) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 7674638256168252833928) (lf 981870490002604060) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416491669) (lf 981886979388424232) (lf 12416491669) (lf 12416491669)) (node (lf 6107619411) (lf 9150666050922397696102) (lf 6107619411) (lf 6107619411)) (node (lf 132506789224625) (lf 7453232284685629177876) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 120407194837147) (lf 16107266160) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526433) (lf 8486367065097252634678) (lf 12953526433) (lf 12953526433)) (node (lf 14832853149) (lf 7453151213295266594824) (lf 14832853149) (lf 14832853149)) (node (lf 3293449) (lf 1044946174291296278) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3211591) (lf 7674737337554715590692) (lf 1597587)) (node (lf 12013838499) (lf 1035937872303685656) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035209) (lf 117660629778496) (lf 128107132035209) (lf 128107132035209)) (node (lf 56631493189671) (lf 1071984263790706696) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 702640716170477700) (lf 3252619) (lf 8191246189211708604484) (lf 702640716170477700)) (node (lf 11068532865974057385996) (lf 7379562406379015110684) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 7449731143) (lf 8855491109851092566092) (lf 7449731143) (lf 7449731143)) (node (lf 7584194637) (lf 7453367388276404027404) (lf 7584194637) (lf 7584194637))) (node (node (lf 1220629) (lf 125353654517800) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 963880277192015912) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976631495) (lf 909811794976522266) (lf 122609976631495) (lf 122609976631495)) (node (lf 679987) (lf 7305604289999667413014) (lf 679987) (lf 679987))) (node (node (lf 85837127663781805736280084) (lf 1080989263955099748) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15235342531) (lf 128655075131446) (lf 15235342531) (lf 15235342531)) (node (lf 123710025195679) (lf 5903651732698609958920) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326229) (lf 7453223280784909303834) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221568645) (lf 3195219) (lf 7305793449980110340134) (lf 13221568645)) (node (lf 125355399856260) (lf 16107044888) (lf 125355399856260) (lf 125355399856260)) (node (lf 113813212455107) (lf 9150611986836148224064) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407143297191) (lf 5682272791614206427148) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695889) (lf 3383707) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 117658213859356) (lf 16040452267) (lf 16040452267)) (node (lf 53331750412361) (lf 125359358771296) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503521126143666995246) (lf 828744804740546580) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 84023517546408279848181766) (lf 1080966174479351866) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11585104750433446215706) (lf 15033172008) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 6510157849) (lf 936845487368699952) (lf 6510157849) (lf 6510157849)) (node (lf 2040040) (lf 7453223278585886048278) (lf 2040040) (lf 2040040))) (node (node (lf 990879889489035404) (lf 1116978477548142616) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 918844288368394372) (lf 8486367067296275890234) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332689952801) (lf 6272631650169745866760) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178785) (lf 1044949473094664218) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1630343) (lf 3514795) (lf 7453367404769078444074) (lf 1630343)) (node (lf 26940786663461) (lf 1053967664244621336) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921869) (lf 8265105225299742343240) (lf 44535388921869) (lf 44535388921869)) (node (lf 9150666052579048063176) (lf 7453178237092054122508) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 2214731785) (lf 117656804573208) (lf 2214731785) (lf 2214731785)) (node (lf 1080969475564880016) (lf 9150620974244193681436) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 132505178579145) (lf 9150639020528540401750) (lf 132505178579145) (lf 132505178579145)) (node (lf 16040911055) (lf 6051252713483388846100) (lf 16040911055) (lf 16040911055))) (node (node (lf 1677893641) (lf 1026930675263766600) (lf 1677893641) (lf 1677893641)) (node (lf 1581231) (lf 1080987063388209192) (lf 1581231) (lf 1581231)) (node (lf 122610245001371) (lf 6493884492663606050824) (lf 122610245001371) (lf 122610245001371)) (node (lf 1949918) (lf 1044931880639922198) (lf 1949918) (lf 1949918))) (node (node (lf 14966579351) (lf 900819985864507416) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768159698950) (lf 136351925076026) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181475939) (lf 7231889363602151653384) (lf 7181475939) (lf 7181475939)) (node (lf 3162411) (lf 8781442900588476366880) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 7453250307880231714852) (lf 1106053)) (node (lf 1008911880453079196) (lf 981890277923356696) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 44535120437257) (lf 7896107289032050409536) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307497681061) (lf 8781532959386884407304) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1155211) (lf 3375473) (lf 1044946176036126768) (lf 1155211)) (node (lf 3288686629) (lf 100066027552796) (lf 3288686629) (lf 3288686629)) (node (lf 8707854109071898132620) (lf 9150548943038434689100) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 129207851638955) (lf 828755799320117260) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1812127763) (lf 1053928084040663068) (lf 1812127763) (lf 1812127763)) (node (lf 12349374612) (lf 1080966172666970152) (lf 12349374612) (lf 12349374612)) (node (lf 14430134419) (lf 936823497136144392) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367650955440) (lf 7453277320681902964756) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 120409073868947) (lf 1035945571099918422) (lf 120409073868947) (lf 120409073868947)) (node (lf 1597507) (lf 8265042165009354391606) (lf 1597507) (lf 1597507)) (node (lf 1008927827197264028) (lf 8781316786604770230280) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3244301) (lf 6125039693076896153626) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3342663) (lf 6494019617145101828134) (lf 872488965)) (node (lf 15235080355) (lf 1008918473160097816) (lf 15235080355) (lf 15235080355)) (node (lf 1044945627757707400) (lf 126456722931776) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13208400242012121219110) (lf 6051198665889813790732) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 918820095354028164) (lf 3449251) (lf 1044946177512521798) (lf 918820095354028164)) (node (lf 3288719403) (lf 8043645193033766928412) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 123159664394326) (lf 14966989007) (lf 14966989007)) (node (lf 893005) (lf 8191246158425383026700) (lf 893005) (lf 893005))) (node (node (lf 1243008891927830532) (lf 963870384875814966) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 12282290327) (lf 1080973869248479272) (lf 12282290327) (lf 12282290327)) (node (lf 122060220809414) (lf 909817292534661156) (lf 122060220809414) (lf 122060220809414)) (node (lf 1728691) (lf 6125039690877872898070) (lf 1728691) (lf 1728691))) (node (node (lf 88521223397517) (lf 1117024658312331376) (lf 88521223397517) (lf 88521223397517)) (node (lf 1613893) (lf 8486466144289054965814) (lf 1613893) (lf 1613893)) (node (lf 15101321423) (lf 6493947543058389352456) (lf 15101321423) (lf 15101321423)) (node (lf 3277079) (lf 6494019610548032061466) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074183301) (lf 3391835) (lf 7674737338654227218470) (lf 11074183301)) (node (lf 56628540153895) (lf 1035945568885194776) (lf 56628540153895) (lf 56628540153895)) (node (lf 129206375243971) (lf 9150666030031676768320) (lf 129206375243971) (lf 129206375243971)) (node (lf 1071984270166769830) (lf 7231799293808627335180) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1302663) (lf 85770966892568) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 128653330300956) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 136354475212896) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503516619794991923246) (lf 1044917586854330388) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 963857191810515078) (lf 12886007872) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12550758555) (lf 16107044904) (lf 12550758555) (lf 12550758555)) (node (lf 1549304248956157976) (lf 111063023394890) (lf 1549304248956157976) (lf 1549304248956157976)) (node (lf 1007723) (lf 7453232285785140805654) (lf 1007723) (lf 1007723))) (node (node (lf 6375612447) (lf 109955994943512) (lf 6375612447) (lf 6375612447)) (node (lf 1026932878649892996) (lf 109963645616186) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 12986944728738600452128) (lf 7453223270889304653832) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3293473) (lf 7453223284083444187168) (lf 3293473) (lf 3293473)))) (node (node (node (lf 79790579942186610048679940) (lf 3457381) (lf 1044946175633473578) (lf 79790579942186610048679940)) (node (lf 1333091880732508196) (lf 1080990361923141656) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 100344827939109294114947084) (lf 8486484168583169130568) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117024664621465800) (lf 6272613637970259607564) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 5436088337) (lf 128651921014808) (lf 5436088337) (lf 5436088337)) (node (lf 1499315) (lf 900819985864507432) (lf 1499315) (lf 1499315)) (node (lf 132505178579089) (lf 9150612001129799385178) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856716849) (lf 828750302298767380) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 32437673631771) (lf 981896878281670732) (lf 32437673631771) (lf 32437673631771)) (node (lf 1532063) (lf 1117019159478976552) (lf 1532063) (lf 1532063)) (node (lf 999920078253801626) (lf 7674476113383164837896) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227907) (lf 127555698081814) (lf 3227907) (lf 3227907))) (node (node (lf 53328528777241) (lf 1026920777309929496) (lf 53328528777241) (lf 53328528777241)) (node (lf 127007486189767) (lf 8486484160886587736122) (lf 127007486189767) (lf 127007486189767)) (node (lf 15772459235) (lf 7305703361494888349704) (lf 15772459235) (lf 15772459235)) (node (lf 3309867) (lf 1044942876427452448) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 90117) (lf 3178801) (lf 1044946174962384928) (lf 90117)) (node (lf 87046201075363972919820304) (lf 963872580610506776) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8486466154191170060422) (lf 8486511182484352008250) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15504007331) (lf 8781442887394336833544) (lf 15504007331) (lf 15504007331))) (node (node (lf 110510650499205) (lf 3424615) (lf 936849889374634032) (lf 110510650499205)) (node (lf 3959775267) (lf 819740897712603164) (lf 3959775267) (lf 3959775267)) (node (lf 121509793849541) (lf 9150620998433449492552) (lf 121509793849541) (lf 121509793849541)) (node (lf 61030076604459) (lf 7453205258689818394636) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14026940557) (lf 85771235426332) (lf 14026940557) (lf 14026940557)) (node (lf 12282388643) (lf 1080963973643681832) (lf 12282388643) (lf 12282388643)) (node (lf 8855446076609906966728) (lf 9150621011627589025888) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192107241) (lf 1044923084412551188) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 85231410240267290920763402) (lf 14362435670) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738221944865) (lf 7896044233139708969014) (lf 35738221944865) (lf 35738221944865)) (node (lf 6241869901) (lf 6051198663690790535176) (lf 6241869901) (lf 6241869901)) (node (lf 3449251) (lf 1044942875756363798) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1204359) (lf 3440961) (lf 7453277329477995986980) (lf 1204359)) (node (lf 2617548835) (lf 1080969471201902616) (lf 2617548835) (lf 2617548835)) (node (lf 110514274869385) (lf 9150485886046581620800) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307497435301) (lf 7674755336560062316552) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1946296333) (lf 3506545) (lf 936857586492899398) (lf 1946296333)) (node (lf 2885984269) (lf 8043618171436002656284) (lf 2885984269) (lf 2885984269)) (node (lf 5436465223) (lf 8634085144969901506636) (lf 5436465223) (lf 5436465223)) (node (lf 1071985919098699946) (lf 7674638245168773726220) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14161191059) (lf 109960491499560) (lf 14161191059) (lf 14161191059)) (node (lf 11437512780695877238806) (lf 981890277923356712) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376054855) (lf 675621316220600340) (lf 6376054855) (lf 6376054855)) (node (lf 974947) (lf 7674728321559367811092) (lf 974947) (lf 974947))) (node (node (lf 8043618172539877081226) (lf 1080983766665396314) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 6644359235) (lf 112162400469046) (lf 6644359235) (lf 6644359235)) (node (lf 12913153249393756520526) (lf 6493929528659879837704) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3260687) (lf 7305631313796454940698) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483134469) (lf 3457357) (lf 7453277330577507614758) (lf 2483134469)) (node (lf 55528088969251) (lf 1117004865827602456) (lf 55528088969251) (lf 55528088969251)) (node (lf 58829040083011) (lf 9150548936441364922432) (lf 58829040083011) (lf 58829040083011)) (node (lf 128108608643239) (lf 7231790286609372577804) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 647199) (lf 3375485) (lf 1071984268622544976) (lf 647199)) (node (lf 7449468967) (lf 9150449837458353291292) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 136353804124246) (lf 14966972615) (lf 14966972615)) (node (lf 16175177933) (lf 8781559983183671934988) (lf 16175177933) (lf 16175177933))) (node (node (lf 30238247673875) (lf 1116992772206690358) (lf 30238247673875) (lf 30238247673875)) (node (lf 16711688377) (lf 1026932871938015272) (lf 16711688377) (lf 16711688377)) (node (lf 6510272585) (lf 936839989810561062) (lf 6510272585) (lf 6510272585)) (node (lf 8121147479) (lf 7305631311597431685142) (lf 8121147479) (lf 8121147479))) (node (node (lf 121506840682645) (lf 900805692213133336) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926681079912863791333380) (lf 9150666024534118629430) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967070927) (lf 828750301493461000) (lf 14967070927) (lf 14967070927)) (node (lf 3195163) (lf 7453277323980437848090) (lf 3195163) (lf 3195163)))) (node (node (node (lf 73735) (lf 3162463) (lf 8781559997477323096102) (lf 73735)) (node (lf 88859811120685952352403462) (lf 1117012562409111576) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8043708269824413548682) (lf 119860189937736) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136905372803303) (lf 6051225687487578062860) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1695919) (lf 102263641554968) (lf 1695919) (lf 1695919)) (node (lf 91882494649641645491159056) (lf 9150566931048665137180) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 101553901350691461298454544) (lf 131956831289446) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194343) (lf 6272586620770541846548) (lf 16175194343) (lf 16175194343))) (node (node (lf 13745439023113) (lf 918844280247222279) (lf 13745439023113) (lf 13745439023113)) (node (lf 532541) (lf 1080981565829988392) (lf 532541) (lf 532541)) (node (lf 104576584825608357357961290) (lf 5460866824533992112136) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 893021) (lf 1044928582104989718) (lf 893021) (lf 893021))) (node (node (lf 10805829783) (lf 123151745089560) (lf 10805829783) (lf 10805829783)) (node (lf 47834057990211) (lf 117660227125306) (lf 47834057990211) (lf 47834057990211)) (node (lf 123709958095056) (lf 6494001586253917896712) (lf 123709958095056) (lf 123709958095056)) (node (lf 3260711) (lf 6494019613846566944800) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 155659) (lf 3408183) (lf 6272640672762163413028) (lf 155659)) (node (lf 123708011454623) (lf 1053944574500093976) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535120453701) (lf 8855473085556978401338) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 936849886690279432) (lf 1876069) (lf 1876069))) (node (node (lf 109960357789828) (lf 3441003) (lf 7674728336952530599984) (lf 109960357789828)) (node (lf 129205167055019) (lf 918820090991149084) (lf 129205167055019) (lf 129205167055019)) (node (lf 121510062301325) (lf 119860458373196) (lf 121510062301325) (lf 121510062301325)) (node (lf 109412288167125515646877738) (lf 6493992581253686394892) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 11879587985) (lf 918820095219302428) (lf 11879587985) (lf 11879587985)) (node (lf 12416606373) (lf 918836583665713192) (lf 12416606373) (lf 12416606373)) (node (lf 8855446076609906933904) (lf 9150639028225121796196) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507057856721) (lf 7453223277486374420500) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 85232590957989897410068490) (lf 15033524320) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926222913568) (lf 7379562420672666271798) (lf 175926222913568) (lf 175926222913568)) (node (lf 6241755165) (lf 828743704423596040) (lf 6241755165) (lf 6241755165)) (node (lf 3211529) (lf 1044943975268007958) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3195205) (lf 127555698196516) (lf 1335435)) (node (lf 6644097059) (lf 963880277192015896) (lf 6644097059) (lf 6644097059)) (node (lf 128107132035269) (lf 8633995066380284166208) (lf 128107132035269) (lf 128107132035269)) (node (lf 1062975421309026468) (lf 1044949471886704648) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 81000833945388945089052676) (lf 3424627) (lf 127556906319946) (lf 81000833945388945089052676)) (node (lf 3288637453) (lf 8633913981795782049820) (lf 3288637453) (lf 3288637453)) (node (lf 6375989323) (lf 8855464088253328293964) (lf 6375989323) (lf 6375989323)) (node (lf 7315742797) (lf 936849886958714892) (lf 7315742797) (lf 7315742797))) (node (node (lf 12013756563) (lf 117656804573224) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957911) (lf 1116998268757737512) (lf 101717107957911) (lf 101717107957911)) (node (lf 65427317907527) (lf 127553416159254) (lf 65427317907527) (lf 65427317907527)) (node (lf 1007667) (lf 5903651740395191353366) (lf 1007667) (lf 1007667))) (node (node (lf 15944730714125) (lf 1117015861950873696) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 123157516910646) (lf 15235326147) (lf 15235326147)) (node (lf 123710025195735) (lf 7453160220494521352200) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195157) (lf 6125057707475405668378) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9463472261) (lf 3244369) (lf 891813892429758502) (lf 9463472261)) (node (lf 10773348921001831055364) (lf 15301640216) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99740291179273090748661770) (lf 8855446067257749012544) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407143526599) (lf 8191020978444014092300) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187975) (lf 3473789) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 8486421093999130017820) (lf 16040468655) (lf 16040468655)) (node (lf 44535523156041) (lf 128657491050586) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856929895) (lf 6124994653782087483412) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 84022336846697872777953286) (lf 12483387450) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 32439015923739) (lf 1117004865827602472) (lf 32439015923739) (lf 32439015923739)) (node (lf 5839069209) (lf 882802292242808880) (lf 5839069209) (lf 5839069209)) (node (lf 7986667575) (lf 6272631657866327261206) (lf 7986667575) (lf 7986667575))) (node (node (lf 990879889489084564) (lf 1035913683047514136) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125907571875973) (lf 8043645209526441345082) (lf 125907571875973) (lf 125907571875973)) (node (lf 1843297) (lf 7674566185375712411656) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 7674755346455666966554) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122439) (lf 3342687) (lf 909828291207708714) (lf 1122439)) (node (lf 1035927981061849222) (lf 1080987063388209176) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058124478159274122) (lf 128656283091016) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132506789388489) (lf 828747003226963980) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2214731789) (lf 1105944) (lf 2214731789) (lf 2214731789)) (node (lf 131954281685166) (lf 8855446047466539712540) (lf 131954281685166) (lf 131954281685166)) (node (lf 123709085573321) (lf 136355548954736) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040943847) (lf 7305604288900155785236) (lf 16040943847) (lf 16040943847))) (node (node (lf 1677910025) (lf 963880280480464968) (lf 1677910025) (lf 1677910025)) (node (lf 12953542815) (lf 1053962166686400552) (lf 12953542815) (lf 12953542815)) (node (lf 122610379350219) (lf 6051162634893771505672) (lf 122610379350219) (lf 122610379350219)) (node (lf 1941725) (lf 7453277321781414592534) (lf 1941725) (lf 1941725))) (node (node (lf 1302683) (lf 136347495235608) (lf 1302683) (lf 1302683)) (node (lf 98531217785703672605851654) (lf 126456320278586) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709823778976) (lf 7674593206973476683784) (lf 123709823778976) (lf 123709823778976)) (node (lf 3408169) (lf 7453277327278972731424) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 548883) (lf 3391803) (lf 1044926384021225508) (lf 548883)) (node (lf 123708011454609) (lf 918839882200645656) (lf 123708011454609) (lf 123708011454609)) (node (lf 44535120453641) (lf 9150666026733141884986) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307766132963) (lf 7674728314962298044424) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 221195) (lf 3285391) (lf 1044943977012838448) (lf 221195)) (node (lf 1053944579064422538) (lf 1080949679992406044) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8707854109071898132676) (lf 128656551526476) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407411962059) (lf 7305658327697637818380) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1204243) (lf 1008892087766876188) (lf 1204243) (lf 1204243)) (node (lf 12349489316) (lf 1008908577555300392) (lf 12349489316) (lf 12349489316)) (node (lf 12470404365078690807826) (lf 9150666053121420951658) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1085498367919587536) (lf 1044926382947483668) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 102814874558611) (lf 16644104312) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953460897) (lf 9150449851752004452406) (lf 12953460897) (lf 12953460897)) (node (lf 15101305037) (lf 7674512142180183867400) (lf 15101305037) (lf 15101305037)) (node (lf 3326217) (lf 8781559988681230073878) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597603) (lf 3227975) (lf 7674755351953225105444) (lf 1597603)) (node (lf 15235063971) (lf 1053952271081603096) (lf 15235063971) (lf 15235063971)) (node (lf 1044949476249747652) (lf 119859653066816) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 61029808136231) (lf 5534689831825006821388) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7526974222789667537028) (lf 3375481) (lf 1044943978355015748) (lf 7526974222789667537028)) (node (lf 11068532865973654683660) (lf 7527136358968959959068) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 7449862223) (lf 9150639015030982262860) (lf 7449862223) (lf 7449862223)) (node (lf 925805) (lf 1044942875085275148) (lf 925805) (lf 925805))) (node (node (lf 10182728842672787832836) (lf 128652189450280) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12282388647) (lf 1008916274136809512) (lf 12282388647) (lf 12282388647)) (node (lf 122609976631447) (lf 909811795379175450) (lf 122609976631447) (lf 122609976631447)) (node (lf 111830139851395718072385586) (lf 7453178242589612261398) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85837127663780156267462668) (lf 1080992562489983082) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14161633475) (lf 131953610063926) (lf 14161633475) (lf 14161633475)) (node (lf 123710025162959) (lf 6051225685288554807304) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162391) (lf 6272640667264605274138) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000375941) (lf 3277145) (lf 7453367402570055188518) (lf 10000375941)) (node (lf 1368103) (lf 16643981336) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 9150620994035402981440) (lf 120410416455883) (lf 120410416455883)) (node (lf 1071984270166999238) (lf 6051207673089068548108) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1302667) (lf 85771235328007) (lf 1302667) (lf 1302667)) (node (lf 1433767) (lf 119857237147676) (lf 1433767) (lf 1433767)) (node (lf 62127843434569) (lf 126458870415456) (lf 62127843434569) (lf 62127843434569)) (node (lf 110620845065368920025317422) (lf 7305586274501646270484) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 84023517546408279781031942) (lf 1116994971498381370) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 94905178115550791936065562) (lf 15301640232) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8120967193) (lf 936845487771353136) (lf 8120967193) (lf 8120967193)) (node (lf 16712007864) (lf 1044925283570057238) (lf 16712007864) (lf 16712007864))) (node (node (lf 1302559) (lf 100059182333976) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 8633941019886220738618) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510321697) (lf 6493992579054663139336) (lf 6510321697) (lf 6510321697)) (node (lf 3211553) (lf 6125057710773940551712) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1122313) (lf 3375461) (lf 7453376411968333201450) (lf 1122313)) (node (lf 22542605918217) (lf 1080989262411497496) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 8486466154184659615816) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621465828) (lf 7674539165976971395084) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 3288473609) (lf 119855827861528) (lf 3288473609) (lf 3288473609)) (node (lf 131954281685136) (lf 9150638988642703196188) (lf 131954281685136) (lf 131954281685136)) (node (lf 114912724066449) (lf 9150666042126304673878) (lf 114912724066449) (lf 114912724066449)) (node (lf 16040911023) (lf 6125039689778361270292) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214797321) (lf 1053952273028038728) (lf 2214797321) (lf 2214797321)) (node (lf 1581215) (lf 1117015860944044072) (lf 1581215) (lf 1581215)) (node (lf 120410684874907) (lf 7231754255613330292744) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162371) (lf 891813891356016662) (lf 3162371) (lf 3162371))) (node (node (lf 1826975) (lf 12214255640) (lf 1826975) (lf 1826975)) (node (lf 118210990497987) (lf 8043744288718243676218) (lf 118210990497987) (lf 118210990497987)) (node (lf 6778806339) (lf 7453250292487068925960) (lf 6778806339) (lf 6778806339)) (node (lf 3195179) (lf 891813892027105312) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 1044928583044513828) (lf 1138821)) (node (lf 8265006124671624773776) (lf 1008911876090232856) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4899512329) (lf 8265042170506912530496) (lf 4899512329) (lf 4899512329)) (node (lf 125909316706469) (lf 7453376393276635529224) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1269899) (lf 3408241) (lf 8781560002974881234992) (lf 1269899)) (node (lf 4094042155) (lf 7896026204447548293148) (lf 4094042155) (lf 4094042155)) (node (lf 8707854107422429315212) (lf 8412697194487219961932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1071986469458690250) (lf 7453250294686092181516) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 5570256915) (lf 1080949681804935196) (lf 5570256915) (lf 5570256915)) (node (lf 1499191) (lf 1116994970222805032) (lf 1499191) (lf 1499191)) (node (lf 14698569923) (lf 666609718516678668) (lf 14698569923) (lf 14698569923)) (node (lf 1085497268139327664) (lf 1044931880505704468) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 6862900449933387776138) (lf 1117010364392734806) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4765294659) (lf 8486403093894271664182) (lf 4765294659) (lf 4765294659)) (node (lf 1826911) (lf 5682272789415183171592) (lf 1826911) (lf 1826911)) (node (lf 3260685) (lf 6272613645666841002010) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409359877) (lf 3195211) (lf 7453250308979743342630) (lf 1409359877)) (node (lf 12013887651) (lf 1026932871938015256) (lf 12013887651) (lf 12013887651)) (node (lf 1044949476249747592) (lf 128655746220096) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13208400238163494748198) (lf 6124985642184786214924) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 253969) (lf 3473785) (lf 8191291226307494019142) (lf 253969)) (node (lf 3288719399) (lf 8412580074508629049372) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 125358687682646) (lf 16040730831) (lf 16040730831)) (node (lf 16175177963) (lf 1044943974596919308) (lf 16175177963) (lf 16175177963))) (node (node (lf 10537312403) (lf 981884783653765174) (lf 10537312403) (lf 10537312403)) (node (lf 828762948696850582) (lf 1117002666804314152) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122060220809366) (lf 909817292937314340) (lf 122060220809366) (lf 122060220809366)) (node (lf 15168323762) (lf 6272613643467817746454) (lf 15168323762) (lf 15168323762))) (node (node (lf 121506840682651) (lf 85764591550488) (lf 121506840682651) (lf 121506840682651)) (node (lf 55530505150531) (lf 9150593966940080570422) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101321375) (lf 7453178234893030866952) (lf 15101321375) (lf 15101321375)) (node (lf 3293463) (lf 7453250302382673575962) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221666949) (lf 3440987) (lf 1044943976341749798) (lf 13221666949)) (node (lf 56628540203047) (lf 1080981565829988376) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314784459) (lf 112163608428616) (lf 129207314784459) (lf 129207314784459)) (node (lf 1071983720075411622) (lf 7305586270103599759372) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1433735) (lf 85771235328024) (lf 1433735) (lf 1433735)) (node (lf 4362477609) (lf 131951865233436) (lf 4362477609) (lf 4362477609)) (node (lf 62128917192777) (lf 126459138850916) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192090855) (lf 8781325800401094754324) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 963870385950048390) (lf 12886040640) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 102816283967642) (lf 16643981352) (lf 102816283967642) (lf 102816283967642)) (node (lf 1794139) (lf 111063023444042) (lf 1794139) (lf 1794139)) (node (lf 1007707) (lf 7674593214670058078230) (lf 1007707) (lf 1007707))) (node (node (lf 2080595991) (lf 112155286634520) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 112162668904506) (lf 1630279) (lf 1630279)) (node (lf 123710025212113) (lf 7674584199774221926408) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195173) (lf 6494001599448057430048) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79791760533807327459983364) (lf 3506533) (lf 8781559999676346351658) (lf 79791760533807327459983364)) (node (lf 1333088032240467976) (lf 1117019159478976536) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 100344827939107644646129676) (lf 8634085142770878251080) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1117024664621449416) (lf 6493974566855176880140) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 5436219409) (lf 128652189450264) (lf 5436219409) (lf 5436219409)) (node (lf 1532083) (lf 918834384642424872) (lf 1532083) (lf 1532083)) (node (lf 132506252353737) (lf 9150621008329054142554) (lf 132506252353737) (lf 132506252353737)) (node (lf 1657386792662171728) (lf 7231844334202947633172) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 32437539397651) (lf 1026932874555457612) (lf 32437539397651) (lf 32437539397651)) (node (lf 1499311) (lf 1117021358502264872) (lf 1499311) (lf 1499311)) (node (lf 990912328639266970) (lf 1044912088490803208) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3252619) (lf 1071957876451164182) (lf 3252619) (lf 3252619))) (node (node (lf 53330676293661) (lf 1080963973643681816) (lf 53330676293661) (lf 53330676293661)) (node (lf 127008023060679) (lf 8634058113476532584506) (lf 127008023060679) (lf 127008023060679)) (node (lf 15369789635) (lf 7453277314084833198088) (lf 15369789635) (lf 15369789635)) (node (lf 3326251) (lf 7674737335355692335136) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 155653) (lf 3244337) (lf 8781559994178788212768) (lf 155653)) (node (lf 87046201075363972919787536) (lf 981886979388424216) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8486466157489772093574) (lf 8634085135074296856634) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15772442819) (lf 882806691161735176) (lf 15772442819) (lf 15772442819))) (node (node (lf 79174032212100) (lf 3457383) (lf 127555698294832) (lf 79174032212100)) (node (lf 7181131819) (lf 837755296490520604) (lf 7181131819) (lf 7181131819)) (node (lf 121510062301381) (lf 8855491107652069310536) (lf 121510062301381) (lf 121510062301381)) (node (lf 58830516477995) (lf 7674566187574735667212) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10805715081) (lf 819740903416971292) (lf 10805715081) (lf 10805715081)) (node (lf 12282388627) (lf 1116992771199516712) (lf 12282388627) (lf 12282388627)) (node (lf 8265082710607389065360) (lf 9150666047623862812768) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507192107217) (lf 6125057704176870785044) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 85232590831888008332066826) (lf 14630838362) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223011888) (lf 8043618185729653817398) (lf 175926223011888) (lf 175926223011888)) (node (lf 6241869853) (lf 6124985639985762959368) (lf 6241869853) (lf 6241869853)) (node (lf 3482023) (lf 7453376400973216923670) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335431) (lf 3473729) (lf 7674638258362913259556) (lf 1335431)) (node (lf 2885984291) (lf 1116998268757737496) (lf 2885984291) (lf 2885984291)) (node (lf 128107132035271) (lf 112163071557696) (lf 128107132035271) (lf 128107132035271)) (node (lf 1062977070778040516) (lf 8191264170624869285896) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 5167521805) (lf 3539313) (lf 999907981276201030) (lf 5167521805)) (node (lf 4093992973) (lf 8264979100320919928860) (lf 4093992973) (lf 4093992973)) (node (lf 6376005711) (lf 8855446073854818779212) (lf 6376005711) (lf 6376005711)) (node (lf 1941613) (lf 1044931879968833548) (lf 1941613) (lf 1941613))) (node (node (lf 10403111059) (lf 112159514787880) (lf 10403111059) (lf 10403111059)) (node (lf 1396180759362191382) (lf 1008911876090232872) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 6376054807) (lf 738672810515529750) (lf 6376054807) (lf 6376054807)) (node (lf 974931) (lf 1044942875622146068) (lf 974931) (lf 974931))) (node (node (lf 1286173) (lf 1117012563684425818) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 9150503894947532996662) (lf 13356277955) (lf 13356277955)) (node (lf 105784551419033653416149022) (lf 828744803935240200) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293455) (lf 7453205266386399789082) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630618117) (lf 3490125) (lf 7674638259462424887334) (lf 4630618117)) (node (lf 6778298403) (lf 14362001432) (lf 6778298403) (lf 6778298403)) (node (lf 58829979623499) (lf 9150566950839874437184) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407277777095) (lf 7305577262904345001996) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 647215) (lf 3391869) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 109961632350236) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 123159932829786) (lf 16040714439) (lf 16040714439)) (node (lf 15906676941) (lf 1044949472155140108) (lf 15906676941) (lf 15906676941))) (node (node (lf 30238650343447) (lf 1116992772475125814) (lf 30238650343447) (lf 30238650343447)) (node (lf 136352328261814) (lf 1035940071326973992) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120967255) (lf 909820591069544490) (lf 8120967255) (lf 8120967255)) (node (lf 8121147447) (lf 7453205264187376533526) (lf 8121147447) (lf 8121147447))) (node (node (lf 121506840682637) (lf 10469212184) (lf 121506840682637) (lf 121506840682637)) (node (lf 125907571876035) (lf 7379562422871689527354) (lf 125907571876035) (lf 125907571876035)) (node (lf 14967038159) (lf 7231844327605877866504) (lf 14967038159) (lf 14967038159)) (node (lf 3244315) (lf 909828290133966874) (lf 3244315) (lf 3244315)))) (node (node (node (lf 188423) (lf 3211615) (lf 1044949473899970598) (lf 188423)) (node (lf 127005875298467) (lf 1026943867054456856) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634004080183119200394) (lf 123158724870216) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789404873) (lf 6125012663782550487052) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7600842271574581133446) (lf 105562176487448) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132504104607919) (lf 8412724189696705167388) (lf 132504104607919) (lf 132504104607919)) (node (lf 114912858317001) (lf 136354877866086) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192058063) (lf 6493947549655459119124) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1677910037) (lf 918844284475113544) (lf 1677910037) (lf 1677910037)) (node (lf 4362575901) (lf 1117010363385823272) (lf 4362575901) (lf 4362575901)) (node (lf 104576584825608357357961242) (lf 5534653800828964536328) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 892989) (lf 828759098526138390) (lf 892989) (lf 892989))) (node (node (lf 1319071) (lf 126450682626072) (lf 1319071) (lf 1319071)) (node (lf 56630151012419) (lf 119859250413626) (lf 56630151012419) (lf 56630151012419)) (node (lf 123709958095008) (lf 7231871349203642138632) (lf 123709958095008) (lf 123709958095008)) (node (lf 3309863) (lf 7453250305681208459296) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286731) (lf 3424567) (lf 7231871364596804927524) (lf 286731)) (node (lf 106113677893777) (lf 1080966172666970136) (lf 106113677893777) (lf 106113677893777)) (node (lf 4899528773) (lf 9150620990736868098106) (lf 4899528773) (lf 4899528773)) (node (lf 13134604257418382426180) (lf 127555697967112) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 109960827576454) (lf 3457387) (lf 7453376415266868084784) (lf 109960827576454)) (node (lf 129205167022243) (lf 10469310492) (lf 129205167022243) (lf 129205167022243)) (node (lf 130306155323533) (lf 123158993305676) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407546245323) (lf 7453223273088327909388) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14027071633) (lf 10470088732) (lf 14027071633) (lf 14027071633)) (node (lf 12416606357) (lf 12482723880) (lf 12416606357) (lf 12416606357)) (node (lf 8855446076609772716176) (lf 9150666049822886068324) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507057856689) (lf 1044925283435839508) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 87421711769747) (lf 15704612970) (lf 87421711769747) (lf 87421711769747)) (node (lf 1441187618913386528) (lf 7527136373262611120182) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15101305051) (lf 7231790284410349322248) (lf 15101305051) (lf 15101305051)) (node (lf 3227913) (lf 7674755344256643710998) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597579) (lf 3227973) (lf 7305793448880598712356) (lf 1597579)) (node (lf 11208532131) (lf 981894675969933336) (lf 11208532131) (lf 11208532131)) (node (lf 114912455598217) (lf 8855355995265201438784) (lf 114912455598217) (lf 114912455598217)) (node (lf 1062977070777794724) (lf 8781587002582412951560) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 112710479126669) (lf 3473779) (lf 1071967774337515594) (lf 112710479126669)) (node (lf 7315267597) (lf 8855274910680699322396) (lf 7315267597) (lf 7315267597)) (node (lf 7449731147) (lf 9150611993433217990732) (lf 7449731147) (lf 7449731147)) (node (lf 893035) (lf 127555697999884) (lf 893035) (lf 893035))) (node (node (lf 14161240211) (lf 119856096297000) (lf 14161240211) (lf 14161240211)) (node (lf 12416639143) (lf 918844280247222312) (lf 12416639143) (lf 12416639143)) (node (lf 52232641372183) (lf 747682208390889498) (lf 52232641372183) (lf 52232641372183)) (node (lf 811091) (lf 6272586621870053474326) (lf 811091) (lf 811091))) (node (node (lf 18143888187405) (lf 1053967666190827620) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624729795) (lf 125356540198966) (lf 13624729795) (lf 13624729795)) (node (lf 123710025195727) (lf 7674521149379438624776) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227925) (lf 6272631660065350516762) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10000343173) (lf 3293521) (lf 909828290939273254) (lf 10000343173)) (node (lf 15369281699) (lf 15435874328) (lf 15369281699) (lf 15369281699)) (node (lf 99740291233317385855918090) (lf 9150593972437638709312) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407143526567) (lf 1044916486805815308) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302673) (lf 3506557) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 8855355975473992138780) (lf 11745452199) (lf 11745452199)) (node (lf 53331750412365) (lf 131956025983066) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856929871) (lf 6272568606372032331796) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 84023517438318590189256710) (lf 981886982677020730) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11585104750433446281258) (lf 14362001448) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 8120885273) (lf 909823889604427824) (lf 8120885273) (lf 8120885273)) (node (lf 2039929) (lf 6493992586751244533782) (lf 2039929) (lf 2039929))) (node (node (lf 990879889489084556) (lf 1053928081825431576) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907840311429) (lf 8265006138411358617658) (lf 125907840311429) (lf 125907840311429)) (node (lf 6510338129) (lf 1044923083607244808) (lf 6510338129) (lf 6510338129)) (node (lf 3490077) (lf 1044946174559731738) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1237127) (lf 3408225) (lf 127555698245674) (lf 1237127)) (node (lf 1035927981531652230) (lf 1117015860944044056) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1679437) (lf 131954818023496) (lf 1679437) (lf 1679437)) (node (lf 136904835899593) (lf 7231817308207136849932) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3288473613) (lf 196619) (lf 3288473613) (lf 3288473613)) (node (lf 131953275027600) (lf 9150593952646429409308) (lf 131953275027600) (lf 131953275027600)) (node (lf 132505178595529) (lf 9150611998930776129622) (lf 132505178595529) (lf 132505178595529)) (node (lf 16040943823) (lf 7453178241490100633620) (lf 16040943823) (lf 16040943823))) (node (node (lf 18143619751945) (lf 981894679258415176) (lf 18143619751945) (lf 18143619751945)) (node (lf 1581243) (lf 1080983764853276712) (lf 1581243) (lf 1581243)) (node (lf 122610245066955) (lf 6124949611188743929864) (lf 122610245066955) (lf 122610245066955)) (node (lf 1933532) (lf 7674638250666331865110) (lf 1933532) (lf 1933532))) (node (node (lf 14966579355) (lf 837769590141796376) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821732469624815622) (lf 128655343566906) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859683) (lf 1044926382142177288) (lf 1859683) (lf 1859683)) (node (lf 3424553) (lf 7674638256163890004000) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 548899) (lf 3440955) (lf 6494019616045590200356) (lf 548899)) (node (lf 864779649745649808) (lf 12885426200) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 4899528713) (lf 7527172407557188288576) (lf 4899528713) (lf 4899528713)) (node (lf 128108474425541) (lf 8191237149027105013768) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 352267) (lf 3309935) (lf 7674755358550294872112) (lf 352267)) (node (lf 1053944578863022218) (lf 1116978477548240924) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8117504253868195217548) (lf 131955086458956) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407411962027) (lf 7453232280287582666764) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1543675923) (lf 1026906486276390940) (lf 1543675923) (lf 1543675923)) (node (lf 12349489300) (lf 1035930175722176552) (lf 12349489300) (lf 12349489300)) (node (lf 14698602707) (lf 675614719150833672) (lf 14698602707) (lf 14698602707)) (node (lf 1085498367919587504) (lf 6494019607249497178132) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 120407060603027) (lf 16644137080) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115288670369) (lf 7527172402059630149686) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101304989) (lf 8191020976244990836744) (lf 15101304989) (lf 15101304989)) (node (lf 3178765) (lf 1044957169407737878) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 8191264186018032074788) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 1080973869248479256) (lf 11476983971) (lf 11476983971)) (node (lf 936859236700815496) (lf 123158187999296) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 65427854647335) (lf 5682263784414951669772) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 918813498284261508) (lf 3408249) (lf 7674755369545411149892) (lf 918813498284261508)) (node (lf 11068532865974057336844) (lf 105563585773596) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 14027448523) (lf 9150666036628746534988) (lf 14027448523) (lf 14027448523)) (node (lf 7315693645) (lf 7453376395475658784780) (lf 7315693645) (lf 7315693645))) (node (node (lf 10182728842672787832836) (lf 136348502523944) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12282388631) (lf 1035937872303685672) (lf 12282388631) (lf 12282388631)) (node (lf 118211661586583) (lf 792721503199559712) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859795) (lf 1044919786011836438) (lf 1859795) (lf 1859795))) (node (node (lf 85837127663781805736230924) (lf 1080992562758418538) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15235375299) (lf 136351656640566) (lf 15235375299) (lf 15235375299)) (node (lf 15101321431) (lf 6125012661583527231496) (lf 15101321431) (lf 15101321431)) (node (lf 3211543) (lf 7453232287984164061210) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074117765) (lf 3342681) (lf 7674728331454972461094) (lf 11074117765)) (node (lf 30239321546787) (lf 1008923970718318616) (lf 30239321546787) (lf 30239321546787)) (node (lf 129206509478091) (lf 8855491103254022799424) (lf 129206509478091) (lf 129206509478091)) (node (lf 1071984270166999206) (lf 6272568601973985820684) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1433739) (lf 9328459783) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 123155772080156) (lf 16040452263) (lf 16040452263)) (node (lf 53331750395977) (lf 128657893703776) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503521126143666798638) (lf 7453160227091591118868) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 118209782145171) (lf 900825487650652224) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550824107) (lf 15435874344) (lf 12550824107) (lf 12550824107)) (node (lf 8120770585) (lf 127555160940592) (lf 8120770585) (lf 8120770585)) (node (lf 2039992) (lf 6494001593950499291158) (lf 2039992) (lf 2039992))) (node (node (lf 2214846491) (lf 102258474024984) (lf 2214846491) (lf 2214846491)) (node (lf 1026930679425286276) (lf 8855301948771138011194) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 53332555735073) (lf 7231862342004387381256) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244321) (lf 6272631663363885400096) (lf 3244321) (lf 3244321)))) (node (node (node (lf 40134926016521) (lf 3391845) (lf 7674755355251759988778) (lf 40134926016521)) (node (lf 26940786663433) (lf 1117018059967332376) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 8634040106774604464200) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110461640) (lf 6051252709085342334988) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5435957257) (lf 123154362794008) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 9150666010240467468316) (lf 1466419) (lf 1466419)) (node (lf 132506252353741) (lf 8634085152666482901082) (lf 132506252353741) (lf 132506252353741)) (node (lf 8855513644349823500462) (lf 6272613642368306118676) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10330320810210796666888) (lf 1053952273296474184) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1532087) (lf 1080989262411497512) (lf 1532087) (lf 1532087)) (node (lf 999920078253867210) (lf 7305541231908302716936) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3187075) (lf 909828289865531414) (lf 3187075) (lf 3187075))) (node (node (lf 1318945) (lf 963870381587218456) (lf 1318945) (lf 1318945)) (node (lf 127007083520195) (lf 8265123232001670463546) (lf 127007083520195) (lf 127007083520195)) (node (lf 7181492323) (lf 7674611221371986198536) (lf 7181492323) (lf 7181492323)) (node (lf 3244331) (lf 909828290536620064) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 8781415881189735350308) (lf 1204357)) (node (lf 1008911880453079184) (lf 1026926274868150296) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5436416009) (lf 8486403099391829803072) (lf 5436416009) (lf 5436416009)) (node (lf 130307766132933) (lf 7674737322161552801800) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1400971) (lf 3441009) (lf 909834889216999492) (lf 1400971)) (node (lf 3288686605) (lf 7084387479601361141788) (lf 3288686605) (lf 3288686605)) (node (lf 8707854109071898083468) (lf 8634058123372137234508) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1071986469458690218) (lf 1044928581433901068) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10134659219) (lf 1116978478823964700) (lf 10134659219) (lf 10134659219)) (node (lf 1396146124410372118) (lf 900825483422728232) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 14698569875) (lf 666609718919331852) (lf 14698569875) (lf 14698569875)) (node (lf 958563) (lf 909828289731313684) (lf 958563) (lf 958563))) (node (node (lf 8043492070650799079562) (lf 1117010364661170262) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033730115) (lf 8633977046484216512566) (lf 5033730115) (lf 5033730115)) (node (lf 53332690034775) (lf 5903633718300100444168) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162383) (lf 6493974574551758274586) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483101701) (lf 3244363) (lf 828759099599880230) (lf 2483101701)) (node (lf 15235113123) (lf 1035940071326973976) (lf 15235113123) (lf 15235113123)) (node (lf 1044949476249731208) (lf 131954281152576) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13208400242012120989734) (lf 6272559594774731063308) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 647185) (lf 3539321) (lf 1044949476047454278) (lf 647185)) (node (lf 7449485359) (lf 8486367050803601473564) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 126458199326806) (lf 13893198023) (lf 13893198023)) (node (lf 15906726117) (lf 7674755338759085572108) (lf 15906726117) (lf 15906726117))) (node (node (lf 10537312389) (lf 1008906381149601846) (lf 10537312389) (lf 10537312389)) (node (lf 12953526455) (lf 13690830888) (lf 12953526455) (lf 12953526455)) (node (lf 118211594469526) (lf 792724801734443046) (lf 118211594469526) (lf 118211594469526)) (node (lf 991349) (lf 6493974572352735019030) (lf 991349) (lf 991349))) (node (node (lf 86322065875085) (lf 819740897712504856) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505183301) (lf 9150611981338590085174) (lf 55530505183301) (lf 55530505183301)) (node (lf 122610245099727) (lf 6051252706886319079432) (lf 122610245099727) (lf 122610245099727)) (node (lf 3326231) (lf 1044928582373425178) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221798021) (lf 3473755) (lf 7674755353052736733222) (lf 13221798021)) (node (lf 88858040197222780681601030) (lf 1117010363385823256) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129206509461699) (lf 7896125307828606435400) (lf 129206509461699) (lf 129206509461699)) (node (lf 132506789404901) (lf 7453160222693544607756) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1695879) (lf 9060024344) (lf 1695879) (lf 1695879)) (node (lf 7583703081) (lf 136349911810076) (lf 7583703081) (lf 7583703081)) (node (lf 101553310987325458780586000) (lf 128658162139236) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175194347) (lf 5903651739295679725588) (lf 16175194347) (lf 16175194347))) (node (node (lf 963870386419851398) (lf 981890281211904064) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362575931) (lf 981902372551442472) (lf 4362575931) (lf 4362575931)) (node (lf 51133398278219) (lf 15570763899) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007675) (lf 8191102048734865047574) (lf 1007675) (lf 1007675))) (node (node (lf 6375596059) (lf 327704) (lf 6375596059) (lf 6375596059)) (node (lf 43435608825923) (lf 8265060181606887161914) (lf 43435608825923) (lf 43435608825923)) (node (lf 123710025212065) (lf 1044925282630533128) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162407) (lf 7305658338692754096160) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760605864921497911300) (lf 3539301) (lf 882806693846089776) (lf 79791760605864921497911300)) (node (lf 1333091880732491784) (lf 1080992560946429976) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 114912724082885) (lf 8634103157169387765832) (lf 114912724082885) (lf 114912724082885)) (node (lf 1925227) (lf 828750301761896460) (lf 1925227) (lf 1925227))) (node (node (lf 9731940489) (lf 131950455947288) (lf 9731940489) (lf 9731940489)) (node (lf 1466531) (lf 12214255656) (lf 1466531) (lf 1466531)) (node (lf 123709085524113) (lf 9150639022727563657306) (lf 123709085524113) (lf 123709085524113)) (node (lf 1657386792662171696) (lf 7305631310497920057364) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 50031738724379) (lf 1053954472319729740) (lf 50031738724379) (lf 50031738724379)) (node (lf 1499295) (lf 1117024657037197352) (lf 1499295) (lf 1499295)) (node (lf 999919527894007962) (lf 5534689829625983565832) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260675) (lf 7305793441184017317910) (lf 3260675) (lf 3260675))) (node (node (lf 53330676293657) (lf 1116992771199516696) (lf 53330676293657) (lf 53330676293657)) (node (lf 127008023044291) (lf 8855419042361449857082) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369789603) (lf 7674638242969750470664) (lf 15369789603) (lf 15369789603)) (node (lf 3375405) (lf 1044943975939096608) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 286725) (lf 3309873) (lf 1044949473497317408) (lf 286725)) (node (lf 106113677910173) (lf 1026922976333217816) (lf 106113677910173) (lf 106113677910173)) (node (lf 8486466157489704943750) (lf 9150593969139103825978) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772442787) (lf 891813890416492552) (lf 15772442787) (lf 15772442787))) (node (node (lf 900799099506311300) (lf 3359083) (lf 7305793455477668479024) (lf 900799099506311300)) (node (lf 90068884532267569981440010) (lf 864776894657396764) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306155323589) (lf 9150666034429723279432) (lf 130306155323589) (lf 130306155323589)) (node (lf 109412288176133265261609034) (lf 1044923083875680268) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 11879456905) (lf 864776899690758172) (lf 11879456905) (lf 11879456905)) (node (lf 12550824099) (lf 864793387331960872) (lf 12550824099) (lf 12550824099)) (node (lf 8855378520966094717072) (lf 9150621013826612281444) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507192074449) (lf 6272631656766815633428) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 85232590957989897477251082) (lf 14630871130) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 175926223011872) (lf 8264979114614571089974) (lf 175926223011872) (lf 175926223011872)) (node (lf 6510321741) (lf 6272559592575707807752) (lf 6510321741) (lf 6510321741)) (node (lf 3383707) (lf 7674737329858134196246) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597575) (lf 3522881) (lf 1044931881579446308) (lf 1597575)) (node (lf 2886000675) (lf 918844280247222296) (lf 2886000675) (lf 2886000675)) (node (lf 114912455614601) (lf 8043699256020504772672) (lf 114912455614601) (lf 114912455614601)) (node (lf 1062977070778040484) (lf 8781559980984648679432) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 5167489029) (lf 3359091) (lf 127556637884486) (lf 5167489029)) (node (lf 7315218445) (lf 8412553052910864777244) (lf 7315218445) (lf 7315218445)) (node (lf 7449747535) (lf 9150593979034708475980) (lf 7449747535) (lf 7449747535)) (node (lf 7584194667) (lf 882806691430170636) (lf 7584194667) (lf 7584194667))) (node (node (lf 12013723795) (lf 1105960) (lf 12013723795) (lf 12013723795)) (node (lf 12416639155) (lf 1026926274868150312) (lf 12416639155) (lf 12416639155)) (node (lf 5839052823) (lf 792716005641420822) (lf 5839052823) (lf 5839052823)) (node (lf 974899) (lf 7674755343157132083220) (lf 974899) (lf 974899))) (node (node (lf 18143888236565) (lf 1035951068658057312) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 117659958689846) (lf 13624713411) (lf 13624713411)) (node (lf 12913153249393488019486) (lf 7231799291609604079624) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3326223) (lf 7674566195271317061658) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630683653) (lf 3178833) (lf 1044931881713664038) (lf 4630683653)) (node (lf 6778331173) (lf 14630469656) (lf 6778331173) (lf 6778331173)) (node (lf 58829979607107) (lf 8412724209487914467392) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407277777063) (lf 7453151215494289850380) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81605370723245044590002182) (lf 3416479) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 112160655638556) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 125358956118106) (lf 16040845519) (lf 16040845519)) (node (lf 1080994218402152652) (lf 5903633724897170210836) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 47832447000599) (lf 864793392365174842) (lf 47832447000599) (lf 47832447000599)) (node (lf 1531963) (lf 1053954470104891432) (lf 1531963) (lf 1531963)) (node (lf 6510272537) (lf 909820591472197674) (lf 6510272537) (lf 6510272537)) (node (lf 7986798679) (lf 1044923084546768918) (lf 7986798679) (lf 7986798679))) (node (node (lf 121506572181645) (lf 963856087935844376) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907840311491) (lf 7527136375461634375738) (lf 125907840311491) (lf 125907840311491)) (node (lf 14967038111) (lf 7305631303900850290696) (lf 14967038111) (lf 14967038111)) (node (lf 3277083) (lf 1044942876024799258) (lf 3277083) (lf 3277083)))) (node (node (node (lf 319495) (lf 3277151) (lf 7453277332776530870314) (lf 319495)) (node (lf 819750800901554310) (lf 1035951066443415576) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478226456714) (lf 125357748158536) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 136904835915977) (lf 6272586616372495335436) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1187857) (lf 109960223064088) (lf 1187857) (lf 1187857)) (node (lf 132504104607889) (lf 8486511165991677591580) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709085573325) (lf 131957099724906) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194319) (lf 828747003763834900) (lf 16175194319) (lf 16175194319))) (node (node (lf 18143619768329) (lf 13422878792) (lf 18143619768329) (lf 18143619768329)) (node (lf 499741) (lf 1008926169741606952) (lf 499741) (lf 499741)) (node (lf 104576584825608357357895706) (lf 5682227753418909384712) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 761917) (lf 7231916392896497319958) (lf 761917) (lf 761917))) (node (node (lf 14966595743) (lf 128649974317080) (lf 14966595743) (lf 14966595743)) (node (lf 56630687883331) (lf 123157785346106) (lf 56630687883331) (lf 56630687883331)) (node (lf 1013431976714698912) (lf 7305658325498614562824) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3326247) (lf 7231916398394055458848) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548875) (lf 3473719) (lf 7305658340891777351716) (lf 548875)) (node (lf 123705863938193) (lf 1116994970222805016) (lf 123705863938193) (lf 123705863938193)) (node (lf 40136939708425) (lf 8855491099955487916090) (lf 40136939708425) (lf 40136939708425)) (node (lf 13134604257418382426148) (lf 7305793433487435923464) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1138699) (lf 3162479) (lf 7674737344151785357360) (lf 1138699)) (node (lf 837765199679471754) (lf 963856087935942684) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121509793800333) (lf 125358016593996) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407546245291) (lf 1044925282898968588) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 14027202705) (lf 10470121500) (lf 14027202705) (lf 14027202705)) (node (lf 12013838485) (lf 963872580610506792) (lf 12013838485) (lf 12013838485)) (node (lf 1728595) (lf 9150639029324633423974) (lf 1728595) (lf 1728595)) (node (lf 132507057660081) (lf 6494001592850987663380) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 102815008792731) (lf 16107233392) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526449) (lf 105565330604086) (lf 12953526449) (lf 12953526449)) (node (lf 14832853197) (lf 7305577260705321746440) (lf 14832853197) (lf 14832853197)) (node (lf 3260681) (lf 8191264178321450680342) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335443) (lf 3162439) (lf 7453367401470543560740) (lf 1335443)) (node (lf 11476967587) (lf 1008916274136809496) (lf 11476967587) (lf 11476967587)) (node (lf 128106595131529) (lf 9150503900445091135552) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892455) (lf 1044957168468213768) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093893) (lf 3539315) (lf 7674737355146901635140) (lf 112710479093893)) (node (lf 11068532865974057386020) (lf 9150422815860589019164) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 6375989319) (lf 9150621000632472748108) (lf 6375989319) (lf 6375989319)) (node (lf 7584194661) (lf 7305793435686459179020) (lf 7584194661) (lf 7584194661))) (node (node (lf 7748434236364146507923) (lf 123154631229480) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639127) (lf 13422362664) (lf 12416639127) (lf 12416639127)) (node (lf 65426780905495) (lf 765696606900404250) (lf 65426780905495) (lf 65426780905495)) (node (lf 811059) (lf 6493947550754970746902) (lf 811059) (lf 811059))) (node (node (lf 51129505521685) (lf 1053967666459263076) (lf 51129505521685) (lf 51129505521685)) (node (lf 14161600707) (lf 126456051843126) (lf 14161600707) (lf 14161600707)) (node (lf 15101321435) (lf 1044917586049024008) (lf 15101321435) (lf 15101321435)) (node (lf 3277077) (lf 6493992588950267789338) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074084997) (lf 3342673) (lf 127555698212902) (lf 11074084997)) (node (lf 15369281669) (lf 15704342552) (lf 15369281669) (lf 15369281669)) (node (lf 99740291233317385788735498) (lf 8855464081656258527296) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 127008828350631) (lf 8781316788803793485836) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433745) (lf 3539325) (lf 1433745) (lf 1433745)) (node (lf 1433771) (lf 9150503880653881835548) (lf 1433771) (lf 1433771)) (node (lf 62127843434573) (lf 136354072559706) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856897103) (lf 6493929535256949604372) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 84023517546404981246148614) (lf 1053944576715079738) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11585104750433446281242) (lf 14630469672) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 8120967241) (lf 909823890007081008) (lf 8120967241) (lf 8120967241)) (node (lf 206716307161204) (lf 7305649325995941199894) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 990878240020267148) (lf 1080949679992307736) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026932878649893058) (lf 8412580091001303466042) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 6510338081) (lf 6125057697579801018376) (lf 6510338081) (lf 6510338081)) (node (lf 3522845) (lf 8781559990880253329434) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1368199) (lf 3490145) (lf 7305793452179133595690) (lf 1368199)) (node (lf 8486322024707295297670) (lf 1035953265466703896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 136352864600136) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803273) (lf 7305604284502109274124) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5435957261) (lf 1138712) (lf 5435957261) (lf 5435957261)) (node (lf 1080969475564880016) (lf 9150611967044938924060) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 123709085556937) (lf 9150621006130030886998) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040943791) (lf 7674539170375017906196) (lf 16040943791) (lf 16040943791))) (node (node (lf 2214797333) (lf 1008916276754251848) (lf 2214797333) (lf 2214797333)) (node (lf 1581239) (lf 1117012562409111592) (lf 1581239) (lf 1581239)) (node (lf 122610245066907) (lf 6272523563778688778248) (lf 122610245066907) (lf 122610245066907)) (node (lf 1958111) (lf 8191147084731138834454) (lf 1958111) (lf 1958111))) (node (node (lf 1302679) (lf 864791188308672536) (lf 1302679) (lf 1302679)) (node (lf 98531217821735768226848774) (lf 131953878499386) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6913040483) (lf 6494019600652427411464) (lf 6913040483) (lf 6913040483)) (node (lf 3522857) (lf 1044931881311010848) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 828755800930730020) (lf 77978150488493595035746308)) (node (lf 1008894837821505680) (lf 963875879145439256) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5436416069) (lf 109964048269376) (lf 5436416069) (lf 5436416069)) (node (lf 128108474425509) (lf 1044942874816839688) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 614411) (lf 3342703) (lf 8191264192615101841456) (lf 614411)) (node (lf 8633913991695749628042) (lf 6863008536317934354460) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8707800064226900869260) (lf 136353133035596) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407411765419) (lf 1044926382410612748) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1812111379) (lf 1035913685531148316) (lf 1812111379) (lf 1812111379)) (node (lf 11946721428) (lf 1053944574500093992) (lf 11946721428) (lf 11946721428)) (node (lf 14430134467) (lf 792708309060026376) (lf 14430134467) (lf 14430134467)) (node (lf 1085498367919390896) (lf 7453250299084138692628) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 120409073885339) (lf 1008923973335646294) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115221553312) (lf 109963377180726) (lf 106115221553312) (lf 106115221553312)) (node (lf 14832738461) (lf 1044916486537379848) (lf 14832738461) (lf 14832738461)) (node (lf 3195149) (lf 6051252716781923729434) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3293511) (lf 8781559996377811468324) (lf 1089541)) (node (lf 12013854883) (lf 13690830872) (lf 12013854883) (lf 12013854883)) (node (lf 8560226109437932765320) (lf 125357211287616) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13208400242012121219142) (lf 5903624713299868942348) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 918820095555379338) (lf 3424633) (lf 1044949475913236548) (lf 918820095555379338)) (node (lf 1433647) (lf 7896071240443822080028) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 119861129461846) (lf 14027448519) (lf 14027448519)) (node (lf 893029) (lf 7674737324360576057356) (lf 893029) (lf 893029))) (node (node (lf 1243006692703223812) (lf 12214951990) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 100617327796375) (lf 1053952271081603112) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976533143) (lf 792721503602212896) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859763) (lf 6051252714582900473878) (lf 1859763) (lf 1859763))) (node (node (lf 88521223397525) (lf 1117021359777448042) (lf 88521223397525) (lf 88521223397525)) (node (lf 8338874188302428700867) (lf 8043744286519220420662) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025162911) (lf 6272586614173472079880) (lf 123710025162911) (lf 123710025162911)) (node (lf 3227927) (lf 1044926383350136858) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 7453376409769309945894) (lf 13221601413)) (node (lf 30239724216359) (lf 1026938369496236056) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410282221763) (lf 9150639008433912496192) (lf 120410282221763) (lf 120410282221763)) (node (lf 1044962122311188646) (lf 6493929530858903093260) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1695883) (lf 9060024331) (lf 1695883) (lf 1695883)) (node (lf 1958063) (lf 125354795368476) (lf 1958063) (lf 1958063)) (node (lf 62127843418185) (lf 131956428636256) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503521126143398363182) (lf 7674521155976508391444) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 819742003734659206) (lf 918839886428602432) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12550824091) (lf 15704342568) (lf 12550824091) (lf 12550824091)) (node (lf 12691900407449786056728) (lf 127555160989744) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 16712007864) (lf 7305658333195195957270) (lf 16712007864) (lf 16712007864))) (node (node (lf 2214846487) (lf 105557411561496) (lf 2214846487) (lf 2214846487)) (node (lf 1026932878448541828) (lf 9150449853951027707962) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6510223393) (lf 7305649318299359805448) (lf 6510223393) (lf 6510223393)) (node (lf 3277089) (lf 6493992592248802672672) (lf 3277089) (lf 3277089)))) (node (node (node (lf 40134926082057) (lf 3424613) (lf 8191264189316566958122) (lf 40134926082057)) (node (lf 26940786647049) (lf 1053968763756265496) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939109294114947140) (lf 8412697192288196706376) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117020816129425608) (lf 6125039685380314759180) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 3288604689) (lf 126452897726488) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 837769590141796392) (lf 3959873587) (lf 3959873587)) (node (lf 123709085556881) (lf 9150593986731289870426) (lf 123709085556881) (lf 123709085556881)) (node (lf 1974385) (lf 6493974571253223391252) (lf 1974385) (lf 1974385))) (node (node (lf 1269787) (lf 13691347020) (lf 1269787) (lf 1269787)) (node (lf 1532079) (lf 1117018059967332392) (lf 1532079) (lf 1532079)) (node (lf 999920078253867162) (lf 7453115184498247565320) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195139) (lf 936849887629803542) (lf 3195139) (lf 3195139))) (node (node (lf 35736342732825) (lf 1008906378532012056) (lf 35736342732825) (lf 35736342732825)) (node (lf 118211393167559) (lf 8412697184591615311930) (lf 118211393167559) (lf 118211393167559)) (node (lf 15504023779) (lf 7231916385199915925512) (lf 15504023779) (lf 15504023779)) (node (lf 3260715) (lf 7674728328156437577760) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 7231916400593078714404) (lf 1335429)) (node (lf 1008911880453062800) (lf 1035933474257109016) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 114912455614661) (lf 8633977051981774651456) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307766132901) (lf 8191246156226359771144) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1663115) (lf 3457393) (lf 936856486981271620) (lf 1663115)) (node (lf 7315267627) (lf 7379535384781250838556) (lf 7315267627) (lf 7315267627)) (node (lf 1695823) (lf 8855419052257054507084) (lf 1695823) (lf 1695823)) (node (lf 1071986469458493610) (lf 828759097855049740) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10403094675) (lf 100064886702120) (lf 10403094675) (lf 10403094675)) (node (lf 1396180759362289702) (lf 918839882200645672) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 981902380672499858) (lf 720652914045222924) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 958547) (lf 7305793440084505690132) (lf 958547) (lf 958547))) (node (node (lf 8043618172539944263818) (lf 1026940571136852058) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 5570601027) (lf 8855337975369133785142) (lf 5570601027) (lf 5570601027)) (node (lf 53332690001951) (lf 6051207670890045292552) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211535) (lf 828750302701420570) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630585349) (lf 3342667) (lf 7231916401692590342182) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 1053954470104891416) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 136352327729216) (lf 1663051) (lf 1663051)) (node (lf 131407277777123) (lf 6493920523659648335884) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 253963) (lf 3187075) (lf 1044957172628963398) (lf 253963)) (node (lf 3154468903) (lf 8633941003393546321948) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 128657222615126) (lf 14966972619) (lf 14966972619)) (node (lf 15906726093) (lf 8191264172823892541452) (lf 15906726093) (lf 15906726093))) (node (node (lf 85771907383428) (lf 1026920779927552054) (lf 85771907383428) (lf 85771907383428)) (node (lf 16711622839) (lf 963882476215304232) (lf 16711622839) (lf 16711622839)) (node (lf 122060220711062) (lf 909818392046288934) (lf 122060220711062) (lf 122060220711062)) (node (lf 958565) (lf 828750302432985110) (lf 958565) (lf 958565))) (node (node (lf 121506572230805) (lf 837755296490422296) (lf 121506572230805) (lf 121506572230805)) (node (lf 55530505150469) (lf 9150620988537844842550) (lf 55530505150469) (lf 55530505150469)) (node (lf 14967070935) (lf 6125039683181291503624) (lf 14967070935) (lf 14967070935)) (node (lf 3424537) (lf 8781415875692177211418) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7231862348606289805445) (lf 3490139) (lf 8191264187117543702566) (lf 7231862348606289805445)) (node (lf 88859811084653856798556166) (lf 1026940568519524376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314800843) (lf 8486421118188385828936) (lf 129207314800843) (lf 129207314800843)) (node (lf 136904835916005) (lf 7674521151578461880332) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433759) (lf 9328459800) (lf 1433759) (lf 1433759)) (node (lf 7583834161) (lf 8412697168098940895260) (lf 7583834161) (lf 7583834161)) (node (lf 101553901283135817486237712) (lf 131956697071716) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192090831) (lf 6051225691885624573972) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7896026205551422750854) (lf 1053947875249963072) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499771) (lf 1035945568885194792) (lf 499771) (lf 499771)) (node (lf 52232909840411) (lf 909835984232333382) (lf 52232909840411) (lf 52232909840411)) (node (lf 1007725) (lf 6494019608349008805910) (lf 1007725) (lf 1007725))) (node (node (lf 6375596055) (lf 117653515862040) (lf 6375596055) (lf 6375596055)) (node (lf 56630151028807) (lf 8855355991966666555450) (lf 56630151028807) (lf 56630151028807)) (node (lf 123710025113761) (lf 8781388844198808289288) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211559) (lf 7453232291282698944544) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760605869319544422404) (lf 3359079) (lf 891813893100847152) (lf 79791760605869319544422404)) (node (lf 1400875) (lf 1117021358502264856) (lf 1400875) (lf 1400875)) (node (lf 121510062301387) (lf 8855464086054305038408) (lf 121510062301387) (lf 121510062301387)) (node (lf 59930564976683) (lf 7231844329804901122060) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 10805715085) (lf 136348502523928) (lf 10805715085) (lf 10805715085)) (node (lf 1466515) (lf 1008906378532012072) (lf 1466515) (lf 1466515)) (node (lf 132505178546321) (lf 9150666044325327929434) (lf 132505178546321) (lf 132505178546321)) (node (lf 13577312605488510795824) (lf 7453205263087864905748) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 50031738740763) (lf 1117004867103031372) (lf 50031738740763) (lf 50031738740763)) (node (lf 864793395251757214) (lf 7084387493895012302902) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 1810525) (lf 5682263782215928414216) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 7453367393773962166294) (lf 3318163) (lf 3318163))) (node (node (lf 87045020344130017658339344) (lf 864793387331960856) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 7896134315035445444742) (lf 9150566947541339553850) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15772475619) (lf 8191147077034557440008) (lf 15772475619) (lf 15772475619)) (node (lf 3391789) (lf 7674755349754201849888) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p38052 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x230441d5237813a0b140724467813e119a91ac063018e1e7445f878900fa001c8ca51c9818e47240a6446b813e11aa919c41909b948c604091e9040948b62508063074248b2917c063245b104c1f547a18f42031a915c84709bd1e863d091e700f91e9e3d380c6a453018c0b3814ca44f1a0c2275225a3ce212a3bdc0630ef5488e3ce80c6a32b465412f48a9918e22a439952218e220bc290fc06304e600f403c521da31e02028e8c16701e209d415d87e4a34b174427147e580c6474443487e504ba004400391a4a3a3018c3c887bb23a1471e8e38260a437069410052198e220bb290bc7b70f8948561cd84a3235b005c06391ad0eed1fe643487f8905b22c441652138e124442908c11d23dd20e640e8838a41f0e3c38482f08f3f1e7c063510f818e1374887879ca41b00ec03180f1034e01ec3d5c7ab0265482e1e290f6a41306940ff5207a3d207fa8dcc22d237148168f387988b3b1604288859d0ac946260379188a4070d8c16d838c98ab0b6c16e8c549027231c40947f791261fda900c10105d1476e04c810123b547fe45b88228eff1dfc42751fd858e099a8fdc74f0ed222d446388c4a3f3033406c91cca3130b1c8c44859918e21628fbc4250a0d207e170838490232044468881e916f22e445b47a58f4a031a3c3c3850f0e20428fac397238303fc8e051f3805e007412883168f571eac460878aa3e312ec072518d819a034c8c651ef80da07bc1978156a3db0e4408282148fe322fc3f851eb87020b8a3f0c8b10fc147a63ea91e791621e328eec06704ea47728f2c16703fd478e03280c72392054a8f0c0fb018d477e4688810810f013404351dd807601e23cbc8c10f2d43b6399876921da229a8cdc733233621ca8edc05501611fce46087f2a38f471c3f051d584220e5a8e1c06723a91f760ea81a9018e02ac3ce88bf0f291e0641c877f818e1e043d347758fba1f943ba877f0f1220dc8e148338f42031a3bdc0c70f3a1e843ba877b0f1220cc8e1d1c300f947664588832a3af1f944348836a3ab089c12f51d3874214b41f851d180f200140a551cf809e44628e6c04d0109472e04f84b501c947168e280c68f6f22c43db51c98f6e471e45887a0a38b1e8c8a0814a900f1dfc40351c380120faa8e0c099038246328dfc8bf0f6546f6032803d01e2059c8ddc079231f031c8c78788a3730b4c037832d04cd46de44987c6a36b0cb418951b3905e1f428d0d1a10fb946c60ed814aa35f22fc3ee47c391821f0a417c8bf105d46b6460879ea3571dd43e88200833f026c0cf51a9819a0ba28d3c11d02ad1ee63dc88930fc546960a5807923471ecc8d0c8bf0f11467e09987d3233b23043d5519b91a2229a8c9c09d232544b604f912ca3331dfc3f2519780960212444c8c7111146563f280c70efe1e928c9c2cf0525068e04d81a2a323089c12e41a3824a068a8c7c8bf0f39463602980b0a31701bc1699189845a099a8c3c06b0115461603782d3045a09a244fc6fd0f0b1e1444f510180a244028c1c1050109460604d81a2a2ff08dc11c873aa2b7165c8ad517d8cce1d4240fc81f070d06c60be81b08f0722dc3c18823070945ee17c831490db1da42ec886d118945e619f875486830d043aa5177a26200d23c3c787103d45d602a8250a2e7207c404c8d1101121b6463886ca2e3163c3b6516f828e0c82455c8ab0e6545b627c8716a2d704ac39d5169821a0e5a40cc85f10e2206242bc8d110ad459e3318750a2cb19bc3a851638aca1ccc42d88b9115545868af873a85cb0b9c17280e4a2bf00bc0188608a2bb165c056820f0399456e10680ad03994566167828ea2af0b34148450d8d7e163c22d84928a07140c068850ca2ab007401883d0846308c4117835aa2a70d6c8a8c09d045e0b3c148514f8a6e14c4097514d80d6041c042514b8b26079410b510d875a44328a4c09f097a0eb42355147819a034429e85c8a28b03440708216810f01ac08280868003002400280010946104429383e9029a450e41a914191261ee289fc401227b190439d513b85f60c4a89cc0d701ba00d289bc6af226b1cfc30891338ed221dc45c88c8a26308c4119873aa25f01c425e83fea25b12fc235512b898e0392894c1230a3d449e39a853aa24b12e4891c1e70b914486082911f80d6021288ec4a509c2169c4238863917e218a88dc11d027d087e2c9849c8433087c0668218a23301ac2188088a22f177c25c850aa22b01ac0838088a22701ac2178088a223042c1ca82f0a21f22fc423510d813e12f4231510b8bc21db2884c5db0ed9441e0f382170bba1db287fc09f074e43fa882c4b700e2107c1d28400a20701ac25b8427080144060358109085a021a87fc47d096a118a87ec4b7084e0ffa87dc5170a321ce487b8312a1f31da41c288c5118e208287bc24f049a00d287ac5970ed943ce2c1875b088a1aac878c56321df1da442b90ed91a2230a875c68f21d30b4414950e7846a0a3a872c73d0e9e183c871c8b510eb231c43a50e18b261db286fc75b0b0611142b450dd89d613f407250db825a067286cc7350cae194c16a8266a1af335c2a28cc0a1ab43541ae836515594356560836117a9434e1b18c3ca1a30d8c56050cf8d660b7c38050cd8eba0bdc1ae834ca19708d4166826ea19316043ad859d0a22158a863c2df0d660aba862c25904f1) (ReplayFast.packedGroup 6 0x3d646f4816301e600ec8d8906122821e3c03d840908361074829905d0756188424483d2a4cf09dc92d8de8a4973154925904ca4af164c10d43ab87560ea439d525580aa495405a86bf05be288292ac055016a1b0c35f8a7ca4970c6c19791c11eb23c4492d8de901e6058c01d922980f2468c8d84c5581fe496c6f4922904ee40448268391249607143b68055016a1b0c35f8c54a497015493e5229a09a496c6f480f3245247047885229872203fc0f28215043a06949148f59246747bc0ae812706b648c61bf82d7245f16d43b852298076045c0b192278f5601e2911c2732539483608291d7809a447a8e9c3111fb147460868504a31f463c94251cd86223c5a045d2590115471e28592830a0d46f68eb83ea818f03ec06351a580c648c28cac0672329465e03391c68fbb03ac3ee513f80e244fa8a5c0fb24951e0625487808eeb01a43ba50d183ae46f2863c0f52465234625291a4919f025c91348cd8956474a465c117241923262cb914a918f075c93348c380e2495a460c107232d22fe03892549173075c91448b183ae4742455c4a3245d01f6031807c80f3018c03c407f80c601fa03dc06300f5020603180808d171d6434546898eb21a22343c7590d0d159e3ad85668ac71d6c2b141838126060a12ec06704b9061604981848317024c0c543ed80d20fb21f5c06907d5112e04b844a87d301a41f443f180d20fc21f7c06907dd061e049818684c7019c131425f80ce097a130c06704c1054e0328152829b01940a6414f80ca053a0a8c06502a1052e032814a8893025c224444d812e1132055c09101550a1e04a8286889f025c227474f8e7a1d3a1a6c75d069915a63ad85688acb1d6c2b243538eba0d4a1a8c75d06a10d3e3ae834e8313024c0c448a186ce434244bc363218d184639f86108c1b1cfc306460f8e7e183a44ac06d2399224e45c88aa910722e4441480d917220323f6c8b90fd91efe45c87be90ef22e443b488f918e230a3ffc8c70ffd1de645887788f5b22c43d64871917e488a3b9c8bf0ee520a645f888e904f20a4413481b9052206a400c82910011fbe41487ee8f9f20a43e7486f90e221ba42fc87110bd211643888448f9b21c43e6488d91422232442c8a11109210e450884290f3228443c477d91a21df2443c8d1110d21fe468887e903b207444b486b903a21aa42ac81d10a9213e40e884e90d321a444a48679126219a429c89310a51f5e44987d68a272304289477791821dda415c8c110551f6e46087da8ed3233c3b448c5919a1da2461c8c50ed122be4618768915b232c3b448a791921da2399c8af0e65214645687328efb229c399451390a2144a00bc77d002d1de63bc80168eef1ddc00b47738ee6005a903c0f100c6481a8c8c067232146c608c806523614a3e0ea928ea47f12dc91f51fd80de47f22cec75b0b3947b60f291eca2af02748ab5159813a456287ec07121f9445e086911688c7027c23140b9813202e205ac0990169099e037826688cb027c2324469813e11a2137c06f04dd09ae037826a84d301bc134426d80de09b214bc09d052d0a3e04e828e852302741484293813a0a4a873c09d21cd0a5604e8294a1d70274875440180e210020abc06d02ad0576036815c82bf01b40af408d80d60232059c099016502de04c80b682b701b40ad415980da0562044c06b0111436e04d90da833b026c0ce419b8136066a0d0c09b0341100e0388402880b01c420243ff80e20ffa897c3ad225d44560279114a39f04248e750cb80de432a94fc2d723e1477607b811702da069c01d91dca53b0c448115207a40e01e294dc03925330c447465297853a391a94ac29d1aed4a4e079803b022e4772948c1e3234f01b48d3528f8126045c0d38182a463175c20e9230a51b181401a528b86224062944c0f323bb1eac8ee528785320c447d8528581e64772941c48d22154a06128927f8d8a1db293ec0ff01630264058527b80da078c0ab408b85564062042c06d010a04748fc8156810b3a6c7f280f71f76024c0338f17008202140459079021210a4217907520e641c425184750fb9460e0e489baa24b0a7475450efa1de06a40d38e46a1df3a0c0d58efea1930a7414c8e8c8f8301b40f191828f67177c892479d809603f488f478d8232076c07980930f121e3445f88b10f661f043ea9229030608041a4829f2192160487740c7818e12942e8879d117e1f44423820505be1382937c09324dd49e61889010a4ef0c44788527586223c621f2c39907ca1484317849f24e74234203c071080d49c6738829d1f7549be0c587c7050d1fde14e8e948f8f1fdc3e3526d853a3972935d08104ea382241fc81d107d49a6027914ca3c322fc3e051ab81ee025c8f085d723561e72933c11502c2052a932c09b03da4942931c1e301c949861168250a4bf0fec29e50e9813a43a292ec06b009e0222063c0fb094a031a92dc04b22411e8e3d180c6a3c312848f05259809e448292bc4290111495608784b701c9494e28890f2a4a3043c927c4b901c9460e8c18156a49b01b40ac9183803a460a3d7c8930f5d492e20992498df2137a923c10303a114ae295852921d9491641787888f03018c04b87812459490e4528829104e0e32920c7c3106148fe03784250c9210128e3d1c7018d464615f9190a47b162c876523b821e48da91cc8311077)) (q (ReplayFast.packedGroup 6 0x69424492dd0532075407b822700ce0ae404a81190f8e1d7414f803f00f21e243c691bf235e21c43b988b92386127c1cc839b0a4218bc2038d5e853f0c44817420382e607d40818f0b00aa06be05880b50916072a063d2a900ce1e7470d80e701fe031c13882751bb236ec7118dc9035e0c446c841af83aa069c0b782b9012a0b6c0ff87d1255a21c2063ce1b01fe4aa43ce8ec3018e34c46998dbb1f963bb407380cd019e089c15c816d250a1e243c791af0fe24b8c3eb825d23860a1c1c0874905360a7c17b834f102a477c40688af064217540d781d70405031e70d80ff1d864aa40638e24899f469420e838101024b8c3c440c7899e484497384cf24220a6476a80c7034a0c4469c40c780a6075407380670572025405c846d018e0c4481a876f24d640da90dc81d0da93b5614c83112065133e76a8173099d3ca643887a70f1220e495c44cf83aa039c03382b9012a3c2c79489bb015a276c2678201099a135490e44cf81ce019c15c80950fa21f6426788709e5301540d281a701723ca44f386bf0d42181c30b82509d873b0c7d24d3b883a175c040878f01621f5c90d4d39853203dc7a88d39206634ec9604ed5a3ba3c9a70dd2a900ce0ae404a879d01323b5413882751bb236ec711805524b6075407d8e1b10e21f4416d80b1034a175c10152afa262094276ad2a90f3a4acc76a92879b764abc776d2871dd94abe11382b902da00ec94282990f121e2c7d891af0fe2467402a825d23860a1c3a4829b05ee02c41a781a5102a04cc406811506413b5695992a91c4a4abc00e805300aa47bc785816d02ce3b52957d2af24224b2c973c16705324b761888f50a5970c4414c80f71a7240cc69d8f5101620694960c78d257f107404052af82e64aba95cc07d00120fa2957c1f525724abc4dd52b9834a02c2785c2992582069c78552b3a5521e747618dbb1f4a07941c8821d042a47040d28eed246600ec7998163022a4a223d4d1bf0f514aa61938fb4a457129491581f3212d4a862968152a457127c25380e505ae426a713c4a51c4e07cc83b51eb90e248aa713c49f094e039416b907a9c4b496c19391eb1c4e03f47124e27864e496c8f592a11c4b0a649694e1b893e129425184a71c4a386c71381f300e21fda950c053223d467e8cf8200a4d7129c37c87a510d21b528f5c1d5044e0ae493580fd0206364471181a7022e1f1c1a3816f019a033c07b81d500ce0ae404a91eb06fe0e040ff87d10fb221c437c84a5254147ae18d832f1eb236aa3ecc0cd019e0ae43ec87d1100e47ac971526b853249aa93ec39b026a1ebc00b526b83ea1e746ec8055255e02c292dc3271d86496c95f82752571499e1d28406a4b709d49598fd984ea079407f925b07223f643ce8215043a07049658d90a4b7496c9354fd984ea09c47ec525583ca0dfc892c2fb06b53f661c880ff03ca1e7410a8dd9038a4952761cfd9257e3f64954832724ce033c93e912525ce484414e92dc9d7f12942538ec31d7d4b9e14e92e582e2391a93ed27d22494a6e03c80391d5149f614c81e501e60ae41c892e30f1201e494d927ca5c7089c8d787f125c30974143831b25bf0d1c1bf527d81e64a1403c80391c8d499e7ec927d24cd4b760b58e5ca4fb0a7414c8e8d06223aa2761c76f1d85499e14e8fd91d5207941c892669fb349f47ec8ff4a5b7156c96d4fd9a4fa4aa47ec81711dfe48440b58f44a5b706940c251d380a602c27ecd27d1fb23fd414c91d28f8f060c3e382869fb349f495482991fb201540798327044e019c15c80951dfe045c942803b0f121e2c3f8919d050e04cc0d28179016221c408192d99ffe129c25290050ede400293ed2a9064e49f496c91c11e3a058c7ba81e525260cd418a52d981fe07941c8821d042a070491992d582e24b5296bd1e700f94b560b58ed4a53b0e94200527da5aa49f496b5293a53a055a93ec055238249f478e81a525254b5e96a829920514b5607f81e50722087410a8595034a070492a92c185324a4c78552a9a5524b02969c3111bb14b46027911ea5534aa495952cf86fe4b3616b8770a5534aa43ce91c11b22382407f81e507220874965c1651b5648ce1979232a5930e6c1f5528381664a0c10d52c7896e101a962c34701c60dfa961c48d01694aa695492c1a5724afe14e8e82a5734ae494a52bd904e1da295dc5ef21c94ae692c90c8a56f13ec38d52b5898a0392954d2a925671e746e452b189e21c6a957c0b50b2e072a954d25b1c1203fc1c882991bb2015405881c525514ab625284a725414aae35f876ca55303fc92a52a19c4a1dbc7135255a4aa1db294ec127062949de36290f49eb346443dc91b08fef0b5c0724327864e3f7c950929d1bd241343fb816d1eb11fde3fb929d1bd2418413b9276a54b18841ea5277a09a404493b92a520214a9e3d48132a54b015446584090836105420e92a520a54a8e08c81d50f321e543cd87b723c21f5c0a5818303fe0c6c1a3838106fd4a861938fdf253a4a846f44f599e22059c9088f58a543413495092a31e214a9682e90570c4212241d283d2a5470a6493c478d8232059c0ea878923c21e340c252a181ee069c0b681170076489a94ec79d0fed0c9e19387f6a4cf085410e8595039d492e086821698ab1da44138386864f315492591c11e224134933901100aa0c6c197832724b6) (q (ReplayFast.packedGroup 6 0xa8c81183111d423f0c7f581a901d60a8c78c81c9008205bc82182bf03aa089c08b9023009e024c03392a7237e47843b98871030a26ec04582ad029a3dac0f791ef02ba27348c389bd005e096412889cb0cc20fec3758658855b0e6429083e30b42423484b90fd212a1dbc253909a81170c6c197814b1ed502168338fc31d4202146fd80e90072022c78c92111ed6076c911816b07c9022e0b882bf044e019c0458273204642641c881e5055a3dac197927b005e007409481270f53094430b873a855b06ac08b809303b60ab2269c7a902650ab601c80e9026a1e6441980ab093e11b41569095021a005c10e85070bbe1c1c84b84b321350ab620e83e6826b1eb409a408b8356045c01c80e9244d02161c881e5020a47b410e8595241a073a000c07f018e022c9388001010a3a6c156816d02ce3c5c1c1d2111ec10ab601c81a91a8a351c13a81d501ee481c03c83830f121e2c3c791e10f2e46743eb80ab04020ab42c387691036134c78b92111ec2046445890cd0305134e08b8132810b0a748ee8d331c8d0006000808502d23d8490880ed82de3c5a042c0011be607d415d80ed1ec20cbc8f7801d010903b60008e9b1be603b401b804520e2461c217907881db000474d8df301ee03b4138901920f2013c8e790750352447c8c380cf019a10bc951907108ea02aa076c0011d3606a40fa8e9b13760724155928a8003000414e81691cba48440b78e468003089c15d806701da09c426980010fa20a743ec4a89821244623ecc0371d82397490891871c8e10bc0238eb08003019c15d822704e2134c94a829d006e07547608e8d239e3af48c3842900023ad2269c1d5012603dc14e8d771d823a3402791cf1d7a1f6472e91ef230e044c26947d9a39e3af402781d5012604648c384d3885e10a475892151d6903b607684d28fa335dc6d5804124223642269c4d3242249b2269c1f521de460a076c0ed006e4a542698109223d134e26983112191134e0ea809301ee07d415d806721de072414c92970082011c75e8e8d1d62175c00082011d6a1f44211887124ba2a2426987d881db0464113809303ea019c14e8d771a6643bc0768e4702120a64746925d2202109c758927d1d6934ce14c929881db04640ea80f703ea43bc14e8ebd1c8e175c8cf408b80fe49c4063807f24b63a6c7f2808b1be603b40b58f6124220c9e0b88f1681db022c6f9803904ea03b415d80790f1646741938f61065e484493d8f17022606ba193c03900f21e248df839103ca024c03381db023205344388d3320ea043410e85df0a4a41da0d7c1ab0265031e7da8327207501fe04c879d018e410c7e190671bf6019c11382bf012601fc7f581d501e2232c0d790950206389c13990232132386c76a8f6b00da07bc9088f19022e069c95388710ee6127c1cc80e505ae426c25984b1212e4234212853707fd3b5608c88cb01e2075404980171daa01ec3c491bf10e21dcc0a6849f073214841f183ff21193b5604981d50232232c00b902301e20c4478c81a7254e46fc4388773029a0e642908ec307ba4232761c4b707fd389e46580f103aa389c03c878b233a0f947b592111e32045c0d3813487cb024c08c83e49c4f040c01b803f2112122405a43e5857e089c03380790f1246fc8d788710ee605341f291c2919705b40b38f1924223daa0d7c0f103aa06bc7b592111e32107446541af81260afc1138067023206bc1399023213210741f38e1b807649d26afc42107fd0f9e03d8789237e21c43b9814d093e128c25383990a42423484d8645080d06be08c8093035e00f401d9275204506be15f822700ce01e43c491bf235e21c43b9814d2386127c25183990a42386a03fcfc30126419c15f822700ce079407f8391040647047b58f1903b604640b1803b035e01fc13990232132015494181a5038a1f1c3bb8347002e389488b80e3096e12ec84b837f211a426c296831b0c6605343dc8262802f1094215908d2112149c1cd814d2282005a03fc09303b606bc08c839103ca0afc11380671eb20c6c84c8d5f00fe1e248df91af25c61dcc0a691c301c60e6429083e71c3718bc9394d5f872207942048d5f034a07143e392c51c49357e70d80571abd38963bb87b29c3703fc05984891abf106c8444d39896e14123d9c0ff238d1dde385876c835f03fc15f80670132425407a81af00f61e24438922b094601c484641af883a4252063c79d018e40ec7dd8df30576024c13a80f3035e3c5c9088f6103b604648e08fe52516059c0338223243e00f486887890f161ddc24f91bf235e0e640a6825f0a420f9c317840720e506be7dd8117007606bc7f281a702da4a220d7c1af20ea040c7dd811701e6024c15d8067013207941c882031ec2076c0b192850f1246fc8f08871029a148469c907b096641dc2ef87b325b6086a69cc49f05ae0394038876f20e612bc83b41af81e63eec04982bb00ce06bc7f281d502da4a143c488711a67129c252907b0ede41da0d7c0f31f76024c15d8067013203fc0d782031ec2076c0b1918e84070e4407f81e5246608720d7ce27094601c483940c78f3a4aa4063820304e209d46ec8fd9062206ba698c103038e122c05941af9bb2015408181ae8407031c08192a90f3a4acc1019286853f477c4574203818e040c95992a91c4a080c0b9921100a6040c14c80b1016a) (ReplayFast.packedGroup 6 0xf9e16481071da907fe17c8312802f046c0338001012a089c15f8017059207fc1f38e7100723f347e2838f21123e942658fcb233e01ec3c487f1050e0d1c81d82eb0e123ccc7e781d71d19132e087922087cf07fc8c68fc483ff0b240ff81d507ce3fd40858ea087cf07fc0ea81dd01860b2415f8227071e0f7c785900120760d1c3b7828705d640143fd86f724350f7e1c7908c854b130c20341ff857e089c04a806711820f7c13982a51d5240a4855803903fe0344085810f1fea42a40d48eb5213a0174310825100660f9c41987dd23ce11b403d840907a50f9e25384a3215a428432282a7884210020ffc2c9012a0a9c3d187d705d20e041c98ff5035207fa153c2c9054e0bc438887092152129c85642a780720b241c083931fea06a40ff87d505da479c388807b07ce42a2152c2d91c36033408784d11ab23af401c81a9099601ec15282a70f121e2c3c787f10f2e1f5c14380ab03fe08043ae84cd0b0e358487c44d1871e0b2404a87a510661fe443487b7050e0d1c81d837f05d60c6c37b91b10daa3e443848f928997386c08780cd071e0b246ac8ebd03520f9c75f84cb022e3e343e383472075132e08c87c7068e0dfc953831b237e231a1f3c4d109960f9a75fd03306223c9a75ec10f02164b626accebf1d790f7e4609061044e0afc1ef8f59050e1d741a4929b0f1e1f5c3c5879705b23aa47fa803907ba0a9c0d482010156161c6ac90f8a0c323047ac82c9057e0e4c0f292e30f124a6a7acc227057e0f7c143834705920e3c81d82e9019a4b8c1bf8789063601e47ac80391cb9230616491c711821e3c3eb906104e648041c0838f20523fd490491daa0c30afc4608789044e1fc414383470f1e1f5c8d79191063646347fa906122563c72830c2c90202014c05881a503fe0e04177906106fd477603681ef01c946360808e1aa0c3014c8c681c720c1230608082c9243e48041c788c12051471e1c982c9240146962ef821ca33f10747e54eb58072106423a807b240a02aa3fac1e30fe93ac60f881568feb0e5410a43df857e025403387f50fe6479c3f0879f00f202048e1849f007e00e420483df0c5e3ac494e8eb4a31f1afc3505183a2e60e12895c1170076069c91350c98d7e43d2830cd5b0169005e08d8001002e41846dd50998dda1dc2830c10705924184174507b820e475a830c38f1f89005e15f8227002e033408381010216043c6bb8dc91c4606a40ea906120c736ac7049211207636441a381170f8d41860ea82c9057e089c04a806702321f1c1a3906106fe0c6c8d89141255a1e8a830c38f1c11417e1c7837e802f005c70d8e08a0a734c43b64017802e386c1519052a0bb006c88f50578bf21892829d269205140ee0f782c9071e0cbc1bf4fb58d763d1636e869e802f005c70d8ea89e1707540ed8f449ddb0afc113809500ce20cc3d287e10ff24b826a0c2cb0e120bb269fc48b0ed91e560369262830f037c10a411b800234fc7da8d41207634ec6f48f0b1d2a00e407482c920f6426c7ef81d521921e54160906321320344087905d1dda01ec3c4878b0f1e0a94153828123c21e5c3eb8183030e02ac100811b0b0617448784eed88121064209906120a6415c1d2864508011e560008fb5207634ec6f48f0b1d2a426c7ef81d520f603a401c806301260a8c8088eed021e41743ca807b0f121e2c3c788710f2e1f5c05584cd04011e56074803900c6102420c841320c2414c82b805d0c420e9482f83d30f2a43be23680aa9ddb3bb400050c9871e413284dd09700011c3e387876ca1330b0483182f10e12418282fc09310e2129c25290630ede417a84bc393211b0b24844c10b05d141ee0d281a91fbe042c1c9906783ca085281bc0e30a0940d608585050a0e1c3c885502fa21614127ecc55b03153c662ef821a9e1700040808eec9183476c02a88c09ddb0b248268ed5871e0ba2760c2c91d430e4c1744e8d894e21c2713c1f306fd356e361876c9a77000469d8e951ab640ea70dc38f1a9d356e15192692021353e16482e89a77005c0004d3386d60392465c2c903e64942460c2ed016a1f6636190f4818f07cc06347d1827e048418947ad8bae13723c6c6df01c9005e03588c08003000400b90808ee720743f345a1823a057a267c1ef00da4a7a1f3c20101561e5c3e940178002005c83543e587560f521eec0390352481a063c2d7225502162618537080901fe2fc86a0802f0a740008fc500023aa492d80c700021e74704817303aa005c03f827501ee0aec7ba81ef07ba033c04243dd83de09d402980f7012a0aec03383dd215234c405880b5034a122484e803f240e01e41c087890f1e21c497187d7093e0b5c10090ab215a172c3bb84b10a16109485043dd80a603dc69d408ba3d2080203fc27503aa03dc15d807f019e0334042c103099e42a203fc2751ab6356400b805301ee02c405a81a50f1a01e4040803f083a427424490a8802f477478e400180fe00048218fc320ce3a840428feb0546408c0458dfb24ea0afc11381a9054e0a9401c88cb01d60a8c81181d50126019c6a78d4d022e426495391bf23c21dcc43881850732127c00b8f6b07c601ec20483dd0836423484483ff00ba188429a92ae87c703ac3c5878f0f2e1f5c05581ff055b160c87c4017893e0e6445c852107c642341ff8409002e0f9c84a408b9d42)))) (q (q (ReplayFast.packedGroup 6 0x39294cc4c508094a5e1629295845e0a3a947c031027d4a36357918ca51717c487250e3a1c61d3a944c363070d0fce1f98034a4e301b493852878a2a3f92941c05d07c949f691580e501360d6a93cc47108de390a936c36305be43e278bcf170d11495637e8edb8f0a22ea3f8d25505f649b492a81e5043a08542ca835b0136064c93d87f09c1338241f44ecda5aa05c40b58ecd0d063b6a93ac16b1c6549ce35186bf08c51fc61bb85b50ee2178c29f84bb0fe149b60f2821d042a165404e85b50ee2178c267926d24e301c429f526d83ca087491585b50a7e49ae2628770864b043407f8e48863b0c743938324a4c70e4418d82fb24a9496e2228e70a4ab07941bf9231019e08720c1c1db0232060a877c2c906fd3af620e807a807303a401c8ebd0bbe14140d290eea457027416780e4a44f452488692238d7e1a72910c2d304cd48762c881ce8f57106c3d5807aa43704ac1ab85bf2301485608a81191c6948262469074a40f1ce4900c5b50a7547b60959180a39301948e451e983b6060c90b814ca3c3017401a51d38c021cea8e6c0e301a209a400f8088a38f07a4092815ea363130c202509b897a426a8d0c1eb06b20b3c1bf519f86b24562179c10101690bae17980cf05d546362f7860ea2b721fc439512b8bde1df2889c6690ea542b628a8576a157047c0cd50a18d761db284dc3ad0801423643b888a87b31b0438d43cf879e00841ec5079915a41de3c28700a0eb040c05a5073874e0f4278ec6691e3941c639b862aa0cf065c89250638cd61892830c2fb062d414e0cb81cea06713ec2f55029915a223434550058e6a189c312805d07520f42801c5f90d3540062c7845b0ae93fd62c88fe48f9b1f344624fe5832e15da7efc82b10913f3e1dc860c9f9b17f42fd80349f971b243b84fc58b1a1db27d2c59325553e4e37486e701ca3dd428085e69f231ba40724f8fa3fe0e1a7bac20f041203927b0c6bd0ed93d6616b86f48f97477c3e54f338afe1db278ec5f90c4d3c6611782909e2f22dc4454f11897214040724f0b8be21a2a77fc4c10de93bb6033883723b24664419800d04bd3b562cb915b01ca02640e64ec18b1e15ea75fc05701653af60868f189d4703d407480f31d453ad61f5924500f9134626181e10a6213442b7820f0b913a860f3810d249d3a36032852d119a450c0a94e838bfe1a6a70dc59503a13826922807a9be7105420d90869ac30b241c784ca9a8f049493d45bd8b7a1fd628a85748f3707a4092819a89a315bc86d43e7820e0e0e0289112864f07a40ab42038c420f5a08dc5150b1a16ac2ba40ed84a20bf418a407f8d7a01fa00bc19b033e04b42ba40018002005c08d906b04060e0c076816b1be5080e07683271be503b63fa8fe520f603b208dc01707ce039c08d80f101ea03a41018fff1d0613440b88efe8407080c3cd91c11d511fee0f1839304391e6e10181711e39080e10191c102d6484472e4203a5aa080c97243e7802e046c84d83e702e63e921f3d09b02361fec00b80011ac20f9c70482c90f36059c7ba838f09963e42303c60725190f9e16483e7019a07bc6a381671daa3dd26a3c2c91daa3fd21f3cd611a8e382416482bf00ce02547858e1b02ce3e347ba83e71f1e0e3c4388eed108e01dc46886f705d5386e1648ff5071e0bac80187090ee1351e6b08d471c1348440b98ff49a8f0b2415f8067012a3c2c6a387a510d2386c0b38f75071e1dbc1758e091f25386e15f809500ce1e9443482c91fea0e3c3b782eb200a382637b86d49a8f4b640b3876f1a8d36ee325873a9ac305c40b98efe9ab3182439d4d479f1a129c7c94d458132073a1f3cf8d094a3e3a08dc7fb057e089c00b800121360f9c6dd811b1c12386c0808d7705464b4a08dcdc903aa364408d816120c50f9e000926907ce1e7475482a3205134ee2da85e28ff7005c69d8de90ff605cc7ef48c7865623061d883af0e751fee82680171a7637a40b88f1123823a5415192788ff3164c24947f5820e3b023e9d1a104bd071624581c50165134602992c320a50f8e43385a6802f005c1f1800101ea03c42688fff0f373fd4164838f0996400a269c3ab07a1133625b840087c7005c00083e3099a134475480eb1fe913460738ec0899b0b240738ed487c71e748c68e088267224c42d8562823736440d38dc8802f046c0008017099a04cc83541af8dce1dc2099c13304e640648e6838f0592480474d803920f2132c83a8fbb03560f8c7b0832f09a206bc3e287c3236e3f948f387d30f36075403d820109aa02aa1f1c13304e6406483c838f0592480474d84cb20ea3eec0d58eb520e2188402e811709a646c418d82e904a20334118837e835f0b2492a4133871e0b247dd8d451a8e0b640998f1724223d840ed8119231a3a6c01c807924521e243c5831b23c21e5c0d780ab030606141af86b9068e0f8c1bf81e51fc906be1c781a503523f94085906682673eec08b803b00f21e2c8ce8133035e3a6a268c117071e07bc197903b068e4a3c0c18fe503ba042c83b821d0b6a0572099c03b00f21e2c8ce8fbb022e04cc0808099007601e43c491bf022e0e3c16481a509a2069c7b08fe503b605340f2821b0a4a149c83b90730b721fc603880e489a700e426947c78446487c8d0825c89a304040d287f51fca069c8e98f16899b005c0008df320d6) (q (ReplayFast.packedGroup 6 0xd7c46a8d2e849317544c585d5011e1f3c053890f0132026c4c6824912ee02a473588d582fa234e9858986888713bc2f54249813e027403f8099005a006c35f824884df1aec7a240a7814e175404787cf1316164c2c6857f0ed6243c17b835f0eba026404d826f12fa4c0c221426f8e8a1cf406a809f01320274015809b0d4217b42ff826f000225dc35c80a921da39ac2b089868f9f09144c546818d821db22eac5cb2651111e35c9304888702a473544418bfe1bac351429f9df23b9c0d48e4084ab1b0c49d42498936126427783d4811f023c4a542458132026c99541438e8a1d3a052c58d2615028e77881a91c71023e1a18995265a0294220808f0146240c1c889a28147027c04e807f01460c441c88ef5120a2464053c2f70afe1cf498340a38146035401582670192006c04e809b1f5a402c1c7901504ea374480d9121011219ac05340a381aa00ac133809d0146050c6f08277071e40e20a1c09d071e0952051c0c920b9023e22080a526320d0c4ca932d01aa00ac13380c90036027404d8251053e023c49889150d02447c221899f02fa36da047c09d013e1dac34f802b0036094406a82670132023c04d85d51206247c46a89330d02092412288df088624b40be8e671e5a3ecc7dd80a3028a050c22387791f7e0b0c25688328d03027404d8fad07223a2a2eac6b7013a027c3b5869f01aa00ac133835f0192006c04d82471f5a4064805901b203a2634340860f10fa200415782d904ea374489091190e2e029a14fc441014a0d0c4ca932d053e00ac00d825101aa099c1af809d013617541238fad20160e3c1c88e8b014e24143718259122d175649f874505ee4cba221c0d30192163499182171de90a7e1af875d123e24c417b86b7069a15fc39e829e83671da43e781b2888302941a18995265a0a143b5898d26464bfa052c3910149095613982711bdd029698c8343132a4cb448888fb128202941888ef5121d029647d894112f20e3c05292fd13460d7c3ae809d120a240c489891b0e8a0b743a789a11fc622ec2ea9076814f027480a8e8b12060b7448d40a5871e23ec4bc894101aa00ac133809f0132023c04e876d0d861b044bd89af124a405474590191d12402c7ea8f4b0576241446989031216110422180a5014e075c08c82552359249604c809d048e240c49788df124a07e40548e78935f24544d1d3231de925e606a80c912f1250606a80c9050a25044d18979a1420bb44bc49a3850a25044bd4979935e42844bc8745264a24124bcc09f013a01fc4d192ab121605f44bc49a38d724cd44d1899e935f027c04e809b0af615e439a876f0d4525ee04f809b260615ec39c9323062d250604f801b013a00ac128807f131923ee064809f00360274015809b12f60a144d78941263e0944188807f223e23ec48c89a903f23cac76e81631b6126be06a80c90132006c015809b05da1db436186bb0d8225f448c893304a24cc44d7497b8132027404d8e671e5a25ec7d682ab071e3ee24bdc09d01363e6c1888ef51dc6058446d49418132026c15182991cd124ee04f809909ea1262488c343132a4cb41af875d0eda1a94991891112763bd42c2828512f62504999c74513431cf48fd497b82fa0354064809f00360274015807f0d761afc12882ed26664c7c492824712f524ee35289050e8a24ec48c86bf266a242a49dc2f70e8a0d7c142932e92230d0c4ca932d264624ec985891113420a1477a493b86862654996876d0d4a0354064809f00360274015807f0d761afc12882ed261624ec4cf89790e8a268a985c09f013616bc2bc4ef5813a4c2c99b81a903563bd299bd30b0132027471e81a71cf13a2e04c809d1d1206a47ea49a381324cd448889a3125a02a416e82471d154cd61af875d0e7a160c8fd53338132027404d817d01524c7c73482991ccd4c360be930ca66302a41238e62a65f0d3440a88b70e9d4c0e9818918a65b026404d93292657165410881cca5ff027c00d809d00564bfa994c8ef0aa6262a982c09f013a1ab435b9304a64f11142b1532582fa24ea8b7c74b22dd4c8e014801b027d4c862f88285088a1a2a98fc099013a026c7318fad053a3eba98ec76b039936de6db82731f654c6e1428fb2a633034c0148156a62f19a43a8463f8c7e1cea98ac4c9262722b43c286fa9a5f1d7404e809b06a634bc14f53118d5a0a141a98689102f223440b489f913e22b2987c8ad10f21832986c2591f6d4c2e04c809d0136399c7cd81ad1dc54c264468688a60f1d741af92e0a60b25f403f897aa60705f44d05301813e026c9744f45813e02747a252ff80fe1a841288737062d4bf635686b313694bee2f8860ea5f31d7497052f79026202a88ad115072d4bd60be829f069d4bce2da85e4a5e3027c04d85150af539ce0d681a71ce54bbe3c288aca5db1b7438b52eb90ea223c394860ea5d314542df857ca5cf0b3411a8268a5cb2d4c59e83bd165d4b863568285115e477c1a6423b847608f439d52dd812a0ae43d252db845a09a291cc4a907420fc491c844ea5b30ea41eb866107a14b4e0878508854f0e9415352cb82160e5417452c5895a0e8431983f0a58718cc1f752c18232472295cc46508d6163c85652b3812e12ac43852ad82d60542954c5cd0b4d4a9e0f5835903354a8e085929f83ca039294ec711072a0baa94dc10b03ce) (ReplayFast.packedGroup 6 0x812714c48711ea442470a4e1f853a0aac6e84e15881201c40358e1f082210347148e151c5e4c7e0138019090a0f42717c06b00e2387c2068e151c5e1044714840901ba032c907c7770eda121c2834d9981b6032c1784d799c4611cc6bc4d9581ba032c38584810a0d364e1ea83d10d8a4cc26c8c5070d8a19ea47ad2c111ca23d26b4c07100de4c7c82c493d883a40c2115c41d2179010e03580710086363c0368ed302d623aa021c41500d6362c6ca8d99127a23943a88411081a08ac6c980431b1924f6960806b1b2a36640358d8b082210346c98d971b1a08ac02188f591ea15544d5404380d610240308027003216ac99c90ff1d0224f41e88d811b22360c23684891ad2025c2548d63008635fa6ccc06b1b2a10244b5806b00da35f499c933b1b0108ae035806f1b0a036c06582c3057636649078d88845308ac114877ca67705a429388f0a673177c2088d92a66f20d48ec91411066002c0a652c18b964b0299ac5f10d52183a3eec5f70c4d010e02187dca2331cd429e4deda23237b2998c023003243d409f532f81261f72952c7770a1518362f7860ca14f38dc0eb8e329f4710548534e81804e00649524e6f9cde3e8c0d58e809cdf06b40d38e6ea65b01c40368f4302c63bf2995c58f1ad14ca613988dca617116c34d52c191ca153c2a888fea43f009c00c86c30d820f4a876c1db258135a606c802321ea06726b3cd671b02358c0d48d7e9acf359c6b481ab1b61359e0d681a71acd3ad636186bb08c9255600a80071d69240e35b8902927b009c00c861d07a9239e1a1875284b7487c3c4825b10e123964938dcf11ca24f413a930b083a4ca4264807100d62554876816b11ce4c9483b5329867e4172876c0d90196087406d806d1e7a0bc48b289a692ab175c0b988f4927b239498584c901b2032c038806d00d61d5419f821d21da36a46ce84110bae255449e93258cce10ea876c8e526160364065806b043a4c9447a85d71b860cfc83b89a70cce43b2992c0d901960874472930b0992036c038806b0eaa05940b48d81062236f44d38271087619bc1788dc091cb4c2c26480d9019601c4037806d00d608744d3843b0cde23949928da102d236fa992c06f00da05ac0b98f3891cb032c06d82f101b2087403788e511ea23f42eb82e11fb54c86170838c9e93149c7a4504180e201bc0358de7201f403c13b9040a63f01c4037806b082210746f3530b91d603646e780cb043a1d54037806d124e4c2c0b5817102e63b1c79c831104e63cda985c0db00de01b4035930b02d205bc6d08dad1afa0c446cf82711b5e132c6d1530b81b601bc036806b1b7e372c6ce81651b020c446de82711b9a132c6e053059b0605946cf530384ea05c478452ff9b4605946c44dcf86861d524cbc06f00da01ac4cb8da102e23b2a4cbc06f00d605ac0b28d8492df01bc036806b1b9e05ac7a4496ba5fe25bc4cb855112d525be2a3854b12dd4bfe47a88e70a8623c24d3c8eb131215444b3493d927a09644d3507791ba41dc47052e182d623c296bc1691b494b1e0b08da49df33be40b3816d1da13be677c81631e7d1ee613187b902a5458e06e80cb0a161b0c28248c981960374285850511921dda88cc2711c0143b60358dcc9db3059c0b68ed892ab25bc47381fd12a941fe038806f0dc6196283bc25911ed3b9e7738dcca0e716443b6507191d626240fe8958a0db41c4189505d80de01b417c833aa07317dc32b501d80e201ac703827520fd406688f801f04cd40563c7883508260fa4004807a9fab0aec8ca47758eea097a7dfc7350e7208fa7ddc39b081a0fa2416c22307870b0c12f40e981d212ac2af839d08e6112441e91e7105a01f412383c29f6713747d6d2d710953e6e250846f08920f04416883c9f0344e42004f45898a1002796c5ff0d453cae32492da9dcf3fbc13a8fe09dc70e9c2314edd8ade4602756d17f04cd3a2e2af818a9d13076c08c81529cf3145c734c3b50e75397e2b8910c9cb3163c22985bc9a5f03f404447278e4e2fbc3a2837517651c9e3a2872706ba2ecc1b78c3c8e4f1c9c3a08ce28e4f34bc91787270dd6339a4c8c21309ee179a393c7270e7a1c844c892e09b6f04342f24991868e34bc91785b50e821d142bf89911a5e4c2c28a85b5215a48bc08d84c11b6d37862608693076a11926dbd22f05ae16d4979853b24e23dd43cd499185ae33342c18585192a2ecc4c8898f19c62b6c1be86f11eea252c27b80e49a5f1d0c66049af9eea252a446c8ad111a1a1a42ec88d10b9268e0378269005603924cfc5850eb60bdc0be916293171b8c3b8497d88724b1c21e497b809a461a4bcc5f10c19252e2ca85e692830794915493f8ed607340e58053016924ee22d849a920b17dc48244778bde1ad43068477108a21ea498c6270c4a0174839492d8d9617d43434925878a0f2c01a491f8d6e0d8c12382db0569246602b80b8922f21f43f78278922b244430749138482183a488c8771139242e12c904e814f029c4a547d38fa601f212ad06d1d5a0a7484240a7814e09544ca49058cc21892481c2470c2123ee355932091bf17bc39f90ec91ab1bd43b848d391a6397c2378e5891a711c42398f8087bb07541ee47cf85da0e5a12ac08f0ea9029e05389368493164c12a40a78baa1f3c053890f0492262c46a858511a5235614286ad05ee))) (q (ReplayFast.packedGroup 6 0x1c401c8f7302c6022c204931f1f4623242ef92711c0a429201cc08b1b221024038802700320e5410b8039083a423c24290928073102410b808b0086364401d8071004e00643bf8163007201840e28d6904ea4a143c587db1d0224f411183d50c16092a030c0710812037406580ab0456126481740398efe058c079840901ba0364065807100de01844c7822b1d7626ac82d90b905764a143c4878b0f2e0e4401c890d217d26ae013801908fa0f424c7c40900e2263c740893d0556107475b498f804e0064242c3d121760374065848522164a92486c1df25651dfe038840900da0064012841d1f0e3e2c0e28e5b05561dfc7a741c581ba032c00c81c51c491e661c8906106fd085e6c880712386022c6c88071042e1e62386c2df06c60e3210bc39500e210246f982170e16263c1a18d74842f102406e80d901961db488585050b2e085a1cac39501b61c3424cc40900e208ac85d91c2872b01c420480dd09320e5481a822a872b0e5406d84cb081201c4013801907a21e6620e841b215d12661ca876d01b2032c2cb9256815708ac24491c2811701c40458ff3015624347f440ab808636440458071026201bc7ee8275265a2372045cd9100e201b405587990932022c0eb841d1f0d022e6c8804302da03c401d807100de01b469f90591f0e423c08a928504ea1e2404591bf0b9626ac45c4d3f9b22010c0b680f100761024038806f08324b0410087d523ce01e47058d3f250a4144740905a9a7f01c48438e812125126624c80ab00e2428c486c38f01b6032c17447998156010c0658071003206940d6849901623ada24cc41d1b2104d62c78498815702ac0eb806d00e207647c481d51e623644021816d026204d488485db1b5236340e888d8826b01b4038840901ba032c28291630a163e2c995877681573644021840901ba036406580710046364c282850b026a1e6405585970b1e0674737890c815711b403887770e1e05b401d8ebb212602ac90292848f330374065840922c634fc282413581ba032c204850b0a0a3644038804300de04d4749848b0eee416a09ac06d00e201bc7ab811501ba032c282846d02da00ec0d680ab026a1e62705d0b100e24104703c2732041364e6c880431c0e1f547058d9323ce05b401d807100de01b47148f57022a04d2714c16d250a38a406d80cb00e213d4244920e9c173644021816d0262386c6d488d89c0f172c6c8804302da03c41008da980e2010c6c88d93035a05b42048da92176106c7574da980da01c472d91091d7249c47024d93834a032c00c80b09b23364402140ab835a03ac0554d9180d601c40368da91b1f059447549ab8a86152447289aa8e1b1c348884d8d891a38a2045c167011601e26bac0dd01961c2c6c843e387c620d23bfc62104a113863bf84e092d70a14866404392d6102401380190086164c2ca83d10046006409f807100d635d46c7841b1e3d35d620a840d1b19010e818804292d7010c6ba859b24e210242f1896a9aeb35d420a8d75081201c40378d930836487c8284d938086364c6ba8e0b2062102406e80cb00e201b40308e071da63da420d80f304ea0aec7be8f8b21761ddc188910b0a0e3d3c7a1847d007a05cc0ec8f8500f24acc3c44e079b2635d420480711c0e487c6f94e079aea09d4021859b24e2381a70fc0f304ea0aec43891c90f12001403c4e0b9aea364c03880430b3649c4037806d082a3dcc825901d1c0f14944954d759b2610246ba921f267d35d63bb840901ba036c065807100d6006401285071c1637e43b686bf091a0a447038d749c17032c20480dd0a0e01ac206921f1bee01ac06d8019004a1db435f848d052235cc703d2811c3d381629288f09b27010c2cd927108120374065807100da01ac6c98e0b25c2381c6d2840d0e1e381428590bb22164cec6e152e18b3649c4038806d082a3dcc29292e09c1701c4705931f882a10748514d939b26010a8e1c41b2165364e2cd8d930bca40c6204859b24e225aa6c9c0db01b2032c1ca821d0bc61c3c17740439b2610540214d95844e4652021c0431b2601c40368d951ad210748518f87062205ac9949030a0df0afc8e14d959b26106c47a8d950bb61024038906f2166487e3b690bb81ba032c243921f0a0d1f1e13987c6a0df364c47a8d950bb61ddc6c9841b11ea36542ed840901b6032c03890bb20de483e1768df2a0df01c406580dd0a0e036c012876d0d7e12341488eaf053a41ba85dc0cb0812037428388f51b2636542ed84870ed9263e4ac82df131d42c616c82752081365620480dd019601c420d841d216242fc85d931f241d364e021840900e201ac6ca933d1c3a105c6c98e0ea67b01ac2048411081a384c6c9c0270032364a70ac0270032164c1e84e0b80e201ac70384111c15365647a8e1500e201b403585df1b2a381c6d28dc30b6a4cea6cac8f51c2a3654065840901ba141c99e840901960374283921f22114cf699e933f80e201ac710ce21081a385a99ec5db0eed4ce62068df89c53006483a4d9591ea010c70a8e291b294cc63f0825e9b2b0c4427a85df0bb63654884806b00e2036c06580250d7e123417682911aea387c6fc4d958812036c065806f00da01ac2068de51b4e37146ea8e170446075c3b68d950d8a1234708867505da35cc04b84a90c5e37dc0758fd584e23f52717c16903ae) (q (ReplayFast.packedGroup 6 0x189a9e9c5f70e754f4662d858718c9328e35686b919454ed62fe85fb27693e262df8f889e2f3c5c3a753cf8eb61d6466553cd8e8a1d045d753cba29214e29e4c2dd20f14f1e39b85fd270d4f069e08c34a78b0b6c1c253c18a9e305a9dec2df20f1483e9e0920f27794f0e2c08ccea78332e466c854918c94efe04d802b270d4ef6661854318dd4eee233936b897e4daa9dcc5f50d961a229dbd3a703ca072a9dad3af006a4ece0c99386a76303442e453af860e0c2401a4d45813635129d6c5fd047d4eae10e81cca753038c06882eca74f072c0e780ff0439126e24d81030a154e9607185c8a7470e9c23253a18cda1d42658c6ad19614e5e3569396a73f1ab435c8cb2a6cb18949b2862ca73b13141ff52818d8a4a029cdc82107194e6636486fca72f1acc68953958b02332a658c6b30d7232c2684c6b30d6e34229c9c1570a814e462888562a71f4e3c2c18581194d4e3e67b858719414e36301873aa717014c08080b0a71322dc9aa538786b60b3c1485385848e4ca29c1cc4d0b122b0a9c0d381159e161c57653818b161624653537f8b162a429bec2db21f14dee664858319214de66688ed316a140a64d990290bea336a180c3010e75439e8738290a6ef2ea42c08baaa6eb4dd42c0858515a94dd6662858915a51e0e3c1874ea1c71aa48718978a6e71adc447537184ce196a9a0d34108cd439e2fe90e690c3458c430536f90ee208a1eac05d07a94db60bb827f06b5439612390e4a6bf164c9af500f89f61c627b9c107201d3d0e3b58f431ee64dae2608770a6d321fc45953678bde1d0487253658e6e454a9b1c827240515ce2b9873aa6c313d42f347538cc61d4a9afc4f50bc54d761fd8538a6b713c43328712a6b31cfc8fd53578ee21b2434353558e821d3a9a9c055017139a61d98e68a683038c0689340a6a302a41594ca98d6e1ae4654534185d24d029a7d34f158e161c56a534f8b12162c646534d80aa02ca9a5cadd0b16325a9a4c1fb18a94d1e35586a919594d1608180b2a68717dc32e8626a68312d42608716a67f14740cc857688ef135423b533d896a119290cc6ab24314cee18091d2a65b0eb425e8464a65710cc028843aa6531d642f886a9263f44cc307488d8eb217c4354888ca50f033c0689286a62307ec0fb8a64a11f423c55d49cd83f62732970c87712f125ce01c8972903320641a952c382120222960c4f301c94ac628b80349e171aa478552a9876a11aa952c4c90df54a8e26082d1250d3d5e7ab871d0e3e1a2c42e85689eaf22bc81488571ead4a1e14b803308d54a1639a8538a5030f24482527383d204940ce4e79821a142a3e6ce7908d506d63e681b4a4af17bc357930ea43f222444d86faa43317d48145213821e0bc2907c5450a9e3182902d1290e7547a601a83092387146439d5163904e0e128abc3fb1c290e2695e8388a297224c445868aa1cf08bc31550bb8cb6195433383fea17313bc2f150b1879218aa852c05d093940a63ac9028a147423430750938d4e3432847c1f91439421e168871892cf00e44b3505b8e7e26ca828c235059a0a5a825c0cf019a0a5c017819aa08307ec62c50358a8a29124d9c7590d5217c481449b19a261abc68549ad935a1a9c35489b0935b26b435789b29f6703d47d940e9807a03a2101c05d040504de0238136a02b03d480a4f9b873a3e6a23bc3bd08ed40c61af9310a05f1294954502383e6486a746c1df1d194076253914a8f0303d43c041b186c206c23fdc10b0ff5403e1639018a00710548e14e8b83ba3a2a49dc58f12753fce25892c29fcb0b249514fdf823247a27eac10f24313e8e36192b091a303e446848cf895a233a466c06911993d3e2c88f4e865308dc1944d6980ba35a2486c4a11219092e0f6824a9f170b2c909492d8d4e24b27c4c591250d0c9e09283269e3b1b0478e4f87820e230a7c2c6bd200536360f68d8c9a5f012c6974d3180a634c27bec2cd21cd3dce233846500660ecc7f282948eeb18cc3ba4f578e5a15a27a7c1970af13d0e3b581970aee1ce41ad4f319e62376413a90229e6309c41398dfa9e3f08444a54edd845a099a769c2470d6e463275cc2c704d909ee12386b704f6463443a87ea9d6f00c41ea4329865209aa757c22d04d53a4e2fc86bd0c4d3a06939869c9cb71ce419d4e29a34601ea3f8c3910fe10fb61cd83ec9c4b040c05b495589820b4434b86f48eeb25543ba4e158a2a16fc29c4e0b8b7e42b2703ce071c161ac43578ca89c17381c68486b51961381e35386ab0d5232aa702ca470b0a27126d4c5f70ca5364e08382f09b231abc3088d8f92221bf26c6c12d1db935d6026911a9ad3188469fc22f04a126ae0f690aa836316140d8498f8c0600d249ec3a51d8524361ce846f089123d63228f44919308d48ab482ba01e09d470347db824a47ba3cbc6bf0c0a116434d43c1986a151461f40ef882e11d402284a3073603bc7dd883110560f02077c41708ea0114077854707823f7c26e477f812604640ed91ac8787151c2a68cd8811702348c380d100420ffa021c633078500e601c8043082a01b40358409082210346d68da72176022c47a44998b2e0742242c6c521c10e561118fd4849715c40ce422b8636468210bc81d0dad071628f873a815716d429f40439b1e010a045ce150ed901860ef852d029900e66c8804300da) (ReplayFast.packedGroup 6 0x2b41dc8771039a166c0fa887b186e2eb466f8b5319b60b7c824c2590d96412243dc7590e7e17c44bc887310f621f443c888710de209c45686890bb2434c37c86cb071630e2944c5c507ee14fa873cfff0ee242d625f85c8a12b31dc3b885c9098626ca838d1490f9a171429f50298b2e31dc24a8771015a171447280e49fff1304734846a9fbf13949604c7d90ba1a1a63bc597092a02b44d980712569279e019851e9367165c24a879d0869150e3b8857922fa255223bc59708d648ac05684f30929071e1b681c702ea11dc2a189b31f12292c633854b197526ce63b855114bd150e23b81c70a86332c7c487bf949e31ac2a58cbe8a8711dc0ba81c719521d642a187bf0b0e3f7a3dfcc8b1f12322451b854b18b5150e60b87bf1f12150a3dfc551143111de0ba81c708ee1efc538855118f91efe39f8175038e11dc2c0875b0ab632a43df89b319521cfc1b188a710ee3ffc1de89030aa2279a7ffca3324162cda4d9cc1f0aa22882396c73f088a1d6c45789b326da1cb27d8c5810eb62d4c9058a4a88ef156c9dd81c702ea32a42c0875b1f62111423b8fc39496154463344779f86459c23b8fdf8e7e0d8c453932910ee091c972897888ef305c23b8c389f870f3c28182eb27e642d484a83bd25ca31b41708c1699531ab465441c782ea45940e34f51942a151c6184899a70e0d6c0178898947f230420348998066147c11d41c785f61b1c703876d0afe16440e38177037e0c5418b834304824f3c7d88ca31a9a1cb444c8a3f19be434c64ec73f265128fe26c94170e011cb642b88870e591efe64e875b147d071e363876d0b224eec2bf8e0705f60dd40d2834706da4e1c8a9835b06f2007c017803304760c5c13f81572252070c0e385210ea20bac33393cf1f62328c3df8d4d99ba30ec5278f5116ad1efe22287be9947331c6198b4f1ea2291a3dfcd4d0f7e328a6a6d05b2052337c61b82df1a991efe86987bf09b205a40b58fff151237227d8ca37184a2cf46478f518e7e482a738c3632709328e3df8fdf1f863ec41558e708f7f3d4472e82ab1ed50c1e17d834328050ac616a8eac82eb328c17d8307032e454c18b8a4902620d6c13f8cd50d5a16441ba836d1c161a045d58c351972335c0a3836305be0e1441088230ffe1efc40682b1055e0c7405081cd03ea2d44139817499470bec183819722a644ec2c8837506da382c6518f578a8631842a38a2899474e841a24307a4ee0c1a473c55118dd21863c2882488f30384282430791ce0db423c8ca319ea4f544c48c3516a20c1c1b182db108b1c7c66c447991ce4f5423c93cf27b630ec5ab907106c60b6c674871f8e7a43e223cc8e727aa1d648388479130a4ed4a0044798eb241c49ed8479192e309459e873d26f911e63ac907127b60bec873817708f230fc4ac93b5278111e6222875906c63d5c23c873d0e3e2d6c86f82db10c111e61b1888f115e231487c882110ae211414e92890ace174423c5071a7b60bec34090e703760c1c06580db124e23ac838895905d20b6c69a920a860f19a417d90e703264efc18393f4a1cf1b04873866b278d34662cd877091cf0db468c8cf511ce32c49ea8cd7186a1cf493652bd8a2e43da68cc36d11ce1cf465893d51a32339c9e78c9318760b7c26c93fe9a3334643ac88e70e7a32c49ea92bd184a0d8c447882111362cf490185d7219d4af6a0b92bd0aa6285295ec4d90eb21cf49ff4d1991ce30ae2a98a5091cf0db44738cd5198a33d465893d527760bac66b8c8d26c630d2473cd191996346461588e7199d30ae3ac8d1919624f541758ccd19162d3c5238c2b186534669ea8d19257a239c67452bd8eb632c41758ce719262d5c5278c3b1857505c26c81fd241634d495e8d50947f2d1c615920b147d34661b68d1891cf4ff447352bd821a087407085089a334af49ea8d190eb632c49dd8a37142a0bac9b1d417088a0d8c6a690f89a334af43ad82fb27ee4f5468c8c3f192e0b7c22284d9187e32c45ad82eb26c6482a68cccb127aa4eec17593a1282e140c8c3941118b62cf403b84db1a32504aa0bc2df05ba2c82a0ac2df27fd504e3ad82dd2822482c60a807709b637f2a08c44509b2425295ec75b19624f5464a8c3d21a64eec2228a5105d62d640fe82db2406353495e540f8cbe1d42a06c553148d3b6e76d8700a80b0b7c16e8b22a6fb0d8c9be53b58cd60c1a9b1cd4d280a3542905c36303fa4d8c3b4430785f64efc9fb93b50d820c1c184920b0c4d502e25f8466a417064c905540985ba1bf2a03c5170e75501625a8466a807454c1895401999e153c63153ff86c641e29fec2fb06860c4c18a91530c3e06fc3b653fb85be227a9fcc33f22f5159642b85648a87150c2a88a44a7ef04f41278316a7eb1a0436081bf200a0c5c39d85fb21ed4fce26c84d518d94fc652393dd05be3332396c44521be159c39693578b364d5a9f7c2df0df94fb61e58628a7d721fc44c53e9845a195a9b2c4bf08c9439e1ad82cf21cd418e2fb93e086131b0483143078cd61b049e39365060e0c2449253e78dce13b438953e585aa099a9f1c5f70c514f861fd8652a6871b049a153df8d8218b29eec1fd07194f6e35c86ad19254f660e581cf01fe02d2873d0e705224f5e00f803307a133d63ad875919e94f569ea85870b02322a9eacc8d0b0633129e3d3c722a6))))) (q (q (q (ReplayFast.packedGroup 6 0x41245975359982e1524618509585f60de40ba859509de178c2f585b9041e42549c3936306b506e617d93bf02ea0de40dc85b506ee49c49ac51639986294c2a58c6e837331dc8b182fb187e0d8c0dc516385f6458a758c53d1d6214e29c2cc191716051c508532b88764cac88f536d832e15ea9b1c02524554d662ca91332653178c2f585b91ee94c961d28402a61317c434352fb87f610e2970c6c70ed94b06666858319294ad62da898aa3f716d48fd52a98b5e3fd2945c703245d490e1b1887a9b1f091c6c751fb8b2a1d542f2820f0fe115962b288aea28f244415a4fcf991a05d27a1c345062532362ca876c9133333c2c18c96837333a42f88c3f13260de47a18175191a4efc1ba8899228e1f6439d924319d60ddc2dc82df070a4aa441081b910ea3f3a8b1cf4302ea32349df8899228e1cec8b18025004e01ac038860923f6259a8cdd19b2519490e1bb9133129642560db90949f2716547c98770a417144466151fb89de4c92150c6cb0541458e0c78f43277e05d41bb9163062e44c4128802100ba06e49b5846aa2c744cc2ca81b70bd5451e0c7851f004e0eac1d98377037316548998495037202b44a585b901c944ce27b84e701c93d0e0ba93bf0b2a065c2d7938706f23d3c3b68377004a3d0c8ae84e501c9437e42e90dea1cf0b941cb50e58e76263e300898ea1a74e3401a50718e8a41262f886a921c92ede3a18745176d3ec63328fb0a0531ffc4104cf5832e40a20e3c51723a505d60ba8cf519a205d467a81c70aa6292a693c5451975071e67a81c702ea338267ac36d20e2349c35b90d320923e2467a8c351f120dd45d5874521ce4f543ec8cd70f070b7c3c150e786ea2eac3a29358a1a741c40e38cd8a19f1b8c4c5871511961c4a154c5c50ee10a8635b873f0542223c45793291136221c37e829913650a86154889b10ea222497d82a1136541c61b690cf20923e248388581281941c6867904906ea3e249e786b70e7e41c45c7836321f20b6c57e50718e7e3e2435b93cf0e8a47ec1b1874520e20d8c1238b20a0e31adc83850cfa092071c7c48ccf0b024f3c35b873f06da30fc529920b16b541268248cb9038e0f0c52450a389fe1c621e0c3c1188541260e390490aa640d284ac345062941c69458c3aa093330c1e18a52a053454c7e1c34522750c1e43e87ef2189071e18381c702ea33427a8c07704f90c1e18381c719a91cb63d188670b490c1e7a883071b9e071c17d872c9f630fec32c4f519b9e165c6ad81c71ea21aa461a8cd705be39c497d824716a1363e35482e11b1e4bea7a8c1c71b9e349a738d16310f9323601793b28e5b4f543548cc51a4e1cb46464d91815e1262684c4c30ee10c1e0cb83071a11353643b928c9a1335340cb86a9038e30d46c882fb10420d6c3ff827f16a2091c6844d91986a0e1416d8b509a9b071c693c3631869342616d82ae8ea70cfc3a94cdb80b24982664c2e10df90aa62f886fd05360aa485189b299470d8c9ee4c778d5a34224d9c5f10d1126163ac913312f12446400887c838f0db40e348e58b02331a43dd2430e0121861b182df219e216e430838488ef244438041c790b611dc0e390f502ea1a9447293cf10f63f0c4c2858118c6154452349858e7e26142a88e7113b909ee12c827a930b28a49058b2e91cb11dc0ba81c721ea1a9436188e4922b04140e848e5982e30dc61e8c3b09b617c45909417048e245438048c9915a17c4984485b88ee3e247ab447788ee216c0e390f50d4a05d443dd395279e353242dc2fb038e43d4361859706ea065c7c49153276e44ec90882eb02ea32fc66e8c3b19ce2ec45278b5705c2091c0a38f4c8c7317d43a486cb0b3b096431c45438b922352272c5c308a615e223bc1c721ea1b0c352837502ea0bec9df837708ee160427281970326063c0ab854310f6216c2ce487b8ea24ddc6668c330cce4a2416f826d19920bac5a786f52091216e2c0876721ce42541dc8c3310b64fc22a1c9851fbd139623b85810ece0bec9df81c721ea1b0c3528175270e0d6c012803304fe232411d823d09ca33346198b4f198e50149f8824710421ffc15744e585f60de41ad837721ea3e242ce8fdf0d861a942cb85430b861dbc86990bb077212440e681f509ca0e1c42dc82110ea25e2272cc39187a2c843659417048e364223bc377038e43d436186a506ea05d423b819709ca1d4461b8bad198e337c33382df04da336c1758b531f62096469e459d9496151c65d44e586ea11dc0c7819302ae065c0bb837705f64efc3ac81c721ea1b0c352817509ca1d4433390712512328c37a87710b3623947ef80e520520ee42108979228e21cc287856489cb11dc0c7819702ee0ddc17d93bf038e43d4352817509ca0ee439f875919463d4443d859d25c2216a43dca4524162d32272c87b0ee2172427284c3097e26ca43dcfff18ee23947ef447786ee0bec9df8759038e43d436186a50b2e0dd40ba938706b6454c9db8379004a00cc464823b047a44ec90882eb08ee226443d8c3714962eb466f8b531976051ca0b8d27241521ee7ef827f0d861a942cb85430b36170c3b790d321760ee424881cd03ea21ea2a1c6c30b2e150a869c5970b8615b407280ad092911de87a86c305f60bac1ad88c904fe4e1c019802506f20ddc9df86a50b2e0dd43a88f890cce4a2407284770dea) (ReplayFast.packedGroup 6 0x17fc9ed4e6baa6e3e7c735553f8d8a18b2a9ec11f024615da3fcc4f50ff154ee36d8e82aa730274168949aaa6f06b47354e65835a069c7324fbd812a024c7de477589621dd2a9ac2d1052d54ce3a494b584b252d27d0c4b708091e1e3c390cc9cff40ac8428271209d36de6db85e29cdb39b40d581a71cfd39b673681ad1f413bae7758e44aa5f54bc71d55319dd206a477d4eeb9dfa06a4775552f9dc206a47794e7d9c8638ec72284b104460e6c20691bc9cd739f40d38e6a9f3f06ac7cf4e9784ea3a5aa8bc03d2a2d54b601e807aa5af05cc96b552b82e605a46d1552982e605a46cf552784ea4052a92d17f04d1548e11d828eaa4312fc771551f846a191c134551d8b4a044c2ad819caa3708ec8ac55198c861ceaa8bc27700f1366e0b981691b35545606680e10a0d4e8e25a93a2869f0bdc1a7551383da066aa66c1f102b9520ea6694831b1132665218c99028e2e920b0c1611c812b9e57389cb03fa2af2166c235059a099aa88cedd009e033c88f550f820e0b1c1785465824a5192a86c1050439542e25e83ad080d542617c833d00b20c52a83ceed07d65416007801523292ade55b81fd03f6271a55bca1703f22ada3d6c4110f59532e35e94caaa0716342d78576aa0304740ad54ff85aa09b2a7ec1ef02b953ee25084dea9f313ec21e54f78ee253d62df94f3897e118aa78c5ff0ca953be2308574a9db146429e54eb867a45eaa74c361111d539e19e81fea43f487c34353cba25a4f2aa11c5bf2845232639f88c8966b2cd459b86cb16712d1e3588b46a9cb342c35a8cb285170a2c0ba41e183c2066aa71c6c305d5492607d9248a9c314c411d47a180c61e82a6fd17f04d5537632482a6a9b7517c8ac54d9895e3eeaa6bc4a30a4e3eea927c10900d607cc92754d5820a17aaa69c09d059a0392a68c4a907420fa211ec293051e08f434d54cf824a092a3d5c03b0f554a860ef92a0a99b05b40b38ecea99717e434e54c98dba1c52a63c6dd0d395316079807ca9871e3c03d54c1a2820532a5fc07100da14fc49c54bd8d2e1192a5dc4c9086952e628a85bf0a8137360b181611b9952de8ad863aa96b0bdc18f54018bee01c40379400a9671cbc18f54778ca2507285cc59321714f6e35d94768887164c22153098d524c229b6c59126d913962c784e493671aa44d952a38d2e4a8a4bcc6a912f124ee35f893aa58f163496353378b224f6a12dc06704b5471603291c4a46707bc91952e3857e4b8a981c065266d125e1399302892b125c3b58494a37b18cc8de8042a963106401f807aa02b1f8c3c78079000e097a704c167202a104c8a088b90026001470454af812643b2a56c04f22ed4dce39f9372a5d71cfc97554ab8b06229aa4ac58d292952a602d9155027d529e25d87709db73b6c3a754a587f614faa51c2e121f152864c586e30cba232c38a549f80b60f42a4ec1e505ae178ca4dc10d23e1526610994969f1f3e3c3a74f918dce3e42a4bc37306e20392a4ac5af0bcd524ea498d130d6232caa49c6a70d5632d2a48c051230d523e02b805b0391523634e948b9efa196a9d5c09b01324eaaa44c1552231521e18191c2a90b03f405a548382da05846d154818422386aa25d44b176951fe0f09180a8fb07940e4543d849e50f2a3ac1d1039a04eca3a547b85f2474aa34c6e128d21c5aa3cc285055d4b1e2d590ac9df33be46e192c71b1551de36d869ca8eb026c01a5473813602741ad547199b2161c64b53ab8192034c9d55459813e5162612c587184951be06480d505d14f6e0ca93daa8db0b14149546b8a2a1ceaa31c0e328c551a616282cb0d39519e162828e88f3033423c546583d205629fec2ff27f946a606f91a8a8c703441745461845e0a52a2fc2fb062951762828716a8b707ac8c05459874e00d2a2bcb5104b2334aa2ac14d001621c2a29c3b308c5514619d944f83de0562a26c7350c55512e5d5854f172d4af6a2091c325794f161b193c4a8930b4c134544789861002a22cc57050a2f5aa21c52d21d950ae2fc86c11f0a1a84117942aa8830be439d42b3850a0aca9fac5910a3a06549fa93650af54fd62c893f50aee11940ca9138a87f06442bb543da1ee5084a1b543b86061ceaa1cd4210e7550de09d8314a86b00ec03d5433910e1a22a18c3a5284150be19d942d82521ceaa15c6a10dc20a3aa14c6270e6e17ec2fe8317284f04ec01a542185fa0bfc01a430386065082a12c0e10801508e28a93f4a8430c1401a541f89721412490c0391241507616a8268a83728a42a98c649c3f019c70f53ffa7fe4e9aa0cc319062e0be41a248e794a6239c66c541393aa154c5894cb7996e30faa08ce0d210a09d4827418d831a0722a06c519060a1cea9e0d3c1187d501602d83d105f20eaa090c12102461ceaa01c0d101c20872a00c65f0cad4ffe0f381caa7fb46040e453f58b2215d29f9c7d90eda164423153f1824e14f29eecd5120f14f6e28e85769a6714442b4436986d234ca9e7cc31182e152c50a53c78032009c035807107ae10d29dfc51b08c906e61b6837503714ed6261843aa6c715345284cb79862153450a4549948e153465b41b98fb215240dc5095997e1534527454982ea165417d93bf06f24d8c3a690950a914d8e2da8d3b06ee49c48994549a6c631ac2a48cbea6c74d8c9d9c5490aaa29129b1cb970e8a)) (q (ReplayFast.packedGroup 6 0x41403483831c860e6c72092592242023471c80370862088c1388e49094603eca6b877f106e38d48cc825d06360a641c891a11c79564e1ef8e4f05aa191c134801f22410f7e1ef95931c7d0f7e1ef8e40ab27041488f81050706390c44884b100d6013c71c95931c76023420484311f7639248ec86f901f6212c26f84e31e4e173472581e7097e534cacac2991c79564e1388e890c6620dc8cc882cab1f3924a67c43101194936a6888918a42149c71981e3249920a607a807c8b3f0ce471d80fb1052211c44891d90962104c27182030c5e461214dc3311c81080e20984b1115648b41f7829b1c8e167c1018e4a9dbb3b7471c495f859a1b461968e4086ab0e841ce8e451c86108c4af42ef86aa0344167915305de19f437686f70da2393a6cac0951b294e8e18d924f9c7a49268d08e34a3d7025404b8e3d1c8e12d491551cfa39e3932426c27104ea393471c8d630672473c7244339858618cc25880fb0df240746b192591c6e5614208884b109a476443483eb07de1b4c1cc83a10536148c33e8e471c9612fc19c8464a03b03ec161827508261dd2421c47d2745210625484a31c8e392404f924e8fa715c48a447738576019c8ca87a50442089c4348e3d0da6467c8ac867d06aa4e1a345c7db1c8111ee001800d0fa5092e87a824a867307d40eb81d51c6638d424c94ce8407128c19c88911052476442383eb24920e6400a839b08da080c7214339857a1be425186d68407393415e86f9094654849b285710cfa38d410181db1c7238cc19c8e3b0c6609c4369877304bd0ce615e84a306720624720429b801e0af437c80fb094601a43d391eb109e2074271829b0da90e8e13b8e388537161c1d0839b0746346c68e86ab08f621044218887115a0a6c345483183de055c00e8411082a39246b18a891c9906260e995931c6e49ec0188113024e0494ac7815d1c6a38fc29081dd1c96453c1c887f11c8a1dbc06780d1020a0c942088e4f06fe358c37c85b50b7e0d1c10c81a5276e165c2318e4729a220c441b91d90f8621a442581890daa111480e559383aa0c9c71a55918ede393aac7c3271c6a074c0ea815d1c6e042c3f8521780422a22744c633073612c41f841839d12485c0c1558d884223d249fc6c3127d2fee3ac8bfa91cf239ca0dd41b0aaa153c52450259fae175c812558b862645eca1fc059027d39ae2a98cd092a30d7c4a8429f9cd60a7a79fc53122fd370e6e1816b1e7d3b1e0b5817102e63b1a8f2c0f123c9394e72982a30532395a729ce53053a3d32912c591287d2fee3ad875d17f53c8e93c8f229e4f489479384731c91489623a846f1c8d3eb607a8fad244956260b38150ab0f075c2938150ab0b128c2eb841109c5560e2dc81aea09f129c827558180ba0f5aa7dc46f244a1a0ca78c8491076112a912c46f29f5413e07a841d09c6489403d46db8db653c2815d1c92606004c1f44e0da056413c1398e0ca48307ac1ad4e978bc247426bdcea51d2e35ea78dd2411e354be62c48a8ca48349040fe81f9150d490659281f715213c6e4f189d703f626ea789cf1b1b2e09d4789521d8256066a77acad10a962b1254fc36506ba2a7a74dc343182d257e028808892bb041c04649578d8217dc37192410ca5107e20f862492a30bdc97c494f8eba1d644a749478132026c90e491b8132026c0e4891b12a23bd2483c90712be25744ab89471ccf0a1404f8099013a026c0548e9b1cce11140be894e929b1d6c3ae894c930f0d741c44977930e160c4bb4c7d888a1aac63e8562a6b71b0c9ad557f81aa034c1bf543385460a74784524181ae00b4371922f0e2613ec1ff488d8e7e2232892c28524313cb604f809d1e593e7639b86529f2f51e414294330ff93bc6359926c9dd7477c8664edf9dee39ec0d58f9c8147028c76f4e759cea3e5c0d58ef09cef026404d81c901a6032410e85951a8939be2c483610eba07ec1c44d71835639da6b7ce6f1dd535ae6b791251ad60a646b85125853a0a8c6e94def81aa034c053837e840306a410049b5813a026c89248cd919a49047454951936a0a144a84d6f9ade37441558deeaa8b17fcaa2557d8a2a15f2550caa10b122f9aa89c0310a363b04a898574aaf730d42c48ab495af162456b557997ca161455045ad8b5a2fd42c48aa28b5b16142c08aa488a7114c2d68574aaef027404f807eaaeb173c1c555738b7e1dc244fc73d113d55c61b38589111d55be082925caadb08442f251ffa3fe4d52244c4891d7d4c3e2f7930eaad703d4a5849858d522612ab4cf91245d3e3e3a28f8eaacf17140d7556599a6154c526556389fe1c6a07ec10301fa10eaab0c6550cb60fec33d459d8e921672889c33f22253c5e2fa86cb1e2d557e375869caabb07cc2e4555b85c255663ae835d21f1555e9f88eb0aaab15f43cd8540aaa70a14488d3351222225aaa8c2d32316099c11b8312aa9f091c99a554d824200d2aa5cec1135615d2a3cc35f28f155262df9484aa8f1cecaa1c65b22fe550aaa2c6eb0ca5550e169833304cd550602980b8aa6f0bf41895487a90e00d2a50c6e30cba1b04a508712a90b1bac3b8447788ee18427a7c45b1e9d404e26384bf1d0537b637586549bbb404c6f68ddca027404c13a8273204d404e8098277208d232e46587708097012ca4253db80aa41d2993c511264d15ce2b9835a9f3f) (q (ReplayFast.packedGroup 6 0x38dc726816922420c6c6a08e4f1c66033406f82371c8a0e0c3178269003e00cc3e08088846f037c11b82c18c9209a2009ce330026074c06f8d632a5a0e6c07882c1255a45043c7808100f2105401e8e4d1c8a3cac71c4d419a82536280cce3d237a38e21cdc1e51c6d0b066b1801301be54b429285271c9639140f681e71c6a38dc72680f11e5646cc914803d1c71004e06680df0736004c80c82c12b390e6e1608e33019a037ca968d63223e007c14d826685830b041cd8d632a5a004a160c0cd01be099c00f82c1223e54b46b142c181be099c0198013058256ac72642c181be09b482f8e4501be099c00f80cd002602241668e3d012a08e413681d31c9e12c4160865308120f7c71b84311c92149c07c902a8737561c3178e4d0c8e19247278e45070703341c18e430636563c258839b08160fac41a81eb03e6450490a92a11c95561e06680df04d2007c88f550f8962393a3e0c3df1c6e0e0cad584311c86391472495872286535a009c0df002601d6368826c8027004c0f78e32802739343238e4f0c9239142588d6300ea004c0f98e4a80eb358c06680df04ce08b471c82771c7e0ba46b18e4104ee0e3c71f40139c8a14b4727862f03a60c6c0a887bd1072543c1f88075001e004c8e282c10f81536606f905f04d10fb61f68e429a8308d471e822d1c720a647268d411c7d0f8e29183e329b154b693a817303c638daa87c52d07dd46ce18d912181be08dc1334d41819a35027b9c31b04cd39f63248e4c9c5f149c719495f898a101a448c2c11c9e0ae471f905f2a591f064af8e3c8ef30b3471e422582161e520f8c3df1c6e03e41ed8409085e390c73e85d703e2561437b86f91c7e543c1c082251c66535c8d98e2e844b0a6c7b941f180920e6c07c84a300d2212c42791d929ae3eec1f58e330a42148c3178e4b25ce07c471e8095044a0b043bc87a7022656cc0af43df9c9a56fc72283df1c9e1f0471f8f8b1c811f061ef8e4f0f8212bc2518e4b1c9210c438391168f8304141c18e432b2638ec1ef8e4f2a3e22447dd9121106e38cc8cc87c106364964ae08e38ab7f10a4adf55c391821002ae0c22304ba09c47208e3f1f163932adfc105011956f616b88f5098a00b407247b9801600343dc55bb85a60b3c71d8e3d067256e614c8e38ab6f393c07180cf094e12c425984ad1c9239147258e4707fa0fecadb85ff1f3e3a042d5850aab6f16fc8a455b5a27e3932ad9c1d72b3956c63b78e4aab13049ca16552d820e358c0858e37021e392406795b11c7654b4ad98268a347468cac4552d820e358c0878e49021638dcad88e3b019e54b472295b504d154b60858e37020e358c0b381d7012a018c0878e4901ce104c704852d2a5a392c3c4887105825642adac0e7020e358c0878e49021638dcad88e3b0066059c0eb80d10802101c20485211e7e54b472585d70f12218c2d355b38942128c2528e471c8a392c79f950aab63025415f827321a256be25284a729835644725528782ce485e0ab8e329a8f077c0ee81d91c6638d46a38e36a38f471c6b1516b8da2432c82fc6471c993636ad08e488f8f129c724442d86b2363403881f3098648ac07382cf085a38fc08392971ac638e40b3916b1c761f1c18d905f1c8145ae16692e70666440e327873aa09739048dc8e388fc710a4726442d86b2363426181f3245610b47238571250e460434c916a885b10b41ac8d8d098607cc3f1922a905b19f414b47e381ce019425080970f461f5c1ac809d02d2175c8d58205034a0e04953904b2342007401885ff287510b6032909b288e391c01892a702d206948d540518a42042421680511c8a12dc3f1882d0c5e440c90b8e4c8fc701ac3f19141029a485404d925d03d648ac71c80e51c7a0b248dec2991c7d20b6416925d1c710146290842d058618cc25891bd258a3a241f88e471c860e6423e805107a146f641a8837228246640a680118022097a216c409084e10b47228e43073612c474491bd106a0044a6055adab5a10c472655ad821202240278e3904e2257471f54559096211c3db9454ab5710a432491cd080156a600d809f0192391c72680890862392421494651c89569e035810701c948ee15d82bf1c7e48ec71e55a5918243f2ad1cec32b43109472651e187564782acece41066238caa32c41101f201a425080972b3a38fca8f9465109620cc0ec8e4b2b0a567e37c9590ab3b567472583e724f2390c08380f90942447c00e87ad10964764a6894d70a4238cc0f88158ab3b0f9c93c80f90942174426e884b23b2567aa32d1d929a21484ace81d703aa38cca328e34ab3b547c0348097094203e4438884701f212843d692792b3710bca48551f856e0ae415d82bd1c7a38eca8f8e4ea49b09c411182bb094601a407d84c70982392c7238097249a38dc0ec883323b21044acf524d812e128c0348411249a20dc8ec9199106609740ef81dd063638cc6a38e34a38f10440348e3f01f609dc01e807d0f1220bc8d7959b1c760aec111901d04ba393c18d84c70982392c72392b329a2077c0ee85211c66471c71a559b882238fc07d8277007a01f43c9884f0f1220bcacd862f2b39567e29194d0ab3b38fc9739594ab37127c07d922d1c8e130472786f90407080c2715599871e3902acbc4a71c9d08de1168237062d210625788411c954486ac98e3b0576) (ReplayFast.packedGroup 6 0x38dc20a896318f213ac3fd4b699c6a08dc72484b51c8e12e4725855f096e393c1ef8e3701ee38fc5b491f10cb12da671d82371c9212dc722863316d145fe4268e3f0f8b39046b08e4c8313127c06087c5031239023e2c49f01a20a6c71d8067024a38d404980c10f461e9441987a7236e466443491d9107e1f14727917f097a12d47228e490c6648ec00a8043109a38fc95c867d0da61bdcacc82f0a57300bc148523b893e10441f5517f824a38d404980c1093e0a6c71d80670f4646dc3d3883f0f8a393c41991d901a2044c00e802f1c8e0f4c14b83471d16392c26184b91c8a392431983a1245a0fac6b1840901110f4e7238e4f093e024c06080670f4e20fc41991d90f4a21a433e8f8507a6157c72584c309723914724863307421b4c1f584d708950f4e24f8031003a113c22683a1073a11b47228e4307a6108472647c5893e044c01784c5098e13047228e4b1c8e157c74583a10f8915de23584650b1e15da431d17f1c9612bc2558e451c8e257c431873aa2ff48ec72284a31c9245fc2548e46a2ff45fc27c86dd26c948ee29b895ea2ff1bd48a1c6930e7520b601180290026039c11b80e5097639223e4c127024a12cc25884ad1c963914723914f2a15193609381250062008c0148013093e12cc25384b108ca392c7248e451fbe453c761429b853619323e2c44f068e20b2326c02f04cd030606082b7005e099c36880c08b4b054c8a194d0857f193439d40c1856e00bc71d82bf1c7a0a4471d82c31c9e56c471d82bf1c7a0b0c72786971c8e19f495c83591c6a0d1c15d8e3f002600a415b923b2b4e358c0118fe51c6e45fc72480c50182044c01885d10abe3a2c3e287c923ce20fc435844f0b4a00241d085211c8a4e742048a88a57338ec15f8e3d005e456291dce3b0586393c15f8e3d056e00bc3768290a2ff0b0c7278013097648ea863c6950e7531ee43385a890c7130434992b8909303040c4c32f03111a2e20485cd094a08dc427886b09ba11b4886855b0d1616922d1c4bd1c52168c6b1468b83be0774719868b1c69168e2e684a5046e52c43c4879310c6213c863846d221a156c2d1484780260562396c06300e217342528237002620cc43891e7108e52c4863929d24ea11b404f83ad097a44342ad872d0a42101c424815d0c82007428e943a9093018c2e6823700261cb429283f782b238ca11cc8491e7e392c11c85cd1c9e08d471e8033003e0fdc20094dd0812390c63d92270a2a45fa63dc4a70992391c793929d0d060e74a7843f79c9e38f406884bd07ee391c351868318f602246b14c7b8b9a10749178c7a909300cc203950b12be100c24f84c31c8e393c72588491c7608d471e86831c9a10a42108d631c8649e42e6839d29e2431a424c4c31c96127c7268409085210846b18e4324f217341ce803f218e3ecc4248273107638e4225822f0d0638f299dc4251d854c0e25384b1095a39247228e47013e22fa827c27529893eee2e881d91c8a128c1f148d1813e004c25f94bb0592569a3d6c86b1072390c11b801311a23914251958529ae3eec3d686f91c661484291846d1c9e392c6f08159299a0c14a1648d18812175c11b904f1c9612940ec88d109ba1be4726846d1c9e4434322855b2a1614842d2504f9c86175c72684292606358c727803f02e61be482753038812175c0fa82370992131403882d9085219141538d630222390c0b994b10f26213c94e92a1813e031a94ec2370992391c79384a109b93e1e26280130596569c00d8f871c9946ae1ef8e3700d6004c8768e3f020e56f472650ed8a4a05a4033809703b212942eb823700260aec8d587a721da47240d2886b2a3a38d290dc5210ab61692373c2d707be38dc0358013020e0e3cad482f10dce03928f8c431021e02328dec2cb23e146ce13891cf1c712a26078817300f5258e36483db0cb24a74720490da6060fa20afc1090119014602880211c9a2a24042c0211f0e38fca8f83df1c6e03dc1d68e47012e0e9472183af0062004c72484951e4e12842eb841709ba258c4248847107621c448681d703aa156c7198e35010a14dc0af933b28b50146a238051224339f471d405189860ffc29b8e330a621484a23801300a2392489082371c9a191489f8e4f058652bc90d8e34a243014472484a72241014626183ff0a6e0144890ce4f11ea3932028c3df1c6e38cc0eb95ad00a1417e1ef8fd582d238da0e9d4b11c85004e0098e4903a6079471b81ef03d607cc71992151c9605a4292814d0f7a21ac817423781ea03e411b4e299c860a9c726401380263932030c4af20be3912009c0131ac610c4066808c8027004c71d806703a639340f281ef03d607cca968e371c6638d490a8e4b01e2024c0308e291c8a417c7ea9141117239042908d61127a38fc72182bb04ea00fc8dd4fd59c9a07cc725952d03de38cc0f5921503ca38dc07880611c52391482f8e350126004c71d806703a63f543d1505f896612ac727905f1c8d3f560098e3b01be0aec7ea4e2983d638d404981f31c9607bc719952d1c9a004c71d81d301be12bc2968e1f1fa90186204842b084a390c722803f1c52018282fc3ad11e93f662928e4a9fab3f5471f4d4186ba1e1a3e0c5ff0d2e19521cdc29708d60d1c7ec438381ee03cc11bce3707be358a009c01305364482009c2372366004a11bce3307be)))) (q (q (ReplayFast.packedGroup 6 0x146429080f11c66030408981df094a478c04987b91c6a38ec095910283a703c410b91410f1e0e546b181d31c76049471f95a11c9249d41cdc3832962390ca6e8e4c824b00bc009829b058e04920e9c3951ac6085c8a0878f0f76466420480c104c2074c71f80bd05350e5610b87bd109e10241ef8427084638dc7248e430bae4a743d68e3f05363e1cacb41d381e23934212842124ea074c7244225844a01f2130c275209e0896003825c842f03c471983950186075c0ed829b1c6e38d471f83df025604b46b182251c7609d40a782171b19053e0788e330226148493a814e842f0a6c71f80c10062101c3178dbb04c2393c3f386f9042d08961698224872b03c4719811302960cc682f92751ac50a6e16480f11c6603040898031004600a400980e52b4e039c0858d631c6e059c0eb814b238a450404980030f1e38d403d812b025a0d52112c0290046004c07280f11c6600bc0ef81d703b6392c71b8e3509a204ac8818268824b4c0c727865104d103c607881251c9e0b4400e82cb1c9a049c094802f0f524062092c0f1024a0b2471f4125824a38ec01781270252393472083312a3209aa092c0f1019e00740928275109a358c72288c31c9904961c1829b01e2038c0928e35012600c41128e4b09660e6c6b183d31c8a0e5431784498fc610021cac3d31c8a0e0c06783951c721f8c92e43d3870618cc1ca8e390672473c724439b8536019c0928e350126030441991d90f4a4664009839b1c8a18cc0219197002a0c6c1f8852102b90e6e14d81251c6a024c06080f101c604a4093803106960d5620495b4869748d43d0862f007e38a2112c031044a129c2588e491c8a14dcad1422580ce0e0c14d80f1024a38d40498129024e030401887a5233208921a4c4092469089607182cf1c7a089c02182251c890a6e07880e3019e049471a8129024e03040188023005202ec0ee81d51c9638dc06383df1fca0b4c7278d631c7e38ec13a82251c8a062620a877481e3049471a8129024e00c4078834b1c8a06240ee8e4b044b14dc1e941898052008c00980f101ca0d5471b83250692393c1128e3f0df2129c0c480e7053638ec0928e35012611243b94355869639141aa8e470692393c14d8031073612cc25387c90c9a392c72485ff0a6e4cec6f6439b824a38d40ea844906aa391c1a48e4f031200a4011801301e20394073829b1c76019c04980c1022600c401787a30f4a46dc4348d950db238f433e839a88930d2c72283551c8e03c40928e350126049c06080310c5e542c2008e4d229e102415384250852392c7218e490e5a358a1a5c3491c9e06240148023002603c407280e7053638ec0928e35018218cc258834a86ab0d2472781890052008c00980f101ca039c14d8e3b024a38d406084ad06aa3914319834b889238dc0ea834a8893039c1ef832508221dd46b1435581e204a4093803106aa0f4e203873b0c8239321aac3491c9e12b40148023002603c407280e7053638ec03381251c6a024c09380c10a42453c72581dd0abe31ec3d1434b8126465ca83831b10610d260c480290046004c07880e501ce0a6c71d8067024a38d40498129024e03040898031005e1dbc39d8e4b03ba0d2472384ab2566157c3d187a50f4e200c8db8867233220fc74585a9068e14841a582971c7a36548c8862f06361bd41bf86f707020b941718e3e869719f42ff844f12be0e8472241898052008c00980f101ca039c14d8e3b00ce049471a80930252049c06080311c9a0624722913f0812108421284291c8639246b1803f04ea38fc7f28e3703aa2a2439687891c9621c43b79596831300a4011801301e20394073829b1c76019c0928e350126030408980310312393c319884d096238fcad38fe5021e358c71b8e4903aa39043d187a50f0240ec8db88691c8e0d1c0c5855b0db219f42354189831238f40938129005e431c148418980620494093812901e200a4011801301ca0a6c71d8e4d0c7e218c07380671c6a024c06081130e761dbc72581dd0f461e9c8db8867107e062472383498d2615da0c4c1dd1a3634741d0855f1d16113c224818506920d2c342867f0b1614ac2d440f1853638ec03381251c6a024c09380c1022600a468d8d1d01a2127c07881891c7a0f4c1aa8e450afa393c26784c7098239247258e4703ba157c20883a10f4620cc3d391b723b220fc745818524765344227844906920d2c31886350a5115f64268e3f1c820d6c81d435587a60a6c71d80f1031238f4113849f01a2019c0928e350126030408984c3097a13147258e471c9e07742af86830f4e49bc41f8347119e0d546b182751c8240ec71f43d3853638ec07881891c7a049471a81290ff6391426184bd098a392c2be8e471c9e07742af868307a62daa3fdc7fb1c920a6c71d80f1031238f4113849f00ce049471a80930182044c68d8d1d12c6393c26384c11c96391c0ee855f08220e843d188330f4e46548db91d9107e18c431a8e8b030a5344227844906920d2c294c5290cfe48f24b1c227093e049471a80c1008618cc3f38d951072077491d8e4b074212fc72347fb81e2062471e849f01a20a6c71d81251c6a030401484b7099e12e47228e4f1c9618cc0ee8d9481e30a6c71d81251c6a04a411b882d1c92393c25b84b9096a3914725857d1c8e18cc2af917f16d2358c07980f11c7e) (q (ReplayFast.packedGroup 6 0x3c471981df00a2391429680151c6a0304018802f04ea02ec3198e4f017a025404b8e3d1c8e0b440c5c4c10d2e0a5c0cc846a817b03c471980c103be0144722852d022649d48e440bb9dda54141f840158176005472780f11c66024c0288e450182008c0148013059620b405e80e52b4e042c0878d631c6e39240b384a3288656c205ec0151c9e03c471981db0126014472280650182127c26084c709761e9c7238e4b1c9220e405e40bb802a393c0788e3303b6024c0288e4500ca030471f838303161e9c41c80bb0982131c25d8e471c96392405ec3a10a5a10441f440bb9c7e0e0c0788e3303b60304049806503161e9c435879f0fe602f4720831b01760054727876f1c9608a471e814f1c76089c0288e4501e238cc29680151c9e076c0608031002616a42d3855b0abe391c23584630cfa1a34143834706fe0e4471b876d0ba211fc724422980a239140788e33002a393c71f876f1c9614b41c181db0182024c032818b0f4e21ac01885a90ab6157c723869708d5062e00a8e4f00a2391425795b0817b38fc05d814f1c76014472280f11c66008c0148013017a127c251884101ca0c946b188b11c6d02f671f8383017902ee00a804385ae393a00ac14f1c7603c471981db0126014472280c10c6612c400a80431c7e0f4c1ca8d6280870b2400ac0511c8a053c71d863301e238cc08980230052004c114801501ce08dc1c180e51c9238fc25c84b51c82392c723838f25be233200ac0511c8a12c40a78e3b0c6603c471981db0126019406087a50f4e466441c80bb031638fc42683d30086358c00a800707e2051c8dd418b81e238cc0a78e3b1c82014472284b103b6030404980650f4e20e43d288690f3e1f0c1148633022600c4009838f06fe0d1c36b86d903161bdc33e855b1b26358c178921301a23924235922d1c8d02ee02880bb1c8908a60288e450962053c71d863301e205dc71981db0126019406081131a36347418d8305025e143c10b87a50f4e47148f19197233220e4297884d04c60054111822907d61fa47a8421780a239140788e330226008c014801301ce08dc0728e49097212d47258e8d1c8d053e01782d3024b1b4413340bb896202ea05ec0511c8a02ee0788e330126076c08980c10a4e478a028c0511ac6053c3178125063603c471980c10062008c01482171c76390405e80bb03be075c0ed81451c9638dc71a84c3072204ac09691a11fca38f471f822704ea097c8d7878906aa020205ec0f11c66049410b8e3b1c8201446b180bd029e18bc18d8065018200c400e80230052004c1ca83491c7e22fc1c78e4906fe08dc9d782ef04e6393471c86410c8a1cec727812d1c6a024c3d288690db219f48a942ef806200a4011801d01e238cc09280c1029e18bc05e80511ac60e5418d80131c820d2471f838f06fe4ebc45f8e49046e01946ca8e3d234238d409780930a32465491a87a5044610244348e3905de0ffa1a4c0f11c6639040288d63017a053c31780c1022600c41c18275084e13141a483911c6e059c80a9141029a14841ff840908f648d21a4c14f084e192c26280c1070602f431780511ac609d46ca8e3d024a0e5418d8031003a008c014802f00260dfc8d091e91c6a0ffc0498348884f03041c180bd029e18bc0288d6304ea365471e81250636393c72684490ee6109c0498381249111260a786411c9e00c400e8023005200bc37c8e49267614648f4951a884f0e0c3b982e3001a4cc4402439585920b3c71f8e3d070609d46ca42179cfa053a028c7e3042e03c4018801d00a2022406883ff0a3214ea05ec0f11c6602f46b1905f017a358c24f814f0062008c0148013072a039491582d72b6e393c87e87c6872b1f8c08480511c921294725421781e2417c71940bd81e2085c93a80bc842f053c72686490c8a38ec7278275094e38fc3e28e48817b085c05e80c3093e053c31780f11c6603040898031010210241ff8521029a450480a9120842f085cad78e4885371294a6042178062127c08980c301e238cc3c491bf029a1484ad083fe83a748ac71e414f8062053c2008d8d0062053c200840901e238cc0118029099208dc10b8e4b0536358c93a81d30186075c0ed8e371c6a3f9471f8e4d0842390ca588793109e567c26f846d1cbe3c9a198c03f046e3eb426f8e4708da397a0e9c031029e101c078829b1ac649d411b85211c66044c0a681d32282129c3c78e4f2962390cac68e4c853700c40a78448842f08dc018814f080203c471981df094a074c3f18d6283a700c40a784010812101c29080f11c66030408981d3029a47248a080032985074e0789274829f03c471980c10226127c26184bd096e392c7238e4903be025c11b814f23920cc4719414f81e238cc2618fd8824b03c471980c10226049424f84c3097a12dc7258e471c92077c04b82370a4a478a092c01d03a60494724814f2586358a0a7c2171c7e0e0c01881d3080218bc1ff80f1018249d40a791412a4e448210bc1251c9200c40e9840107fe008c01480130536043c45f91bd246e56da092c03103a6100431783ff01e238cc0608237042e392c1cd8d63072a053c93a841d1c7e1eec8a0812523321e3c71d807b000e098a1cdc3df1faa01421cac03103a60ffc07880c1029e1eec8a09275233210743c7839b04c238ea10bc2370062074c200862f07fe) (ReplayFast.packedGroup 6 0x1f413b904a847303c4724806f002612dc072802d1c9a192421284cc80fb03c4724806f059602146b180130472392c25c94d301ca38f40288e4f0d060984204807d1c724b6c796893284c302146b18415124508e60428d63082a12a404b80f11c920b2c1c180851ac6014472782bd04c21dec3d0862f007a4b6c71c420385de3902078ce4d059602146b182391c8a128c078862f0c8e393c15e86f904060b1c13b8e390b3e1b5a163c0851ac60b1c01b803f007a390c71c862124c1080e37c84a3010a358c20983830f121e4c417884f040503c616580f104d108e632482390c92004c26289a2865340bc72542ef9092077c71942cb859638fa16ac42b08fa141a165d5991a9d0b1e2098828846f0b141744225a50e38da042ce4d02be39241318e330596393c1128e450852191447a909b0066021472394771c9646ac71d4225858e38fca8f815f1c9208dc1ef8e3704c638cc007c4a303ae05a42088527044a003c81542cb858e38fca8f815f1c9208dc1ef8e3704c638cc0eb8065094e1be41658e4502d256142939454844b05a420882248597057c72486c9058e38fca8f83df1c6e098c71981d708520b2c04a80931c7a38d42168770859710a41318e3305960e6c72542cb82be392411b84a704c638cc03282c71c7e547c1ef8e3703ae1e9c4358e41059638ec21486f90ba2138423682d51c8e44bc90d910c85ab0b1c71f815f1c92098c71983df21da38da165c4290c9256ac8e683290762501c20242c792ba0f9c721815f1c920f7c71b84291c8a3eeca328e4b11a2391a0afc43102bd0b0600a884684c7390400a91ee844b075c293890c83e3128c20592c8832739140688e3b032638e41318e4f203a358c72681f10119064e15d8069046e127c19c8e4f0982131c7238e4b012e0e8420881931066476429183e88327005400981d903be38dc71983df0a46358ca688837107246643c981930449098e16c924d238d03c6116823501e109866a381df2b3908e611c82c08497092c2618e3f04c2101c79f944884c3107411b803307320e941d68e431c8e1284973941d1c7a393c37c94fa84971b4475c4229802a49d48f78e40842f09d415d8383002a004c8f387e10102098493a81938636055a0a7c3a50706138c72686f92b1a393a0a6ce43007e1074264827500e6567c7d68e47029a10f484d414d8f26213c3c491bf083a09d400a84bd2136542c15385211c861eb43458e371c9614dc2988e3324ea567c0a792ad029a390493192150e76397c3e986910495053e06181db066238d2092c4150836391472184b7054d02f62fc862a80fb0af41c187751c7601bc00982bd05321dd471e94d31c7501d632282a711ea1bd433883b10d7a18aa028c1250212358c05e8e3f1c9a12ec720807d00ea38ec13a8e37032605cc4ec842508563914721876f1c9601440ec85cf07c501d6067864700e9049625d8e4d002604940a7418ba54e38d2092ce4d1c8202f471f8125299e358c15d806700fa38dc1c184bb002605cc0c9818b0856390c01f82d711ba039410b809b03aa38d210bc4bb002603948f580432375062e25d8013124624843fb41258976004c0928e3b04ea46cc6b1407d8976004c1ef810d1ac601f413a814f9c76049616a8647134501f608683830e0e12ec0a7807d1c7a1e240c58e3b05aa049203ec3df1ac612ec00a8193010201f493a8037007e00f493d8e431c720cac215862107c9064e20d84151c86391432282a68317004c8d7906f0c5e0b5c1c886f50cfa4b8a0a7c3df1ac6043438384bb0026027416895390f2a01c401c8e331c8a49d42938081248a534472389550d2e18bc42183ec824b004c037864729a64b6c078d5b91c7903061d2958c817b0b2c0878e4d0e0e0bb205dc2c7024901868c08e3480a312bc722842500c1010e00a802b003600b404f8e471c9a12a47228645084a3e0200ac03100a2391400a8e35025604b4021849f096212bc2548e4f1c96391c2b8914308d5010e0218e4f017a56c2021c0bd1c96010c0c58193002a38d40288e4501e238cc00e8023017638fc9328e49018238dc704914d1ac5030602180bd1c96008c05d8e3f00524a6c1c9946281770144722814f1c7618cc05e8e4b0086062c0c980f11c6603040118029109a02ec0eb8e3707be3a846b1901d1c91010e0c9814f1c760144722804305ae393c31982c9059e38fc71e884d2b7641bc72487e710724b147448e4721fe390a021c043002a38d405e8e4b0ae2391c2ad8193029e38ec0288e450c6648e434182cf1c79064e0288e4501e238ba0c5c0230052004c073823701ca12e472440bd805e02f471d82d31ee602f471d82d301e238cc0ef80511c8a14b400a8e35025a04ac06081130316478c04a80971c7a391c1ac90510d321cea0c5c02f042e05863178268817b346405e8e3f01e238cc0ef80511c8a14b400a8e350182044c00982cb105a062c8f18161063638dc1c9810b06fe064c10a418b802a38d4018802f012a025c71e818b1c8d058605e8e3f059620b40788e3303be0144722852d0182044c8e4816702c21b9c6b140bd81e238cc0ef80511c8a14b40608113070602f46b183df1c6e098c727822902d24722114c02f012a025c71e8e4704521a5ca9a4263870603c471981df00a2391429680c10c66213405d4229802a0d6471a40bd8706))) (q (ReplayFast.packedGroup 6 0x24c0c540bf810a358c0018e390446010c0738009001a1e248d7825d0636001c03e8e3f053238f412f82631c6602fc8d0825b03b638d2003c2631c66000c71c8223001200343c491af04ba390402180e7010a358c0318167028a38dc4388391000d00360018e39010a358c01e800904c6010c073927500f1000e13180851ac649d40014007812a024c0068e3d1c6a08ac12e40038012098c719804301ce02146b180631a36347403e8e3f02920e0400187890f1e1e440a687d7100e38dc17181d723ca081435988710b120d9c04981b28007002402180e7010a358c03c80810006001a0a6c3911c81052603e8e3f0012098c7198043010a358c05f800703be075c7258e37064a02043c9884f0292391480e95908293010c1318e3303ae38dc19281df1c96076c71a8009019603240428d63002a13440a4814d1c86567c198414d80ba0e948bb41498086098c71981d71c6e0c94042841d1ac5020602182631c66075c71b832501ce021495f8d62800f01f471f800904c638cc02180e701a202146b1806310e220cc8dd8e1f0f121f8400385210102097c20483e10c5e101472240bf84c638cc02180e7010a358c04a8093017e38f471a822b0fc901f600482631c66010c07380851ac6042c71b81d70fca390418d838f00160254049924e8017098c7198043021638dc0eb810f1c92039c0428d6300c621c43c4807c8013098c719804301ce03440428d6300c609d41398e3f1c9a38e4720810f02160e3c7248e3702ce075c005887110661e248ec94b10292390c0048005238a472412c8521115639141d28d5e8017098c7198043021638dc0eb80851ac6059c04a80932746002a0a4c04301ce021475e8d62824b08b40218061819e099a01fc0851ac600fc02180e7010a358c00a801300c201e41928224818f08b48f0400b8086043c72482631c66039c0428d63012a002c71e814b1ad24504721878f296101f620e8173010101462a28c30808706247228043018e014426182031c9501460428d63029a49d40c48e45010a358c165807d1c7609d4063814d1c66004c038922b1c7a04940288789235e46440a489de829b04941604051824a014472481891c8a02146b182cb00fa38ec13a838300c202047218409074a0ffa092c0511c9206247228071010a358c165807d1c7609d41c18013245638f4092862f20de46bc3c48229257d049606380511c92062472280851ac60b2c03e8e3b04ea0e0c0928e3303be392c93a841d01023934153814c824b14840288e4900860624722807d1c760b2c1c180851ac614dc7258229083a17342d182171c8e212c26e814f24f1031e0288e49008606247228071059601f471d82bb010a358c13a83830026049471e80c71c8600fc20c81930f41031e0928e3d008606247228071059601f471d82bb010a358c1c1806300260e9406388330327025c72384bd2455031e0928e3d0312391403880132456031c0288e490086062472280851ac60b2c03e8e3b04ea0e0c26284bd1c9e391c37c80970326100c317877283271484165807d1c760aec1c180851ac6018c02181891c8a12f472380970f4e21ac0288e4909860ca2092c0511c92010c0c48e45059601f471d82bb010a358c13a838300c602546ca92dd106618bc43491e700c2390c1d280c721363d147238e4f0d061be436a40c7810a358c165807d1c76102410b4061807e1064414405180a2062472284b700e202146b182cb00fa38ec13a8383002604949158e3d00c218bc8828e43007e031c41e91e70fc201e40a29190818f064c0c48e45096e0184317840107323e840638e471c9e004c0388125245638f43418e4d0086112c23685071a721c2c1138e4b03b2442c71b42278a6e177c85341d383ae38da030c0c71c8e393c0c48e45096e004c0388193024a48ac71e868300fa38ec113804305960aec0428d6304ea005483787df0fce1fcc41d881d050e1b4c1a386f70a0e11b4226855b02fe0182092c1891c8a12dc0218071059601f471d82bb010a358c13a8383002604946ca81d2824b0b2c03e8e3b05760e0c0638e47012e02146b180430312391425b82750696393431781248327062413040c78312391425b8071010a358c165807d1c7609d4009922b1c7a3934212909b0c5e08e48378e43235e00fc3c4841b209d010e0c48e450326392402180c71c9e12b472395a12135064e0c98e4b0312391403884a70942393c9508e46818f004c0c48e4500e2010c72784ad1c8e472c24f922b2b6e568489740438326392c0c48e4500e2010c0634193831239140388013094a12cc2558e491c9e391c16b91ca828b0c6c00a8013028a485a0c4c1931c9206240eec0511c9d06260428d63059601f471d82bb04ea0e0c0c4419387b60b2c03e8e3b057602146b182750706004c80e81930826128c72781dd1c7a027416880e500da38cc17788d700c621c441987a11e521e243f080070102051c12e41dd80fa38ec0428d63059609d480e8e4f07b6064c16b82d505de38cc8ee809b1c6a0774ad842ef83be56c216ac07d1c76089c04a84a3010a358c20982cb057609d41c18063002a004c43888331e521e243f08521010209740a383f6858f38f414c904a84c35684722407d85a601f211cc2d51f3e210a078c30b23c101f603782cb010a358c00980f11c92472c72382391c8a) (q (ReplayFast.packedGroup 6 0x51a21f2c3e522c5131e07f8ebe812b15c404a420180b245da075c0eb040112f6135826906360adc8e244b58b2617aa259c4b3082a10442068e12896712cc20d84171c3912ce857841d1c1d124e2c986c509de0f2424944b1896207e40fe8abe8963273451044af8e7e39ba256c75d130d0e2639f82e1071112ae8ef834e894b0b9c24fc6c10cd6558a0d7c5c3035d12761fd843488ff10f4933843a88fb3b4c9b7920282c31ac40b0447b84ca08fa227c2f722dd11362c2817d0ac9112e92a874e88931654ab6442d8bde1672213c2f725e910661b294a28827164c9b044078b5e1dc21fbcdb70a0e178a1f9c5c124490fc63758f7d0d450fb639f8c6687d70f2418443e788b6552c28e813f00b6014c49d43e5a76628a42a68c6087c73d5c6328a490a9632e2160c2c11ca639521efc10b04390f4e29e811d1d610f0e33483b0877b0cec169952487631b0431343ad867e07fa1d1c61d0ce906c60be836103ee06c43e5834e8737111486f868687330be495e4395a2e60c7a1c1d079111e175c9cd40bd8d7a02f21aac75d05ee22a21a5c5bf0a2a40021a4c89d1106167219ccc6d077a3252199c5ef0e8e1cca198c64729fd0cae2dc83298de21dc2192c3c92a7d0bbe29d853902aa0fca171c36306be2a7216ac07128610b2e0cd81a103da15d2163ce1308e23842161c8d31efd0b060508e531e960aac7af42bb91820ffa00fc01f005e04fa15cc2d31c4d061e0678186854f04f409d898e8547016c1f2429d81fe02da14dc75d29d10a1e24e858f08d61252131c66b0c4d0986169837e84bf361c6c482991b05045e08b87aa84bb016402a81ce8437079410d825b819e0dfa125c285008508e609192b0846b16cc2f4822b896e14fa114c689102e0d32113c2f928f6434a112c11f0339088e0299344842f03fc02980b2840b230420142038a3a146c87b41f18b6248920eec6bf26150766019828f052a0b443cb41d388b63ed20dac663219d06ce0d981b51b8209cc7ed41b584ee09c46df41b39fae36f413a8fd2832700bc00e82508317013c8c34189a28e183a0b0c4d90df5054636190e0829f19a435d8f1d00ba415a0a6c6a91191052609e9060828b1b843c641258bee19849f640c5aa12539a061c3fb207102fe42d86fc81770f0c05d8553197100260048ea51d1e0a6474e40bb8786330a040c08114a502560f690b4812707b48c04085810a3b440b88da4810b05ac0b28d8a810340d4524407d81be09a203ccd1f1a4206d2031d2d71b85010e35393b8807f007409d93d8802b07dc16f8feb1fe21a0c7f1401395ba162466c4011a7863362006c6b30d9617d47cb400b85ae4a7a004c00920d20a8c813400985560a7480d400783d651f2002c05728b1000e003831b001238ec1318e330006010c00291891c7222443bc4005810a0014001800b0085001e04280050006010c003800b9c7e044415e81dc800f002471d800304c638cc02180071c7a224471c822d0175001e0048e3b000e098c71980851ac6001471b81670086039c11a919f1c6a48a401e8e392372536a004ce410012000c15d8e3f071e0baa004c0030586393c15d8e3f0e123932003c003000e38ec15d82c31c7e393c7268e41071e1c2417540078006031400440058006010c0858e3f057238f415e8e4f057645ac71d40038086000c00380052b5e0c92003c0131c7e02146b18275000e38ea002c003010a004c0218111001a391c71b800b1c8a098c7198d63002a38ec0028789237e46bcad0912f2136148431780111171003625684ab2981001671b80151c76098c71980851ac6059c0098043022238fc0068003001639140738079007e56840028e43220a24f431785212a4e450445c4015801a010c0678edd002638fcaca800d0006002c7228e7d2195001e0098e3f000602146b180070745004e0018043019e004c087930305363922006c0030016391406182631c66010c07380d1010a358c18d800d1c76005425384a11c9e391c1d68063021638dc0b38e4d0c8a56342038e430a42468ca58406380060c6c0068e3b0186098c719804301ce02146b18e3f04ea49d43f2401584c638cc02180851ac63924192810f1c6e22c471f400d8636002c72280c304c638cc02180e7010a358c0038e39001a3924192810f1c6e38fc0b395170f1246fc0a88521247e3932006c00b1c8a02146b184a5094e392c72786510495002e25884af2981001e1168043019e09a47268f2b0c8e543c7224003800638ec00380098da2098c719804301ce033c0428d6304da462c71c82771c7e3934087810b0c92392471b8e451c5e3822003c0031c76098c7198043019e02146b18013000e059c7208e37065a46e43cc400784c638cc00681d3001a02043c4882f04c638cc0ed8e35000638ec004800b1c7e018c199807d1c8a005471c8299000e38f200ac043064a033c06580c9002a08b40638e4302c207c203ec043064a098c71981df1c96076c71a80851ac6092c268910280c7010c00682631c66076c71a80031c7600240058e3f002a0b1c953820d234100360018e3b0012098c719804301ce02146b180632376001401e91c51c720c6c0924009812a024c71e8e35000f08d48cf400384c638cc0428d63002a00240018e39001a1e3c3eb8e41000e01f471f82991c7a02fc1c083911c6e075c8f290d1034a) (ReplayFast.packedGroup 6 0x1f8c038806b107609c46fc8db90a4e00e418d8259068a199c3f88998807304640ed806b00e237e4493803902a6060c2d287b50f7a0d1c79887c3107206147f9855b1c064a8c6b5483b81b60ba449388372112256403582db1ba51b5e475892701b601b403589971076422436b8271260920ee0b8816b04e63b2241bc2e911d61f8c06d806d0622422441b86d7100f05c40b58ece8daf01b403592fe85d323ac3f1806d00d60ba418886d7100d0ba617488eb124e01bc036806b106706cca95817302d254a4417c2711b410ba617480251062036c6cc84cb0cd620bc81942e9804a20c4475892712b20364065806f00d6262410e81fd0aa6201c41981b31b3219bc4c94025934e23ac493895901b6032c036806b05d20b6ca958025004f37040b58f3c804b20ec49389590fc60b6c06580db05d203640358025042a009c18881c1107e35ac14886bd191920fe475892702d601bc0368f4d107b09cc7aa483b924e256416d80cb01b60ba4475803900da01ac00c802504a225c41238dd302d63d32013c0d90196009c10a40dd9ad605ac16040279076165406580db05d223ac06e806d00d6009c00c80252832500464686810d8a1af405a846505221bd44b98ecd1ad520ee2ca88310c3e1db2418c8eb124e1f8c06d80cb00de01ac1748ddd06223c4c4188837924e0b6c4ac483386221f8a0d6cee7035a35ea418c06d00d638040b18f70905f164c9e3482d8e9e20a645e88272789207636585d0902f1adc9b348118a9a2372403c06d00d63b1c402cd9d02ca3602401c55313111fee3398ddc8fef1d043fb47f985c243123fbc6a70d96112a3f9c75b29551fa6038806b087619ac9e347e78fce24e23f1c7e311d50d3e1ae834e8fcf16d4a5f47e38fc61d544c987e501b2032c3ea821c8fcb15344c047e380da01ac03147e180e201b485f85271f291f7e2c2829a8fab16d493847bb80e201bc3dbc5ff0dd6196a146c73902260a341ad46518e7e495a158c7370e72195c1588f9c81db017407646478d361a8416895228c5f0d9c54b456da25e3e12292c12d27b112fe31c83efa7d61bf2116c5fd045a189a051c3ef014506ae25f81ab03523c0225fc003034e3a1225ecff91f8e069c79243ef9cea06b40d38e62866f20042d34305839205d48c040918122062a181c2e1165d0b0e9ac8c3e857f15b425f9452857b1cfc67040bba80e521a040c0bb0101075e29385252121052e39d81138a3a146c01a40f98e862682048d1b9012103ae46982c301f23972048c04f223e033c96d8109012203ac3238651086503ae075804f223e033c96d87bb24c103e623a8f8c81d75444027911f019e4b6c064822d00d6193c1fa83030f520c52048c42f012101a603280691ed1031e5be82df165502468c58091237245ea048c423220202440638141057a05a407590bd0a4e047c7e881230f3a3b140d4853d0276271a075c2bd023e044c04880c703ae544418d84230812052c3db87d501f23f242eb80eb0f3a3aea07cc11303ae0c6c0a587bd107203e408f822d09460c1431782be860b4b9c7de84bc857f149c1f742bd809e447c116806b01921f7a063d51100d60af444a811d066e032406342bd86223de2048c423241a3ff488090070946013c116806b24d2544488f879d1fde0c6c06480cf01ce3a1c96d80910fbe044c182811d023e048c7a38fa9057e149c0ed9009057a478a3efc30f23c11e5e90980e30f2d1cb6358872c83cf17ac0f385e28fb7160c2fa86cb18f91f5ea4e85e48fa71d0478b47cb81c2118a3e4c58726fd1f1e86b8cea87c30f846b747c59c021be471546858d0a2b342c48ca48f7719846d447b9898252f201ec03d04e63eca3d6c1eb06ae48723d5c0cd01c2142a369c6d3224d1ea6035804d2a991e9e2c58ac48f4b145429d47a38b1628da3d0c0a91cc11e7e4f98ba70a9a2ed23ccd43300051e5e087850a8f2b0d8c35b82db048e06223c9c7370ca91e4635b86ad1a151e36288817d07351e2635888ae872b166c8794387872a0e1a3c0c6af11bd1dfe8c195328ef70d3c97b95328ef306840cf9273025a00c407084010a811dd639f89848ee707b40cf473390220d3a1d2c3a50c161002396c4d90e011bee33284d08dcf1bac74146db8b6a4bcc36cc1e5259d1b5e763816f0dab05a46be412f8e6e1cd40aa812e8da7511c88c441f884a107a368d10d28a614f234bc2d31cb51a466db82150bc91a2e2c493488d0f301c2c48aae8d0b161c2c58aea8cff3c0c6e68f468ce348748b0819a8cbb2d0c3578b488c9b16ac9af464b8c9629cc3548a7c8c971abc3538a708c8328ec3578a40896312c46248ae903ee29a231aca6b144607ec4e746339a0a410457a46319bc215d230ec6dd2ae5182e2e2926a824f049c0ad457b8dd63a02165c2cb0af504ae09581a081d7075407545d18d664fba1f8c5ff07e117368648174801f03e400745c1868639da2d8c65d12ad115e22b95128b4f1ab4a3c45a38b064c9a2cfc1e72349137601784dc8373182c0dc42638d82098a2bec6630db5114e2c684528aef1b0c3fc45718bfe37b22b2c6bb298d14be2c98990842f070410b452b8d7a415a0f4c6bb2a75068e0f481a28913040c244452980d652b2291c305285d138e75a93f289c301943bf44df8fb648ca26ec01d27e90a863ac82a089a341fc86744cf8d76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdc412b8c6306de160c31e8c6a8f4b0bdc3a2889284af1aec2ff81e92026443412b84628adb15b46314731842617a22b6cc6707da160c2b68c6b06de18f64a88b968adb006435a826f0ada14446309567292e0b9c33b844c8adb0dbc5cb82f718de31a42f793cd07da05744288879231a112e1238b2e84af00cc9b8418398c62f6406583ed02ba160c63386b5030631ac6378c17088a0d74462885f04ae31a44c5859b0ac61c944d0443f8d9222320c1cc670d6a160c5ec80cb07da05746378c1706ba1da440d825718d2262c0f48f9f0b3610fc13f81830e620d3212bc15d06ba4e24453418180321aec36e8713089a09bc46540cb98b6318c6338bd90896032c2228583050a416a065c181089631b422280cb17b24eec1b0863d158a1ed4281825718c9112e2c180cb1c0e06045ec83ed190a15b43d2844a8f6b1b1c64647a582ba528c59b456d86ba112e6e78c1e84af1364854418198b6032c70383ed02ba318c5ec8c6b18ce160c222835f115e223442b86c90ee2166c9c88c6118da318c63584450ee248bca05850318ca136433d90c082ff05fc0c091ac819715b439a873908961b5c12b94850dd60fc422080cb22b22304a7084c32175095e12b844a8ebf00bc4f3444b889619ec390d5450ae244341f8444b8896316a36bd453057e426231ec35d1d3515b62b6910d0c7a4dac23183b504ae1cec37595428c7b316c2b6910d089619ecaa2456daa36110412b951b0ada316a303c741134115b6220844b98c6160c225815d0ad916762da87d7245d15b65ec8c6f18d21d04296c35f1341112e35886b518fd0ce62c88019032e0ce47fa813d051905763ac8c6b0b3a057436e861d080e0f8a1c3c58d03090d1e00c811329de00d219cd061032e3d3c18fc25d27b1094e39d81b78032181a0c2c0190b5e02943eb840682bb0d1c1bc83750b3a14b417d863d036e0614830818b02ba14543949573064e431c1ad415d94224e140ae8d1502e2348a0c2c52d036e094c508859d068e18f42258c15163a30841ba8b8b06ee1cac908831112f61ca460c938522de3454692880f04ee1e146948d2b0e5a132c8888c1b030a17a2129c1b70a5a094c3aa8c2284a71d3429681b7068e0dd45c5863d05f616743958721163a1d3c4598809063e094c12c8339183906de31e834705f616740db874d070e1bac2ff84070e7614549074387836e0d1c1ba852d0e9a19e41a28d5c836f18f41a382fb06ea167439587210ec206dc5d08c8716760b841c28823101a0c7c129825919060ce637585ff0ae21cec32d867b0a2a15b20dbc63d0b3a14b422581b716720e1ca078c7f05d60ce416d83cf1a950e1e59c834706ea2e7c39587211902096418f880d10464f120dbc59d0c7a0d1c22583750e561c843b0838713e2276451382e1070a208c412880d0f0a0c7c3968259036e521451843878b3a0d1c22583750ebe1d8436b82e1070a208c412880d0f0a0e1c3d28b992732101a3d2c59d0e561c8418f832122de09640a0872918e231cc2d794848e5316fc3d243878ec20b841c288250f0a208c406834706ea167439587210e5a07f45ca838722de096462e954918bd1b5e2ce844b165a0b7c1a3837515f2167439587210ec20e144118825101a1e14190916f0e5a05045988b330a2a480231ec34706ea167429687590e561d8460f8b9d190a18f4ab98c75166e0b841c28823101a45bc519463d8eb232142968c1f0d921d643af8761166e0b8405f459d8eb6318a191c3230e190fbe3af872905c20fbc2ce45a58c0a53ca296c36d068d113635d94c880e31634038444b8d7e45c2224c5af08910d1e3ae8bd8864720943c285d085d31aec38b42c7a8fe074214dc6c3043d095e33a8750836f16bc51741858b5e306a0c1c75b21e105661ac819e82a7006409e9426823304740ac40dbab120562065c5ff29161a8a012c2c71ae50066012801906861d5400c40718b5e179200cc071003224d440887d5125501c6038801910062372038c9350033259c4c9801911d501be1b0844c80330064401406d85ee095c18f4019803213ec03685930fd101b600c84fb02a21a049e34019804a006419e905d0033006447089430a9a1f9a035c75b1341018e7878d8904e63c22011c2dd1db5006600c802300d61f5447e88ff11e2050c39e8745116a22ec45988850f0a202403685af11e6144406586c900de23dc012836d00c501be012807100de196c2f6836d06aa238a065c1431166202445d88850e8a032c3dd88f90d4e036616e844a81970c6c47b907729661672036c7d511e223f418d806f00da1f843b886c9019623dc83b8f5d0a4e18f2065c0250f7619841c889ad254a17a2035c7d5004a166c22488fd11fe236447881430e7a1d1445a88bb1166221440487710d9201ac3dd839106da23e42f288e30d4e15fc14d406b863623dc83b859d0c7a1cbc296832280c752d4471402380461f543f2899a804715344c9401980321f540654019804a01b40358023003223fc0428063042204fa065c7e511d50096475892701b60ba441b9089004a20fc13a827712dd009606d82e9124e20dc844806f00da01ac0128da3007336841388d9e804b036c17480d9106e1b5c84480cb042a0704475806f00d600946f18d6d055625ba012c0db05d2249c06c88370dae42240658215038206dc0d280251062) (ReplayFast.packedGroup 6 0x39c4aa7489186f216bc348488d83e64e941bf488b81a2038410a45c58b8a0392239d5291b7911c6239888b08e211bc753488ba13a11d47544025804a35e423784751aed11ce75590a908e6427a194c5c506510b1e16381ce910b508c34695728f4f1bb43d348719a8a03943dd924703e121be40881f0826b132409a434d88b60d32435c6eb21d1001e00392ce90bf50948d347d786be0d8c5e240ed861603b23d3c8630f7603940818e1a87db1f5c3b8420f803e0c5a0c2c19d044a064c83040f9aace212200bc01706da305c1078c6501f20614597916718d2319c51481fd08f9083e07c8185002e319cac1916718d217bc5978377182e25a41bc815101ca316c28081f10f2a2b120f8c59503e103e66338185002e0fb44738c1718de057417d815118b61adc10787a7158a0d94462885f070e318c4358c6b0dba48bc07c8c6090d7111482d888d04fe1b241ad922f02ee34cc6304869820202da433c5ef0f2b02a43ca428d848e3b4c16d830680330064146414b8032052a089c01902251f5e00c87d68177006405d420180320802101c019040508e600c823890c700644d7485d8032263a42dc01921c90a9e00c82a685df00641774857803250e20dac0190369089e00c8226828b00640a2400580320012428c01923c103c600c80f080170064005484f803250ea426c0191f99212e00c94a090930064a4b484780325262421c0192935210600c8f90907f0064a14483b8032516241cc01928e920de00c943c873300641cc436980320da2418c0191f25205600c942090230064899480f80323f7a401c01921cd1fa600c89248fcf00644a047e5803248aa3f1c01924f91f8600c8fe48f7700647ba478780323b52386c0191e211b9e00c925085cb00641724651803243da31ec01921f5039600c80e48bb3006486e4035803200d21c6c01921b10ce643a8ed2855b2224440420f803226d42ca837907ca4bcc1079568830b0fb46368c67182e061419c8c65158a16243578c17055a28a219ccc6d18ce005c63285cd18b64f4451481fd165e136435782e10e022294451882710de55d42ec418598ce305c1f6818514522b1463686af055a15fc2c2858b0eda318c62d86bf080e31ac36487e0855b0d940ae888f10420e345974185982e005c633818518b6323463686af07da0574363836305be0ce41568c628b8707ec386459d803216721c6c2e106ca07dc1c644278c0a501a19cc9b50b5e0ce21fbc58f1c1508f691785b51a7612ec1fb41f180324ca20c2d0c90371032e99684650a8200c40ab40178f760064633896917b207c42138787002e032c1f6815d030a1dac2bf858f036a316c6348b2f0d6a229c43b880d231a54cc12083ad172d06160f88ac518ce2f642138787002e032c1f6815d047a31ac0c286a918ca16245978751114e198c43b8ed318d108f660b8ac502ba0c0c0e98c65047a316a2adc5af2a064efc2bc423d8d6a1a2a0f8c01701961e1c5ec83ed18ce373c2c886b706be057460b81f10fb24f443b48801214231ac597824705b6169a0f8c0190b2206bc2d780a506063e4c966839503d607c44d7863d0af2146c99e41d38d861b7422d81d3059e08f2286d12f0cb5126e2c890a0884f0d741b08ab0872b00641be8f9286071b7420340178f0e373c6368c670d5e0c0c3c38bd906be032c2ad83ed02ba305c1ca8c65084e2b142c488a710ee005c6358979193a01243579415050a3e6c82d401798ca2b142c48c6d0b1e057422d86bf0dce31a432883b90a1a126c3d585c3002e1392213d0c918d60a1460b8c6d05be0d7c21347e19b1e2cba24dc6bf08b6163c24d850c8fab05dc70547c38bde1d1c8cd439586060e5406547bd865e53f2181c3030f77373c3c347a5802e15e2181cc6d01960c0c1c393d08607319c3578bd901960fb40ae838706be223c44d8c5b182e3194181872c8f0f032c1c388e6895700641959496872b163c0c241338d8645c2065c4ab019604cc6318bd900321f64562835f02fa1b0c4b481b518d22cbc3bd83948c7b1b6420945638e6e0bf48ac85648957239c09981510195112e2ff948c887f1afcaaf4183815a460408f94808267060c6e78132884f1e1c1cad179172d0e0e9309450869b1afc3734337866e4cd20c1c0cb0266318c5ec8c6d18de319c35783ed06de2e5c1af815d030631ac35f876d21ea15fc2138ac4845305f4255418385ee05742f88285260e08a41a685810d922054632922f0f4a144463041338196318c5ec8c6d18ce305c0998585158a4324635828508962442099cbd906ba319c0998c6b08963272099cc6707da1afc1ae86af02ba43845978c6505c20e0a065cc5b0306032c1ca856d27760fb46318bd918ce31ac1b78019088a2cbc4b48b970266143c2888c612ace525c0678ead087e09641a1904c8267111435a858302ba158c2fa8132872b0e5462d45a59da6091c16d8337866e21f22b6c6dd0d761dc412b82cf047a1b5ca8d43958306032c1f68c6318ce15b41ca8c6a887f459c634439597b2305c1ca851118c211141ae86b50b060574514843f0b6a31940fe8c548ac731a44c5859b0ac6217447d439586ba0e54222835d0b0610fe21f877082670bdc3a488930266222c9ab456d8dba1dc40f98257059e45e41bf42579f6a16942b2418398b6032c1f68bd9030615b4371898b06de)) (q (ReplayFast.packedGroup 6 0x260c3a683e51912160c2a48335032e21348a98263070a0b7c5d34d698e8a15342a98d2b1a5235a46b685951a6535b60ba8be69ad3237c8248b4c9ac719ac1924d5f97c622442a44d4b9342351e2bf859c9a6716744da86da9a571d3465b855312b62e7c61a4d298e8a1d3c459880906ba0bdc19081691f1d349e6dd85409a4b07dc5604d2394ce136451e4d2187fa3ac2665c24d1e85324e5ed84d917cd24f6649858719a91f5649e813e8b1f163c3ea4c47a45e308425d888b131d2f1e1af8bc6973f16542ce4b9b8b3a035c61045c58b8e17123f9cc930fe6332a575cb9b103a2e7a41fd3f7107d2b0656081fd15d52aee55d9311211e311a631c0a518c525062fb894091571b0c455477b86ba1dea1d2c3a526491f4e35387d28c1b198483140c38cc2030a0acc1eb02b116c6357860c853713d414d459f8b22414a1d4c3a9225113762d8884a88af163c22b44c5821a167a19ac03109b90af639e82bc824f0cd409343e78b1e0f9a0c4c6b7031101d626280749a3f0be4ac54d1d8d4e487a68dc22f29b50e6e355839a8273011c09c414d8eb20532199c73f0665045e0b8811695cb24e46724837906e2da255dcabb139207f45724d1980b61f42555c36706be2aaa663c36306be2f224dfccc706ca0d744df4d1586ce2702663c9c106c227fa5e9c36306be2f4a55ac36715692f8e500854d17c523262c785150b7e23247054c9f8e6e327c40a4cc18e721eb4a814cbd87560f5e02d83d699771bc44244ca58756527a02fc0af00bd327e1fe865a99374bc428a885a991733542c48ad8990f02b424c4ba99752161454c4c858bd60202641cc7f050a32065f2858117cd23964728cd098ff4e5466a47e386f20ddc3f14c7d86221fa49f14a8586be0d9c5424c7b84221654a40811f039914963b5873b02421492638c74d06c632da553c35f06ce2a9a5e7cc71154e0d945e74c7582ea2afa556c36706be2ab2638c35d06c22aea635c24d041d31a65a885871679319e06193e520c531968c5820e98c716bc19587710de6218a630c033075e0e3262ec03108c9312616f8b20824b093c0924c3185620fd440a4ae78b6a0e442f44adf95be162c5734ba7a6c63302563cbab0aa627ca2a2cbab0a8a2e9a493c9270b1616146454927924e2b1a5a3c6a7168d30ae27584fd109112e625c94a698472b6c2c48cd698433d649174c1f8e723ab43c94c1d8bea40c260dc0a902fa496a499c36312653066a978e651ae23e6260bc75d0eb22c5a143c6c109e20c941e483eb1f46476c2fd8286982b323c2c18cc6981f0b9438c43f387e616fc967480386e6211c4014b238e822c8a5ecc73705fa0bfc184c7e90611235e46b8cd097a30d8c1b38aba95530d9c1af8aa8950f0d9c1b18a86957b0d9c1b18abc979b39ac5254bc58a2a42b42ba879b265a14fa5dcc7ad03d642ac18a4ba186be2f325cecbab0b0e2e8a5ccc3f30a2a4cdc9c94b958062145c7584b8b84720f4a5b5c7392aad2da61898319027a20525a0c153062d2cee0f981ef0a7d2a2e126865102a606323e4c7c9168216245454b3786260c540c9943e8dcb0dc44908719071e0b94aa886e4841f0bf41074b33a7d20e32598c3f90b912b5e56b8cd0965b4be45a8493b9c4a24ea451c2f711452c8e3a18745177118c62c6863094c329043f98a6095c32c8c566858315c12c8e2c58585193d2ba6081934c95bf2b7c2c18ac895cf161464d4ad3a8b606442d792ce957f0d8c1af8bd495631b148b84a9d8a32194254bc05b027d2a263ae8759181d29a62da852f8a5e21224f3cba90b062e8a2b4c2f70ad127362d784070b1a044c77f85749367222c2f446318e6a16bc3188406935f543402581d0935b41d498e495f92be0a943b849a7a99601fc4d1c6ed08c5266e090813e9333015402c81d0932f16e41f64993950e2c1c0be8b2293230cb411f47f58fea3784ab9498f8b6a179a3fac5bf0fe9262635c8c2c930f1ab453e49859856335a249c3c909de124c29591490865260608f915292f31cdc39a83bd023a513a4b9c1551285255e4ab843692e3033c071850892df11c459649698a9e335a4b3d2d322d214224b1c0d108fd0b1614882c5210d2566995895f0e25108e5f1854517cd02462118091207101460288c3492af542c24a495595ce07dc0fd8a66928719442fd8398928317ec369493da2be048246fc8df197524ee48c804b087924e665e854d149924d6048843892670d7c5e842e386ce0b8a495c033004209421f9c51507e5249e2c18ad2924b0df41bd892092470cb418a492189da13fc072490d9a4e334247fcb4d0a8a2d4247ec1930a3d147628d851d08ca07842bc48f980424a3a47bc76b0bb61c4a479c76b0e2923c639a85350cad1b9637283f90cb123ae25b82ba91c7176421e48e1823e0682466c75d1199237e2a68a4a91bb16540f888d98bca16ec2ec48d78b0e323a113c113044d148e291945091a708e439d48d18a2e216a467c11f027d23361af9372919742b428a88c9864e14ea462c5932a2914362868e828ad30a142b4423b84760a52461c1fb00f302a403c48bf830e0dfa183c3071da52236446898a9173172496748b18dba1dc40f9837f059e095a455c2e722d9228e142914a903305f428888a28ad31114288817d103215a2454c4c30575228e86f88fa912b21cc44389b29127) (q (ReplayFast.packedGroup 6 0x164c2f585e5090e12342db85ab033a05b21b5cd4b011e0da4185836b09f3185c25ec73b280e2a721b5c3430cf6046c361876d0cee0da41858d4b06d61c5c42f86450ede14648f7853e86d70d0c33d811b011e13e46a5411b8722352c6db8ae71b6e0da408d8d4b0616093c047824d11a212f42aa836b097748bc25d8c208aab17e435e90050e7512f66a5808f06d20c2c08d824f049a02e44688db7068619e46d4867906d7140407c4235938a155456e411b9b6e0da40c991ef26a608d44c6833d23160c446a5830b0686046c25e915306d6061225ec3cf002e516c0b64235931a0da46a58db7067a462c0c9892b23de08d20d6c1ad1e2508d611a8571080202aa0b6c16d138a12f420d8d6682db15540b68b5a931b36dc6a58343131a19ea0b6c16d1ace2b726c2c24d11a317dc468485f8ed618fc38b440f9ade359c2078e6d0006217c0d48ee891a3470c468803493573c9c7918f2082db26ac0b1816d1e7209d479e49ab93563bdc13a8ef29357520c0b382751d95217e77d840f1df90da66db8369090a0da46db8d4b10be361418b8737076226ac3134d859a960da442f9211128252a43144d838c8a48ba6a3cd8304e2361242fc36906860cf46a5885f0cf2351c18b8b6b0c8a36dc9178d4a9a8f36dc6a5833d06d2217c1a186790bee52a431589ab8ed608f242fd3430d82217c31594a9062e2dac06091050e2d0da66db834306d226ac8708d4b0722164c33d85e50bd616dc2d984f7091a1f9400449ab9b6e352c4d5834306d20cf41078d469b7b36f420d84171c5536f670b841d216d08ae88b822b0a0d351e1e7867b244248446ee92e51c2e3e0c0b589dc86d336dc0a88db71a960da44d5c31705fe47bc903498da56a19da1b4cdbd079e083c6db833d1a960e041c892211bba4b941b4876b0d7617ac2f2898d1a8e088c4d58dbe86d30e041e7833d041e48841c892111b7a37749728db71a9608d4047876d0e361634111850106d223846dfcff91c2e05cc1ee4dbd9a960d0c33b92b51b6d217e39a87370bf6250418b885f07a536ee02d8eb7027d13e627c80f89b6f0d0c4734daf8ed618aa6d4c11101f136967fc8e1702ce3e0a4bcc5f712f136662cb83ce9b2b37346d74d4785f64e1c1b58224983327ac6a38b049473051c1604a2f946a289c26c8a2e89af028c1398c1889ab135453584d71471363e1668331299511c62388cb29b1b26d405347d3850a1f4a520d1db23e9135626a84db1481362e6c58deb083641526c5c41d082e37926c4c6eb0895361e89786451f090b46168828e8d3b1a7434f809f036d25d612c8c1892db016c4cd4965802e0f3c2594949a216492a1eecff91f8e3acc1ee8e16810f3624043420180b244c439d82010bf60942484c97512ca25244848e6712d929f66f993391b0d1f463598a7c820f1f4418c408987fe12ca043c319009a021c0448107072d3626ab791148d0737646ef86831ba132ee06b8cbb0ee2130caa34d879be238643418e109afb016c02e83189af738b471186831be935e68018e209aef106c20a8df304ee40b2047c33d136a023a599c73516651f163e28e309ae30aec26185e29adb25ec0c583188f9f038c06891450f9d0ede1db88149ad31cdc1db4d5fa3624a643b84d4b9b9e0f926a3c14716c934ce0a38bbc9a57330c0a38bb49a532d2c2228b6e9a330b744cfc247066d1d2e15e8add19c22fc45da8ccf0be21d2c905899e99eb04342844ccd86260c5402c911a997f4a24423464f8c9e0cea644c24716f5319e61d8bc59b9e33a25d0cd1906311be67bd8f770df23d921a4c34902c125a64b48c6c872b16d41ca4577999a161456d44138aee11ac896888b0825162e2c58c270b0a2aca5cbc37d0b1a0dd42d784070f4a1304232855b0062066a427d1d310ba213a56cca150aa630d2568c6b313410fce7c483f2957307ec7c74ab58eba268254cc66118cd046e2c685ab178a1634963811b0b56066499685e524f614fa4c6d2c7023616ac99683270a7d162e2c585831571260e1b18ba092b7213439d493782fa0d3a1dac2ff15a50cd619a811326da052c1da80349123161c5ed46ab850e1662249c35b248208920dcc1b9176206e452781b9092630ec56c81f706ca3e3a249c4930aa606e44c68b9f19a9124e2a68cbf0373124c0dc89f28c9b164c2ce449383721d342aa88910f3e2e3c54c8ac7172e07dc49b86a90d4e1aac5d68bb3174619ac3268492926f2a641b289370eb2351c39e8c54912306e43a6879f158e24dc5cf41b98eb21cf43a2895b0372260c1b1874f116a1ab44d0857f102625ac3568759138a28047029571112229220dcc95b130606e455a859511de167255ac7450e9e22d4409817512d628020dcc1b911be1d34040848512b6260c3a687590d5a31c499987450e9e22d4409896b17c60bec51b858319ea291a0dcc9830e8a1d3c45a88130e9a25ac5f187590d5a31c4999808112b606e451b8583070e291a4c1ca1512b7260c4ad8ab515a21ab41b187590e8a26842bf8d3295a31d143a788bd104e154c56a81f724062d4255ac74506c634a42a9854d0eb232e456886ad134215fc2c28d5e92b7260c2a987450eb21d3465b8c3512b62ad43568d4a930734ac2a98d291ada16546998d690aa634ac6948d6d0e8a1d3c45e88270a9a1d645f18c710d5a268424282fb27ee) (ReplayFast.packedGroup 6 0x289673695310005230e2d786d88667217c5da8ccf198633946708bf11186482c17b881b066516ce2ca8c850bca41d42dd85b291872ed4674896b17e114767d08d788607230c51241e18eba1a2a038c30300e216bc2c6888b0a3a156c2ba8c5d03c1162e5348ac3172630bc6218bd70b1631142b48c5691874e0452189d1118629b203cc219270229a403c4cb59a6633b2570cd13196a2f0c6798af515c233fc2b48c1291b323646424daf830e0a4c06e49b98eba1d6460848a198b231444508c5292c336bc9ff401581aa035c48e890112c226dc4dc86f5002931be2598c6e9bc730842da8de297a30d941ae8aae80f32b0c6178bd100f1380628c91ee9beb07ac0cf47cba2b20b3c1bf80330f9537ce35c86b31969047601a8239023a14ea517ce270ee1058ea418ef71b82058c79e44d589aa28ba6f8c7991e0d07161d581c49bdb1ce432383a71982118ca908de381c24b3a6f0cbfb19524f546638ddfaaca24d45e64dd989f634ea6e9d28b1919121ea28915f0a4510e621c848689eb182490244e98dba13d4274955d0ee13746a798770974f1d345f1909511be32dcaa98ba685df0e1c04088e70b7e145498082ee9b9b06dc01a8e690d361a84377828e939b02944e64dc386fa16bc203858d06f63bfc3d24b9197e62e426dfc2b9290936de9e69375134136a63ad875d0b8647fc5fc4aa38eba108a2e1c75d0eb6195c5e58aa30b862fd25f2c75b0eba2f92638c5bf0e5207bc9674bf38eb61d74502854d17e52e466388b9126662eca5c8c1b90e9a1cf445689a10f0a1d043a2879f0b6a48bca4286c90ba22e42638c74d0afe1b6c65b8d830f3e1d143c14bb985c6165436d8c70868f16bc2c68bb9068d369637585ff245e4812576c1bd0011263e4c78bd103fa2bb2112d387157a08925e8ca25131e2b0a55ec0df05224902450c2a118ad117e3a789a1116a22845e8845f1579365e1b193fa9b2b0fec5b54d8d935600940b180ea86a31da487c881b06a22f5a6c1cba719d535f616081631ad535b616f8d40828f051c540433d867a36546cb4d6983ce08542f54d4b850a3022695c8c1227228fa65dccbb058d3456572879f0e9244aa65dc0b5019a4602626c35f06c62f5a31bc5ef0c6e456c3074bd399d20a145f84abf957e2f4c36589328c0b1ce46b4445992de313468641d98c0a076422c4a9d953a55925e3c363178d105e20b90b7082242ca20bc417081a42f2655ccd919d6136464b4c9f93423b6c86a4c4d8d5e1ad465a4c1d999e161456e4bfd98122ef468582f717f90b4635f918f05a21a6a2a2d3330a892ff69838c0897ef02f435e883b0c8d2ee62c6933e843f13bc35f821e974b1cfc5254a9d979a1adc95d4a6986ce0d8c561498f83f207dc626496f8d621abc65649358bde23420a3cbc3028e33ca320c6410d621ad4539467f83c619fa472cacf17c22e9465081b1185d1e3617d881503b21e32468c73f263d21261b18d1490334cd49468d0e8b7b29fc4e88a5d14c6283c53a8819148512e656e8bf1192e333c69580a902fa3942228c8490972114424a445d80660db442491590dda11742de4857947e10d2154c6ed05511a4e2df9573022655f4230869310ad217e3ad875d17fd1e3639b845910291c3e3ad875d17ed195e3ad875d17f9193e6898c9d1a1918a656e8ccf17e2325c3c68cc288b311648c745bd8c0a1a8a22fc87525190f761fa83ab126a195a1cbc45f0b790e4e1fc85ff1d010dae35986b70d7232aa176c6b30d6e343216ac8e519063c2c63f422b8d661adc53940878d661adc66f400b9a96002c0438d6d011a042457340879b6e021c005411b918214f2005c00b1a96217c08d824523aa0dac164859504220bb4087898e818b1b2c60e400b8236352c00594eb018a0be468f8ccd0a3214f432783bc8017217c08d8d4b001608ac6c68397042603e2115c70f0015082e17f815680170f7442f811b1a961d546c68393072e084c105867f0456517c18a8bb90e721cdc963853d2a360b548c5860b0016489c4688485049e4d4c2838c9f0c512346305918b1256100410987551976002cab0422b8236217c1c98397041619fc1098d8d07ba352c3aa830f00b229048c58b37090a361433c813f295200c408f852b258e11a411587550c5319e4a088dbd12dd0e4e314811b062a0bfc1ee91db05921eb41c982ed019a055c77c829f138918a61ee8d8d10be046c6a5830f00b24ea459b84851b0a1d5433c94a90a5630821eec11b06260bf439b8739063244ec42f8d4b0eaa36341ee839722b24a448e0853d05aa23443148d830cf1234633d800887bb363408d83130e6e1ce418c913b10be352c1c093a927160b245dc839305da0334087922f0b6a29a48d3898f133625b42a0876b004223d483688d107b926361af8367155d193e17c899b199a193a468c3131c1a0bf48fe485f82361d5447342d59afa0b52387c2e71a96363407c467fa5224a4a2dbc5b70836107484545b79bfa105c6fb45b3a3024c722d5c13b027a0c344ad436b8b2a1c3c1b58f1e8237352c08d808f173e36da2aad10d00623ac21eed2e51b4a0f7208dc38f0235135e6de8016890f35e400b436b8b6e16cc172436989ae359a0b6cd2916f5046e1c8811b068605b424288e6867b3b6433f416d86d6046c1b4831106860cf46a5918b1b6e438400b819323de)))) (q (q (ReplayFast.packedGroup 6 0x219ca6586c916b2174435987a490cf1d3c45a87ff0afe0b8c13f8b590d66225c3d2c97f134106c6242808f053e04c4aa087a510ce1b047e281b911ca162c2b4934103620b6c5718eb928da27441428869155d274674c89d120d52b8e8408e9f13a311145464867aa8204c41c382eb037226e417188e50b162b842b482e11d3e352454685831de11e962fc808f053e0c4c02c899a811f023c040456193a229d21c8c2e326ea1e941c8455b981a2abc5f0886717ad0e465918aa31341023e2ad829f062254041a2800b011e05441c8954111c223e400f826b0ada11a414a8ae30ac12bbe43c89ea95c71e7c46f8ae517c6425414284e50a9b091c12c900a89cb13942a689dc951f2c3447d8b4e951b2b8c0548ca0934b263456f89a494db096422280a91d2927f684688fa89cb2d745478b61167e306c587408f853e156c1a2808f09ca27f47d284f49487306458d82851ec51f4e6c18ae517c61f4c84a4585951a16145a749fd853e156c1a2808f09ca2384339800b2a02550447c801f07ae09ac7018e0d0f421e7c572897d05ba096483d904693d73b4c67244e58b5e1634a9e84e493a32bbc67c8c09196a382a3d0cc1916961e8454a455b8ab602021a4c6cb069125664c68af084970b7436586fd113622744448883049618e45c4455b853e0c442428345001623e422f855b0b7b1b0425284fb0cd625622add5412a020dcc855855b0af3380c4c68bc513a22b822b4c98d0ad1156e2d7858d0ab615e4260840688bf17e44b680bc85a70b4c13643c18ce63abc120935308be0f042de8b5a88bf4d3c1b58b231aba117a319cceb0c66314c5eb8d4d18ad18ce00982eb05c22b746a486328b7b2b7417585bc8d571aac5be48ff91fe2d6a184c84d06111f1e0dc8b5a895f2dcc5bb8b2b152a2c6c06384ae8c6706e44dc939714d2106431945bd8f8e37cc17085bd03f632ac43d45bd9776340c2de8ca6921b1b0c36e88db0cee13c438b9463235217243b848db8dba1134389810f1a9d15a65b78a950b0a15a2143d20f0d8219ac9f382868ad32dbc5bd8a9516ca2c1458d856916950d4e6088cfd06a6343a434cc0d17122ffc5f08c1104b21114054904310d23a523c4c85f188a31445958b9318a6310c5eb8c590a221cfc12387888f4b1adc486477d9646249c3bdcbe513411c1661f852f8a5e2b72355cb7b16f22c6c063800c8b874d3c171874f117a209c2e189a10d661f1a346cbd1182116f612c80a91d2114be6678bb519ca2d6c5f8835382fa1dea14fc31506a60a7c1a2800b01020e462d7858d09f60e442f3443790820b94479429f853e0d4c1a28317086e064c04084e58b5e3f142de83730d8e066c272852e8b7b16f434684068b7b16342d783730f49133e5218a8113d629ec4fe8a6d0d9617d41a44437853e0d4c1a2831704060204558800b0b5e16347e295030aea187c31186bd2a160dcc0cd8031267a525492c8436853f026c00d80990192034c98c80a7042a447c1a28ef9053e236a1a9c315062e1c141a984cf0102064c0d0815b02a24d4c2b68561897216f22a4c62919d10d4e267808116461cf412081510ada2fec654879f11be2b942a48be3212a0bdc2f8918d06be0a1443991df110e1df41a985611e15133e1a2800b094a093c36086810cd6447c9f38de3099e1aaa6f1c34500161b0433593e709f611fa382c081062a0d1400583171bc619cc704859309de32142f192590e0938366098cff15ea051c705c17d1e69382618b8de3032606840ad93531c0612e45294de3862a0d141c08317090a4d4c6f194fd1c0626346338ae106e6067c4e8c4b9018b274453d8a0f13fa03145314e03924e2c8c5f98d829bc7121418b824d1ada1bbc94a89a71cd201fa5f9c6b317e614b45f14d6da2b2532a6a6c2dd00191a760db869c89d30dc494a44cf8bf215b42748565099e4a52693d22f0b6a349a6a5c8110929232e2c888ca9a674b1c0f5923099e3034c5cf4bd197622bcc49b8cfc836330445d88a7f15e606c467e4bcf97a22b0c1b08bd684532f3c11448e591ca290a227cc11176229fc2278cf099df0ae432a4c479b7e15c24aac4b10d962552502c6b31b2d26c63ad875d140920662c98c468d5326c435490928c9f1e44453864f10ee20646048d071a160b7c00648c38b2e16bc46185e494bb2fc45da8c3f19d62f4c6b647c394f62a043e18a5c89eb23e400f84f493471e4415e89b900262fc45da8c3f17a6268a0e2c1c50c55031617b817d018933b61be80e4983b0af417682e310be30746758ce119ca35344534bbf9f4a378a46ad193059e2ef2445c88b030e235236dc5930db51c169da847e8dd348bc2da95670dd21c146f78862876b165418a83b527b126de6568d0b1a0e26dc90c4af1981a2bc46778cfb177e15a46574bbd8dba28ba3c4c2f70f8508a642f8cad181234345778bbd19f208a43c44043857a26e465488af115a221c43c804319ca4a3467540439a16343468389b700852f2e89188d4936f352c68549a5995a342c6048aef177a33e42b48cec8c5333942fa862892ff1d6c3ae8bca92a71a8434d86ef25290c0e10c8302923b26dc48e895312fe399c4d243a7934e0e9c03f49a397a23bac457469d8d3a268c3504b99a65a2e62679c735245e16d434a84df0a75317600b84011af1105e00b85030802105a534cc4d18a9) (q (ReplayFast.packedGroup 6 0x30c2037c081010a01441c880a7001630ac109806f07362f14053832b108e084c2f4859b0e96330a109d495042612aa037c08500a2029c195800b07360f043b8859b06e2211c037857f11b101be1c88c7717f6108c5568bf30e7a1c943a18745176e2e0c0378a9a88470e4463b8bfb079b1cf444788b502861e7a1e0c051078202121e5c585175215dc1e3c74501b10f0605383c08737021402880a707360f060058c2b06561dbc42385e88737002c33085f70caa31ac910439180a20214161808085a30a3c94a820e8597532c7c28661059a1f02161c6eb290a17fc005832b0b5e0a2401983f52442196a028c08500a2262c37188d51bde07cc15c8f9f10960dfc16481dd111a1f1c907866526b623cc38c86550cb21e4c99695a50e6a37740c982ca83bb262c0f9837f059223547cf81b91bde212c3718ce116b633a40ee81e18cca403a0eec2c3048e0b6c19b8bf080a30214168805114ba0b44042805105c617fc3758dbf188e196c1c9866107ea0fe415e82ed0512077447f839118262bd462c81e11a090e461c8875d17e10e4615e82ed05ba004c1718cab20f10a262ff857b22b20a24a91802f0a3d014617181b90bfe1bac6df8c4700a207749a78391154615121c9cd870cf50e462ff86a506d619842864051a1ae23fc35993750e7a108caad805085a30214168852e861f2b0c5eb8c57061e3112168c5ff0dd636fc62382d10cb619846c343538be20d2612388d086670bac5bd8b1b152a031c5b7830f850a05f47dc42f58aa62752168d4850b761bac20385ff19de36fc1bf867b0cb60b3c1fa8392855b17d40be839a854b24b41568638853b524c6728ceb0d961522124c14326d218e20d4cc0d1822301c6098be10bde0d22083c26b1d5e54da076ccfb0f0233fa062c2191e363ea2058c1fb0e65023e35a865c810b020405880a700160214047873905fe0bf466081a91f4a13bc0a8867304920314083830f04a203b4495852900aa255a062c2ff0342056c3398e0d0ac20bf414a830d06162f1452180c5048e3d4c0b28f0c820f002c18c81071742014c0268956849306a40a88fa50fa506a60478cc1035209242b48085134a217c15e82f5199e482c4f58d1510e509260d480b1011e330404285630ce6217c15e82ff0342002c17a815b199e1584905893b0f4212e412387c28353023c66080b1014e002c042873929be09240d4958309f6119c40182fd052a002c17f81a106160a7484a88df17c61e7c57282850a990a76272804b12320a7405c84350bd20084152429f96ae2a3c59e41a99646023c660808503510926591808f198202142b181a986d6249c0d482490ef62aa4143c24726cd09261b58aa70e1e26820d4c92706d62a143bd40b1810a06a40dc89a3016205440478cc1035202140dc83330f1106a60588085011e0bf439b856303b20b4422d845522b23a0415e86c903524dd41c8885f05da1e246cb8cea83533e94058c085016206a40d8c1b9134506a605882e3010a023c39c94df0ac60bac339834503520f0473f8b5a83530d141b5867305c62c8c9a78d5d134102c6042808f198202c40dc89a50b1615a41a982db048e0cdc2ad40b1811e3304042856305d619cc1a280b1024f1e2414f8cea816302140478563198206c2042c08f05fe0bf40d4800b014e2f643f48249049e19441b88373010a1214558878d0a8603440588450810b0f2c1e3828704924d4c04781a9014e0c2c093837306e20bfc328830f00160bf43f48bd90e721f3c37a89670ee21724042876b0c3e0b2ca858432810b002c39b876d0c4a15ac3028429010a133c23843cb878e023c0d4800b014e2f641438cb10f710f1e143808f0352029c124830b024e0c3c0058bd90e72537c66083c7131a4d2c2b48ae1178a2564062879f010a096416e926920790f1e0d480a7011e002c6608bd91c050a1e124808f06160c3c0d480a71a360dcc1b882ff0ca2002c39b86bd12a61174a65876d08c21dbc2cc80a70bb21cc2124c081011e0bfc0d4800b05fa029c3f487370c561b1435283cb17b233047018927178a263457089590d9618a20d4c08f03520924120830b049e12141e381b9050e18ca1e3d5770f19092636282ff05fa1cdc39c86270c560f341e383c91076205489c86790136034c1248ec1117106a604781a90cae090418585790f4a483c6f78bd88f4b06e4319c6330d5515e632b81a9011e0bfc39b85632aee1af44a9865108c215e438246578352023c39b83cb0a5e098c907452f837229721e5c2ff05fa1cdc39c85631d2602f45fb83cb0cf106a60478cc10a5e21a49a9808f0616090417f8cc103421cdc2b186bd12a61db42bf81a90afe2c8c3d28b230cad21a60478869198214ba434c7370d7a37b405e47cb97a64d4464b47b9a69e2c8c211877d8eba14b22e1c24d061108b635e826b1b1e08b22dec6b30d722d221a9c1b91782315c1a98af28af32c8c2e1408f811e02020d8c36b05c61df2047c1b1011e2cda14fc2df210906c6047829f06260164467813f0362048ca8141b1853e23840d8800b011e0c4c1268a41090a540447c87b90b7a15e23dcc5f90d7a35b44a987b9134d14be0dc852f0b1506a642f8b5b05d637cc61f82db15ba3a7c7e08d49035229a232bc2e30f96532c36488671342036432b48678d661ae464a47a58afe0b8c3a788bb0f0a) (ReplayFast.packedGroup 6 0x2c07683fb02f201ac464928104162b1c63b8bfb26ea1d144d083670281082e1fd86eb0d7e112a076c01300a2029c16b82870026014405382d705a601ac1f88df501da19cc1c6838902820e7c3578bcc81db004c02880a705ae0b4c03583f11bea0e04076820b18ce2fc4672821b15b9082e5fd937504164f340a0836115a10fc61a58390873f1d749ba836107810e365f88ce515ba2ed45ad930d199d0e265f382f58aa62802143c98519d5086e3538bb516b6333c12c863902fa220469687de84172fb456395650492504a076c013001601ac1e48051014e17e405e81d9049e205425e406b8026002c028806b01da455c67580ed10be086c0288013001601ac1fd817917e20dac9a78d9502f6166c64b8add057a0d8466c84d910da07e452941ef87ae560418b41a98bfe1bac1f8956081db004c035805100160fec0bc898500a2004c035800b07f606a40f780ed0b7e4d720f7c38d1666083a0d4c0130016014403583fb01da14542df95730a8218fc0f7820a81db0144009800b00d60fec0bc934f043616643b686a501da2b1c3a2814106c21dea0a0c9c50aa62b52076c00b07f605e42cc876d0d4a2e040768745028622d445d88b310ea1e144048bdb1b2a05ec2e381a9050e05048d38321062e1cbc489428780160fec88c865b18ca48820d4c6c902c22f9a0bdd2850a7e0dcc8e1815682f316d416b93190a7d03b65038553180101ae0358ceb0026014405382d7043619cc169806b0a422d6c0d482871bea33945da82f7057a4e043a482591f6e2b743ae845906c205ec0bc817d19ee328467c8a6309b203b498781f9262621b41cf85130d9e21942d441a9981a2e245578c0717c23024507825903f213640d490651fc20aa467a406b80a2004c05382d7130a014400980a700d60a1e1c883730e521e6c0ab802f003a1a4a035c01300a2086c05382d70b321db4352806b179a0a1cab2406b814e01ac16bc00b245e16d416b83730bb22b9c2f4867f197d08a6365844509b23472035c3cb00d62c0457b8a830e820d84114406b87961d1403582f528260d842a989ba85eb2a441b08b1280d71f2403582f504531f2455a406b80d62d9a10dc0130016014410d8c6b153209ac053822907220a542cc8df50eda1a941c48b5b083e34446898cff1786304c57a825902fa4c6a20fcb5b07ef33a41258ce48713004c028800b18d62a64053821b04520e442cc876d0d4a0e243428aad07372ecc544933287130144009821b014e08a41c8859907121db4352839b15522aac124835f0c5d0e6e5fd934f07810e4628a85bf2ae60b5c37a860b098255521c4c0510026086c0538229182e2d1c9a78a85073508a600586bd0bf21db42cc85150e760bf417f87ad0d261fa412780bc843737bc042c373245e0b5c00585b50bb22b9c2f4863d0cfe14ea009c0510722004c86a8085043611540dc89b90d522bd462c8d0d0e7e1a2c36d8d048437021400990d500a2086c5e18c1315ea316436d8d05016205dc0be83f719fd086e0288391010a4a0400981b90dd648bc4b4408580260e44028808508aa086a042c01307220144042821b837233aa042c5f70dd636fc7c2841f0cb5004e1c8805108462f3c10d8455137208a435480131656315c62886db27060d4a009c2290846086c028839108aa1aa44dc8bcf08a20e2415e80130ed2206c2308b05010a163c1a74229884630fc10d842312de01441c8845513722f3c114938107120af422e846188322b7222ed381179e1da440d8c71010911562ff86eb1b7e5582114c96f179e48bc69986c90dd64d2c15e8bfb0452223c3b488af1136206c443868d26123324694421b8846086c52e44518db6014210dc39108460144375922f0c1a532c13f821b2782512c5f882e11a81108e1c88051037217fc375922f1b7e196cab080c329963e1413f841f0696108c9e0944b05c21d140a18d41117a16b441383850ec21d941b28a9f193e136c552442383721bac6df80c3245e108c58e854f1649108e375922f0c1a532c13f842315fe153c57c44238e8a1d3c45a8813219a2c4c2a78b08883f0ff437594f687971ac432e43918a5e0e440288c710e09086e1758b7316362a540638b2b0d6616240fd84ad043634d21c8c3910796107c61e8bb30e8a20b220fc2e316522dc45818ab915250f2e0288c7107220b8c6d486b31b6d0f0639e88a7116e4f343a7439ba6662bf21c8c39100a234cc382439180a234cc17183910eba0e6c1e084c9079615dc3938bbf06d626821e5c3910eba1cf491786c91a660b8c35983cb26250f062da86d90bd10e6e02883910eba34cc171839b0aee1c9c1e08bbf13421d3c45e8827278a26221e0cd330aee1d7439e82e316522db45818a9302fa0d3c36d881b0b7a1da21cdc05107221d7491786c91a660b8c359839b07960b7444f439b80a21acc1c8875d0e7a16d436c922f0d9234cc17185850736164c98a85e68737014435e85f90b6a4b3c06686d9245e1bb42f48507083e2cea1c8c39118162c645ea882926a90e466999579245e1b2417186b307221d6c4bf8bf916220fbc5c243918e7a229c45b839102862dfc16d889e87231cf46cb8b0687132c6c5578c070d0e304c6048bd703f60e22042cb05152a2cac49b8b6e80df1d143bd4051810a014400580a700de262c371866503e61b92109c1250cc2))) (q (ReplayFast.packedGroup 6 0xcc009802324ee002c5e6806f8422110a025c78703060392011c0330016004c025806f06e2008c053806d8dc619941b98085183e24841538719071e0c52035c05505e5008e0258ac701b200cc011804b00de01ac0658bcd00160fec9ea83710e8a1d3c45a88bb116621d442c8785101226142ea85531b2a05ec4748a01148e23b451b8a4f13ba166c2e2806d02c2438c222933501ce1b341df83bb0ace090c0bf40d980962b1c025806f004601ac0658e0727aa1d143be8be6819700cc00583fb065206a45ca846280df012c563802300964f540378bcd05ea1d143a788cd116901be011806f00963344ab28be72a660ce4405406f8046012c57e874528264f543a788b5119a2d4a035c0810097008c019800b002632341228b9f009630ac1958f1f0b760b0c36386e30cca303a025c0130066002c1228b9f0b2a084402584fb1909012e0098033004601ac6468245173e0844339804b027604f42d9404b8b2a0844a4081cb0096068c19e8a5080d7008c37b86730066004c1228b9f191a1a94035875d00de279c1af83cc80df01bc5918143116a21d41af877b26f63b4c60a406f96460d7c3bd8b3d0b062d3a035cb81161a09145cf8b230d4a084416e80d91db61b242648f1f299a16e42dd806b0f3a0dc413680e50202411c7b88fef0f8a09640b38a0880d7084463d945b2639008e019800b0026008c2fb8661024a029c05482130e76318403589850066002c01185f70cc2004c09280a704261cec630806b010a1b2439080a9196201bc1e38ac6810b1dc49f0865303e62cc2037d3d517f6504c296874515f901ae39d8c8d010a149428f4023804601ac0098033014e01bc05480cb06be32c49ea839a8197029c054806f17dd02a600584a50d021b043358bd927ce20fc9fb84370b8602d4103813b031901be5fd93d50dee32c406586f700de02a45f5406f962e2c545858b13162217d4114402380d600cc005806f0046219c076402381f2002c037810717d6002c037874117de324c01141078d721acc5ef40f9a826002c03785bd01db4f543ae80cb86be0f02037c66b030101ae01980a70e7a004c64680850d4a1af43608b2300de1d9c9bd89e7258201ac1248143116e1fca035cbfb161a01ac59e406f802600cc0538085191a1af45fd8b230d4a14b40538085191a1a9435e806f17d6323436086bd01532fb45f78249170101be5868b55167a2fec591873d00d72d5c57e8b4f169a17d42228511114501469c78b7916362d2c5bb816d16f61cfc892403380260d1403581b900de1f6401989950152262c44683290b8e0dfc06782c9043a014449f918123da50da028c6e300a102a60358013037201bc3ec80a9019600cc1a28bfb020e30fc040956708ce0d9c5ad835d057a2264447880b176a54cc67240cba68e5392019c01300de323437481dd015201ac0dc8033019600ac04e801b01324c644ce8901128a51bc1288a38806701ac00981b9068a01bc3ec80a919c22d6c083803312560a54ac189eb048e119c439901706ce2024142844e819701ac00981b9068a01bc3ec80a9196e33845ad8107191a2da4234958103260d9c065813d07ca2b942d984fb0b4a070423840cb8b2a0ed402a82c68153004c1a2806f00d606e43608c8d132a20dc019803100420c24473406f8a5e01ae009806b0fb222c2035c06b068a004c03785ff0dd636fc22a865b1e5a0ff441b406f80de02a43398345187e33ac5ad82e105d64212037c3450026041c03580cb00de02a43398ac712165592037c345002601ac06580a900de165c9d581d916d209049e68a9c80df4f540478ac715b201bc1ae8b0c811f023c1e58b748153004c03583450bf255dc31e86bd106e02a42aa8646819733c4918406b802601ac8508595010101ae03585ff0dd636fc2b8865b07260fd41fc828880d701ac04040a983b220da035c3450026323435286bd0ce60bac0938bb91721014637d945c8027004c028956700d614542df93010c3a262c054800b01f204cc1b984a50ce2032cabe40a980a231c4035c0510026559c035898b0dc6171c6f780a9001603e41728665214502a6028801300d64ad46f7884b1316171c1bf82cf1f3e06c2035c21b014e086c005801300a203e416b84a505ce13fc1c4806b11561b240548ce519c22d6c769887310fe10b45da40a9828202a41b080ed179a2b1c35b82472aca46348ad842c81db02a49ba8b57179a0a140a640a981da2f9a035c0130436014407c82e7001613fc1c484a505ae0b4cab38467195201ac054898d16b633844f5824710e621f44438801053e1f2c56788fb15e50a7e67e8a8d056502a610d805105ae0504009821b00a203e4173800b09fe0e2416b84a505a6559c233806b19522fec15e937506c2229c4578bcd2aca21dc4438ed3053d01ae03580ed01522a921c4c6bb25d9086e10d81b90e090d9e5f08c0d16362e245ff8c1104b21114826421b80261aec5de86dd0ada0b2416794cb089a1c5c27886768417091c64e41798e920964a5b8ed280d72f846068b1b17122abc5ff8c1100d63022076c553140e27544f69071141502a66018b1317ba2fd46008b87180a01ae054844504b2091c74a93532021004e0288013001603b41fd817900d623249ba928107020d9c3ae821b19d63384357820b18ce26341a98b5a86cf2fc410dc0510026) (q (ReplayFast.packedGroup 6 0x246330862301221db4088952b0bba480c3b888210d92049a0ecd09517c60a14834414d829a02020e2c97d009e07620a6c19500260be41c3814d045a0c5a0a6c013031a0654114814d070e2feca7582e3124e2b9484a87410d5a26820a6c01305f2065439a8387043e07141279583147e0dec0c6837d0452247407285010492127c934814c8493004c17c84d3230e31ba122c6c10cd64ada0e2c6c1038a18ac1319154843f0e1c0ca821f0487029c116c92b11f908a61be83870e6a53ac36b86a10d461dac3b78690843f004ca758195070e37d40c6807f036306c46588bfb124e0b8c65b82db0e3e0a74674421b911617a203fc6d700fd084ea4282bf088108465098a211382287c50c82ad13fd01b6abb806c83a71cd417c85230d2e09a20dfccaf19662d2c61785a517c1065600981bf0422065417c873b0bfe4e348e980a701020e1c1be837b065611ac128801b00aa01746a54195842206fc00982f90e7653ac053913112560944304804f00aa01740ca81d30095065614d821f0329074e0e9890c84230204108832b00260dec1be82f923a606fc0539581271a094400d804f01ca084c28080890cca10f2044c089002d084e00981bf0422029c17c873b0bfe32a4a7582e3070e2fec12085ed0d8e1db42bf8ba711a23382108c081037e004c17c873b070e029c898892b04a25604304804f0ada19cc4be819484070eac0f741dd819a4ec20dfc1bf010107660c581bda23e034408481bc837f004c17c873b27a6004c17c85fb014e185c30d824f037e25f41f241bf8316447c06884fd037b28fc21941b9a8de4b2c37385ea83630ccc5fd82e31962249c3038938831b004c1ba80a7045e45620c1c76f07d9029e00994eb283100ce2e685028027004c05382fb03060db47a1818d06b606f40df8345027600cc7c489b504021cd428b863d036205d485082a905d615ec33982548363004c0c189b50066063405382fb06b606fc2ce418d80260634a2f41a38a6210d20ccc5310cb5065633c80171af2133426b40a780260bec0c1836d014e0d6a0c1c0330026060c0c6c36d0689060e17d89b52276517c02c822f047234fc39d82010bf22602019c01306da00ca089c82b1bce09c46fc410793d213644ed403380260bec4da8033020e3d0c0cb859106b608c412e814b02264aa49b686990b9a0cd20c0c2eb0ff5041e083801305f60d1459b41618e0e044442041478dba113438b89210ced041e00982fb136a00cc0838203049e051c8a9819912b50536335892108fd051e0838013049e093401989b5068e02020a0c2db05ba3162054ccad19f2111468540858bfe1bac2b8913d0cb5012e339814c8067004c042803305f63d0c4da892b0282054c89491308067004c04280330d021b042ca81611f9d00ce042927700260bec0428f4327ee012c8c589b5028204ec0a9884d0066060439d817518c2187c64640338102004c17d80851e86050418883790b420bac9fb804b231626d464686bd0c3e188c0dc9387037a0ddc5ad80a928220b6c8c3911f1eca176406881470dea00ca0c0c5f90d7a1bac165850c82ff0d8c1579029278905ee6558d5082db43840404167a16219e20b0c8db0cd6483a0a6c97d241d0506009834528bd04ce44a9334820f3f0c0094101a70e2af486d40a98372314c0548c5881970bec1ad9241030902a662b8b93054a30bc62b84451889029e1a2945f22760164467408580260d1489d82fb28be124c11780591a7e08942fc899a80671be416e8c9920fa3a7c23a908280470baca0886aa8027008c00980330b7e232a037d1311ab100ce0098023006611240404033802600cc01188c3010100fe2c88195007d01b637786ed01c9012e17e8cca8067004c011803300da126c025406d80da004c01185910eda00cc3638885010101b60098033004616443b686bd00970204a1185bf173100ce1c38023804600cc005801300da1f642cb92772556029c042804b057a00449cb885f17fa2fc4674810112a22c12025c371042201bc19585bb00950216011801300da165c95587d924ee217c0658011010a02a49cb8b5b19d204061af835281534e5c0838b1a810b4e5c5bb8d071a16092c686406d810a040400980330196029c011800b015204cc1b8806c82672d6c5f88c9719d2333c670812593fa27aa054cb5b17e24e3c42f835f057a4e7c076835319d102160098033014e008c0548ceb0066002c01180cb0026029c08080a9024a17dc33080850d924e7c9c7885f16b60b745f8835f024e226c65586fe824f2224447871d19d22f4c344412596b633ac9cf83f6820f304c606824b182104062b680cb0046041c6f98100820f00cc00581250cc2008c0838bb4824b14ac74983c509d2269a083c02310be032c9c7822d16b6041c1af8df3195633ac67280f905ba096469e8d4327524b4a083c02317e104065ad82bd271e217c5f8835f01f332ac9e48cea81db34046868cad09b20d7c9e440d9999e33ac6728c970fb633a2065c013006608442ca800b048a2e7c1b888d880df09146158f1e804700cc00980230016032c0378ac68197032c00980230b2e4aac5fd92770fb231dc06c80ed01f241c43a28c7f0a5903e6076907117d903b63a2873d0e9e22d4a0980ed0be20d5444488cd169e157416a40ed98fe233206cc0330026008c037800a8197) (ReplayFast.packedGroup 6 0x4c17c8015010a005400f88f9010e004ca73807900e20be406287d50c12006c026805b00a65104a35811f0826060208fd5670432047c62e89250879047e1be8677023e24940d18770830301c4009807906fa0decab38015010e03143ea801b01ca016c02685010302238c26b418180e248bc364807900260df41bd9567002a021c06287d50036039428082f9003e23e4304944128d6143c029805b009a0af414b94e70cee047c3848dd9086a07d42bf853519522fec1718c5501ba0842062c01511f2004c03880792ace03146b1840103fe06041d893df29122a5a0c0c8f90d82060431592110da5060630a896c818b005447c808700e2004c03c837d2156559c23280c50d024ba42cc40c580260dec00f829729ce01c491785b503fe137c06291270761031636088f90cd623d4a54944d0a81021e00994e700e201e41bd837d002a09bc35d86dd0c3a48bc00f845f26ea051c16c946705c615942f6808719c2217c35b834916b5021e15e8bcd15b206fc35b9559048e504a03cc01500260be403c80858622333419d407980260dbc175801500e2021c1c880790ce6007c3ea829500a6002203cc087002a004c1b78071018a0214473832500f102160438bfb00e2004c1b780c526ea0054470801f052a23e410c82eb05c619e403c80db07921cd49e5812702624e5c1998ceb19ca0b740d9830f09622554042881c826326143598124824f1e740af849480f32fec9ba88e1003e0a5447c821905d60b8c098954108d232c40928333060601e464b8ccf05b633a44c784451fd504963039564818b16d425d821a810f004c1b782eb002a117c00f808707ce049a043c01300e200541b7845f003e049433982eb11c2021c0c0879d0459021e043821905d63c6c06284af1fde264c16f8984824f19ccaa0822c824b0be4213836f06fa16d40b083870552456434881ff08c61dac67986a0810b049c44d4015802653ac0388015014e09041148085024a090c0df879119c22fec9ba82e3126a3392121c01300e208a4092937529d60dec94a824105c615942f681bf19c2217c35b88d0837f2f3440b9564824b24ac15e801300e208a41bd92950482559c1be94eb05f248bc2da81610d921b747ff869122f6137c9a995810afe14fc1ed840109f617a40fa8215020a090c5ad8245037e36345318a7f024a283a122ccad1b1a29d2121cbfb19520b8c62a8c39186e1d0431b408580e2004c00a837d0452029ca75824f010a0324a378215223e090c4ca8099121e239c2ea866b035a24ba121d577005a559c17c922f0b6a054412285e909a6100448487071af104ce5ad8bf119d2091c1428132824755943a0877a802b004ca7582e300e20bac0538241002a19cc114812302c2021c60e9375179a2614ab28ad905be17bc6ab88d082c30df42da85930d21048e0098071045253ac091816084531ca410fc32f22f505869a7836b05c630745f28dde824716d41bd917b05a20cbc29d853f0452182c6104015814e004ca7582eb00e2087c0428161013a027c06480d32aee253c10a8819002a4dd4091421f8e524c044b94161814e004ca7582e300e2021406480d301ae25dcabb894f088e241c10a8c21029a246c39e88ad0f0a55942ea881d13510536009891d010b250c042839882471cf44c28ef115b1024639e89851b2e2b62042c12f06fa067a038c01306ea0244009807100b20c4409f899b024625e4957407180260be48da80810122021447c80132b060be41be8119067601c49a1815107ae05843b586e31316539c1bd814d07c90586371898b0eda442447b87170cca41ec04440718026539c042809105f2054403881610ada13d20b0c01305f2024447c94e7010a0df40a8807122521cecac1837b0d82058409f802901ca14041f2821f0cd618b210fc61509a60f6483d847e82c31b0402d862d0cd60f9208fc70902c10216048811f010a016409f899b024617dc957416d901e10ea042c081010a05b408f809111f2004c17c8593070e44a439d910307ca190c2778c85241a10ea042c0810026539c17582e305f2024408f816d010a0df487081190d4a1b1415e8cb707ca360c1c382df09de2fec87c84b51c0a47049068dae810b23e41f39129010905b6009816d04270cb40ff41b18bfe084c39d416d8026539c08f8091003e0be48ac816d010223e45cb912917f64f4c15e8927196e3bc46c1416d8426021208fc09100260be408f8059062204fc66681230779047e009811f012205b404082f91b86438436284f482db047c35f816c823f024400994e7003e087c00e8123023e546c12182ef0361090e0098091043e048ca8d81212a82539c17585f90ce6002210fc0912a82004ca7382eb003e087c339822da2b2002210fc013012204fc02d94e7003e23e40ec829501020df41c3819b036106f60de897c83b355dc32880bc837300ac01686088123004c1ba8090832b4a044734091812202020b3c029005a147a048c38701220654242824281b71b140b386268123024406d8080831b1b8c4c586550cb61994454414d8372078206dc195070e090a048c081002653ac171818d032a0534109873505f20e1c1be837b065613746fa8bfb01b60bac65880a726a632dc1f28d8305be19841ee851f005203942ec81d926960ccc10f809114a5087e1f28661120a10f43b5925911b1))))) (q (q (q (ReplayFast.packedGroup 6 0x260c55f84d9218503e6004824d002a004c17c93f700961654646837d0c321cec292807106222e6c03ac11903a501c606d8d4500e9012e009837500120054009807100960dec3ec90a10d7609bc36e859106fa1dc40a3929704ad012e00a90c9002a012c09e8013001201c433980d905f232f407c80ed801224ac957851501d903e60098015001201c402582f9197a0c4409e813b0ce603641b7892b1a7e094493092af01da00ac19d82a90d3a0df41bd945b23ba14d420b80fd0872543498e404b802a432402540ed8012004c17c81c5241d012e00a801300120364a7580710ce60be4495819301da16444a3831f03de06444d7804b28d60e5c0db841713320874086843c81db004c00a800900e20dac0c980d929d6090417c80db0ed615fc15e80f90bda06fc626885f16b623440768bf081f31cec36b895281b70c7c1638055197501c606c82f927ee09342fc957706de01c40a5873b006204ec096915906fa4e9c2cb89a681b30be42ca8c8d1f4a1af40c980d9027a0c44128926100561674a2840d986fa16546a2831f28b616bc20386ef0f4d00260098375001102ee34d873b07663742004c0150026539c00480f901b21f6409180db017606640289471137231340b08ce080a3313402840bb80260be40048123002a03e48c98317027a0c4c4ca8081132202ea06dc0150fb2004c17c8317027a04ec06d89951099048e07c801301b200543ec800929ce04c40a08123033316443fa8080824732a49ea8cc70245050600a801305f20c5c07c9193001204f409d831329ce1cec0a085910a364eac4c880348283004c00a80d90fb203e40988ca90012539c5fd93d5030504c607c801301b200543ec800905f20c5c09e813b29ce1b0434090730afe2fec06d884d088e060a06dc6c104c6501431540d981f2002400a801305f20c5ca7382eb01b219cc06d81310e6a08ec2c880810b7e2bb4856413181b6004c00482f90261031e0a080c681b703e406c801329ce00245fd8c77057a036c626801119c222846758ce50c9e0a8464440db97f6060c4c28ad92aca31fc16f87f681b3004ca738009002a0be418b831301b216449d585ab0a2a020206cc01329ce002407c801505f20c5c09e813b17f60364426899527564bf42bf818281b303e45fd801329ce002417c873b01b6143c65893d5030631346758cb116b60b7406c8cab19b230fc2e7887a8307331c09240f9802a03e43ec90a10b2215b207cc01500260be400480f9062e04ec09e94e70b224eac0db8131a8d6020207cc01301f20af4a73800902623134176801110be3384453887719ca3b4c5ad413180260024a738cc715b255944c287410f0503e600982f90012539c17583170bf202f474980db194a10ac9ea8131189a217c6f98ceb16b60b740bd80f88263004c00494e70bf2036c9ea8cc717ca04c2004c01500260be4a738595033200248508183014a51bc0dc80790e76374c0b34183802a004c004837b06fa20c438681f080130664009837d002a323417c8317027a0c4ca7382eb0ce601e40c191930d8e0dec1968811001216bc4e688631f7e114a004c015191a066400982f9062e0df4a7382eb0ce601e40c186c702760dec40891932302457407285b91296070400441838b2a323417c8317027a04ec18981b7034216740c141a1880e052c875899083070be418b813b027a06dc39d859525561d7c8ac86d703061a8a0ccc015191a165436086bd1736004c00a8c8d0d7a464ca7386c105d6165417c8317027a0c4c1bd832d275a27340d08997033106860b3873b0c2602120ccc013002a323436086bd05f20c5c09d837b027a464c189832d275a273493b87bb0b650606332945c82c332a415e8aef115905366bc87070965047e2ff843f0361029e9e992ae80f3027404240718d7a01c203ac84d029501c6abb8dcc802b004c1ba8013002a01c403a807919b6004c109807080f317dc4cd824f042501d6038801305f2248a038c071002a01d495a86e31f62239a03ac07500f2064ca1f807500e2005403c808728c2064c009836f0482029c114808718ee0af417181a117f64dd445688790f0a047c36495610bda183c5e68ce0823f4dd45fd80910666502467540a780f201c400a808700ea51840c9801306de0bac17c81c706fa48bc2da832b0336347c26f81610d2214fc9a981ef07f619140c580171b7a08d474b8a25035a4b9203cc071002a030c473801305f201d400a8071049e3614abb85f713360dbc06980c9042a246c97e894f27a6145491786c9090a05344bb89070e7a365a03ac01500e201d43718fb100e24ad44734075814e01c400982f900ea51ac2df81ff2422449a03ac0750bda1cd4038801500f2021c5fd80a711c2007c14a8c770026539c17182bd023e4dd447383fb24be52246ba813f00b610d4264818119c20d241994181930a4ef456c411f8026539c00a807105f2349c26f81fe80eb029c009899b00a6013400d801500e201e4ab086f10de61b24a20808717f6007c14a8c7729ce0bac17182bd00ea08649ba8ced02221324989828680eb0054379801329ce0bac03885b503fe380429f83fb00ea0022062c1992881021e2ff86eb2ac1021604c800880f301c400982f9002a4f4c28c80c30bee029c09f896d003618ac3b5859d11cd005600a9185002a029c00f9448802b) (q (ReplayFast.packedGroup 6 0x4c17c836f002a00ac2cb802322f601d4a3585bf065e449a021c9870d4e1f42015c015005600fc01480150b22002400982f9193651ac2df813d043e449a015c01306de008c00480150086032406b946f27561dac01586e3030223ca015c0430052006c011802b0012012c12880710c1a239a038c043129a008c009836f132a111c9ea86c90121012e02180c901ae008c284801305f20054014836f27561dac00d911f001200b403881ef009501c69e985f70c564b643ee40438012005400982f90052071c028804313161b8c03882a702a609940624071801200a402880430dc6262cab3801305f2071c00a836f22f6506406d832f065a1dac0628fb109a21cd489f853c80a3004c1b78009002a0be400e813b0a32029ca0c40438046004c1b7800905f200a40e3801527aa010c153815304ca01441b582bd198e021cab08bfb0d92223c44d8091018e1bf4675405184ca0be40e38651018611eca0281d92325010e011801306de002417c8029038e00549ea917b283209044a1836b057a0ca4a2d846303522fec021832d2ac217b442e8055039207d46638c5511a230da021c0090052004c1b780152832250c17c81c728b65604379804300aa07240f28843009e008c004804b893a239a021c0090052004c17c917b0046216c700876f294a239a014c0810047004c1ba802300120cac009837b06fa005401480430326012c04d91811022318a025c59504ba4574128802b01c9010e0098015191a002401180290d7e464c1b794e30fb20cac1bd837d0b2a0be41898317027604f4025945b0086457407280850cf613bc69d404b814a21740d04043802600541be82f9062e046409d8c8d0012008c01486bf23260dbca71832b06f6516c8ae91d701ca026406e88ee805332342ca802901b224ac0c986c713164ad42d7851f28b60974957402986de0cac646859505f20c4c18b813d197a00a4363898b0dc64ad4196818d0c060a9c3008099019251bc41c91d703c2177c044402986f617fc375811f0e7648bc203875f051d008e0048015191a165400982f927ee17dc26e84850a4a00a412686230c3e01c401188d30192447c97d823c80474f4c195837b004500a600a8c8d0d7a004c8c9848505f24fdc00485f70a4a4f4c189831708f600a43308c7d27c602941d4832d018500a600a801305f2323400485f7090a4fdc29293d309ba0cac1bd8595047a008e1c3945b02ce1eec4d681f08013004c1ba807d001201441888015027a04ec02180290b2e004c17c836f24c24abca28837d0a2a4604011879d2a1a0732011c0130086002400a8051027a4abc18882f902764984a28833b0a6a0dec1be807d00521f641b785972756012c3398241004605b4a0d407d801201441888015027a04ec02180290b2e1f64025801305f22e6c1c1405180a2004ca7580150052010c2cb804b00120be4495819300de020428a807586fa048a028c013005200541be85971a8a0dec4374043805249dc00a40298052005400982f900ea0024021837b25b60c441b7813b28a204f4025807d04824abc28a93d51bc2313407c805080eb004c004804306f64b6c014831106de005409e813b009601f403a80c928de447c0549411125102a64ca866b283500a600480290326005407685910afe00a400994eb0012012c021807d06f6090417c892b00de07bc28f837d2ace04c409280a901fa3172054c677124202a2092c79d2a1a0c12054c677057a10d429887710d9206fc0998c4d015103e615e8bfb02c202a605489b681db00a400994eb002a0024025804300fa0be43b6831f01b624ac0c881af00de07bc4d7856f0a2a1dc451f8703087100a6009800900860dec076802906fa03e4a0681552ace185c30d80e5024a062c934849e824b250407ec921087903e600a80130012012c021807d010103b600a80430d021644004801329d6012c03e80ed01a604c2076c0130012010c00a824d05f24fdc184894307c901f61bd92db05f216541be86811256064c037807d027a0c44128848700560e5203ec5951a8a0c7c06d856f1061010e03e801501fa004c17c8cbd027a03e4339804b001209041b780ed1bc24f540214123a3024e9a07ec01329d603e4025807d0012090407e857f037e010e626804281fb01f402592e081f301f402587b5002901f602580090482004c00a82f927ee0dbc07c80fd02760c4403a80c901aa035c88f92db0dea142419d94510ee214cc29b873b0c2e10eca0d802280eb0c4412682f912860804a28807d00e903f6009800906de03e40258cb105d6005412081230ed615fc2c88bfb028e00a4096940d025e055430b817703760dec893876f0b8a050408480fd189a031c0bd90f9288a0d4207eccb101fa04920a0c18305d6031c0b18a7b141e2a040068a7e825b004c00a80f9024616443b58147033200c4025800906de0be49fb837b028204b430b81bd07c904b6004801305f200549fb873b0c4a04b433c81c90f3a02d49ed80d110ad066600a801300120dbc17c93f70096188430d84d30e765034096837b028207243ce80b527b6258a0a3c01300960df400a800906de093417c93f7026221344a188511a56189433c837b02820c143ce93db08690506a018bca82630264064821d0609048e00a80130012093417c93f7063e01c4096873b0c321db207ecc75178e) (ReplayFast.packedGroup 6 0x23e4107916712f6052c1c3837706f20cac6d2826701ca0ffc044810d021e132427b8e07279e1efc03b8759010e27141b2816113b901de03b81518a962d320a5c00b068a01b4090c65f002d010e1f1865f054623e4107916712f6002c00b81210b264aac3b68c7705d60b8c14a804309923b0c246838717f603740808e0502c24f3a021c4b3008644bc24a4121854623e44bd800b06560224a8a825b0a0d01b6036800b021326d4abf40e18a3e01ba036c14b0212002c1a281950fb2008c1e7830b03160614036812102a203843839073033d0656084830b00464a0c1f181090616062c005814b0046005c0a88194832f1ddc3a84109830a052c01181090fb202141e7819703323e840a68d790eee16440cfc77103ba507a0cbc0230296042400583450fb20f3c042818501c3165464687d90016054417f82fb061a1d443bb80e109650546036870b024104260c2819720c205440468109020a022c3ce9491230e0074066819b025e3bd44e2415182a20f8a0cccd5f096505460c2800b068a052c011800b033205441e78751032a1c2c2594195833212cc0a68194833346c42028fa11365065e1f1814b030a008c6dd88f9080625ec1868d7900da05343858195a2121dc20c8c6950c110636046815f29a9051e1ef80df028d02164bd879d011a02148308317019a04142c893fc830b008c00b416d9cd2118a0aac73f16a5052e01186750293002c3a88344828f042c17841218a3a01b207cd4031cf103b602d830d24ee134a070d1b1080a100c07685e301c2008465d93a680ff033c81b406d840a12ca021d1c1096a5502011c00b068a1ef416987510cd20484011830d062202f40369277002218ac39d876b07c6143c00582eb027a25ec6af838707da4eec3af859b0b72010c264816720ea141c03f80cf05221bd417593cf0f7e29f407c82db0201010e1f6859b070e002c175897b1abe07c425985eb06ee010c10b8111a3260372036c3e30242008c18880bd061a002c1a287510cd20e1c03688f922521cec309910902a904064eb886113d103e62a58077167e2d7c5b18b5d0fb62d8203bc1b300ee05a4a94882f2a5501fe4bd804301f206cc03f40f982e605a4a94952b05563592036c00b068a357c011897b024212cc2428311017a0e1c3a88669028e0c343de801f05d608948c99541259e166c06e80428047048400583450ea2008c036861f191a0f8a036d2770ea219a405e80110c561dac03683e2810b1e7448a808c80db0c5c17f90610016357c1c3817b28b60fb416380e30396166c3ce87b303ea12cc3eb807f279e1efc0368c6c80ff2cd40b6406da6422084411882510b2220c3c28aeb0c72317c63c85a318e5010e5198a31145628b451a8085144d008e090800b068a1ef4021830b07c6010c127824d0ea2185c39d861f0eda052c0c586691abe002c870935300fe0de408090db0dae008c364806d02221324885816301f221849e7411990c22702088c2eb096604440a481f514220c8c51a407f8086093c126818b0ea219a41698d5f001601fc0a392cf0bb612cc08c407fa2b201fa021c7510cd2002c05e906100860f8a0c1c08d016f033c066837e80870b8c17582d31abe0e1c0bd8df517f6033c0c3808d02c6381405b84c913ba010c9e78a2902c335dc52882e11a2e41e205bc08d096612d44ec89c3016e0da2090c00b068a1d4430a8161061a016c652812124ee04fa0b0c00b068a1ef40b04181822640820b1d3cf1d8e3bd40fb880482c31d4433483a302c60f8c646862120c20e1c6fa82d31abe002c0b0818702f612149eb828f074d05ee0a3837e82c3524425a891902c105e64eb832313d105b659c83231639058e3a8862120c2524433483a305a6357c00583e3070e32346fa848902ce05860b1816106d227120b3c4c50bc20fb20b1c00b05d6058c9e78ec71ace0b7c56d416193b2277c4f283e113750556a538130823304649a993bb029227c44ec8a31144e28b44e18a6d146505266c68c5a8163274c4eb89d5137602c44f1414781c216ec09840b58b2a4aac05a414185b60b7c5ba413393d20b7c4eb41319eb21dc2097ca251ade102c096c1ab1f4e06ac7398eee824b28942068d6e824733d421a41198c6233040a540f9939e103c51a40eda362542c20183af0ae9034e49080d281b7354c9ee40d98dd61edc911948508820ff4a7a40d78d664bbca0440d38d76051438940a984ca02a2063cb510b022d3a062d18528a1030e2a88a148007000c3cc82ab1e2902be3ae8759141502a639a87390a45029e2cb80af2149029661985811869024635b834880471cd401140878f462712042c5110fb502062f7817880fb0be45b54075a2f20022038c59510e101460698a8a809706140cf401985f605240cb801904a500ae8c68aca805331245ac40238dae1a6a00ac82b0226375a009c51927e21cea008c7370bf617f45a0400980260dd40118013002a00ac2cb800906de4eaa004c023002a00ac3ec801306de165c00482f90052071c028804b027a0a9c0a98c9b10b60994038824112860c44ab0808706761b2437886f317f631dc1be945b23ba14d447890f5015a19ec98e880f241a10d41dc8075189a004489a8ce080eb31dc5fd8bcd0122261456c8c83122231fa038c0130012099400a802b0fb2008c7df886b032a5582025c02900a2))) (q (ReplayFast.packedGroup 6 0x2cec0a240e38b2a42848a8401d9a7e054400e8595032d007602c93f9059a0074117815b051e518407186bb21ea14120add3f902ea1f64a2f857d1a72507c23c806d02ae14fa0a8cd3f00b20154067810d252a04be1ac81c88257191494c41218cd2005a089c35723d904463af913082130424088812104e2044c2938da08243375c2938d9e822320ac13b82751e91041e0b8849702d63b2a02fcec700be05940b78d9c80bf3b1c36a8d80803300cc337866d0cce0d0c18683112a02010ca39805f00e641ec8eb879d086210a4217920d009a033c088813b03e217340ba801904a6077436b810701de04840a58a3703ae03aa090c9f514b209ec52b4111809a48343ce88f9003e233c4cd835b0bda182434c81270241041e08889e3020e0402090c121138a27745258a370f2a2852090c0ef021f00a404540ef8116037e16e82db1879022e0458f691eda395c0778f66811705a4045405f861a010ca399501062200cc337866d0cce0d0c169837706f2048c02f82eb021e173465e8121086a132406f81010296042452d8861142d043e091805f021e277410c81b30c6a046408482e11429043e091805f0432037a02fc5d903e210d465e859300bd037e419811080bf007c47c8cbd12da4aac30440438686037c021950106220c34019834300be043c4ee866d021e2e94333866f05d6048c16981510b2e4aac63b814b021204ac097415185d62e940918641024206cc095810902970b7416d8a228257296c52a8a171406174caad4121a8060482087c6670cde0bac169810f022304445a641239182257a088c54716a1043e337866d0cce20cc0e181c1280628fc09092ab0221017e021950106220c34019866d0cce0d0c2ca81230256277409d8ad30b2a323409e805f088626b42f541098302149c7a6883d1b45017e64682d3027607d40e0810f086a32f408494e300be04be52c8a5708fa285a095c0330cce0c34021859502460e1c09e9501062219b41a1812f02aa04ac04c81c107da2374221859b019e02d40a4cb21169a2c345ab8b3d169e0d74929412b991a04ec095412f8066199c18680430b2a048c09d834315a63234169813d2a020c44336812f08864c741798832825f323409d81c10257043c21a8cbd0212538c06e41238842230499d811e824332f4091411f886a178c2618a3e80870d0c02180dfa3ae47e412d408b9fda39ec7f380ef1fd1010e019866711f2257c00f826b2a020c44186866f0cda0d0c021811f086a358409589dd043223e44af801f036604640458609052a266c029805e811708640d98119003e0484045812f0ee2037c071897107ce1722095c8f9003e0524304812a829304848ac80dc81171b2410c801f0dde132c090808b03660464097c28f00bd04ae14a899b00a60372090c2231a624aaa08fc21911f2257c00f826b197a25b430492ab0d7e123c24180b922b2037434f86c9011606cc02f8119956e295205cd0ef05920334178408b9e3605e2021c0330cce23e44af801f04d65404188830d0cde19b41a1838722521cec3048fa5197a10d426482231ac245641b580dd174a04044e28e051362010c02fcd6b0582149c415404394b6106450b403380160d14036940f00160d1402f830b25061d44005834500da198c02f830b0316010c03b85c10232005c04584b3017200ca08cc6630316002c00b808b096602e428187ab0b2e43d424692cf098a074205ccc8d0b2a059c70d89992411017e0a4804300ee0c5c17f906100be36641e7876d09220b1c1c383e280bf0f8c036805f0c8a1924897800b068a198c0218077062e0bfc04290610b82165400b838706562b4c16383ff0396425c07f802102ce1f9c05a8d8b0b6e02e40a88132817309c413a86830f7d017e005834500da198c0218077062e1cdc39c80850b8202e400b84b30a06017c87a8481076d02e60058345008601dc18b82ff010a41842e08595002e12cc5698167039501de00583450ea201dc1f1408b8c8a342415d408785b60b74620407780160d14036865f010e0c2c02187bd070e01dc6fa8379009501de19582bb070e197c00b818b22ce002c0c9892b07aa147c259863f255e13243b88055098a04940b1807681130b6c0bf408780160d143a883e302320bfc17e873700da002c1a2865f008641848b380870f3a023404591872922057c0c680cf019a034408280210ed615fc2c68267033642ec6c486c9002e2fec09793cf1dea2e9450289ce810f010c005906101120cc404340898232010c17f815b0e72002c1a2806d0cbe41848b3957f070e04aca8d811f011213240b38163279e21845284089a0c2002c0448593096a079c45f408980160bac1958017079e1b1c25980890b6e1db432280210ee202e42ee816313ba0da49e782df139d047e220912f0f6d04660218316810f0ae43b840778232273a021c00b068a1d44005834500da459c021897b061a197c151812100ee192425980870a061eac2e68260810f25ec15184b3059a04ec0058c8d0296459c08f86c680ef048432f83e3054604ec4bd800b191a165403b80870297139c27b848d0fc6043e569931d0412131496741098b2a4aac04e919307da07cc1bb886e810f25ec151859500ee23ac64691670f6e1b1a03bcd710965010e005810900160d143a883e300160d14036830d06225404021865f0546) (q (ReplayFast.packedGroup 6 0x1da04ec6a7015101d650d89f704b2299416d824702ad002e004800b020231b2005c0090016027403a89f0813b1bdc1758a1101a628cc04e857f1ec2005a04ec09d06361acc4ee82e102ba28c412c82d31a7a4df2069c17f13e205e44ee812118da0024069889d110618e40bb801682ff05fc0bcc179002d05fe4ee812118da034c452882700120d049e28a1082f3048463680090d9605dea078a3082df15440484163896e47da093d59b024d01061c3945a807700ec020411383d6044a08dc517023505863b98778826713e400b40bb8bf21b7405d40db8d66036a023c14b0265010602080471ae505461b48109138d05162f782590c76149c18e414382821d443b892cf0bca1c1c46241418bbe1b6209ad3170011038e071877081fb1d4400440f58d5e106c20e8476818f45940044091812230d41b78091186a031c1af8134818f031c66b86b3012230d400680fd01ea229c3ae813586da2f9a07ac091186a1cf407a40fd812230d45d588b7028603d66e78cd8818f00240488c35018b459400540918012031466b875116a20b6c0488bab0cd2198c6688cd328ae091c48b9378818b03145a8875b198a1cac0488bab06c6031cab98cb9103e208c406916f1491031e3ac8cd50d921bac1f78cd2818b0b7c35986f701220d8c1c0800d05d6031487c8bab0e7e334432f945705a634f2062c00d0dee0e0417582df1aaa3bc2048c0c506c600343ae809119ae1acc16f88450122335c16f86b30eba0e04006833f05d6352493640918eba00245a88363001a444c3a98cd119a617bc04840c586ea2f9a054c6cb05c212fa052c1b505a502866d98fab04ea3eba04bc097094211bc88740898f16467409b4059896e109489f4045927e1db2008c011078500fe52481fb13890036006804502c200fc07e80a500b230f2006c0a101120a14022800d1a820b6c5ac803f0d8602840068089050a350416d80fd20e6031a044c045011200fc07e8c7f00b2339a050c04501fa02240ba803f19022fbc02cc6c320e5011607e808902ea058401f8767008a2f240a882df161a49dc4498be8808b0584044803f01fa011402c92771642346461b4045801a022417b803f01fa1d8c3b382df1a820e14142828305022084411882510ea1ffc40987ed101a1e1493b834f16ae3374123891f120609f4430860f0ba2011407a84a70e4617cc2708320811300fc86480fc801b00fc07e807526ee17345c080a9018a2ecc16f8afd01422eb4123899f001a2ec41a68088814303f493b803e801b02a403a80c517660b7c07e803f26ee17345c087630ece4a342f7800d10ea06245d8889b01421afc22d81350e01031607e87d9007d02a603a8161171d022603a8bae80b3058461d403f801205840a28c6905b64f5407e8767007e090412388d7075a2e741c288211026058c35e9072807f05840a28c6905b603f401f8175127a05042d387fd23be058c8bc8b9c807f05840a28c6905b64f5407e857f0ec61d9c01f93ab00b22e741c28089104209fc3ff8813056a02848338141069e05dc0e680b7025d016619f82f903fe45ec02c80a904a61454062416382c2051407e8175127a25ac0a041619b9e00220adc2dd048e0c1a0abc9171da5054607e817517d902a619f82f9109e089c64d80a8829f0d2c72c85bf026105166128c34828322445f3412f83ca087207ed34f0afe03f493f8ad681fb2cb49a7824701fa308c16e87671e661afc6458337266a2a84738836d2af503f69a7857f1ab501b6036863480ef178c2ca85e922f21d443aa807701fa04ae29c853f0a3249ea090c009020304843a840fd825623d43aa80310a2e14ec0f188c702ad000e6be80031be1036606c84150822372a06ccffb083a371a069c6b3281102c619f8032814f1d54004409da81e005a046c141189e0b74593408583160212036cac103f23494625406b93f22874503896b14e101564e78a0d1cde288a028c0090ea241840048319062e0bfc8f7805100aa1cdc39c83430cce198c32f8033002e01f419487290a76480447a864928b6171c05c80b70fca0874046850b01b2489c02f8a4900d63644a4784d50b6e052c080406b8c962fec4df806b0366175c2588abb0c6a174c6bd80db0be209dc468406b937e27844ea80b102fa26ea02ac3432afe2052028c2ff0e7200240288d210065014633383f50561008e0ba8292803b08bc00e80230d8613c40538d3f07d619ac2fc82c480470074011866f0011008e0288d3f009e017400e94f900a234fc02c805500da08bc00e8023051601ac04e80d3233e0722069c207041a034a035c05100d634fc027805d003a500c3f384ff087901ae036828b00a234fc02c8055009e017400e809d0392063c07e40518d82323400e866b013a008c29583c500d64f6c27f84ed025e0a2c49087e700a104be035801d013a08bc33580230a561fa4a15803f21fd01ae011801d0cd61b0404e822f0a560f148cf87130dbe1c6c03587e102a60722071c531227d008e0ba9460803b002404e801d0d8219a403687d91f9e17e4295814f200a0c0449883d103d20beca0380230ead01b6117828f252e518437086bb0e29007669f805500b20074071806d019e3c6494a8389021604ba036c05927f20b340058021045e027411b806d051e518437082e880db4fe40ba945f0d7615f403687171e8a) (ReplayFast.packedGroup 6 0x2146918a3d08ee161c120955920c22802042c0090ea2002c3338755068643d42e686bf126600343ba8a7680fb01dc4ee83b900121d541a191790b6201f44f782e106c639c203ec077077216c4439887f10121d1c0a289dc80ef2774004875122f2002c33393a10eaa0d0c00889fb144629cc1468a7880db00248bc801329fa1d4400584212b36199c16993a10eaa0d0c008821900be2774036808500ee296c4fd807d14f102165378a5713f201f612c8f390a4e3f7203bc077048200243a8959b22f2004ca7e87550686086402f89dd00160ee433386af0c2221f43f78a4d13e61fe450a406d80121d5403b82410ea2566c8bc801329fa0d0c10c805f00160ee49d0801100da2aec08c86af0c2221cc43a880910fe226c35789dd00121d4400586670eaa0d0c8bc8a490bae1c041708a1f13de1d240a2407780121d44acd9179002653f43aa83430432017c4ee800b0842199c16980770366042408c4077801245e43aa834320c201ae00880b88027002c0048751084201f40098316803b08645ac806d0365004e004800b27421d44210807d1c2a004c00e80090eaa38541bc89b500d653b40ce823101e101ae0c991ee803b002400593a10326007201fc2e10efd00b653789c912ea27e200ec0090eaa1d44005842100fa4e84101800d04820d0c70a8013043245e4acd83b90cce00448f7805f223227745d289b1005a1db424189bf048208ac0a58953003a01d2016c9bf0d4a1afc03a814b003b015489b88af23be01aa009c317040643d42cb85cd0922064c163400b801245e43aa8751002200cc00980930cea007403b8011002600243a880930cea49dc281802d001645e43aa8033003a0d0c1f98085017a12cc305803f02621cdc186811312c1024e00491790eaa00cc009808506861d44008865f0652005c049805106164a0c03c84b30a0603e4643850a812700243a8865f002e45e43aa803306520d0c00983f3010a004418692110276034c03c84b30a7e140c07c850b21ea17340568093263901e60e383290c8a038a016c00922f21d54019801306861d44008867524ee140c00e802d03ca08740678045017a01de1d280ed00c301f418b404580121d541a1917902ea0dfa016c00922f21d5401980110ea219d400e82d3010a008c18680ed008a00fc2598b2e804700243aa805f062e0bfc8f7401d80121d543a883110616185c2e084bc802700248bc875500660d0c3a88011043200b400e82d30cea008c02280610616062c30b803f0025018600487550686004410c801d004600b48bc82d3008a0bac0489061030606cc0b781f915890116004875506860044188921112f60bac419401380be004c8f740238046002c00880090ea2007433a917905a600b43aa834304320114acd83a50c4203643cb81b2808b0044004801d22f20b4c01687550686086401980450c1600fc200830b0042461c17581b2808b002c175814b1fce10347f4403f8c16570a011c0090eaa0d0c01f401d805a00243aa8343043245e401987510022197c194801700462924022805112f6034c107803f14a2136c00e87970a1601840d9404584320c2c0c59283007e294412084db003a1e5c06182e1149603d46e0401d803a372a011c0090ea2197c011402d93ba05bc597401d88363fda008c009014e03f419f866f0066007400889dd026a008a00ec66f0b6a48bc38380768023002407e80c5002200743378135002e05bc01f401d8012029c0628011043200b403c833f01fa198c169801d008a06ca03cc009014e0cfc07e866f0066559c09a80170cc6004400e80c51a5e25ec8c3949120c20084638816108020492016c00901fa19bc09a801702de00b2022c135001203f43378017014e0cfc06287110286257406c82fb02ad00b600889c4804705bc00b4011803a00240628023002219a4a37807880471f6400e8009014e0cfc06280450046006c01680c901aa26d4a37911f145e01e4383866f11ea2592022c009008a1d4203fc3f328b5011635d876b0fb20024053833f018a19bc38587030066021469d89650ee205d405b8157204604bc02240238fb2007400480a7067e03146469073036a008c83088b101fa19bc00b807f02de277203fc16f140201d40618a4f14961694526402380121d443ec80a7061a002465e813d067e48440528c8d003a19bc00c8157230e005c5ca91192ace05344b2815309c61a6c03f8023047d007608080c701321f6400480a7067e00cc8fd95670a0a040c8e88479018a0fcc188801d017624ac0c984e31f6a0c1205dc0990012029c1888101018e1f6419f803323f6559c282810323a207443b580c507e60c2c05d8175016d040600480a7018e0c2c0ab818b024212cc080407580ea299a090c0a7061604840044099814e002404c830b02430eac8b2931707a902660ae812101322ba42458d5a81330574090879d23b6026406380a70616002419f803302ae12cc00b813307b10576053830b0012031492c81e5042a043409a9165002e055c2594121801204848b28009014e0cfc193830b0066055ca5c8df506f253b40ce412180124594090403f807e2852090c0a706160c44004818b02ae04842079317032647bc02f89c482af0024053833f0066559c46091670801050e38482c9145d04ae2da812a81a70c3415140a98eaa16d4917833f0286)))) (q (q (ReplayFast.packedGroup 6 0x172c008874d0006108400e867d0002005401a401d8012002c053875100320bf417d8739067e0bfc8f7920122b202c49d08041061a01440098343002205ec36380cf259a3234883802302a200d2001c0a70012002c3a880190e720bfc8f792010162102417d830d05fa004c1a1801122b200d40018d8d01d626ac0128047022a00ec751807b0112009a001c003146d006600480a706860cfc00583870b9600443a68013003214848fd85b5245e4b3436483172422007c47c9323224e14fc3d4811d0b3a19344b683db0c8a182c47a910d006e014c3b593a10dea102421286a10bd21f9c0ac81f51f16039c1b5804316b227745438049163e007405f40438086011404682db00922e340408c28809303ac0b58024808b009c02480251bfe368c6fe804503be0c8c88e404982d63cbc7b78e571e9a03a47b54045804a37ec6ff8db90abe309a021c36b008e21242ab885314a21e3c05f807b004a284a00cc0a700120cfc00c8316806b03744ee4015802a042425483a107d2021c41a88530aae00a608392fe80270024053833f00160b4c198917d245e00ca006c01100d60ddc6c9400b801a002400593a100220dac3aa834322f21d443338013012200a401a804314a21cb444d887514963b4c52640438086328c61e8c371872056c5c740439042209443a87850e5a337c7698ce2806b2d644ee84d9164207f492140299922323c59e8c9502b62e8a013cdf7207e09cc80f401380121d541a180110025007616f8b1e8027505c06f8b58800f41840048755068645e40e881c9000e0c5c2c881ed23d90036004800b27421d54006921123de0bfc8f9400d80262774004800b27421d5400e8ba500220d0c0068073006a08ac424814b004e0904027804304fa34fc39487eb019626c4447402780121d541a1801313ba00440a5800b274208ac3a8801d024e2e948bc80350852027c013879d00e6199c169906114021d7402280610051011602a8a6a805321245d2800d0432223c06b87eb0d9209f43b88247012a00b2009c00900221d541a1801d05d61d4401a800b0852004c3ce8431043200a2021c0090eaa002c3a8812727420d0c8bc830b009e447c06780cd04a234fc11981110ae60dfa014c0ef0432043a013c04d003e2e2c00c401d80121d541a18035043200744ee8f1b0092009c004875506860044014401d80121d541a1803504320074021805f00121d541a180110295010e00e82d900121d541a18035043245e43a8800b0cce0b4c00883111066052a00ec0090eaa0d0c01a821922f21d44005866705a64e84008804500960164188876d0afe4c8c00c8049003a20cc0d980431576132421284f30d5e1c0429f85c511360ddc4668a0080b300243aa8343006a0864008805f14a200d4025800900164e843aa83430432017c5d2800d00260044175822b1092016455d824725d6226c2eb870080b3017c77b8fe71b823cf469b8115026e41e43d7878f2ad5012e0048755068600d410c804b00be2922025c0090eaa0d0c01a821922f21d44005866705a60c4402488331491012600882ea808b00243aa8343006a08648bc87510016199c16993a129c6011403a805f062220ca022c6bf00121d541a194e30d4a00d410c801322f21d44005866705a64e84008804906220c2c495806f00be01140068ba51092454c02a80af20f222b42648785086a1bf409185311f95012610c81b310662aec25885d31092082a022c09b00121d541a180350432004c3a8800b0cce4e84008805f001a2e94024837906ee4184025880f1256053c022404980121d541a188490d7e1a943a88667002201546fa80af20f20fc422b84c9008b257c21a4035802600243a8800b0cce4e843aa834322f2004487a85970b9a00d49db804509321e7402f89dd0296012403a404580121d541a181e5043a033c022404980121d541a194e322f21d4433382d327421264246843500860c2c0c9807f0245010e0d985d7204a41141398dfc806b00243aa8343219217348c985972756004487a94e3002645e43a8800b0cce0b4c9d0840906220c3409d813d0086046c03f8729251200d43e68131044208fc7df81270b8e446402c804507b6125415b81c100922d6441989fb14e6020453c4049801a012402d89dd0296280403a85d706be036a02dd52b1b3603dc02d817302d2369a02dc1d502e605a46d68da11b56175c0338096809306cc4ee805b00923cf479b82991e7501260b58dcb1b8211cc6e48db101f601241ce84a109c1016e6e2816b1e81004e00491790ea2002c33382d30eaa0d0c210801306220c34908805b00da00641e994ed223204fc2cb85cd21924eac8c9823f047101b6004875500260c3400593a11979004e00491790eaa0d0c3a8800b0cce004c036959b29fa01dc02f81e52806087406780ff00fa011400881472742021445c8a2f20e6080c347830b01b9021600491790eaa0d0c3a8800b002601b4acd94fd00ee017c0f2821d019e4e8402282fb040501f600885430b3e0dfa022d0c9008901de036800922f2004ca7e800b0ea210ac210866705a64e843aa834313ba01dc03e8a6514de295c4fc8a1d04b2027453890c9147613647ad852720b101f603b89dd00da004c1dc80090eaa0d0c8bc808500fa27d41468a16810b1abc39f89dd00121d4400586670eaa0d0c5338a1f05c2) (q (ReplayFast.packedGroup 5 0xc002815f09d6017c0f28141042a0ddc03840058bd6496408f400380ba0942000c0090016029c3a8801306860cfc00880190e720c3417f82fb00a247bc020920101624e8400084310f3a566c214800d00060324067810503e20b8c00280ef140200b400f8247014500165ac89dd1892022a001c0a70012002c3a88019061a0bec19f805105fe010439c91ef240202c400084310f3a000c1a193a10e6e0e1c88f8021000e17ac2f4876b0b3653cc3238027014e0024005875100021e7400c830d05f60bfc02080070e720cfc8f792010686003405884292b3610c400880ef0009001e00480a706860cfc00581e50db208542ee81ce800b0024053833f00161d4400c82ff23de1ce490080b1000210a41a1800d0f3a0044023806905f6280488f80370042006c1868051008210c4001959b070e17a400385bb0b7253cc4df80e5003e0adc0968edf1ade003c25180eb1cae4cbc79740018012029c005875100321ce419f82ff23de480405882fb061a004c1a180010282109401189dd000a042452240058012029c6b0875080030024053834300220bac053800900161d4400c8739067e0bfc8f792010162102417d8041061a014417e80130686172c008874d0002001400a846d0b2612d48708fa522b203fc248817b1ad20adc0d2801d16b22774012825f02d64b5476b8ec91d96128401e402582e2312497f40158012029c005875100321ce417f91ef240202c41868013002a108401a8109148a0094083802902ca00e201ac009014e002c3a880190e720cfc17f91ef240202c49d080150002015c18682fb06860e1c4ee815500be03fc36c84c7016a166c0a44015814e0024005875100320bfc19f830d00a21ce48f792010162000417d8041086a257c01080150b2a4f62013c15502910076012801d004e00a409c855910aa1ec200ec035003a00fc0338f3104e2376c6ea8d9f01f600ea01fcdeb1bd236846f280fb00ca00ee0ed8096806b09dc13a80f30142045c806402580c6351c13b82751e09005600480a700161d4400c8739067e0bfc8f792010162102417d8041061a01440098343070e172c008874d0166039c07f802313ba28044df81b3003e0054012817d148d00967708d7f04ea3b9200ac015034e007200fc9c1137a273c01f89ca803b02846dc82711b690056a1a878f10a61562002d50b000a10d2000c0a70012002c3a880190e720cfc17f91ef240202c417d8041061a01441c380030002542c9b58ee30869000e053800900160d0c19f80110b2612d47d281cf030e05ea000c0090016029c3a8801905fa0bec39c82ff23de48048ac80b10812010418680130686) (ReplayFast.packedGroup 4 0x560200cc80725fd004e4e2800d014e000418583110012002c3a88387000e03440b6801700261e7407f805e802f057c086805e8027001c0648015014e000418880090ea2000c006824106860044009801900be36340fa810b159a2acc564838b0b6e1abc410801710ea199c0154019a4b249a40c58429011500560538001061600243a8833f2742185c25e8032802700541708013156500565668013935605940754003801a029c00083110012002c3a8838713ba001c001805f02be062c04185e92742003e2da811104a10036053800106160024005875106860cfca7e91ef025248bc01780310e7618fc26f86170321000e00589dd000e043407f8001014e496406880c906160c4412080090ea20cfc1c38011000616d4917864d02561b4489386c907b603043228d8d097a2d0c57d8b45011e1d2431b400380162774003810d0002029c92c80090ea20c2c1c380b12742199c09184350222000a003c0a700020c2c188800900161d4419f8387000e1dac2ca800d016253f408893a10cce000c09192d100be10d40f28948801b002c0038593014e000418880090ea20cfc00885b50fe217a40af816300be14e409491ee800f029c004800b067e001c3f892f2800f0004004800b014e1d443b6861f06160c441a1833f070e02c4a7e81110cce))) (q (ReplayFast.packedGroup 3 0x4c001800104820d0c19f8387149a00548c68a1d14be27e456f83650eb643143f58ba5111d00560018001048200240538343067e21f43f7827904b227bc1b28e70801f0034004800b014e1d441a1833f002200cc0548675136a0052006c00d014e0004185800900161d4419f917d006601e405540078012002c1c380a70002001c06880c9002a1d44188800d002e004433a801b00324964041800f0bd1006600680a700020c4400c8007001a029c00083110012002c3a8805f01fe00440648015070e0c2c068816d002e000c1a182031b1a0b6c16e8c2c803749a43f0805e8027029c000830b00121d4400986210756) (q (ReplayFast.packedGroup 2 0x382001c009014e002c00793a1001a0004185831106860cfc1c3800323f616542e08203022200148ba81671c35000e00480a70016003c9d0800d000600041208343070e004400980070c8200545268017142a463443b873f06ca0b845304017943a0b84539401580220034003800b0012029c00793a10c82) (ReplayFast.packedGroup 0 0x4800b070e029c000830b001a003c9d0800321723e940c9892b0b6a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38052 : (runProg 6 (evenMask 217) (s38052,get4 s38052 0) p38052).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3902 := (m.poolC true [19] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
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
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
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
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 23] [57] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6629 := (m.poolC false [34, 36] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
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
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h22 h28 h42 h44 h52 h64 h76 h84 h90 h94 h95 h106 h108 h123 h127 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u31 := (R u95 Z1553 95)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3534,Z7476,(R u1 Z3 1)⟩,⟨Z780,(R (R (R Z4816 u42 42) u76 76) u106 106),Z780,Z780⟩,⟨Z1814,Z5566,Z1814,Z1814⟩,⟨(R u121 Z2547 121),(R Z6837 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z166,Z3786,(R Z7691 u28 28),Z166⟩,⟨(R u22 Z1025 22),(R Z4901 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1953,Z5699,Z1953,Z1953⟩,⟨Z2731,Z6939,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z363 71),(R Z4044 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1274 121),(R Z5097 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2076,Z5841,Z2076,Z2076⟩,⟨(R (R Z2904 u52 52) u64 64),Z7077,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z618,(R (R Z4554 u42 42) u106 106),Z618,Z618⟩,⟨Z1606,(R (R Z5421 u42 42) u106 106),Z1606,Z1606⟩,⟨(R u62 Z2351 62),Z6733,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3328,Z7267,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3615,Z7515,(R u65 Z23 65)⟩,⟨Z811,(R Z4834 u76 76),Z811,Z811⟩,⟨Z1847,Z5595,Z1847,Z1847⟩,⟨Z2602,(R Z6867 u52 52),Z2602,Z2602⟩⟩,⟨⟨Z247,Z3830,(R Z7748 u28 28),Z247⟩,⟨(R u22 Z1081 22),(R (R Z4969 u42 42) u106 106),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u7 Z1981 7),Z5730,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2770 u125 125),Z6986,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4142 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R (R Z5117 u42 42) u84 84) u106 106),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2189,Z6043,Z2189,Z2189⟩,⟨(R u57 Z2938 57),Z7146,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z650,Z4636,Z650,Z650⟩,⟨(R u1 Z1672 1),Z5452,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2412,Z6751,Z2412,Z2412⟩,⟨Z3385,Z7299,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3671,Z7581,(R u1 Z40 1)⟩,⟨Z864,(R Z4856 u76 76),Z864,Z864⟩,⟨Z1874,Z5622,Z1874,Z1874⟩,⟨Z2642,(R Z6891 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u7 Z314 7),Z3868,(R Z7835 u52 52),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),Z4988,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),(R (R Z5758 u42 42) u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2809 126),(R Z7025 u52 52),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z493,Z4356,Z493,Z493⟩,⟨Z1427,(R Z5141 u84 84),Z1427,Z1427⟩,⟨(R Z2241 u123 123),Z6427,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u57 Z3020 57),Z7194,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z689,(R Z4738 u76 76),Z689,Z689⟩,⟨(R Z1734 u42 42),Z5504,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2440,Z6782,Z2440,Z2440⟩,⟨Z3441,(R Z7343 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z88,Z3741,(R Z7621 u52 52),Z88⟩,⟨Z942,(R Z4880 u76 76),Z942,Z942⟩,⟨Z1914,(R (R Z5663 u42 42) u106 106),Z1914,Z1914⟩,⟨Z2695,(R Z6915 u52 52),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z331 71),(R Z3990 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1200,Z5033,Z1200,Z1200⟩,⟨Z2054,(R (R Z5777 u42 42) u106 106),Z2054,Z2054⟩,⟨Z2855,Z7055,Z2855,Z2855⟩⟩,⟨⟨Z547,Z4464,Z547,Z547⟩,⟨(R u62 Z1510 62),(R Z5161 u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2313,Z6653,Z2313,Z2313⟩,⟨(R u62 Z3183 62),Z7232,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4760 u76 76) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1773,Z5540,Z1773,Z1773⟩,⟨Z2495,Z6806,Z2495,Z2495⟩,⟨Z3501,(R Z7421 u52 52),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3572,(R Z7488 u52 52),(R u1 Z7 1)⟩,⟨Z788,(R Z4821 u76 76),Z788,Z788⟩,⟨Z1818,Z5575,Z1818,Z1818⟩,⟨Z2556,(R Z6842 u28 28),Z2556,Z2556⟩⟩,⟨⟨(R Z190 u84 84),Z3803,Z7706,(R Z190 u84 84)⟩,⟨Z1062,(R Z4909 u84 84),Z1062,Z1062⟩,⟨Z1963,(R (R Z5708 u42 42) u106 106),Z1963,Z1963⟩,⟨Z2741,Z6947,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z367 71),Z4076,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1280 121),(R Z5103 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2080,Z5857,Z2080,Z2080⟩,⟨Z2911,Z7084,Z2911,Z2911⟩⟩,⟨⟨Z624,(R (R Z4562 u42 42) u106 106),Z624,Z624⟩,⟨(R (R Z1630 u31 31) u64 64),Z5429,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R u62 Z2364 62),Z6737,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3351,Z7275,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,(R Z7525 u28 28),(R u65 Z28 65)⟩,⟨(R u1 Z825 1),(R (R (R Z4839 u42 42) u76 76) u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1854,Z5603,Z1854,Z1854⟩,⟨(R Z2610 u122 122),Z6875,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u22 Z267 22),Z3835,(R Z7754 u28 28),(R u22 Z267 22)⟩,⟨(R u22 Z1087 22),Z4974,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R u7 Z1990 7),Z5739,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2777 62),(R Z6995 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4152 u42 42) u84 84) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1369,(R Z5124 u84 84),Z1369,Z1369⟩,⟨Z2200,Z6191,Z2200,Z2200⟩,⟨(R u57 Z2942 57),(R Z7161 u52 52),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z654,Z4660,Z654,Z654⟩,⟨(R u65 Z1694 65),(R (R Z5465 u42 42) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2427 u63 63),Z6757,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3412,(R Z7305 u52 52),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3690,Z7587,(R u1 Z45 1)⟩,⟨(R u22 Z883 22),(R (R (R Z4861 u42 42) u76 76) u106 106),(R u22 Z883 22),(R u22 Z883 22)⟩,⟨Z1893,Z5634,Z1893,Z1893⟩,⟨Z2649,Z6896,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z318 71),Z3876,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5006,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2030,(R (R Z5763 u42 42) u106 106),Z2030,Z2030⟩,⟨Z2825,Z7039,Z2825,Z2825⟩⟩,⟨⟨Z512,Z4376,Z512,Z512⟩,⟨Z1455,(R Z5145 u84 84),Z1455,Z1455⟩,⟨(R u44 Z2250 44),(R Z6493 u28 28),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u57 Z3033 57),Z7202,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4745 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1750,(R (R Z5511 u42 42) u106 106),Z1750,Z1750⟩,⟨Z2449,Z6787,Z2449,Z2449⟩,⟨Z3449,(R Z7381 u52 52),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3756,(R Z7641 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z966 u84 84),(R Z4885 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1922,(R (R Z5667 u42 42) u106 106),Z1922,Z1922⟩,⟨Z2703,Z6921,Z2703,Z2703⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4009 u42 42) u76 76) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1229 u84 84) u86 86),Z5038,(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z2059,(R (R Z5784 u42 42) u106 106),Z2059,Z2059⟩,⟨(R u127 Z2860 127),Z7060,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u44 Z553 44),(R (R Z4476 u42 42) u106 106),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u95 Z1581 95),(R Z5167 u84 84),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨Z2320,Z6716,Z2320,Z2320⟩,⟨(R (R u62 Z3194 62) u64 64),Z7241,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4765 u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1787,(R (R Z5545 u42 42) u106 106),Z1787,Z1787⟩,⟨(R (R Z2505 u108 108) u128 128),Z6812,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3508,Z7437,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,Z7495,(R u1 Z15 1)⟩,⟨Z800,(R Z4826 u76 76),Z800,Z800⟩,⟨(R u44 Z1823 44),Z5582,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2586 u52 52),Z6857,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3821,Z7715,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1072 u86 86),(R Z4914 u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1969,(R (R Z5712 u42 42) u106 106),Z1969,Z1969⟩,⟨Z2751,Z6960,Z2751,Z2751⟩⟩,⟨⟨Z386,Z4092,Z386,Z386⟩,⟨(R u90 Z1328 90),(R Z5107 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u57 Z2095 57),Z5866,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2923,Z7101,Z2923,Z2923⟩⟩,⟨⟨Z629,(R (R Z4580 u42 42) u106 106),Z629,Z629⟩,⟨(R u95 Z1638 95),Z5438,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u126 Z2384 126),Z6742,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3357,(R Z7281 u52 52),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,Z7547,(R u65 Z32 65)⟩,⟨(R u65 Z845 65),(R Z4844 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1863,(R (R Z5608 u42 42) u106 106),Z1863,Z1863⟩,⟨Z2629,(R Z6883 u52 52),Z2629,Z2629⟩⟩,⟨⟨(R Z294 u86 86),Z3854,Z7800,(R Z294 u86 86)⟩,⟨(R u22 Z1100 22),Z4979,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u7 Z1996 7),Z5747,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2786 62),Z7010,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z440,(R Z4168 u84 84),Z440,Z440⟩,⟨Z1375,(R Z5129 u84 84),Z1375,Z1375⟩,⟨Z2226,Z6269,Z2226,Z2226⟩,⟨(R u57 Z2947 57),Z7181,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z675,Z4682,Z675,Z675⟩,⟨(R u65 Z1701 65),(R (R Z5469 u42 42) u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2431,Z6764,Z2431,Z2431⟩,⟨Z3420,Z7314,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3699,Z7605,(R u65 Z65 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R (R Z4865 u42 42) u76 76) u106 106),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1898,Z5641,Z1898,Z1898⟩,⟨Z2658,Z6901,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z322 71),Z3881,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R (R Z5012 u42 42) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2035,(R (R Z5768 u42 42) u106 106),Z2035,Z2035⟩,⟨(R Z2847 u63 63),(R Z7043 u28 28),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z518,Z4412,Z518,Z518⟩,⟨(R Z1471 u31 31),(R (R (R Z5150 u42 42) u84 84) u106 106),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u44 Z2260 44),Z6513,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),Z7209,(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R Z704 u94 94),(R Z4749 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1760 u106 106),Z5516,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2463,Z6794,Z2463,Z2463⟩,⟨Z3469,(R Z7390 u52 52),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3763,Z7661,(R u71 (R u65 Z127 65) 71)⟩,⟨Z971,(R Z4890 u76 76),Z971,Z971⟩,⟨Z1928,Z5673,Z1928,Z1928⟩,⟨Z2713,Z6926,Z2713,Z2713⟩⟩,⟨⟨(R u7 Z339 7),(R Z4014 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1233 u84 84),Z5049,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2068,Z5812,Z2068,Z2068⟩,⟨(R u127 Z2868 127),Z7068,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u44 Z561 44),Z4490,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u127 (R u95 Z1588 95) 127),(R Z5175 u84 84),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨Z2336,Z6720,Z2336,Z2336⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z7246 u52 52),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4801 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1791,(R (R Z5549 u42 42) u106 106),Z1791,Z1791⟩,⟨(R u57 Z2512 57),Z6821,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3517,Z7443,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,Z7506,(R u65 Z19 65)⟩,⟨(R Z807 u76 76),(R Z4830 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1831,Z5589,Z1831,Z1831⟩,⟨Z2593,Z6862,Z2593,Z2593⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3826,(R Z7721 u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u22 Z1077 22),(R (R Z4956 u42 42) u106 106),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z1974,Z5723,Z1974,Z1974⟩,⟨Z2764,(R Z6972 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z398 1),Z4108,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5112 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u121 Z2125 121),Z6009,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2929 u128 128),Z7122,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z644,Z4602,Z644,Z644⟩,⟨Z1659,Z5447,Z1659,Z1659⟩,⟨(R Z2396 u106 106),Z6747,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3375,Z7294,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,Z7567,(R u1 Z36 1)⟩,⟨(R u65 Z853 65),(R Z4852 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1868 u108 108),(R (R Z5612 u42 42) u106 106),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2635 u52 52),Z6887,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R Z298 u86 86),Z3861,(R Z7821 u52 52),(R Z298 u86 86)⟩,⟨(R u7 Z1132 7),Z4983,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),(R (R Z5754 u42 42) u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u22 Z2792 22) 62),Z7019,(R u62 (R u22 Z2792 22) 62),(R u62 (R u22 Z2792 22) 62)⟩⟩,⟨⟨(R (R Z466 u26 26) u42 42),Z4334,(R (R Z466 u26 26) u42 42),(R (R Z466 u26 26) u42 42)⟩,⟨(R u95 Z1384 95),(R Z5135 u84 84),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R (R Z2236 u108 108) u123 123),Z6377,(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨(R u121 Z2963 121),Z7189,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z680,Z4724,Z680,Z680⟩,⟨Z1712,Z5476,Z1712,Z1712⟩,⟨(R u127 Z2435 127),Z6768,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3427,Z7332,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,Z7613,(R u65 Z69 65)⟩,⟨Z926,(R Z4871 u76 76),Z926,Z926⟩,⟨Z1903,Z5650,Z1903,Z1903⟩,⟨(R Z2664 u123 123),Z6909,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u71 Z327 71),(R Z3974 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1182,(R (R Z5017 u42 42) u106 106),Z1182,Z1182⟩,⟨Z2044,(R (R Z5772 u42 42) u106 106),Z2044,Z2044⟩,⟨(R Z2851 u63 63),(R Z7051 u52 52),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4430 u42 42) u106 106),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u95 Z1487 95),(R (R (R Z5154 u42 42) u84 84) u106 106),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u44 (R Z2268 u42 42) 44),(R Z6545 u28 28),(R u44 (R Z2268 u42 42) 44),(R u44 (R Z2268 u42 42) 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7221,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4756 u76 76) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1764 u106 106),(R (R Z5522 u42 42) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2478 u64 64),Z6800,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3473,Z7405,Z3473,Z3473⟩⟩⟩,⟨⟨⟨Z162,Z3780,(R Z7676 u52 52),Z162⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4895 u76 76),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1948,Z5682,Z1948,Z1948⟩,⟨(R Z2717 u84 84),Z6934,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4034 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5090 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2072,Z5826,Z2072,Z2072⟩,⟨Z2888,(R Z7072 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z602,Z4524,Z602,Z602⟩,⟨(R u127 (R u95 Z1595 95) 127),(R Z5185 u84 84),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R Z2345 u125 125),Z6726,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3321,(R (R Z7255 u28 28) u52 52),Z3321,Z3321⟩⟩,⟨⟨Z771,(R Z4807 u76 76),Z771,Z771⟩,⟨Z1797,Z5561,Z1797,Z1797⟩,⟨(R u121 Z2538 121),Z6832,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3524,(R Z7466 u52 52),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3545,(R Z7477 u52 52),(R u1 Z4 1)⟩,⟨Z782,(R Z4817 u76 76),Z782,Z782⟩,⟨Z1815,Z5567,Z1815,Z1815⟩,⟨(R u121 Z2548 121),Z6838,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z180,Z3787,(R Z7692 u28 28),Z180⟩,⟨(R u22 Z1028 22),(R Z4906 u84 84),(R u22 Z1028 22),(R u22 Z1028 22)⟩,⟨Z1955,Z5700,Z1955,Z1955⟩,⟨Z2735,Z6940,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z364 71),(R Z4052 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1276 121),(R Z5099 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2077,Z5845,Z2077,Z2077⟩,⟨Z2905,(R Z7080 u52 52),Z2905,Z2905⟩⟩,⟨⟨Z620,(R (R Z4556 u42 42) u106 106),Z620,Z620⟩,⟨Z1620,Z5422,Z1620,Z1620⟩,⟨(R u62 Z2356 62),Z6734,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3333,(R Z7270 u52 52),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3616,Z7516,(R u65 Z25 65)⟩,⟨(R u1 Z814 1),(R Z4835 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1848,Z5596,Z1848,Z1848⟩,⟨Z2605,Z6869,Z2605,Z2605⟩⟩,⟨⟨(R u22 Z261 22),Z3831,(R Z7749 u28 28),(R u22 Z261 22)⟩,⟨(R u22 Z1082 22),Z4971,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u7 Z1984 7),Z5734,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2771 u125 125),Z6987,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4144 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1365 u28 28),(R Z5119 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u44 Z2194 44),Z6103,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u57 Z2939 57),Z7147,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z651,Z4640,Z651,Z651⟩,⟨(R u1 Z1675 1),(R (R Z5454 u42 42) u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2422 u63 63),Z6753,(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3386,Z7300,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3675,Z7582,(R u1 Z41 1)⟩,⟨Z868,(R Z4857 u76 76),Z868,Z868⟩,⟨Z1877,Z5623,Z1877,Z1877⟩,⟨Z2643,Z6893,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z315 7),Z3873,(R Z7848 u52 52),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),Z4989,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),(R (R Z5759 u42 42) u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2812 126),Z7026,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z496,Z4362,Z496,Z496⟩,⟨(R u90 Z1433 90),(R Z5142 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u44 Z2247 44),Z6429,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u57 Z3021 57),Z7195,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z691,(R Z4739 u76 76),Z691,Z691⟩,⟨Z1735,Z5506,Z1735,Z1735⟩,⟨(R u127 Z2441 127),(R Z6783 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3443,Z7347,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3750,Z7622,(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,(R Z4881 u76 76),Z943,Z943⟩,⟨Z1919,(R (R Z5664 u42 42) u106 106),Z1919,Z1919⟩,⟨Z2697,Z6918,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z332 71),(R Z3994 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1207,Z5034,Z1207,Z1207⟩,⟨Z2055,(R (R Z5780 u42 42) u106 106),Z2055,Z2055⟩,⟨(R u127 Z2856 127),Z7056,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z548,Z4469,Z548,Z548⟩,⟨(R u62 (R u22 Z1515 22) 62),(R Z5162 u84 84),(R u62 (R u22 Z1515 22) 62),(R u62 (R u22 Z1515 22) 62)⟩,⟨Z2316,Z6713,Z2316,Z2316⟩,⟨(R u62 Z3191 62),(R Z7236 u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4761 u76 76) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1776,(R (R Z5542 u42 42) u106 106),Z1776,Z1776⟩,⟨(R (R Z2501 u108 108) u128 128),Z6807,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3503,Z7423,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3574,Z7489,(R u1 Z12 1)⟩,⟨Z794,(R Z4822 u76 76),Z794,Z794⟩,⟨Z1819,Z5578,Z1819,Z1819⟩,⟨Z2560,(R Z6843 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3805,Z7707,(R (R Z191 u76 76) u84 84)⟩,⟨Z1064,(R Z4910 u84 84),Z1064,Z1064⟩,⟨Z1965,(R (R Z5709 u42 42) u106 106),Z1965,Z1965⟩,⟨Z2744,Z6948,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z368 71),Z4080,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u90 Z1316 90),(R Z5104 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2081,Z5858,Z2081,Z2081⟩,⟨Z2916,Z7089,Z2916,Z2916⟩⟩,⟨⟨Z625,(R (R Z4564 u42 42) u106 106),Z625,Z625⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5431,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R u62 Z2368 62),(R Z6738 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3352,(R Z7276 u52 52),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R (R Z7529 u28 28) u52 52),(R u65 Z29 65)⟩,⟨(R u1 Z827 1),(R Z4840 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1856,Z5604,Z1856,Z1856⟩,⟨(R Z2611 u122 122),(R Z6876 u52 52),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z269,Z3837,(R (R Z7757 u28 28) u52 52),Z269⟩,⟨(R u22 Z1088 22),Z4975,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u7 Z1992 7),Z5740,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2780 62),(R Z6996 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4154 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1370,(R Z5125 u84 84),Z1370,Z1370⟩,⟨Z2206,(R Z6227 u52 52),Z2206,Z2206⟩,⟨(R u57 Z2944 57),Z7173,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z657,Z4666,Z657,Z657⟩,⟨(R u65 Z1695 65),(R (R Z5466 u42 42) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2428,Z6758,Z2428,Z2428⟩,⟨Z3413,Z7307,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3691,(R Z7590 u28 28),(R u65 Z62 65)⟩,⟨(R Z888 u26 26),(R (R (R Z4862 u42 42) u76 76) u106 106),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1894,Z5635,Z1894,Z1894⟩,⟨Z2651,Z6898,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z319 71),Z3877,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),Z5007,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2031,(R (R Z5764 u42 42) u106 106),Z2031,Z2031⟩,⟨Z2826,Z7040,Z2826,Z2826⟩⟩,⟨⟨Z514,(R (R Z4384 u42 42) u106 106),Z514,Z514⟩,⟨Z1464,(R Z5146 u84 84),Z1464,Z1464⟩,⟨(R u44 Z2251 44),Z6503,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u57 Z3034 57),Z7203,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4746 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1754,Z5513,Z1754,Z1754⟩,⟨Z2454,Z6788,Z2454,Z2454⟩,⟨Z3451,Z7383,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3757,(R Z7646 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z967 u84 84),(R Z4886 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1923,(R (R Z5668 u42 42) u106 106),Z1923,Z1923⟩,⟨Z2704,(R Z6922 u28 28),Z2704,Z2704⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4010 u42 42) u76 76) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1230 u84 84) u86 86),Z5039,(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩,⟨Z2061,(R (R Z5786 u42 42) u106 106),Z2061,Z2061⟩,⟨(R u127 Z2862 127),Z7061,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u44 Z555 44),Z4478,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u95 Z1582 95),(R Z5168 u84 84),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨Z2323,Z6717,Z2323,Z2323⟩,⟨(R u126 Z3207 126),Z7242,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z4766 u76 76) u84 84),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1788,(R (R Z5546 u42 42) u106 106),Z1788,Z1788⟩,⟨(R (R Z2506 u108 108) u128 128),Z6813,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3509,Z7438,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3591,(R Z7499 u52 52),(R u1 Z16 1)⟩,⟨Z804,(R Z4827 u76 76),Z804,Z804⟩,⟨Z1825,Z5584,Z1825,Z1825⟩,⟨Z2587,Z6858,Z2587,Z2587⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3823,(R Z7716 u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1073 u86 86),(R Z4918 u84 84),(R Z1073 u86 86),(R Z1073 u86 86)⟩,⟨Z1971,(R (R Z5713 u42 42) u106 106),Z1971,Z1971⟩,⟨Z2757,Z6964,Z2757,Z2757⟩⟩,⟨⟨Z387,Z4096,Z387,Z387⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5108 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2105 u42 42),Z5869,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2925 u128 128),(R Z7105 u52 52),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z631,(R (R Z4582 u42 42) u106 106),Z631,Z631⟩,⟨(R u95 Z1640 95),Z5441,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u126 Z2388 126),Z6743,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3359,Z7282,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3645,Z7552,(R u65 Z33 65)⟩,⟨(R u65 Z847 65),(R Z4845 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1865 u108 108),(R (R Z5609 u42 42) u106 106),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2632,Z6884,Z2632,Z2632⟩⟩,⟨⟨Z295,Z3858,(R Z7801 u52 52),Z295⟩,⟨(R u22 Z1101 22),Z4980,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u7 Z1997 7),Z5748,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u22 Z2787 22) 62),(R Z7014 u52 52),(R u62 (R u22 Z2787 22) 62),(R u62 (R u22 Z2787 22) 62)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4176 u84 84),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u95 Z1378 95),(R Z5131 u84 84),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2228,Z6271,Z2228,Z2228⟩,⟨(R u57 Z2948 57),Z7182,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z677,Z4710,Z677,Z677⟩,⟨(R u65 Z1703 65),(R (R Z5470 u42 42) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2432,Z6765,Z2432,Z2432⟩,⟨Z3422,Z7320,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3729,Z7606,(R u65 Z66 65)⟩,⟨Z917,(R (R (R Z4866 u42 42) u76 76) u106 106),Z917,Z917⟩,⟨Z1899,Z5645,Z1899,Z1899⟩,⟨(R Z2660 u123 123),Z6903,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u71 Z324 71),Z3898,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R Z5013 u42 42) u106 106),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2036,(R (R Z5769 u42 42) u106 106),Z2036,Z2036⟩,⟨Z2848,Z7046,Z2848,Z2848⟩⟩,⟨⟨Z519,Z4416,Z519,Z519⟩,⟨Z1472,(R (R (R Z5151 u42 42) u84 84) u106 106),Z1472,Z1472⟩,⟨(R u44 Z2261 44),Z6515,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R (R (R Z3119 u122 122) u123 123) u128 128),(R Z7213 u52 52),(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z3119 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z705,(R (R Z4753 u76 76) u84 84),Z705,Z705⟩,⟨Z1761,Z5517,Z1761,Z1761⟩,⟨(R u44 Z2467 44),Z6795,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3470,Z7398,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z141,Z3775,Z7667,Z141⟩,⟨Z973,(R Z4891 u76 76),Z973,Z973⟩,⟨Z1931,Z5675,Z1931,Z1931⟩,⟨(R Z2714 u84 84),Z6927,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4018 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1234 u84 84) u86 86),Z5052,(R (R Z1234 u84 84) u86 86),(R (R Z1234 u84 84) u86 86)⟩,⟨Z2069,Z5814,Z2069,Z2069⟩,⟨(R u127 Z2869 127),Z7069,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u44 Z564 44),Z4498,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u127 (R u95 Z1589 95) 127),(R Z5176 u84 84),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨Z2339,Z6723,Z2339,Z2339⟩,⟨Z3317,(R Z7250 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R (R Z4803 u42 42) u76 76) u106 106),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1793,Z5551,Z1793,Z1793⟩,⟨(R u57 Z2515 57),Z6823,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3519,(R Z7446 u28 28),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,(R Z7510 u52 52),(R u65 Z20 65)⟩,⟨Z808,(R Z4831 u76 76),Z808,Z808⟩,⟨(R u44 Z1833 44),Z5591,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2596,Z6863,Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3827,Z7722,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u22 Z1078 22),Z4957,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z1975,Z5726,Z1975,Z1975⟩,⟨(R Z2766 u125 125),Z6976,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u1 Z405 1),Z4112,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1341,(R Z5113 u84 84),Z1341,Z1341⟩,⟨(R u121 Z2126 121),Z6029,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2930 u128 128),(R Z7126 u52 52),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z646,Z4614,Z646,Z646⟩,⟨(R u1 Z1663 1),Z5449,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2401,Z6748,Z2401,Z2401⟩,⟨Z3376,Z7295,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3663,Z7572,(R u1 Z37 1)⟩,⟨(R u65 Z854 65),(R Z4853 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1869 u108 108),(R (R Z5613 u42 42) u106 106),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2637 u52 52),Z6888,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z304 7),Z3862,Z7824,(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),Z4985,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),(R (R Z5755 u42 42) u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2800 126),(R Z7020 u52 52),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u90 Z472 90),Z4340,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1391 u123 123),(R Z5136 u84 84),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R Z2238 u108 108) u123 123),Z6379,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7190,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z682,(R (R Z4733 u76 76) u84 84),Z682,Z682⟩,⟨Z1718,Z5492,Z1718,Z1718⟩,⟨(R u127 Z2437 127),Z6773,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3428,Z7337,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3737,(R Z7616 u52 52),(R u65 Z70 65)⟩,⟨Z935,(R Z4873 u76 76),Z935,Z935⟩,⟨Z1905,(R (R Z5653 u42 42) u106 106),Z1905,Z1905⟩,⟨(R Z2665 u123 123),Z6910,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u71 Z328 71),(R Z3976 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u22 Z1193 22),(R (R Z5018 u42 42) u106 106),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2047,(R (R Z5774 u42 42) u106 106),Z2047,Z2047⟩,⟨Z2852,Z7052,Z2852,Z2852⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4432 u42 42) u106 106),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5155 u42 42) u84 84) u106 106),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2295,(R Z6547 u28 28),Z2295,Z2295⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7222,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4757 u76 76) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,(R (R Z5532 u42 42) u106 106),Z1765,Z1765⟩,⟨Z2482,Z6801,Z2482,Z2482⟩,⟨Z3489,Z7412,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z163,Z3782,Z7677,Z163⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4896 u76 76),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1949,Z5689,Z1949,Z1949⟩,⟨(R Z2718 u84 84),Z6935,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4036 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5091 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2073,Z5830,Z2073,Z2073⟩,⟨(R (R Z2899 u52 52) u64 64),Z7074,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨Z605,Z4532,Z605,Z605⟩,⟨(R u127 (R u95 Z1597 95) 127),(R Z5188 u84 84),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R Z2346 u125 125),(R Z6729 u52 52),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3322,(R Z7256 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z774,(R Z4810 u76 76),Z774,Z774⟩,⟨Z1799,Z5562,Z1799,Z1799⟩,⟨(R u121 Z2541 121),Z6833,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3525,Z7469,Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3547,Z7478,(R u1 Z5 1)⟩,⟨Z783,(R Z4818 u76 76),Z783,Z783⟩,⟨Z1816,Z5568,Z1816,Z1816⟩,⟨(R u121 Z2550 121),(R Z6840 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3789,(R (R Z7695 u28 28) u52 52),(R (R Z188 u76 76) u84 84)⟩,⟨(R u22 Z1032 22),(R Z4907 u84 84),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1961,Z5702,Z1961,Z1961⟩,⟨Z2738,Z6941,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z365 71),Z4064,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1277 121),(R Z5100 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2078,Z5850,Z2078,Z2078⟩,⟨Z2907,Z7082,Z2907,Z2907⟩⟩,⟨⟨Z621,(R (R Z4558 u42 42) u106 106),Z621,Z621⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5423,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u62 Z2358 62),Z6735,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3335,Z7272,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3617,Z7517,(R u65 Z26 65)⟩,⟨(R u1 Z817 1),(R Z4836 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1850,(R (R Z5598 u42 42) u106 106),Z1850,Z1850⟩,⟨(R Z2607 u122 122),Z6871,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u22 Z263 22),Z3832,(R Z7751 u28 28),(R u22 Z263 22)⟩,⟨(R u22 Z1084 22),Z4972,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u7 Z1986 7),Z5735,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2772,(R Z6990 u52 52),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z424 65),(R Z4148 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5120 u84 84),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u44 Z2196 44),Z6179,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u57 Z2940 57),(R Z7150 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z652,Z4644,Z652,Z652⟩,⟨(R u65 Z1689 65),Z5462,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2423,(R Z6754 u28 28),Z2423,Z2423⟩,⟨Z3388,Z7301,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3677,Z7583,(R u1 Z42 1)⟩,⟨(R u22 Z871 22),(R (R (R Z4859 u42 42) u76 76) u106 106),(R u22 Z871 22),(R u22 Z871 22)⟩,⟨Z1879,Z5630,Z1879,Z1879⟩,⟨Z2645,Z6894,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z316 7),Z3874,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),(R (R Z4992 u42 42) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),(R (R Z5761 u42 42) u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2815 126),(R Z7029 u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z499,Z4364,Z499,Z499⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5143 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u44 Z2248 44),Z6469,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u57 Z3022 57),Z7196,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z693,(R (R (R Z4741 u42 42) u76 76) u106 106),Z693,Z693⟩,⟨Z1741,Z5509,Z1741,Z1741⟩,⟨(R u127 Z2444 127),Z6785,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3445,(R Z7356 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3752,(R Z7625 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,(R Z4883 u76 76),Z958,Z958⟩,⟨Z1920,(R (R Z5665 u42 42) u106 106),Z1920,Z1920⟩,⟨Z2698,Z6919,Z2698,Z2698⟩⟩,⟨⟨(R u71 Z333 71),(R Z3998 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1217,Z5036,Z1217,Z1217⟩,⟨Z2057,(R (R Z5781 u42 42) u106 106),Z2057,Z2057⟩,⟨Z2857,Z7057,Z2857,Z2857⟩⟩,⟨⟨(R u44 Z550 44),Z4472,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u62 Z1516 62),(R Z5163 u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2318,Z6714,Z2318,Z2318⟩,⟨(R u62 Z3192 62),(R Z7238 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R Z4763 u76 76) u84 84),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1777,(R (R Z5543 u42 42) u106 106),Z1777,Z1777⟩,⟨(R (R Z2503 u108 108) u128 128),Z6810,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3505,Z7428,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3575,Z7493,(R u1 Z13 1)⟩,⟨Z798,(R Z4823 u76 76),Z798,Z798⟩,⟨(R u44 Z1820 44),Z5579,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2581 u52 52),(R (R Z6846 u28 28) u52 52),(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3806,Z7712,(R (R Z192 u76 76) u84 84)⟩,⟨Z1067,(R (R (R Z4911 u42 42) u84 84) u106 106),Z1067,Z1067⟩,⟨Z1966,(R (R Z5710 u42 42) u106 106),Z1966,Z1966⟩,⟨Z2748,Z6953,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4082 u42 42) u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u90 Z1317 90),(R (R (R Z5105 u42 42) u84 84) u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2082,Z5860,Z2082,Z2082⟩,⟨Z2917,(R Z7093 u52 52),Z2917,Z2917⟩⟩,⟨⟨Z626,(R (R Z4576 u42 42) u106 106),Z626,Z626⟩,⟨(R (R Z1632 u28 28) u64 64),Z5432,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 Z2377 126),Z6740,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3353,Z7278,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,Z7539,(R u65 Z30 65)⟩,⟨(R u65 Z840 65),(R Z4841 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1857,Z5605,Z1857,Z1857⟩,⟨(R Z2612 u122 122),Z6877,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨Z288,Z3839,(R Z7758 u28 28),Z288⟩,⟨(R u22 Z1092 22),Z4976,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u7 Z1993 7),Z5741,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u22 Z2781 22) 62),(R (R Z6999 u28 28) u52 52),(R u62 (R u22 Z2781 22) 62),(R u62 (R u22 Z2781 22) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4160 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u95 Z1372 95),(R Z5127 u84 84),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2207,Z6241,Z2207,Z2207⟩,⟨(R u57 Z2945 57),Z7176,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z663,Z4678,Z663,Z663⟩,⟨(R u65 Z1698 65),(R (R Z5467 u42 42) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2429,Z6759,Z2429,Z2429⟩,⟨Z3415,Z7308,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3694,(R Z7591 u28 28),(R u65 Z63 65)⟩,⟨(R u90 Z899 90),(R (R (R Z4863 u42 42) u76 76) u106 106),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1895,Z5636,Z1895,Z1895⟩,⟨Z2652,(R Z6899 u52 52),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z320 71),Z3878,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),Z5009,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2032,(R (R Z5765 u42 42) u106 106),Z2032,Z2032⟩,⟨Z2828,Z7041,Z2828,Z2828⟩⟩,⟨⟨Z515,Z4392,Z515,Z515⟩,⟨(R Z1469 u31 31),(R (R (R Z5148 u42 42) u84 84) u106 106),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u44 Z2252 44),Z6509,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3071,Z7204,Z3071,Z3071⟩⟩,⟨⟨(R Z702 u94 94),(R Z4747 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1757,Z5514,Z1757,Z1757⟩,⟨(R u44 Z2459 44),(R Z6791 u52 52),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3456,(R Z7386 u52 52),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3759,(R (R Z7650 u28 28) u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z968 u84 84),(R Z4887 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1924,(R (R Z5669 u42 42) u106 106),Z1924,Z1924⟩,⟨Z2706,Z6924,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4011 u42 42) u76 76) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1231 u84 84) u86 86),Z5040,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2062,Z5805,Z2062,Z2062⟩,⟨(R u127 Z2865 127),Z7062,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z557,Z4484,Z557,Z557⟩,⟨(R u127 (R u95 Z1583 95) 127),(R Z5169 u84 84),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨Z2332,Z6718,Z2332,Z2332⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7243,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4799 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1789,(R (R Z5547 u42 42) u106 106),Z1789,Z1789⟩,⟨Z2507,(R Z6816 u52 52),Z2507,Z2507⟩,⟨Z3510,Z7439,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3593,Z7501,(R u1 Z17 1)⟩,⟨(R Z805 u76 76),(R (R (R Z4828 u42 42) u76 76) u106 106),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u44 Z1827 44),Z5587,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2589,Z6860,Z2589,Z2589⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3824,Z7718,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1074 u86 86),(R Z4919 u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1972,(R (R Z5714 u42 42) u106 106),Z1972,Z1972⟩,⟨Z2758,Z6965,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z389 1),Z4100,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5110 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u121 Z2121 121),Z5963,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2926 u128 128),Z7107,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z632,(R (R Z4584 u42 42) u106 106),Z632,Z632⟩,⟨Z1649,Z5443,Z1649,Z1649⟩,⟨(R u126 Z2390 126),Z6745,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3372,(R Z7290 u52 52),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,Z7554,(R u65 Z34 65)⟩,⟨(R u65 Z849 65),(R Z4846 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1866 u108 108),(R (R Z5610 u42 42) u106 106),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2633,Z6885,Z2633,Z2633⟩⟩,⟨⟨(R Z296 u86 86),Z3859,Z7803,(R Z296 u86 86)⟩,⟨(R u22 Z1102 22),(R (R Z4981 u42 42) u106 106),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u71 Z2007 71),Z5750,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2789 62),Z7016,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4182 u84 84),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u95 Z1379 95),(R Z5133 u84 84),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2230,Z6305,Z2230,Z2230⟩,⟨(R u121 Z2961 121),(R Z7186 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z678,Z4712,Z678,Z678⟩,⟨(R u65 Z1704 65),(R (R Z5471 u42 42) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 Z2433 127),Z6766,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3424,Z7326,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3732,Z7607,(R u65 Z67 65)⟩,⟨Z919,(R Z4869 u76 76),Z919,Z919⟩,⟨Z1900,Z5647,Z1900,Z1900⟩,⟨(R Z2661 u123 123),Z6905,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u71 Z325 71),(R Z3902 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R (R Z5014 u42 42) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2041,(R (R Z5770 u42 42) u106 106),Z2041,Z2041⟩,⟨(R Z2849 u63 63),Z7047,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z535,Z4422,Z535,Z535⟩,⟨(R u95 Z1484 95),(R (R (R Z5152 u42 42) u84 84) u106 106),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u44 Z2262 44),(R Z6525 u52 52),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),Z7216,(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4754 u76 76) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1762 u106 106),Z5518,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2469,Z6798,Z2469,Z2469⟩,⟨Z3471,Z7399,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z160,Z3776,Z7673,Z160⟩,⟨Z976,(R Z4892 u76 76),Z976,Z976⟩,⟨Z1937,Z5676,Z1937,Z1937⟩,⟨(R Z2715 u84 84),Z6932,(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4022 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1235,Z5054,Z1235,Z1235⟩,⟨Z2070,Z5819,Z2070,Z2070⟩,⟨Z2874,Z7070,Z2874,Z2874⟩⟩,⟨⟨(R Z567 u28 28),Z4500,(R Z567 u28 28),(R Z567 u28 28)⟩,⟨(R u127 (R u95 Z1592 95) 127),(R Z5180 u84 84),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R Z2342 u125 125),Z6724,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3318,(R Z7251 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z758,(R Z4804 u76 76),Z758,Z758⟩,⟨Z1794,Z5559,Z1794,Z1794⟩,⟨(R u57 Z2518 57),Z6824,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3521,(R Z7447 u28 28),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,Z7511,(R u65 Z21 65)⟩,⟨(R Z809 u76 76),(R Z4832 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u44 Z1836 44),Z5593,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2598,Z6864,Z2598,Z2598⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3828,(R Z7742 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u22 Z1079 22),Z4966,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z1976,Z5728,Z1976,Z1976⟩,⟨(R Z2767 u125 125),(R Z6980 u52 52),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u65 Z415 65),Z4116,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5115 u84 84),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u121 Z2128 121),Z6031,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2935 57),(R Z7131 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z647,Z4616,Z647,Z647⟩,⟨(R u1 Z1666 1),Z5450,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2402,Z6749,Z2402,Z2402⟩,⟨Z3382,Z7296,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,(R Z7578 u28 28),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),(R Z4854 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1870 u108 108),(R (R Z5614 u42 42) u106 106),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2638 u52 52),Z6889,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u7 Z306 7),Z3864,(R Z7825 u52 52),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),Z4986,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),(R (R Z5756 u42 42) u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2803 126),Z7022,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u90 Z483 90),Z4342,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u90 Z1421 90),(R (R (R Z5138 u42 42) u84 84) u106 106),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R Z2239 u108 108) u123 123),Z6405,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7191,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z683,(R Z4736 u76 76),Z683,Z683⟩,⟨Z1724,Z5497,Z1724,Z1724⟩,⟨Z2438,Z6779,Z2438,Z2438⟩,⟨Z3430,(R Z7341 u52 52),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3738,Z7618,(R u65 Z71 65)⟩,⟨Z938,(R Z4874 u76 76),Z938,Z938⟩,⟨Z1909,Z5654,Z1909,Z1909⟩,⟨Z2693,Z6911,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z3978 u76 76) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u22 Z1195 22),(R (R Z5019 u42 42) u106 106),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2052,(R (R Z5775 u42 42) u106 106),Z2052,Z2052⟩,⟨(R u127 Z2853 127),Z7053,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R Z544 u76 76),Z4440,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u62 Z1504 62),(R Z5157 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2300,(R (R Z6563 u28 28) u52 52),Z2300,Z2300⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7224,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z4758 u42 42) u76 76) u84 84) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1766,Z5535,Z1766,Z1766⟩,⟨Z2484,(R Z6804 u52 52),Z2484,Z2484⟩,⟨Z3498,Z7416,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z164,Z3783,(R Z7689 u28 28),Z164⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4898 u76 76),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1951,Z5694,Z1951,Z1951⟩,⟨Z2719,(R Z6936 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z361 71),(R Z4038 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5092 u42 42) u84 84) u106 106),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2074,Z5833,Z2074,Z2074⟩,⟨(R (R Z2900 u52 52) u64 64),Z7075,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z609,Z4540,Z609,Z609⟩,⟨(R u127 (R u95 Z1598 95) 127),(R Z5190 u84 84),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R Z2347 u125 125),Z6731,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3323,Z7265,Z3323,Z3323⟩⟩,⟨⟨Z777,(R Z4811 u76 76),Z777,Z777⟩,⟨Z1805,Z5563,Z1805,Z1805⟩,⟨(R u121 Z2542 121),Z6834,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3527,(R Z7472 u52 52),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3550,(R Z7481 u52 52),(R u1 Z6 1)⟩,⟨Z787,(R Z4820 u76 76),Z787,Z787⟩,⟨Z1817,Z5570,Z1817,Z1817⟩,⟨(R u121 Z2551 121),(R Z6841 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R Z189 u76 76),Z3801,Z7705,(R Z189 u76 76)⟩,⟨Z1049,(R Z4908 u84 84),Z1049,Z1049⟩,⟨Z1962,Z5705,Z1962,Z1962⟩,⟨Z2740,(R Z6944 u52 52),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z366 71),Z4072,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),(R Z5102 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2079,Z5855,Z2079,Z2079⟩,⟨Z2910,Z7083,Z2910,Z2910⟩⟩,⟨⟨Z623,(R (R Z4560 u42 42) u106 106),Z623,Z623⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5424,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u62 Z2362 62),Z6736,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3341,Z7273,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3619,(R Z7520 u52 52),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),(R Z4838 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1851,Z5600,Z1851,Z1851⟩,⟨(R Z2608 u122 122),Z6873,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u22 Z266 22),Z3833,(R (R Z7752 u28 28) u52 52),(R u22 Z266 22)⟩,⟨(R u22 Z1086 22),Z4973,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u7 Z1987 7),Z5736,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2774 62),(R Z6993 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4150 u42 42) u84 84) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u95 Z1368 95),(R Z5121 u84 84),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R u44 Z2198 44),Z6189,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u57 Z2941 57),Z7158,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z653,Z4654,Z653,Z653⟩,⟨(R u65 Z1692 65),(R (R Z5464 u42 42) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2426 u63 63),Z6756,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3390,Z7302,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3689,(R Z7586 u52 52),(R u1 Z44 1)⟩,⟨(R u22 Z877 22),(R (R (R Z4860 u42 42) u76 76) u106 106),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1888,Z5632,Z1888,Z1888⟩,⟨Z2646,Z6895,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z317 7),Z3875,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),(R (R Z5002 u42 42) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),(R (R Z5762 u42 42) u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2821 u86 86),Z7038,(R Z2821 u86 86),(R Z2821 u86 86)⟩⟩,⟨⟨Z503,Z4372,Z503,Z503⟩,⟨Z1447,(R Z5144 u84 84),Z1447,Z1447⟩,⟨(R u44 Z2249 44),Z6471,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u57 Z3032 57),(R Z7200 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z696,(R Z4742 u76 76),Z696,Z696⟩,⟨Z1744,Z5510,Z1744,Z1744⟩,⟨(R u127 Z2446 127),Z6786,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3446,(R Z7375 u52 52),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3754,Z7637,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z964 u84 84),(R Z4884 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1921,(R (R Z5666 u42 42) u106 106),Z1921,Z1921⟩,⟨Z2700,Z6920,Z2700,Z2700⟩⟩,⟨⟨Z334,(R Z4002 u76 76),Z334,Z334⟩,⟨Z1228,Z5037,Z1228,Z1228⟩,⟨Z2058,(R (R Z5783 u42 42) u106 106),Z2058,Z2058⟩,⟨(R u127 Z2859 127),(R Z7058 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z551,(R (R Z4474 u42 42) u106 106),Z551,Z551⟩,⟨(R u62 (R u22 Z1520 22) 62),(R Z5165 u84 84),(R u62 (R u22 Z1520 22) 62),(R u62 (R u22 Z1520 22) 62)⟩,⟨Z2319,Z6715,Z2319,Z2319⟩,⟨(R u62 Z3193 62),Z7240,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4764 u76 76) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1779,(R (R Z5544 u42 42) u106 106),Z1779,Z1779⟩,⟨(R Z2504 u128 128),Z6811,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3506,Z7436,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3577,Z7494,(R u1 Z14 1)⟩,⟨Z799,(R Z4824 u76 76),Z799,Z799⟩,⟨Z1822,Z5581,Z1822,Z1822⟩,⟨(R Z2582 u52 52),Z6856,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨Z194,Z3818,Z7713,Z194⟩,⟨(R Z1070 u86 86),(R Z4912 u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1968,(R (R Z5711 u42 42) u106 106),Z1968,Z1968⟩,⟨Z2749,(R Z6957 u52 52),Z2749,Z2749⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4084 u42 42) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u90 Z1322 90),(R Z5106 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2083,Z5864,Z2083,Z2083⟩,⟨Z2920,Z7096,Z2920,Z2920⟩⟩,⟨⟨Z628,(R (R Z4578 u42 42) u106 106),Z628,Z628⟩,⟨(R u95 Z1637 95),(R (R Z5433 u42 42) u106 106),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u126 Z2382 126),Z6741,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3355,Z7280,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,Z7540,(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R Z4842 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1860,Z5606,Z1860,Z1860⟩,⟨Z2613,(R Z6881 u52 52),Z2613,Z2613⟩⟩,⟨⟨Z291,Z3841,Z7798,Z291⟩,⟨(R u22 Z1098 22),Z4977,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u7 Z1995 7),Z5745,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2783 62),Z7009,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z436,(R Z4164 u84 84),Z436,Z436⟩,⟨(R u95 Z1373 95),(R (R (R Z5128 u42 42) u84 84) u106 106),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2209,Z6245,Z2209,Z2209⟩,⟨(R u57 Z2946 57),Z7177,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z665,Z4680,Z665,Z665⟩,⟨(R u65 Z1700 65),(R (R Z5468 u42 42) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u127 Z2430 127),(R Z6762 u52 52),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3417,Z7309,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3696,(R (R Z7595 u28 28) u52 52),(R u65 Z64 65)⟩,⟨(R u90 Z910 90),(R (R (R Z4864 u42 42) u76 76) u106 106),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1897,Z5640,Z1897,Z1897⟩,⟨Z2655,Z6900,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z321 71),Z3879,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5010,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2033,(R (R Z5766 u42 42) u106 106),Z2033,Z2033⟩,⟨Z2831,Z7042,Z2831,Z2831⟩⟩,⟨⟨Z517,Z4408,Z517,Z517⟩,⟨(R Z1470 u31 31),(R (R (R Z5149 u42 42) u84 84) u106 106),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u44 Z2259 44),Z6511,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7208,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4748 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1759 u106 106),Z5515,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u44 Z2461 44),Z6793,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3458,Z7387,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3762,Z7660,(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,(R Z4889 u76 76),Z969,Z969⟩,⟨Z1925,(R (R Z5670 u42 42) u106 106),Z1925,Z1925⟩,⟨Z2709,Z6925,Z2709,Z2709⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4012 u42 42) u76 76) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1232 u86 86),Z5045,(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨Z2067,Z5809,Z2067,Z2067⟩,⟨(R u127 Z2866 127),Z7063,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u44 Z559 44),Z4486,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u127 (R u95 Z1586 95) 127),(R Z5170 u84 84),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨Z2334,Z6719,Z2334,Z2334⟩,⟨(R u127 (R u95 Z3257 95) 127),Z7245,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4800 u76 76),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1790,(R (R Z5548 u42 42) u106 106),Z1790,Z1790⟩,⟨(R u57 Z2509 57),Z6818,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3515,(R Z7442 u52 52),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3594,(R Z7502 u28 28),(R u1 Z18 1)⟩,⟨(R Z806 u76 76),(R Z4829 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u44 Z1829 44),(R (R Z5588 u42 42) u106 106),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2590,(R Z6861 u52 52),Z2590,Z2590⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3825,Z7720,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1075,Z4952,Z1075,Z1075⟩,⟨Z1973,(R (R Z5715 u42 42) u106 106),Z1973,Z1973⟩,⟨Z2761,(R Z6969 u52 52),Z2761,Z2761⟩⟩,⟨⟨(R u1 Z392 1),Z4104,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5111 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u121 Z2123 121),Z5985,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2928 u128 128),Z7112,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z635,Z4594,Z635,Z635⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5444 u42 42) u106 106),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u126 Z2394 126),(R Z6746 u52 52),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3373,Z7293,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3649,Z7556,Z35⟩,⟨(R u65 Z851 65),(R (R (R Z4849 u42 42) u76 76) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1867,(R (R Z5611 u42 42) u106 106),Z1867,Z1867⟩,⟨(R Z2634 u52 52),Z6886,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R Z297 u86 86),Z3860,(R Z7810 u52 52),(R Z297 u86 86)⟩,⟨Z1129,Z4982,Z1129,Z1129⟩,⟨(R u71 Z2010 71),(R (R Z5753 u42 42) u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u22 Z2790 22) 62),Z7017,(R u62 (R u22 Z2790 22) 62),(R u62 (R u22 Z2790 22) 62)⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R (R Z4332 u42 42) u106 106),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨Z1381,(R Z5134 u84 84),Z1381,Z1381⟩,⟨Z2233,Z6307,Z2233,Z2233⟩,⟨(R u121 Z2962 121),Z7188,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z679,Z4716,Z679,Z679⟩,⟨Z1706,Z5473,Z1706,Z1706⟩,⟨Z2434,Z6767,Z2434,Z2434⟩,⟨Z3425,(R Z7330 u52 52),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,Z7612,(R u65 Z68 65)⟩,⟨Z922,(R Z4870 u76 76),Z922,Z922⟩,⟨Z1902,Z5648,Z1902,Z1902⟩,⟨(R Z2663 u123 123),Z6906,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u71 Z326 71),(R Z3903 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R (R Z5015 u42 42) u106 106),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2042,(R (R Z5771 u42 42) u106 106),Z2042,Z2042⟩,⟨(R Z2850 u63 63),Z7048,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R Z540 u76 76),Z4428,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u95 Z1485 95),(R (R (R Z5153 u42 42) u84 84) u106 106),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u44 Z2267 44),(R Z6527 u52 52),(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),Z7220,(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4755 u76 76) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1763 u106 106),Z5519,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u44 Z2472 44),Z6799,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3472,Z7400,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z161,Z3778,Z7675,Z161⟩,⟨Z982,(R Z4894 u76 76),Z982,Z982⟩,⟨Z1945,Z5681,Z1945,Z1945⟩,⟨(R Z2716 u84 84),Z6933,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4030 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),(R Z5088 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2071,Z5821,Z2071,Z2071⟩,⟨Z2878,Z7071,Z2878,Z2878⟩⟩,⟨⟨Z599,(R (R Z4516 u42 42) u106 106),Z599,Z599⟩,⟨(R u127 (R u95 Z1594 95) 127),(R Z5181 u84 84),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R Z2344 u125 125),Z6725,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3319,(R Z7252 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z770,(R Z4806 u76 76),Z770,Z770⟩,⟨Z1796,Z5560,Z1796,Z1796⟩,⟨(R u121 Z2535 121),Z6831,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3522,Z7463,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,Z7514,(R u65 Z22 65)⟩,⟨(R Z810 u76 76),(R Z4833 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1845,Z5594,Z1845,Z1845⟩,⟨Z2599,Z6866,Z2599,Z2599⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3829,(R Z7743 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u22 Z1080 22),Z4967,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z1977,Z5729,Z1977,Z1977⟩,⟨(R Z2769 u125 125),(R Z6982 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4132 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5116 u84 84),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2131 u106 106),Z6041,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2936 57),Z7145,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z649,Z4628,Z649,Z649⟩,⟨(R u1 Z1668 1),Z5451,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2408,Z6750,Z2408,Z2408⟩,⟨Z3384,(R Z7297 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,Z7580,(R u1 Z39 1)⟩,⟨Z859,(R Z4855 u76 76),Z859,Z859⟩,⟨Z1871,(R (R Z5615 u42 42) u106 106),Z1871,Z1871⟩,⟨Z2640,Z6890,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z308 7),Z3866,(R Z7830 u52 52),(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),Z4987,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),(R (R Z5757 u42 42) u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2806 126),Z7024,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4348,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u90 Z1424 90),(R Z5139 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2240 u108 108) u123 123),Z6425,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7192 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z685,(R Z4737 u76 76),Z685,Z685⟩,⟨Z1731,Z5501,Z1731,Z1731⟩,⟨(R u127 Z2439 127),Z6780,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3434,Z7342,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z87,Z3739,Z7620,Z87⟩,⟨Z940,(R Z4877 u76 76),Z940,Z940⟩,⟨Z1911,Z5658,Z1911,Z1911⟩,⟨Z2694,Z6912,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z3980 u76 76) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u22 Z1197 22),Z5030,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2053,(R (R Z5776 u42 42) u106 106),Z2053,Z2053⟩,⟨Z2854,Z7054,Z2854,Z2854⟩⟩,⟨⟨Z545,Z4456,Z545,Z545⟩,⟨(R u62 (R u22 Z1509 22) 62),(R Z5160 u84 84),(R u62 (R u22 Z1509 22) 62),(R u62 (R u22 Z1509 22) 62)⟩,⟨Z2310,Z6629,Z2310,Z2310⟩,⟨(R u62 Z3181 62),Z7227,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4759 u76 76) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1771,Z5539,Z1771,Z1771⟩,⟨Z2489,Z6805,Z2489,Z2489⟩,⟨Z3500,Z7417,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z165,Z3784,(R Z7690 u28 28),Z165⟩,⟨Z1023,(R Z4899 u76 76),Z1023,Z1023⟩,⟨Z1952,Z5695,Z1952,Z1952⟩,⟨Z2729,Z6938,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z362 71),(R Z4042 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5095 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2075,Z5835,Z2075,Z2075⟩,⟨(R Z2902 u64 64),Z7076,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z615,Z4548,Z615,Z615⟩,⟨(R u95 Z1600 95),Z5418,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨Z2348,Z6732,Z2348,Z2348⟩,⟨Z3326,Z7266,Z3326,Z3326⟩⟩,⟨⟨Z779,(R Z4813 u76 76),Z779,Z779⟩,⟨Z1813,Z5564,Z1813,Z1813⟩,⟨(R u121 Z2544 121),Z6836,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3528,Z7474,Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38052 ok38052)
