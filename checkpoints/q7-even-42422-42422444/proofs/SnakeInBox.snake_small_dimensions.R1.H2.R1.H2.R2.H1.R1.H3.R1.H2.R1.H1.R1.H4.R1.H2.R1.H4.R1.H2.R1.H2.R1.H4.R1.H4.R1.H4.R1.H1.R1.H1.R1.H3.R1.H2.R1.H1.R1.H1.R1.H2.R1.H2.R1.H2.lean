import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s31926 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 15235113123) (lf 819749697295401004) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182403) (lf 117661971955796) (lf 125908377182403) (lf 125908377182403)) (node (lf 1908965) (lf 8781505937789120135176) (lf 1908965) (lf 1908965))) (node (node (lf 80999653353768227677749252) (lf 954868683447631936) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 837765199746654346) (lf 918833288486420532) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 990906280989720716) (lf 15301853284) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16577650871) (lf 7010528444612839030810) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295670931) (lf 6863008534118911098904) (lf 14295670931) (lf 14295670931)) (node (lf 3959873587) (lf 963870384271835190) (lf 3959873587) (lf 3959873587)) (node (lf 14967038163) (lf 1130517866014703642) (lf 14967038163) (lf 14967038163)) (node (lf 3162391) (lf 130853024677926) (lf 3162391) (lf 3162391))) (node (node (lf 156132798865420) (lf 1008905279020367900) (lf 156132798865420) (lf 156132798865420)) (node (lf 34638576148511) (lf 1116994970625966138) (lf 34638576148511) (lf 34638576148511)) (node (lf 1004422578034032798) (lf 16443326538) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3506497) (lf 936859779073704010) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335435) (lf 100064886702108) (lf 1335435) (lf 1335435)) (node (lf 12148056197) (lf 954857686116761644) (lf 12148056197) (lf 12148056197)) (node (lf 15503843523) (lf 14228111444) (lf 15503843523) (lf 15503843523)) (node (lf 69826438324303) (lf 792710506137124876) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 647215) (lf 116557561708628) (lf 647215) (lf 647215)) (node (lf 103915460059277) (lf 8486511179185817124916) (lf 103915460059277) (lf 103915460059277)) (node (lf 1958095) (lf 16442785800) (lf 1958095) (lf 1958095)) (node (lf 2056381) (lf 7674755346455666966554) (lf 2056381) (lf 2056381))) (node (node (lf 84023517546408279781031942) (lf 8265006119719660945432) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1098981675319574692) (lf 1035927976967716918) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12691900403601495457816) (lf 134700912541728) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3490077) (lf 8781505956480817807402) (lf 3490077) (lf 3490077))) (node (node (lf 10671579287) (lf 12482723868) (lf 10671579287) (lf 10671579287)) (node (lf 7084410014100092207262) (lf 117660629778496) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1013431976714698912) (lf 1130531062570352702) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3391829))) (node (node (node (lf 13221568645) (lf 864790093830291508) (lf 13221568645) (lf 13221568645)) (node (lf 15503581351) (lf 126455380754476) (lf 15503581351) (lf 15503581351)) (node (lf 50032947060803) (lf 9150621006130030886998) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056437) (lf 87970996813846) (lf 2056437) (lf 2056437))) (node (node (lf 3288473613) (lf 15301959780) (lf 3288473613) (lf 3288473613)) (node (lf 7449468971) (lf 8264979114614571089974) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322190992) (lf 1130500272888872972) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303889002688) (lf 122056528871456) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 48929945346057) (lf 8043744270026546003992) (lf 48929945346057) (lf 48929945346057)) (node (lf 1107989974220062870) (lf 7822338323837052616762) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9224371956382669815962) (lf 1130500274633703462) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162411) (lf 107764890763326) (lf 3162411) (lf 3162411))) (node (node (lf 35736342700049) (lf 112158642372636) (lf 35736342700049) (lf 35736342700049)) (node (lf 141300197744801) (lf 126456722931776) (lf 141300197744801) (lf 141300197744801)) (node (lf 7047258181) (lf 1130531064717836382) (lf 7047258181) (lf 7047258181)) (lf 3162463))) (node (node (node (lf 1122437) (lf 12214951990) (lf 1122437) (lf 1122437)) (node (lf 127555161342116) (lf 8264979113515059462196) (lf 127555161342116) (lf 127555161342116)) (node (lf 5436448843) (lf 119855224012890) (lf 5436448843) (lf 5436448843)) (node (lf 2007269) (lf 127553416003606) (lf 2007269) (lf 2007269))) (node (node (lf 14027071633) (lf 7822194189957278826520) (lf 14027071633) (lf 14027071633)) (node (lf 1369129474381430828) (lf 8043699250522946633782) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1531272257522516036) (lf 1130507970141470742) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227913) (lf 7453340379872779288612) (lf 3227913) (lf 3227913))) (node (node (lf 50031738707987) (lf 8486529178191163850776) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224218816401005428890) (lf 8412697184591615311930) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364418639) (lf 1130525563669954602) (lf 69825364418639) (lf 69825364418639)) (node (lf 3408183) (lf 13959364688) (lf 3408183) (lf 3408183))) (node (node (lf 1008911880453079192) (lf 123153758814236) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15235326147) (lf 1008918475173527628) (lf 15235326147) (lf 15235326147)) (node (lf 15638257831) (lf 91268592222216) (lf 15638257831) (lf 15638257831)) (lf 3359091)))) (node (node (node (node (lf 548869) (lf 3539327) (lf 548869) (lf 548869)) (node (lf 55528894275589) (lf 837764095804915756) (lf 55528894275589) (lf 55528894275589)) (node (lf 14295801989) (lf 981901275455766612) (lf 14295801989) (lf 14295801989)) (node (lf 7181262891) (lf 8781559980984648679432) (lf 7181262891) (lf 7181262891))) (node (node (lf 112711552835717) (lf 1008911878976176192) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131685) (lf 8486457135990288580660) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 1117019159881777254) (lf 7449747535) (lf 7449747535)) (node (lf 206716307161192) (lf 792718202718519322) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14295670917) (lf 8264961083723387158552) (lf 14295670917) (lf 14295670917)) (node (lf 12148170899) (lf 119858981978166) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568553951382) (lf 1130531060154433562) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293463) (lf 909818390100131878) (lf 3293463) (lf 3293463))) (node (node (lf 4228128799) (lf 98964502642716) (lf 4228128799) (lf 4228128799)) (node (lf 69823216672799) (lf 918839884214009920) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332689952801) (lf 2007128) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227973) (lf 1071971067906162768) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597603) (lf 125351036682251) (lf 1597603) (lf 1597603)) (node (lf 125905692565637) (lf 8265105209906579554348) (lf 125905692565637) (lf 125905692565637)) (node (lf 1908933) (lf 119861129461846) (lf 1908933) (lf 1908933)) (node (lf 13503516619794991923246) (lf 114358605185036) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433745) (lf 119853881704455) (lf 1433745) (lf 1433745)) (node (lf 846773498580123812) (lf 125356405981236) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12396644407632502292496) (lf 1130517864806744072) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007261) (lf 1044919782925336602) (lf 2007261) (lf 2007261))) (node (node (lf 118208171548823) (lf 864774699795087384) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424633159703) (lf 100064014712886) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909840411) (lf 1130534359092019232) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244321) (lf 111062486171696) (lf 3244321) (lf 3244321))) (node (node (lf 14966579351) (lf 963875879145439260) (lf 14966579351) (lf 14966579351)) (node (lf 864796144030826654) (lf 9150566950839874437184) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1153045214430625952) (lf 1130517869235929162) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3359063))) (node (node (node (lf 1351813) (lf 12080734260) (lf 1351813) (lf 1351813)) (node (lf 1035927981531652258) (lf 136350985551916) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99739700883462732043010058) (lf 14362329174) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056439) (lf 91269531746326) (lf 2056439) (lf 2056439))) (node (node (lf 5435957257) (lf 1138794) (lf 5435957257) (lf 5435957257)) (node (lf 11879702699) (lf 9150422830154240180278) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 1130517865075179532) (lf 6107619411) (lf 6107619411)) (node (lf 3219847) (lf 7674701306558673305632) (lf 3219847) (lf 3219847))) (node (node (lf 10330573015638421454856) (lf 117657945423896) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1414164371814629418) (lf 8486421110491804434490) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101305045) (lf 1130514568285077542) (lf 15101305045) (lf 15101305045)) (node (lf 3309867) (lf 122058542137406) (lf 3309867) (lf 3309867))) (node (node (lf 87046200935750735069642768) (lf 116555346771996) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1153027620231151792) (lf 12885934144) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 125909316706469) (lf 7453115184498247565320) (lf 125909316706469) (lf 125909316706469)) (lf 3342687))) (node (node (node (lf 1253513) (lf 918836587893719098) (lf 1253513) (lf 1253513)) (node (lf 127555161325704) (lf 7527136372163099492404) (lf 127555161325704) (lf 127555161325704)) (node (lf 5167996941) (lf 1026943867457142880) (lf 5167996941) (lf 5167996941)) (node (lf 8121147495) (lf 909809594007109654) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 94568200896536) (lf 1812127763) (lf 1812127763)) (node (lf 11879702701) (lf 918834386655871030) (lf 11879702701) (lf 11879702701)) (node (lf 186922882998340) (lf 1130525562327777302) (lf 186922882998340) (lf 186922882998340)) (node (lf 3178765) (lf 999889283538681892) (lf 3178765) (lf 3178765))) (node (node (lf 85232590957989897410068490) (lf 1035911484293300248) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685107373) (lf 981886981804605498) (lf 12685107373) (lf 12685107373)) (node (lf 105785658223678075989245982) (lf 16845766704) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3391803) (lf 15972810840) (lf 3391803) (lf 3391803))) (node (node (lf 2617548835) (lf 125352782102556) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 1026932873683042380) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394278) (lf 7010555456314998652936) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3252619)))) (node (node (node (node (lf 548883) (lf 837753102903230488) (lf 548883) (lf 548883)) (node (lf 11611185315) (lf 8265060173910305767468) (lf 11611185315) (lf 11611185315)) (node (lf 125908377182341) (lf 9150593983432754987092) (lf 125908377182341) (lf 125908377182341)) (node (lf 876589) (lf 84671790792716) (lf 876589) (lf 876589))) (node (node (lf 918828891648401546) (lf 105561572507659) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3020251149) (lf 117659824472116) (lf 3020251149) (lf 3020251149)) (node (lf 14027448523) (lf 1130480481410842632) (lf 14027448523) (lf 14027448523)) (node (lf 1153058410315284712) (lf 10335485978) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 954862087250788484) (lf 819738703521300504) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12550824099) (lf 1008906379203444790) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769431) (lf 1130496975696117792) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162395) (lf 104465013653546) (lf 3162395) (lf 3162395))) (node (node (lf 6375596059) (lf 100062672109596) (lf 6375596059) (lf 6375596059)) (node (lf 96114251522628260181950494) (lf 8265096213702441074752) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1585320401457250336) (lf 16443572328) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3244363))) (node (node (node (lf 2483101701) (lf 819749699509993516) (lf 2483101701) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 981879283881033772) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1908873) (lf 123159664394326) (lf 1908873) (lf 1908873)) (node (lf 16040706222) (lf 855760900920426508) (lf 16040706222) (lf 16040706222))) (node (node (lf 1695883) (lf 14630871130) (lf 1695883) (lf 1695883)) (node (lf 846773498580074636) (lf 136351522422836) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1513262256791060496) (lf 1130525561388253192) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 69826438225983) (lf 7453232291282698944544) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 819742003801809042) (lf 918817893981454360) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 105015642841239) (lf 7527136375461634375738) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558295504352788506) (lf 16443015204) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195173) (lf 127555160834096) (lf 3195173) (lf 3195173))) (node (node (lf 35736342749213) (lf 12885426204) (lf 35736342749213) (lf 35736342749213)) (node (lf 1441187619047604256) (lf 123158187999296) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369789635) (lf 1130534361910591562) (lf 15369789635) (lf 15369789635)) (lf 3227993))) (node (node (node (lf 188423) (lf 837769595577647158) (lf 188423) (lf 188423)) (node (lf 11879637129) (lf 8043600170231632674868) (lf 11879637129) (lf 11879637129)) (node (lf 120410416455883) (lf 123159932829786) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056419) (lf 8560054944608236683286) (lf 2056419) (lf 2056419))) (node (node (lf 9731940489) (lf 810731499300290584) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 7896071254737473241142) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 1130488178931875862) (lf 14295916691) (lf 14295916691)) (node (lf 3293443) (lf 8560226086891635212320) (lf 3293443) (lf 3293443))) (node (node (lf 88520954929289) (lf 8412697165899917639704) (lf 88520954929289) (lf 88520954929289)) (node (lf 103916399583387) (lf 918836587021303866) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690034775) (lf 1130534359494672422) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260721) (lf 122058944790596) (lf 3260721) (lf 3260721))) (node (node (lf 123705863954585) (lf 117654858416156) (lf 123705863954585) (lf 123705863954585)) (node (lf 1153027620096835744) (lf 954875279644983372) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 1099004218327990436) (lf 675614716802023432) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3514795))) (node (node (node (lf 614411) (lf 102261695397895) (lf 614411) (lf 614411)) (node (lf 90068884478223274941366282) (lf 105565196386356) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082829) (lf 15033253984) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800663) (lf 87971265249306) (lf 8523800663) (lf 8523800663))) (node (node (lf 1728659) (lf 7084360455804573614104) (lf 1728659) (lf 1728659)) (node (lf 11879686289) (lf 8412670160794827784246) (lf 11879686289) (lf 11879686289)) (node (lf 1098999269653364932) (lf 1130494776270176282) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3293453) (lf 7453277330577507614758) (lf 3293453) (lf 3293453))) (node (node (lf 981871590588432522) (lf 136349643374616) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 864795044787683500) (lf 1008908579568877626) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 123710025162911) (lf 1130517867491098672) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211583) (lf 882809986475393086) (lf 3211583) (lf 3211583))) (node (node (lf 11208532131) (lf 868380) (lf 11208532131) (lf 11208532131)) (node (lf 11953868503918561476612) (lf 13691076684) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 197920146923622) (lf 104462731952136) (lf 197920146923622) (lf 197920146923622)) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 1116976279800709144) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 9150503889449974857772) (lf 125905692565667) (lf 125905692565667)) (node (lf 1761487) (lf 126458065109076) (lf 1761487) (lf 1761487)) (node (lf 1957999) (lf 91268860657676) (lf 1957999) (lf 1957999))) (node (node (lf 385041) (lf 1117004867103031372) (lf 385041) (lf 385041)) (node (lf 3020201997) (lf 119858847760436) (lf 3020201997) (lf 3020201997)) (node (lf 1695947) (lf 1130493675550572552) (lf 1695947) (lf 1695947)) (node (lf 2056411) (lf 855768597501820954) (lf 2056411) (lf 2056411))) (node (node (lf 47832447000599) (lf 102264782405656) (lf 47832447000599) (lf 47832447000599)) (node (lf 20669964338) (lf 8486529194683838267446) (lf 20669964338) (lf 20669964338)) (node (lf 53332287332377) (lf 1130507970812559392) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293467) (lf 127554758180906) (lf 3293467) (lf 3293467))) (node (node (lf 10805829787) (lf 864793387331960860) (lf 10805829787) (lf 10805829787)) (node (lf 106115691372719) (lf 9150539929242110165056) (lf 106115691372719) (lf 106115691372719)) (node (lf 141302345490593) (lf 1130514569895690302) (lf 141302345490593) (lf 141302345490593)) (lf 3244369))) (node (node (node (lf 4630814725) (lf 11543863340) (lf 4630814725) (lf 4630814725)) (node (lf 11745419427) (lf 123156845821996) (lf 11745419427) (lf 11745419427)) (node (lf 15638077577) (lf 125358687682646) (lf 15638077577) (lf 15638077577)) (node (lf 974899) (lf 936825694213242892) (lf 974899) (lf 974899))) (node (node (lf 927837191354318986) (lf 15033524320) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 4228259887) (lf 7527109351664846848054) (lf 4228259887) (lf 4228259887)) (node (lf 15101206733) (lf 1130491476795719692) (lf 15101206733) (lf 15101206733)) (node (lf 1720444884026638398) (lf 104464342564896) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 963870386419851410) (lf 8265096191712208519192) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 855784546461073558) (lf 8412580091001303466042) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 120410684874907) (lf 1130517866685792292) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211559) (lf 909823887658270768) (lf 3211559) (lf 3211559))) (node (node (lf 53328528777241) (lf 1026932871938015260) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691421873) (lf 1026926275271098432) (lf 106115691421873) (lf 106115691421873)) (node (lf 1035953273856082082) (lf 134705073340504) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3391835))) (node (node (node (lf 9739988966106397196292) (lf 981884783653765174) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637815461) (lf 7084387492795500675124) (lf 15637815461) (lf 15637815461)) (node (lf 981897982156300426) (lf 1026940570264436826) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1859763) (lf 111060741341206) (lf 1859763) (lf 1859763))) (node (node (lf 10805715081) (lf 10200776728) (lf 10805715081) (lf 10805715081)) (node (lf 16040452263) (lf 864791191127326774) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 1130496975025029142) (lf 14698569923) (lf 14698569923)) (node (lf 3547567) (lf 7453232293481722200100) (lf 3547567) (lf 3547567))) (node (node (lf 50029859676187) (lf 8412724187497681911832) (lf 50029859676187) (lf 50029859676187)) (node (lf 102816351084699) (lf 8043744288718243676218) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701911) (lf 1130507971483648042) (lf 69825498701911) (lf 69825498701911)) (node (lf 3424565) (lf 13556711498) (lf 3424565) (lf 3424565))) (node (node (lf 123708011454617) (lf 119855223881756) (lf 123708011454617) (lf 123708011454617)) (node (lf 6644392003) (lf 8412724216084984234060) (lf 6644392003) (lf 6644392003)) (node (lf 13208400242012188368994) (lf 8559982879317617229832) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3309929))) (node (node (node (lf 1663115) (lf 1116994971498381370) (lf 1663115) (lf 1663115)) (node (lf 102815948431523) (lf 8412634130898297126964) (lf 102815948431523) (lf 102815948431523)) (node (lf 990906280989769924) (lf 126459138850916) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16712130775) (lf 7453223280784909303834) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013756563) (lf 8412526029114077249560) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 8412679167994082541622) (lf 1466419) (lf 1466419)) (node (lf 12618104422856315822162) (lf 1130507970409906202) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3244303) (lf 114360350015526) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236557) (lf 837768490630152220) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244511) (lf 12483117114) (lf 35738356244511) (lf 35738356244511)) (node (lf 8265145767599913156766) (lf 16443228222) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3350935) (lf 936853182003937342) (lf 3350935) (lf 3350935))) (node (node (lf 11476983971) (lf 7527082324569524437036) (lf 11476983971) (lf 11476983971)) (node (lf 14295802051) (lf 13691240524) (lf 14295802051) (lf 14295802051)) (node (lf 16712016103) (lf 122054918258696) (lf 16712016103) (lf 16712016103)) (lf 3187075))))) (node (node (node (node (node (lf 90117) (lf 3408255) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 100067101294636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14295867589) (lf 9150548947436481200212) (lf 14295867589) (lf 14295867589)) (node (lf 2040041) (lf 7674755336560062316552) (lf 2040041) (lf 2040041))) (node (node (lf 81000833945388945089052676) (lf 981890281211904064) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 837764100167843978) (lf 8043735278220454035508) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1695823) (lf 15435907174) (lf 1695823) (lf 1695823)) (node (lf 1117028512710705334) (lf 7453250302382673575962) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12147957893) (lf 7084369463003828371480) (lf 12147957893) (lf 12147957893)) (node (lf 12282405043) (lf 8265123229802647207990) (lf 12282405043) (lf 12282405043)) (node (lf 16577716439) (lf 137999044771866) (lf 16577716439) (lf 16577716439)) (node (lf 3211543) (lf 7453340380972290916390) (lf 3211543) (lf 3211543))) (node (node (lf 1302559) (lf 1026919677798285340) (lf 1302559) (lf 1302559)) (node (lf 69823216705591) (lf 7822338327135587500096) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 16845979722) (lf 1843297) (lf 1843297)) (node (lf 3522881) (lf 999910174259609674) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597579) (lf 105562444922908) (lf 1597579) (lf 1597579)) (node (lf 15369412773) (lf 116559775957036) (lf 15369412773) (lf 15369412773)) (node (lf 15503909059) (lf 1117009264277127252) (lf 15503909059) (lf 15503909059)) (node (lf 69826438324271) (lf 104463000387596) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 81605370723245044590002182) (lf 1008923973604081750) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 123157382692916) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 16845438984) (lf 16040845519) (lf 16040845519)) (node (lf 2105589) (lf 909811793030365210) (lf 2105589) (lf 2105589))) (node (node (lf 100615582834835) (lf 8412580072309605793816) (lf 100615582834835) (lf 100615582834835)) (node (lf 1499191) (lf 126456051843126) (lf 1499191) (lf 1499191)) (node (lf 12691900407449987498008) (lf 137999447425056) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3522845) (lf 909820589123387434) (lf 3522845) (lf 3522845))) (node (node (lf 12819095707) (lf 1116994970222805020) (lf 12819095707) (lf 12819095707)) (node (lf 864796144299327662) (lf 8265123235300205346880) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1153045214564941984) (lf 1103512763341062206) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3424597))) (node (node (node (lf 1155205) (lf 981883684142137396) (lf 1155205) (lf 1155205)) (node (lf 15503646887) (lf 11543593004) (lf 15503646887) (lf 15503646887)) (node (lf 58829979623499) (lf 14362165334) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007267) (lf 7453205264187376533526) (lf 2007267) (lf 2007267))) (node (node (lf 5435957261) (lf 15435874311) (lf 5435957261) (lf 5435957261)) (node (lf 4228243495) (lf 8412553067204515938358) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 16845471756) (lf 1728595) (lf 1728595)) (node (lf 3162371) (lf 127554087092256) (lf 3162371) (lf 3162371))) (node (node (lf 48930482233353) (lf 8265105198911463276568) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076653868811560468630) (lf 8043699252721969889338) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305051) (lf 16443031590) (lf 15101305051) (lf 15101305051)) (node (lf 3195179) (lf 111063425695806) (lf 3195179) (lf 3195179))) (node (node (lf 53330676293657) (lf 981901273039798300) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557105825) (lf 12885770304) (lf 106115557105825) (lf 106115557105825)) (node (lf 7047258149) (lf 1103512765488545886) (lf 7047258149) (lf 7047258149)) (lf 3244383))) (node (node (node (lf 10268844169) (lf 1116992772475125814) (lf 10268844169) (lf 10268844169)) (node (lf 1044931881714614408) (lf 8412553066105004310580) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 44535388921869) (lf 136354072559706) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007253) (lf 855766398478565398) (lf 2007253) (lf 2007253))) (node (node (lf 14027202705) (lf 7895981166252251250712) (lf 14027202705) (lf 14027202705)) (node (lf 1369121227842879504) (lf 8265060179407863906358) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 186922882998354) (lf 1130514567211335702) (lf 186922882998354) (lf 186922882998354)) (node (lf 3260681) (lf 855774095059959844) (lf 3260681) (lf 3260681))) (node (node (lf 85231410240267290920763402) (lf 1026904285038542872) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9224227823600260169882) (lf 981886980462428218) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 105784551419033653416149022) (lf 1130531061228175402) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424567) (lf 122059750096976) (lf 3424567) (lf 3424567))) (node (node (lf 1008911880453079184) (lf 1035953265466703900) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1663171) (lf 1026932872340865100) (lf 1663171) (lf 1663171)) (node (lf 16040911075) (lf 7453232278088559411208) (lf 16040911075) (lf 16040911075)) (lf 3391859)))) (node (node (node (node (lf 286727) (lf 83572212072472) (lf 286727) (lf 286727)) (node (lf 10773132750418740527108) (lf 7822284272944942678060) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15369543813) (lf 8412724220483030745172) (lf 15369543813) (lf 15369543813)) (node (lf 61030076604459) (lf 936823495189987336) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 774698310208405636) (lf 1026926277485690944) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941055131661) (lf 116560312827956) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 16643981418) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161176) (lf 104463939911706) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 98966248243332) (lf 8412535036313332006936) (lf 98966248243332) (lf 98966248243332)) (node (lf 12550856883) (lf 9150566945342316298294) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348821) (lf 1130534358689366042) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326231) (lf 8191264187117543702566) (lf 3326231) (lf 3326231))) (node (node (lf 6375612447) (lf 837769590141796380) (lf 6375612447) (lf 6375612447)) (node (lf 96111964126363120197550110) (lf 112163071557696) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332287299617) (lf 2056280) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342661) (lf 8560289163674697580624) (lf 3342661) (lf 3342661)))) (node (node (node (lf 873787397950750852) (lf 1138716) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 8412526040113556504708) (lf 963864885371519020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613961) (lf 9150566962934502342742) (lf 1613961) (lf 1613961)) (node (lf 16040902862) (lf 9395961868) (lf 16040902862) (lf 16040902862))) (node (node (lf 1695889) (lf 119856096428122) (lf 1695889) (lf 1695889)) (node (lf 792728653582860428) (lf 1026919679543509044) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1513254010252525584) (lf 134699301928968) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2007229) (lf 1071941381092212762) (lf 2007229) (lf 2007229))) (node (node (lf 118209782161559) (lf 7822338305145354944536) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437512784544503578662) (lf 136351656640566) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558297154224275530) (lf 1130494776941264932) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277089) (lf 114361021104176) (lf 3277089) (lf 3277089))) (node (node (lf 14966841503) (lf 981890277923356700) (lf 14966841503) (lf 14966841503)) (node (lf 860289795624386718) (lf 981890280339488832) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6913040483) (lf 138002265997386) (lf 6913040483) (lf 6913040483)) (lf 3408215))) (node (node (node (lf 1613957) (lf 98964502642699) (lf 1613957) (lf 1613957)) (node (lf 11879637157) (lf 11543756844) (lf 11879637157) (lf 11879637157)) (node (lf 99740291179273090748661770) (lf 1117010363788755030) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023651) (lf 7453232285785140805654) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 9329164394) (lf 3288604689) (lf 3288604689)) (node (lf 11879702695) (lf 837769594705231926) (lf 11879702695) (lf 11879702695)) (node (lf 14430150867) (lf 1103503963892465676) (lf 14430150867) (lf 14430150867)) (node (lf 3227907) (lf 855771896036704288) (lf 3227907) (lf 3227907))) (node (node (lf 1261056276323049480) (lf 9150548914451132366872) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 1414164371814629402) (lf 918836585679126586) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101305037) (lf 1130517866820010022) (lf 15101305037) (lf 15101305037)) (node (lf 3178801) (lf 127556100358206) (lf 3178801) (lf 3178801))) (node (node (lf 87046201075363972919820304) (lf 14227767324) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1153027620231151776) (lf 1116998269160849472) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1099005867797004484) (lf 6493929528659879837704) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3408225))) (node (node (node (lf 106507) (lf 981886979388424199) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 7822284277342989189172) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 125359358771296) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147479) (lf 8191264178321450680342) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237139) (lf 9150359763266782461976) (lf 1237139) (lf 1237139)) (node (lf 106114751783085) (lf 112162400469046) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832804051) (lf 1130534358420930582) (lf 14832804051) (lf 14832804051)) (node (lf 3195149) (lf 93469628776486) (lf 3195149) (lf 3195149))) (node (node (lf 120409073901723) (lf 126454038577176) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953559221) (lf 1008908578226700346) (lf 12953559221) (lf 12953559221)) (node (lf 123710025195735) (lf 1130507971886301232) (lf 123710025195735) (lf 123710025195735)) (node (lf 3440955) (lf 127558247841886) (lf 3440955) (lf 3440955))) (node (node (lf 2885984291) (lf 126450951569436) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 1035940071595622476) (lf 15235375299) (lf 15235375299)) (node (lf 1908841) (lf 7453277314084833198088) (lf 1908841) (lf 1908841)) (lf 3375481)))) (node (node (node (node (lf 548899) (lf 864774695634010119) (lf 548899) (lf 548899)) (node (lf 12148056227) (lf 8412634126500250615852) (lf 12148056227) (lf 12148056227)) (node (lf 1695939) (lf 1026937270387376212) (lf 1695939) (lf 1695939)) (node (lf 827469) (lf 7453178237092054122508) (lf 827469) (lf 827469))) (node (node (lf 918828891447050372) (lf 105562445430848) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941055082509) (lf 8265123228703135580212) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712335) (lf 1130485978969063432) (lf 1712335) (lf 1712335)) (node (lf 140754200477940) (lf 122056126218266) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 116560313335940) (lf 7084387477402337886232) (lf 116560313335940) (lf 116560313335940)) (node (lf 12550824083) (lf 123157516910646) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348761) (lf 1130500274231050272) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195163) (lf 111062083518506) (lf 3195163) (lf 3195163))) (node (node (lf 4228112407) (lf 12214255644) (lf 4228112407) (lf 4228112407)) (node (lf 106115691405495) (lf 8412670166292385923136) (lf 106115691405495) (lf 106115691405495)) (node (lf 1585320401054597152) (lf 16443621486) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3293515))) (node (node (node (lf 4630585349) (lf 981879286095626284) (lf 4630585349) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 119858310889516) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15638077637) (lf 9150593984532266614870) (lf 15638077637) (lf 15638077637)) (node (lf 131407076245678) (lf 8560145011103226118156) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433759) (lf 1117012563684425818) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 12080627764) (lf 1433647) (lf 1433647)) (node (lf 14027448525) (lf 1130534357481406472) (lf 14027448525) (lf 14027448525)) (node (lf 1720444884563640414) (lf 7674593220167616217120) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 963857191877664914) (lf 112160387203096) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 100617327796375) (lf 7822284280641524072506) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245066955) (lf 16845668388) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227941) (lf 7453340386469849055280) (lf 3227941) (lf 3227941))) (node (node (lf 53328528793629) (lf 1116998268757737500) (lf 53328528793629) (lf 53328528793629)) (node (lf 175926223028272) (lf 9150593972437638709312) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789603) (lf 1103503968455868496) (lf 15369789603) (lf 15369789603)) (lf 3277145))) (node (node (node (lf 319495) (lf 864791193341919286) (lf 319495) (lf 319495)) (node (lf 15637815463) (lf 100067638165556) (lf 15637815463) (lf 15637815463)) (node (lf 120410282221763) (lf 9150593986731289870426) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056403) (lf 7453277321781414592534) (lf 2056403) (lf 2056403))) (node (node (lf 10805715085) (lf 963853888912588824) (lf 10805715085) (lf 10805715085)) (node (lf 12819226795) (lf 8043645207327418089526) (lf 12819226795) (lf 12819226795)) (node (lf 14698602707) (lf 1130491477466808342) (lf 14698602707) (lf 14698602707)) (node (lf 3318163) (lf 1044923081460219936) (lf 3318163) (lf 3318163))) (node (node (lf 10805780617) (lf 119856968712216) (lf 10805780617) (lf 10805780617)) (node (lf 105015911276715) (lf 116560715481146) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034767) (lf 1130500274902138922) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309873) (lf 127556503011396) (lf 3309873) (lf 3309873))) (node (node (lf 123708011454623) (lf 14362001436) (lf 123708011454623) (lf 123708011454623)) (node (lf 1597507) (lf 117661435084876) (lf 1597507) (lf 1597507)) (node (lf 1099005867796758692) (lf 84671522357256) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3539297))) (node (node (node (lf 1155211) (lf 102263910383674) (lf 1155211) (lf 1155211)) (node (lf 90068884532267570048622602) (lf 9150449850652492824628) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112713566560397) (lf 136354475212896) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800631) (lf 7010483408616565243930) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403111059) (lf 7527082313574408159256) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766673) (lf 954863183674900534) (lf 106114751766673) (lf 106114751766673)) (node (lf 1761367) (lf 1130496975293464602) (lf 1761367) (lf 1761367)) (node (lf 3326221) (lf 104464745218086) (lf 3326221) (lf 3326221))) (node (node (lf 981886983952621706) (lf 10201579544) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1564735) (lf 125356808634426) (lf 1564735) (lf 1564735)) (node (lf 122610245099727) (lf 138000521166896) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244351) (lf 8781532989073698357310) (lf 3244351) (lf 3244351))) (node (node (lf 11476967587) (lf 16643981340) (lf 11476967587) (lf 11476967587)) (node (lf 11953940561512599404548) (lf 1117004865827848268) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 197920146923620) (lf 111059801817096) (lf 197920146923620) (lf 197920146923620)) (lf 3473785)))) (node (node (node (node (lf 1335429) (lf 83572212875288) (lf 1335429) (lf 1335429)) (node (lf 12148121765) (lf 7896161321232462676012) (lf 12148121765) (lf 12148121765)) (node (lf 1892559) (lf 14227947604) (lf 1892559) (lf 1892559)) (node (lf 69826438324327) (lf 7453232280287582666764) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 647185) (lf 963886877818667092) (lf 647185) (lf 647185)) (node (lf 97318390292645) (lf 9150566944242804670516) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 1130494775062216712) (lf 14966972619) (lf 14966972619)) (node (lf 2056379) (lf 8191210137324945391642) (lf 2056379) (lf 2056379))) (node (node (lf 84022336846697872777953286) (lf 837753102030815256) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 169328347856932) (lf 1026920777712959542) (lf 169328347856932) (lf 169328347856932)) (node (lf 66526426865689) (lf 1130514567882424352) (lf 66526426865689) (lf 66526426865689)) (node (lf 3375389) (lf 7453340383171314171946) (lf 3375389) (lf 3375389))) (node (node (lf 10805829783) (lf 918836583665713180) (lf 10805829783) (lf 10805829783)) (node (lf 106115691372703) (lf 954868682575216704) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709890896033) (lf 1130517868430622782) (lf 123709890896033) (lf 123709890896033)) (lf 3260753))) (node (node (node (lf 9463472261) (lf 94567329153068) (lf 9463472261) (lf 9463472261)) (node (lf 12282290339) (lf 1026915280154820652) (lf 12282290339) (lf 12282290339)) (node (lf 127557309071496) (lf 1026938371241181270) (lf 127557309071496) (lf 127557309071496)) (node (lf 679987) (lf 8781587004781436207116) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 1117015862219309152) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 7822257256844736544822) (lf 7449485359) (lf 7449485359)) (node (lf 14027432081) (lf 1130493675819008012) (lf 14027432081) (lf 14027432081)) (node (lf 17249018081) (lf 111061412429856) (lf 17249018081) (lf 17249018081))) (node (node (lf 1253401) (lf 116558433779736) (lf 1253401) (lf 1253401)) (node (lf 1107989974220161190) (lf 864793390150582330) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224371956933029675210) (lf 1130525563267301412) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227943) (lf 8191264192615101841456) (lf 3227943) (lf 3227943))) (node (node (lf 35736342732817) (lf 112157300195356) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115691421857) (lf 125357211287616) (lf 106115691421857) (lf 106115691421857)) (node (lf 1876069) (lf 138003608223832) (lf 1876069) (lf 1876069)) (lf 3440987))) (node (node (node (lf 1188959098322862084) (lf 1008906381418037302) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15637717129) (lf 7527109350565335220276) (lf 15637717129) (lf 15637717129)) (node (lf 981897982089117834) (lf 1035947768177016922) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1728691) (lf 114359276273686) (lf 1728691) (lf 1728691))) (node (node (lf 11879456905) (lf 1116976278524887064) (lf 11879456905) (lf 11879456905)) (node (lf 16040583343) (lf 105565330604086) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 1130500273559961622) (lf 14698569875) (lf 14698569875)) (node (lf 3383707) (lf 792723700276658212) (lf 3383707) (lf 3383707))) (node (node (lf 50029725442067) (lf 123155503644696) (lf 50029725442067) (lf 50029725442067)) (node (lf 9224227824150620029098) (lf 117660227125306) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909938767) (lf 1130514568553513002) (lf 52232909938767) (lf 52232909938767)) (node (lf 3506485) (lf 122059347443786) (lf 3506485) (lf 3506485))) (node (node (lf 123708011454609) (lf 1026943867054456860) (lf 123708011454609) (lf 123708011454609)) (node (lf 1614019) (lf 1008918473831350348) (lf 1614019) (lf 1614019)) (node (lf 108203214782563847118798886) (lf 87970057289736) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244399))) (node (node (node (lf 1155085) (lf 102263037575175) (lf 1155085) (lf 1155085)) (node (lf 102816082649251) (lf 918833287144243252) (lf 102816082649251) (lf 102816082649251)) (node (lf 936861435992506508) (lf 15301689444) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16712130743) (lf 91269800181786) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 98966247473176) (lf 14161240211) (lf 14161240211)) (node (lf 3691421747) (lf 8486466144289054965814) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 1130511268944838682) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260687) (lf 11140792358) (lf 3260687) (lf 3260687))) (node (node (lf 156132798865434) (lf 864790088797028380) (lf 156132798865434) (lf 156132798865434)) (node (lf 69823350956091) (lf 102263037968442) (lf 69823350956091) (lf 69823350956091)) (node (lf 1008928926708973726) (lf 16845881406) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3375425) (lf 8191291221909447508030) (lf 3375425) (lf 3375425))) (node (node (lf 12013854883) (lf 8412526040109193527340) (lf 12013854883) (lf 12013854883)) (node (lf 15369543875) (lf 1117004866230616140) (lf 15369543875) (lf 15369543875)) (node (lf 1908967) (lf 127552476479496) (lf 1908967) (lf 1908967)) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 3441023) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 7527109346167288709164) (lf 1351717) (lf 1351717)) (node (lf 15369609413) (lf 119860995244116) (lf 15369609413) (lf 15369609413)) (node (lf 7449960523) (lf 909801897425715208) (lf 7449960523) (lf 7449960523))) (node (node (lf 81000834017446539126980612) (lf 1008911876090232839) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 837765199679471754) (lf 8265096207105371308084) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5436465227) (lf 136354877866086) (lf 5436465227) (lf 5436465227)) (node (lf 2039929) (lf 765696604954247194) (lf 2039929) (lf 2039929))) (node (node (lf 14295441541) (lf 7527091320773662916632) (lf 14295441541) (lf 14295441541)) (node (lf 12550840499) (lf 8486484158687564480566) (lf 12550840499) (lf 12550840499)) (node (lf 14967038103) (lf 1103503964831989786) (lf 14967038103) (lf 14967038103)) (node (lf 3227927) (lf 8781505954281794551846) (lf 3227927) (lf 3227927))) (node (node (lf 2214846491) (lf 12080021532) (lf 2214846491) (lf 2214846491)) (node (lf 69823216705567) (lf 8265060184905422045248) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690018385) (lf 16443375696) (lf 53332690018385) (lf 53332690018385)) (node (lf 3547567) (lf 1071967769371279434) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 116557561364508) (lf 1335443) (lf 1335443)) (node (lf 15369281669) (lf 9150539918246993887276) (lf 15369281669) (lf 15369281669)) (node (lf 126458200178882) (lf 8412697199984778100822) (lf 126458200178882) (lf 126458200178882)) (node (lf 69826438291535) (lf 107761535320076) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1187979) (lf 1008926172627337306) (lf 1187979) (lf 1187979)) (node (lf 103915728511117) (lf 1008905281033994292) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712209) (lf 1130507969201946632) (lf 1712209) (lf 1712209)) (node (lf 2105565) (lf 8560199061995336056858) (lf 2105565) (lf 2105565))) (node (node (lf 118207768879251) (lf 8486367048604578218008) (lf 118207768879251) (lf 118207768879251)) (node (lf 30239992635415) (lf 1035927978309894198) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691900407449987481624) (lf 1103503965234642976) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3178785) (lf 999892582073565226) (lf 3178785) (lf 3178785))) (node (node (lf 14966579355) (lf 102263037575196) (lf 14966579355) (lf 14966579355)) (node (lf 864796144299327646) (lf 8412697187890150195264) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 9445746397716005126304) (lf 1130534361105285182) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3490133))) (node (node (node (lf 11074117765) (lf 12080021511) (lf 11074117765) (lf 11074117765)) (node (lf 127005875298467) (lf 1116987273641803820) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979639883) (lf 117656200757334) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007251) (lf 720658409657204758) (lf 2007251) (lf 2007251))) (node (node (lf 2214731785) (lf 15435874315) (lf 2214731785) (lf 2214731785)) (node (lf 7449468967) (lf 837769593363054646) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 1130507969470382092) (lf 5839167571) (lf 5839167571)) (node (lf 3187075) (lf 130852622024736) (lf 3187075) (lf 3187075))) (node (node (lf 1261056276323049494) (lf 8412679151501408124952) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 1531963) (lf 8265060181606887161914) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 16845684774) (lf 14832853205) (lf 14832853205)) (node (lf 3244331) (lf 114361960628286) (lf 3244331) (lf 3244331))) (node (node (lf 53330676293649) (lf 1008922871206674460) (lf 53330676293649) (lf 53330676293649)) (node (lf 141300197630113) (lf 105561572851776) (lf 141300197630113) (lf 141300197630113)) (node (lf 57731139018789) (lf 1130534363252768862) (lf 57731139018789) (lf 57731139018789)) (lf 3277151))) (node (node (node (lf 10268844169) (lf 100064887291958) (lf 10268844169) (lf 10268844169)) (node (lf 127554490237064) (lf 102266661453876) (lf 127554490237064) (lf 127554490237064)) (node (lf 5167996997) (lf 14630764634) (lf 5167996997) (lf 5167996997)) (node (lf 2007221) (lf 8191210135125922136086) (lf 2007221) (lf 2007221))) (node (node (lf 7674638256168252833928) (lf 8412490000317058220056) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11215908654132681342992) (lf 8412634131997808754742) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1531272257522516036) (lf 1130517865746268182) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293449) (lf 8781505953182282924068) (lf 3293449) (lf 3293449))) (node (node (lf 85232590831888008332066826) (lf 125354526933016) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559227) (lf 119859250413626) (lf 12953559227) (lf 12953559227)) (node (lf 105785658228184424664121374) (lf 1130534359763107882) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522871) (lf 14898937944) (lf 3522871) (lf 3522871))) (node (node (lf 1008911880453030032) (lf 125351439925276) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1728707) (lf 125358016593996) (lf 1728707) (lf 1728707)) (node (lf 16577847527) (lf 93467615510536) (lf 16577847527) (lf 16577847527)) (lf 3506547)))) (node (node (node (node (lf 155659) (lf 774702708119928856) (lf 155659) (lf 155659)) (node (lf 10773348923200854310916) (lf 105564659515436) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377247941) (lf 1008922871877861460) (lf 125908377247941) (lf 125908377247941)) (node (lf 876645) (lf 7453160222693544607756) (lf 876645) (lf 876645))) (node (node (lf 918813498284261508) (lf 12886040640) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288703019) (lf 954862085505450036) (lf 3288703019) (lf 3288703019)) (node (lf 7449731147) (lf 1032298) (lf 7449731147) (lf 7449731147)) (node (lf 206716307046488) (lf 111061009776666) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 116558434287748) (lf 819738702179123224) (lf 116558434287748) (lf 116558434287748)) (node (lf 12282388643) (lf 981884782781349942) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882133) (lf 1130493677161185312) (lf 66526426882133) (lf 66526426882133)) (node (lf 3424537) (lf 7453277332776530870314) (lf 3424537) (lf 3424537))) (node (node (lf 2080595991) (lf 864791188308672540) (lf 2080595991) (lf 2080595991)) (node (lf 96114251527134608856825886) (lf 9150503900445091135552) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1585320401457315920) (lf 16443490398) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162443) (lf 1044957166320730200) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1089541) (lf 136348770959388) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 117659287601196) (lf 56628540203047) (lf 56628540203047)) (node (lf 1908945) (lf 981902374967394390) (lf 1908945) (lf 1908945)) (node (lf 16040902830) (lf 127552744914956) (lf 16040902830) (lf 16040902830))) (node (node (lf 1302667) (lf 14630469639) (lf 1302667) (lf 1302667)) (node (lf 846773498580123788) (lf 126455917625396) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12396644407632502292496) (lf 137997836812296) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1810621) (lf 7453223284083444187168) (lf 1810621) (lf 1810621))) (node (node (lf 118209782145171) (lf 8265060162915189489688) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512784544503578646) (lf 12214845494) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224275482) (lf 1130496975964553252) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326241) (lf 11811881008) (lf 3326241) (lf 3326241))) (node (node (lf 8191210140627843104918) (lf 1026926274868150300) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1581121) (lf 8412724209487914467392) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 1130525565817438282) (lf 7181492323) (lf 7181492323)) (lf 3490135))) (node (node (node (lf 13221798021) (lf 98965375664180) (lf 13221798021) (lf 13221798021)) (node (lf 11208532105) (lf 7084369478396991160372) (lf 11208532105) (lf 11208532105)) (node (lf 99740291233317385855918090) (lf 8412724223781565628506) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023635) (lf 7453250300183650320406) (lf 2023635) (lf 2023635))) (node (node (lf 5436088337) (lf 16644137080) (lf 5436088337) (lf 5436088337)) (node (lf 12819243183) (lf 7527136373262611120182) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 1130525561656688652) (lf 14698586323) (lf 14698586323)) (node (lf 3252619) (lf 8191210140623480274976) (lf 3252619) (lf 3252619))) (node (node (lf 10805780631) (lf 963853891597418520) (lf 10805780631) (lf 10805780631)) (node (lf 1414164371814563866) (lf 112162668904506) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832804045) (lf 137999850078246) (lf 14832804045) (lf 14832804045)) (node (lf 3211569) (lf 111063828348996) (lf 3211569) (lf 3211569))) (node (node (lf 87046201075363972919787536) (lf 116556688949276) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 9445602264933595480224) (lf 8265096220299510841420) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1099005867797004452) (lf 82472499068936) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3440993))) (node (node (node (lf 221195) (lf 981886982677020730) (lf 221195) (lf 221195)) (node (lf 58827831877675) (lf 8043645206227906461748) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436448781) (lf 1026943868799320160) (lf 5436448781) (lf 5436448781)) (node (lf 8121147447) (lf 8781559988681230073878) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269907) (lf 774702707247513624) (lf 1269907) (lf 1269907)) (node (lf 12953460911) (lf 918834387998048310) (lf 12953460911) (lf 12953460911)) (node (lf 14295916741) (lf 1130491477735243802) (lf 14295916741) (lf 14295916741)) (node (lf 3244301) (lf 7453250308979743342630) (lf 3244301) (lf 3244301))) (node (node (lf 120409073868947) (lf 10201415704) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953559213) (lf 123157785346106) (lf 12953559213) (lf 12953559213)) (node (lf 123710025195679) (lf 1130514568956166192) (lf 123710025195679) (lf 123710025195679)) (node (lf 3506491) (lf 130856782774366) (lf 3506491) (lf 3506491))) (node (node (lf 2886000675) (lf 15435874332) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 126457528238156) (lf 1613893) (lf 1613893)) (node (lf 66527500755045) (lf 792708307113869320) (lf 66527500755045) (lf 66527500755045)) (lf 3408249)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981868290979348504) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369281699) (lf 918828889097732140) (lf 15369281699) (lf 15369281699)) (node (lf 1761475) (lf 125358553464916) (lf 1761475) (lf 1761475)) (node (lf 827437) (lf 693631314334793740) (lf 827437) (lf 827437))) (node (node (lf 139271) (lf 981896878281670732) (lf 139271) (lf 139271)) (node (lf 3288703013) (lf 8412697181293080428596) (lf 3288703013) (lf 3288703013)) (node (lf 14966989007) (lf 1130488177992351752) (lf 14966989007) (lf 14966989007)) (node (lf 136905708437736) (lf 130852219371546) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 116560313385092) (lf 8412553050711841521688) (lf 116560313385092) (lf 116560313385092)) (node (lf 1482805) (lf 9150593966940080570422) (lf 1482805) (lf 1482805)) (node (lf 66526426882073) (lf 16442982432) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244315) (lf 11409227818) (lf 3244315) (lf 3244315))) (node (node (lf 6375596055) (lf 1116992771199516700) (lf 6375596055) (lf 6375596055)) (node (lf 106115691405487) (lf 954868681233039424) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025212065) (lf 16846274670) (lf 123710025212065) (lf 123710025212065)) (lf 3178833))) (node (node (node (lf 2483134469) (lf 1035922481624170540) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912193109417990) (lf 8412724198492798189612) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027366537) (lf 8486529212276024311894) (lf 14027366537) (lf 14027366537)) (node (lf 131407076245678) (lf 7674755338759085572108) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695903) (lf 119856096591962) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 1116991672091082804) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573325) (lf 1130485979237498892) (lf 123709085573325) (lf 123709085573325)) (node (lf 1720444884563640382) (lf 93469226123296) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 963870386017198226) (lf 9150503878454858579992) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 105015642742935) (lf 8043645209526441345082) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066907) (lf 1130507971080994852) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309861) (lf 8560145030894435418160) (lf 3309861) (lf 3309861))) (node (node (lf 35736342749209) (lf 105561572507676) (lf 35736342749209) (lf 35736342749209)) (node (lf 175926223028256) (lf 1008911878103760960) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007363) (lf 1130525566220091472) (lf 15504007363) (lf 15504007363)) (lf 3342681))) (node (node (node (lf 1122313) (lf 918834388870463542) (lf 1122313) (lf 1122313)) (node (lf 15637733513) (lf 9150404814656219037748) (lf 15637733513) (lf 15637733513)) (node (lf 8043708269824413548682) (lf 1008926171754922074) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056371) (lf 792716003695263766) (lf 2056371) (lf 2056371))) (node (node (lf 11879456909) (lf 1008889885857382424) (lf 11879456909) (lf 11879456909)) (node (lf 16040452267) (lf 8265006136212335362102) (lf 16040452267) (lf 16040452267)) (node (lf 14430134467) (lf 1130493676490096662) (lf 14430134467) (lf 14430134467)) (node (lf 3449251) (lf 8560289137286418513952) (lf 3449251) (lf 3449251))) (node (node (lf 87971199107208) (lf 9150566928849641881624) (lf 87971199107208) (lf 87971199107208)) (node (lf 105015911276699) (lf 9150539925943575281722) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701915) (lf 16443064362) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375413) (lf 130855037943876) (lf 3375413) (lf 3375413))) (node (node (lf 106113677861009) (lf 119853881704476) (lf 106113677861009) (lf 106113677861009)) (node (lf 5033730115) (lf 119860458373196) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 7453178234893030866952) (lf 1892455) (lf 1892455)) (lf 3457383))) (node (node (node (lf 1269899) (lf 12482723847) (lf 1269899) (lf 1269899)) (node (lf 90068884532267569981440010) (lf 864790092957876276) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724033677) (lf 15033417824) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798679) (lf 7453205266386399789082) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013723795) (lf 8043591147639215128600) (lf 12013723795) (lf 12013723795)) (node (lf 12953460881) (lf 116560447045686) (lf 12953460881) (lf 12953460881)) (node (lf 52232775721043) (lf 1130500273828397082) (lf 52232775721043) (lf 52232775721043)) (node (lf 3162383) (lf 107763280150566) (lf 3162383) (lf 3162383))) (node (node (lf 981886983751221386) (lf 94565113888796) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 35738356244535) (lf 1026922978078392378) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245099679) (lf 1130525564072607792) (lf 122610245099679) (lf 122610245099679)) (node (lf 3277119) (lf 909831584239665214) (lf 3277119) (lf 3277119))) (node (node (lf 12013838499) (lf 1032220) (lf 12013838499) (lf 12013838499)) (node (lf 11953940565911115702276) (lf 112158642618444) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15638257893) (lf 114358336749576) (lf 15638257893) (lf 15638257893)) (lf 3506553)))) (node (node (node (node (lf 1597573) (lf 94567328481308) (lf 1597573) (lf 1597573)) (node (lf 11611185285) (lf 8412670155297269645356) (lf 11611185285) (lf 11611185285)) (node (lf 1892567) (lf 116556689129556) (lf 1892567) (lf 1892567)) (node (lf 61030076833871) (lf 93467883945996) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 385055) (lf 981901276328181844) (lf 385055) (lf 385055)) (node (lf 97318390292621) (lf 981883683269722164) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 1130496974085505032) (lf 16040714443) (lf 16040714443)) (node (lf 2105595) (lf 8781505947684724785178) (lf 2105595) (lf 2105595))) (node (node (lf 84023517438318590189256710) (lf 7822284261949826400280) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 20669964324) (lf 125356540198966) (lf 20669964324) (lf 20669964324)) (node (lf 66526963769369) (lf 1103496268653133856) (lf 66526963769369) (lf 66526963769369)) (node (lf 3391773) (lf 855777393594843178) (lf 3391773) (lf 3391773))) (node (node (lf 12819112095) (lf 954865381221548060) (lf 12819112095) (lf 12819112095)) (node (lf 105015911309487) (lf 8412679173491640680512) (lf 105015911309487) (lf 105015911309487)) (node (lf 141302345375905) (lf 138001460691006) (lf 141302345375905) (lf 141302345375905)) (lf 3342673))) (node (node (node (lf 1122437) (lf 819754097556504628) (lf 1122437) (lf 1122437)) (node (lf 15503515811) (lf 125355869110316) (lf 15503515811) (lf 15503515811)) (node (lf 1663051) (lf 1035945569153761366) (lf 1663051) (lf 1663051)) (node (lf 1666396739890462770) (lf 7453178242589612261398) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1140957193) (lf 15301640199) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 7896044233139708969014) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556881) (lf 1130494775330652172) (lf 123709085556881) (lf 123709085556881)) (node (lf 17249018049) (lf 114359947362336) (lf 17249018049) (lf 17249018049))) (node (node (lf 18143619768329) (lf 9150539907251877609496) (lf 18143619768329) (lf 18143619768329)) (node (lf 1107989974220161174) (lf 105565599039546) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956933029675162) (lf 1130534359360454692) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260711) (lf 936845485422542896) (lf 3260711) (lf 3260711))) (node (node (lf 53328528777233) (lf 13690830876) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115691323553) (lf 1026926276613275712) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047258211) (lf 134705744511064) (lf 7047258211) (lf 7047258211)) (lf 3490139))) (node (node (node (lf 1188963496369373188) (lf 1026920779927552054) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15637815433) (lf 7822257255745224917044) (lf 15637815433) (lf 15637815433)) (node (lf 1679437) (lf 126458467762266) (lf 1679437) (lf 1679437)) (node (lf 9224480056518695862450) (lf 10067050518) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14026940553) (lf 83571339657240) (lf 14026940553) (lf 14026940553)) (node (lf 1450033) (lf 9150449851752004452406) (lf 1450033) (lf 1450033)) (node (lf 8043744303020015894674) (lf 16442900502) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3178761) (lf 111061680865316) (lf 3178761) (lf 3178761))) (node (node (lf 50031738724379) (lf 9150593950447406153752) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150620029082) (lf 963872583295090746) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451415) (lf 1130517867088445482) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522869) (lf 127556905664586) (lf 3522869) (lf 3522869))) (node (node (lf 864779649745617040) (lf 15033171996) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 13624713411) (lf 123158993305676) (lf 13624713411) (lf 13624713411)) (node (lf 13208400238713586335782) (lf 7453205256490795139080) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3285391))) (node (node (node (lf 24740152582149) (lf 102263037575179) (lf 24740152582149) (lf 24740152582149)) (node (lf 6862972516324592599178) (lf 112162266251316) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 990906280989769868) (lf 125352782151780) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16577781975) (lf 7453232287984164061210) (lf 16577781975) (lf 16577781975))) (node (node (lf 12147957907) (lf 9150395792063801491480) (lf 12147957907) (lf 12147957907)) (node (lf 3959857203) (lf 963870382929657910) (lf 3959857203) (lf 3959857203)) (node (lf 12618104419557713788950) (lf 1103492969715548186) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3293455) (lf 122056931524646) (lf 3293455) (lf 3293455))) (node (node (lf 1279039888305635340) (lf 918833285130780700) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356211759) (lf 136351925076026) (lf 35738356211759) (lf 35738356211759)) (node (lf 1008928926708908190) (lf 16443277380) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408193) (lf 999903577189843006) (lf 3408193) (lf 3408193))) (node (node (lf 15235080355) (lf 810742498040643628) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289283) (lf 8265105231896812109908) (lf 117111747289283) (lf 117111747289283)) (node (lf 16712016101) (lf 7453340364479616499720) (lf 16712016101) (lf 16712016101)) (lf 3416479))))) (node (node (node (node (node (lf 286725) (lf 3506559) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 8043618180232095678508) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369674949) (lf 9150566961834990714964) (lf 15369674949) (lf 15369674949)) (node (lf 7449960491) (lf 8191264170624869285896) (lf 7449960491) (lf 7449960491))) (node (node (lf 112711552868493) (lf 1008911876090232843) (lf 112711552868493) (lf 112711552868493)) (node (lf 1417261) (lf 8412670159695316156468) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 15436071014) (lf 6376005711) (lf 6376005711)) (node (lf 1693419988264484952) (lf 7453277323980437848090) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14295670937) (lf 7822239225953552613400) (lf 14295670937) (lf 14295670937)) (node (lf 12148170915) (lf 981884781439172662) (lf 12148170915) (lf 12148170915)) (node (lf 16577650839) (lf 1130525562596212762) (lf 16577650839) (lf 16577650839)) (node (lf 3277079) (lf 7674755353052736733222) (lf 3277079) (lf 3277079))) (node (node (lf 2214846487) (lf 1116991671687872540) (lf 2214846487) (lf 2214846487)) (node (lf 69823216672815) (lf 8412634137495366893632) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690018337) (lf 16846028880) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195205) (lf 1044949469739286608) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597587) (lf 119856096296988) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 954857687458938924) (lf 125906229502117) (lf 125906229502117)) (node (lf 1712325) (lf 981902373625217110) (lf 1712325) (lf 1712325)) (node (lf 69826438291503) (lf 111060070252556) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1302673) (lf 1026940571136852058) (lf 1302673) (lf 1302673)) (node (lf 103915460010125) (lf 8486529193584326639668) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412365) (lf 1130514566271811592) (lf 53331750412365) (lf 53331750412365)) (node (lf 2105533) (lf 936833390794637338) (lf 2105533) (lf 2105533))) (node (node (lf 100615985504407) (lf 9150449835259330035736) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638307581975) (lf 12214681654) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 1130525562998865952) (lf 1794139) (lf 1794139)) (node (lf 3211553) (lf 1044928579018358826) (lf 3211553) (lf 3211553))) (node (node (lf 12819095703) (lf 954868679756480540) (lf 12819095703) (lf 12819095703)) (node (lf 864796144299262110) (lf 119859653066816) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1153045214564843680) (lf 1130534361507938372) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3539285))) (node (node (node (lf 13221601413) (lf 12080021515) (lf 13221601413) (lf 13221601413)) (node (lf 127005875364007) (lf 94566456573996) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979607107) (lf 136353804124246) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007219) (lf 738672808166719510) (lf 2007219) (lf 2007219))) (node (node (lf 3288473609) (lf 868359) (lf 3288473609) (lf 3288473609)) (node (lf 7449600047) (lf 102266795671606) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 1130514566540247052) (lf 6107603027) (lf 6107603027)) (node (lf 3195139) (lf 7453340377673756033056) (lf 3195139) (lf 3195139))) (node (node (lf 1261056275853262856) (lf 8486466127796380549144) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 34638576050203) (lf 8412634134196832010298) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853197) (lf 1130507971215212582) (lf 14832853197) (lf 14832853197)) (node (lf 3260715) (lf 12751405118) (lf 3260715) (lf 3260715))) (node (node (lf 87045020344130017658339344) (lf 1026937269984591900) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 869299194305052832) (lf 136352327729216) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 6778560549) (lf 1130534363923857512) (lf 6778560549) (lf 6778560549)) (lf 3318163))) (node (node (node (lf 1187977) (lf 918836583665713159) (lf 1187977) (lf 1187977)) (node (lf 127555161342088) (lf 837768495193604148) (lf 127555161342088) (lf 127555161342088)) (node (lf 42336231399437) (lf 1117012562812010586) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523817079) (lf 8560145016600784257046) (lf 8523817079) (lf 8523817079))) (node (node (lf 1204243) (lf 8486276976612030644248) (lf 1204243) (lf 1204243)) (node (lf 1369129474381430800) (lf 8486421108292781178934) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 186922681647172) (lf 137998776336406) (lf 186922681647172) (lf 186922681647172)) (node (lf 3326217) (lf 909817290588504100) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957989897477251082) (lf 1026904286380720152) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12685107381) (lf 9150566947541339553850) (lf 12685107381) (lf 12685107381)) (node (lf 105785658228184424395685918) (lf 16443113520) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3359035) (lf 15570108504) (lf 3359035) (lf 3359035))) (node (node (lf 1335331) (lf 15301640220) (lf 1335331) (lf 1335331)) (node (lf 1859779) (lf 9150611993433217990732) (lf 1859779) (lf 1859779)) (node (lf 16040911015) (lf 7453250292487068925960) (lf 16040911015) (lf 16040911015)) (lf 3539315)))) (node (node (node (node (lf 286739) (lf 819738704393715736) (lf 286739) (lf 286739)) (node (lf 10773348927598900822020) (lf 9150449846254446313516) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125907840311429) (lf 123159530176596) (lf 125907840311429) (lf 125907840311429)) (node (lf 876621) (lf 675616915825278988) (lf 876621) (lf 876621))) (node (node (lf 7527046280383705464964) (lf 1116998270033264704) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 8412679166894570913844) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 16644030584) (lf 7449862223) (lf 7449862223)) (node (lf 1153058410315284712) (lf 114359544709146) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 116560313385106) (lf 100065759117336) (lf 116560313385106) (lf 116560313385106)) (node (lf 12282388627) (lf 8412724203990356328502) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603545) (lf 1130494776672829472) (lf 48934106603545) (lf 48934106603545)) (node (lf 3490073) (lf 792726998811541546) (lf 3490073) (lf 3490073))) (node (node (lf 4228112411) (lf 981884780365135900) (lf 4228112411) (lf 4228112411)) (node (lf 96114251527134608588390430) (lf 8043735284817523802176) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1585320401457315872) (lf 16846143582) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3195211))) (node (node (node (lf 872488965) (lf 9329164316) (lf 872488965) (lf 872488965)) (node (lf 10846928735012479320070) (lf 9150548925446248644652) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1712265) (lf 8412724221582542372950) (lf 1712265) (lf 1712265)) (node (lf 131407076245678) (lf 7453340366678639755276) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433739) (lf 14630469643) (lf 1433739) (lf 1433739)) (node (lf 846771849111306380) (lf 12080463924) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1513262256791076880) (lf 1103503963624030216) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1153058959936684220) (lf 91270202834976) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 118209782210711) (lf 8412634115505134338072) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642841255) (lf 1116992771602710582) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558297154224209946) (lf 1130500274499485732) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178789) (lf 122057602613296) (lf 3178789) (lf 3178789))) (node (node (lf 1318945) (lf 105560230330396) (lf 1318945) (lf 1318945)) (node (lf 35738356162593) (lf 1008911876761583680) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023779) (lf 1130531063375659082) (lf 15504023779) (lf 15504023779)) (lf 3178841))) (node (node (node (lf 73735) (lf 837769590141796359) (lf 73735) (lf 73735)) (node (lf 15637733541) (lf 7527091336166825705524) (lf 15637733541) (lf 15637733541)) (node (lf 99740291233317385788735498) (lf 1008926170412744794) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023603) (lf 765694405930991638) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 136348771008632) (lf 5436219409) (lf 5436219409)) (node (lf 16040468655) (lf 7822284278442500816950) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 1130534357749841932) (lf 14295916739) (lf 14295916739)) (node (lf 3260675) (lf 8191264183819008819232) (lf 3260675) (lf 3260675))) (node (node (lf 10268893321) (lf 8265123213309972791320) (lf 10268893321) (lf 10268893321)) (node (lf 1414162721943142426) (lf 9150503897146556252218) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1826911) (lf 1130525563401519142) (lf 1826911) (lf 1826911)) (node (lf 3244337) (lf 114362363281476) (lf 3244337) (lf 3244337))) (node (node (lf 106113677910169) (lf 1026938369496236060) (lf 106113677910169) (lf 106113677910169)) (node (lf 1153027620231053472) (lf 116561923440716) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 9003056068993060733092) (lf 7453160220494521352200) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3490145))) (node (node (node (lf 352267) (lf 1008908580441292858) (lf 352267) (lf 352267)) (node (lf 90067113590792198824411146) (lf 8265006135112823734324) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082885) (lf 126458870415456) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523800679) (lf 936831191771381782) (lf 8523800679) (lf 8523800679))) (node (node (lf 1466515) (lf 6862999526919656341528) (lf 1466515) (lf 1466515)) (node (lf 12953460909) (lf 8265096208204882935862) (lf 12953460909) (lf 12953460909)) (node (lf 14832804037) (lf 1130493676758532122) (lf 14832804037) (lf 14832804037)) (node (lf 3260685) (lf 96768163708966) (lf 3260685) (lf 3260685))) (node (node (lf 837756402512576650) (lf 1116976278525526040) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12685058221) (lf 9150593969139103825978) (lf 12685058221) (lf 12685058221)) (node (lf 123710025162959) (lf 1103496269726875696) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522875) (lf 7453367415764194721854) (lf 3522875) (lf 3522875))) (node (node (lf 3422871587) (lf 126452293746716) (lf 3422871587) (lf 3422871587)) (node (lf 55531042086981) (lf 1035940072937799756) (lf 55531042086981) (lf 55531042086981)) (node (lf 197919140266084) (lf 8781442887394336833544) (lf 197919140266084) (lf 197919140266084)) (lf 3424633)))) (node (node (node (node (lf 1138821) (lf 1008889888743620632) (lf 1138821) (lf 1138821)) (node (lf 99517413499043) (lf 112161729380396) (lf 99517413499043) (lf 99517413499043)) (node (lf 1892547) (lf 1026937271729553492) (lf 1892547) (lf 1892547)) (node (lf 630829) (lf 8559982881516640485388) (lf 630829) (lf 630829))) (node (node (lf 253969) (lf 13691347020) (lf 253969) (lf 253969)) (node (lf 3288702989) (lf 8486484157588052852788) (lf 3288702989) (lf 3288702989)) (node (lf 16040730831) (lf 1130491476527284232) (lf 16040730831) (lf 16040730831)) (node (lf 140754200461544) (lf 7453340374375221149722) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1237015) (lf 837753100688637976) (lf 1237015) (lf 1237015)) (node (lf 169328347856932) (lf 1008906380545622070) (lf 169328347856932) (lf 169328347856932)) (node (lf 66526963769429) (lf 16845635616) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277083) (lf 122057199960106) (lf 3277083) (lf 3277083))) (node (node (lf 6375858207) (lf 100064014286876) (lf 6375858207) (lf 6375858207)) (node (lf 106115691405471) (lf 116561118134336) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025113761) (lf 1130511271360757822) (lf 123710025113761) (lf 123710025113761)) (lf 3211601))) (node (node (node (lf 4630618117) (lf 94567328989228) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 1008900881645305900) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15637979273) (lf 1026938369899003990) (lf 15637979273) (lf 15637979273)) (node (lf 974931) (lf 8781559983183671934988) (lf 974931) (lf 974931))) (node (node (lf 1695919) (lf 123154631311456) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 7084387493895012302902) (lf 3288719399) (lf 3288719399)) (node (lf 15101206735) (lf 1130488178260787212) (lf 15101206735) (lf 15101206735)) (node (lf 1720444884563509310) (lf 7453277327278972731424) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 963870386419859607) (lf 7896161310237346398232) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 135802505322663) (lf 8265006138411358617658) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245001371) (lf 1130514568150859812) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162407) (lf 882802289893998640) (lf 3162407) (lf 3162407))) (node (node (lf 35736342732825) (lf 954875276826345500) (lf 35736342732825) (lf 35736342732825)) (node (lf 175926222913568) (lf 8486529200181396406336) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007331) (lf 1130534362313244752) (lf 15504007331) (lf 15504007331)) (lf 3359067))) (node (node (node (lf 9739988966106397196292) (lf 954863185889493046) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879620745) (lf 819754096684089396) (lf 11879620745) (lf 11879620745)) (node (lf 927853687049044106) (lf 125358956118106) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859795) (lf 104463671476246) (lf 1859795) (lf 1859795))) (node (node (lf 14026940557) (lf 1026904284635299864) (lf 14026940557) (lf 14026940557)) (node (lf 12819226791) (lf 8412580088802280210486) (lf 12819226791) (lf 12819226791)) (node (lf 14430134419) (lf 1130494776001740822) (lf 14430134419) (lf 14430134419)) (node (lf 3514795) (lf 91270471270436) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 981868290106933272) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 954865384040333370) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034719) (lf 16845717546) (lf 53332690034719) (lf 53332690034719)) (node (lf 3391797) (lf 114362765934666) (lf 3391797) (lf 3391797))) (node (node (lf 123705863905425) (lf 14630469660) (lf 123705863905425) (lf 123705863905425)) (node (lf 5570650179) (lf 981896877409255500) (lf 5570650179) (lf 5570650179)) (node (lf 61029942616103) (lf 693629115311538184) (lf 61029942616103) (lf 61029942616103)) (lf 3228009))) (node (node (node (lf 1400971) (lf 12483387450) (lf 1400971) (lf 1400971)) (node (lf 102816082665643) (lf 8265060178308352278580) (lf 102816082665643) (lf 102816082665643)) (node (lf 121510062301325) (lf 1117015861346893920) (lf 121510062301325) (lf 121510062301325)) (node (lf 16712130791) (lf 720660608680460314) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 8264952076524132401176) (lf 14161207443) (lf 14161207443)) (node (lf 864788446912544912) (lf 954863185017077814) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232775720983) (lf 16845586458) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211535) (lf 111061815083046) (lf 3211535) (lf 3211535))) (node (node (lf 8043618172539877081226) (lf 819754091852234780) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356244527) (lf 126456320278586) (lf 35738356244527) (lf 35738356244527)) (node (lf 1008928926708973774) (lf 1130534360165761072) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3309887) (lf 8560199081786545356862) (lf 3309887) (lf 3309887))) (node (node (lf 15235063971) (lf 136347898544156) (lf 15235063971) (lf 15235063971)) (node (lf 13758931139) (lf 136353133035596) (lf 13758931139) (lf 13758931139)) (node (lf 15638257893) (lf 9127526408) (lf 15638257893) (lf 15638257893)) (lf 3539321)))) (node (node (node (node (lf 1204363) (lf 98965375057948) (lf 1204363) (lf 1204363)) (node (lf 15369347237) (lf 8486457131592242069548) (lf 15369347237) (lf 15369347237)) (node (lf 14430101699) (lf 136353669906516) (lf 14430101699) (lf 14430101699)) (node (lf 61030076833839) (lf 7453277316283856453644) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 647199) (lf 1008922874092453972) (lf 647199) (lf 647199)) (node (lf 95119232770189) (lf 8412724202890844700724) (lf 95119232770189) (lf 95119232770189)) (node (lf 1827023) (lf 1130500272620437512) (lf 1827023) (lf 1827023)) (node (lf 2056413) (lf 7453367395972985421850) (lf 2056413) (lf 2056413))) (node (node (lf 84023517546408279848181766) (lf 7896071238244798824472) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12148170917) (lf 1026920779055136822) (lf 12148170917) (lf 12148170917)) (node (lf 12691792317210438565912) (lf 1130517866417356832) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3440925) (lf 8560145027595900534826) (lf 3440925) (lf 3440925))) (node (node (lf 14966595743) (lf 981886979388424220) (lf 14966595743) (lf 14966595743)) (node (lf 105015911309471) (lf 963875880487796800) (lf 105015911309471) (lf 105015911309471)) (node (lf 1153045214564942032) (lf 1130525565012131902) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3375445))) (node (node (node (lf 11074084997) (lf 837768496066019380) (lf 11074084997) (lf 11074084997)) (node (lf 12282355879) (lf 9150611975841031946284) (lf 12282355879) (lf 12282355879)) (node (lf 50033081294923) (lf 126458199326806) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023669) (lf 693636811892932630) (lf 2023669) (lf 2023669))) (node (node (lf 2214731789) (lf 15301640203) (lf 2214731789) (lf 2214731789)) (node (lf 4228243499) (lf 8043618185729653817398) (lf 4228243499) (lf 4228243499)) (node (lf 15101206673) (lf 1130496974353940492) (lf 15101206673) (lf 15101206673)) (node (lf 17248821441) (lf 10738139168) (lf 17248821441) (lf 17248821441))) (node (node (lf 48930482233367) (lf 954846692342661144) (lf 48930482233367) (lf 48930482233367)) (node (lf 1107986125593821334) (lf 9150449853951027707962) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9224362949183415074970) (lf 1130496976098770982) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3309863) (lf 999895880608448560) (lf 3309863) (lf 3309863))) (node (node (lf 53330676293661) (lf 1117004865827602460) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197744817) (lf 1035933474525855808) (lf 141300197744817) (lf 141300197744817)) (node (lf 57731139264549) (lf 138004682096728) (lf 57731139264549) (lf 57731139264549)) (lf 3539291))) (node (node (node (lf 1188963496839159814) (lf 100064887128118) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 96768164659336) (lf 8043618184630142189620) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535388921925) (lf 14630600794) (lf 44535388921925) (lf 44535388921925)) (node (lf 2040053) (lf 122055857782806) (lf 2040053) (lf 2040053))) (node (node (lf 11879587985) (lf 7084324427007554584600) (lf 11879587985) (lf 11879587985)) (node (lf 11215908654132681342992) (lf 864791192469504054) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1744981) (lf 16845553686) (lf 1744981) (lf 1744981)) (node (lf 3211529) (lf 122056797306916) (lf 3211529) (lf 3211529))) (node (node (lf 50031738740763) (lf 1008889887871205400) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227824150619963546) (lf 8265123232001670463546) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364451407) (lf 138000118513706) (lf 69825364451407) (lf 69825364451407)) (node (lf 3359031) (lf 130855440597066) (lf 3359031) (lf 3359031))) (node (node (lf 1008894837821472912) (lf 1117015860944044060) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14161584323) (lf 9150593979034708475980) (lf 14161584323) (lf 14161584323)) (node (lf 16040927463) (lf 7453223270889304653832) (lf 16040927463) (lf 16040927463)) (lf 3482023))) (node (node (node (lf 42334217805837) (lf 102263910547514) (lf 42334217805837) (lf 42334217805837)) (node (lf 783720904639398026) (lf 9150503893848021368884) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 990904631520952460) (lf 136354743648356) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577781943) (lf 93468823470106) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295441555) (lf 810731504266543128) (lf 14295441555) (lf 14295441555)) (node (lf 3557187619) (lf 117659958689846) (lf 3557187619) (lf 3557187619)) (node (lf 12618104422856248672278) (lf 1130514567479771162) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3326223) (lf 127554489745446) (lf 3326223) (lf 3326223))) (node (node (lf 156132597514252) (lf 954862082686615580) (lf 156132597514252) (lf 156132597514252)) (node (lf 69823350956087) (lf 12483280954) (lf 69823350956087) (lf 69823350956087)) (node (lf 1008928926440472734) (lf 16845930564) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3440961) (lf 1044939574134636606) (lf 3440961) (lf 3440961))) (node (node (lf 12013887651) (lf 98967589650476) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311491) (lf 8412679184486756958292) (lf 125907840311491) (lf 125907840311491)) (node (lf 16712016101) (lf 855758701897170952) (lf 16712016101) (lf 16712016101)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p31926 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41ea861c6a10d3a1a6c32a8649067e0f441d150bf8a52317a85cc699091a3fcc6b6417780ea05da41dc49f0d3220d62828580812b365434d82d7012a426485f883503060eac1218d6919860a2c52090c5148520d66ca90bf012a426483982d70d36430c0ce83a707560cd41218d6919860eb434c828b2172120c244848f106a02e407081db0afa36d241ac83b106e186c41a50c58c36292a861c2d70d421a7434d83d107460e9c19a81ab1ad20b040378cc3051603046c78cdf091e0144860c0a30dea1b143a582e2a17301bc14580c1217142fe04a909920e6355a85ec057000a046a829c7fb0e991d4e34d8ac7140609b45934095812a0b5c03990a51b2a1a8434e869b0ea6060c0d581a7034606741e883a30646093466f8d69216a414a85dc7e90e0942be38290ad8fd21be2829cca300a20aec0638d1719ee42b409e80e90df63f6c08d475385ae414c04a8073214a365434d83a7075602e41d6833520de42c414390ae8da71b4c3a950afa15e127c85d8d07032a334285dc18d032233a2857cd69216a120c85c8493049a42ba85cc2bb0d320b7c833874b001601443628cd90e823fcc13890b78c16338a85ac06d00de33ca857c0cf018e32a204ac2d700e642946ca869b012a0e9c1d583ad066a414c05c906f215e355c66f8d6919ee0b040c6806d0906014483380cf2167124c6c350af9ad242bc69950b180e6417a857c2891aad42ae3fc8700812b34cc04a8d68a117014484550a780a200c4062813d00ae419605190650db902566ca82d700e642946ab81eb033a068c0d381ab030602d435082a9051242ac0398699012a032c06790a71a3e41ec68d50ab858201bc855874b0d8a1bd4856ccdf1b1e014424780a2a1570b0417150a987460eb417350a7858201bc34c848d0c1628c413887430d921bdc05180cb19da14a469350538d421a7434d80a701a6414a852c69b03f20a12851c1eb00de11d42388da71b6200e41ea8014a1430b3434d82ef074d41fe15b80530d36028c83386f9075a1b341d1873b064608ba838c3ad06460e8a39bd07f0e6d418e34c906320ce36dc82e9070a13f063408d509d85ae0cfa84dc7f90e6d4266350869b055a0ac403b82d3212f07cc14250958ff61bda849c19d0d360b34848c3bd074d423e39281c8a11303a40289088a11b41943925061a0c205e40398ccea11703a405190898dea1bdc37c86c50d921b3439287130e0a07240b285510239421e022808aa10b03ac09850838236015c840c70120ff1fe436e507d892602e2839c69b00ee41ca83dc47108b141e6369873ea0b71a6482d50778a52416a83ac73f01461b4c37e41778d361a640bb507385a60a02838cfb11b8941be34d869920db01d40b9506b83da08ba834c69b0d3205ca0bbc0f302ed419e16f80a30e9641963fc86f4a0c71a6406782df0e961b1437a80a3090a416a830c179199e417e021808aa0bb1a64245905b9fe636c282cc69b20af029c82ac0a90755414e1e883a6a0a3199c35a904f9f461a1a826c69b0d3201d40bb4fa7893e16021d2c6671f4d0e8e1d280b307451d9633184030a9a13c236cc6d90ec9408e81187668d27198c349504b83f607f432e504989c61e9434586d78dae1fd236dc6db0ffd411e0318154a08b06e42c75043869618ec296504188da164281fc12b067d40f60ae817aa0771e9417e86d70eb60c6281cc6670d6d40de18c90358fda1d5e3fe87568db71b6c3f5868aa03b19ec80e50338c760c62818c6670d1540be0fb802aa05b131c296502b8ce61ada814c1c30769409e1da832d0ef61d7e400875e8eb306fc1da46d58eb20ed436a877ea04b1ffc811c8010ea9408617d8318a03f19e480ec6bd2037197c34950198e3e1e8e3f887a2a02f03841e8470f8dae1c3a80ac79f202720043db50118daa1d8c196500f89f21e7c3d4c8010f51403638f900b8fe21d62804c025004e16e2803c20105aa09fa802c2d104fd400e2a6840d08f140062c68fff8fde1fc43e645cb8cc2172a7fec4c509c13fee1ae8fe51ff301dc0f982d304fd3fde35286ad0a9207840ef819d07913fd61f18fba9fe701e424c83e308b53fc6332836b06413fbe0a68fed81d6042a7f5cbe51fd32fdc2f68bec8d2f1aec34b4fe78ff21d2a1b0c69b06d20d827f2c69b06c13f8e05380ab0af93f8624f81a90a0a15e27efc36d0d5d3f7605580b503bd3f6e3ee87069fb30d9c182832083ef07d40fb865c9faf03640cd815103b9137607884dc9fab152c23e4fd38c96195c2844fd1892a3f3e0cf85789f9b1af434b46778cee1a527e5c0d9033605440ef47c18ff21f027e4c14d01d604320f2c54b090107860f280a703c1283e5078369167d3f1e32f86969f8b02cc0f14fc38d362dea7e0c0df05ed3efe3fc8794842f03f410b802a9f7b0b3c3194fbb80f2126422a4fb98d3a1a7c2d44fb78b3a166c3574fb5994e14a46584fb38cca088c2e9457b833e07740ef86bf0b2a1aba2bbc57b016a15da7d8c19f0b2e12542be4faf8cda14743454fad83f209f27d5c54b0d5d3ea625b84bf01713e9e3448fa58d6a3e8e3f58fa190021ffa7cfc66b0a2a1a2a7cec0fb02e13e6e7cd8c0f0a1a30c27cdc5110a2e30027ccc66d0d153e5e26784d100553e567ca861104462aba7cac21f044627fa7c9c30106ea0d227c8c1f905a209227c7c4c90a55) (ReplayFast.packedGroup 6 0x2cc05a81a51b3e44a46ac8285214a00a46a3845b056e3664038848b218144a6894912b8c623692894c48f225141a641b9068a2530ad403788c682e720dc34c869b02e544561428d58a1f705dc41b86a10d321a7434d91292256445487d512b8caa192419e51298caa1924892c33d1fcf0eb434d8ad9224a3f0a3a0c7411fce0b7a87dc69b21f544860f68c5b98b641aa87dcad9167520de350807700e60ab441b4bc580a61a6c835822f218e33ca523ca0121f6441467a4a01870a1a6c500910f19ee068c52383a6940344845008cf922520dec6464ad995b20dd41c18bc495b32ca41bd8ad8a2532f0c523c2ef148528060bb91210caa192419e912905de291c8958a00a2531954324833d224244a456c8bc522570e0c6bd51298caa192419e91211af60dec1ba8b28a24f44042f4512586fe2b121c2c3852241448e81a8316a2431a6c5bc511f8baa18aa88ec1a7067d43ee87d8d68a17f19c42ac86b6870b0e1485f511b85fa0c5a88cc48b222f436c6cc51139b3212346d2475380ea1a6c3a9504d83460eaa1c2d11707091d4e1418281004a02cc82643858ea60dcc14386a10caa192434e869b22260dec1c2807502ee0cf456c83c905da0a046ab4385850e1a6c679838500ee1e4a889c75306e60a1c34d88cb222605dc67983850f27079c1414385850e1a6434d8cf300ee0a0c140801b005207cc0fc80a9016e0acc16482d508b633bc6788cf51a1633fc1498053045e01c42468cb70e7e023c3e3845d0dfa1e4c22583d519f611d468080cf01460e14646475399ee1d4c88bc38319191d4e1b98752a22b0f340b9c19902e51d4e0bb82870caa192419e8752a2271954324833d165142fe85f911119f105de0d08176a22301d434c869b01da05d285fd0bf19ed443e16d82cd02bd43ee0d181770caa192434d82dd02be0b6c1d590fb067d443618083830695442e06990b08fff20043ff9038a21333cc3058cfe9f6b3ed464a5107894618c2882c2dd02be440e16d9101894218c287fc497017143f615a82b71a7d43ee121862c8dd7122c37550f981a2433a82fc0a7015a417a87bc0b50c61408e17e9022a1334264668818519a543d61389095814642543a150eb8ff21d02854d0eb215232fa879c13d00ad43c634c8ff31ab541fe03b82d30d360a04142828703ce41fa877c0a30fb641aa876c7e90e7543ae149828b1a5943a639490e78fd21b82872c699091a1baa871c051014642bc09046c581461bd4362874b05cd057e34c8ff302bd438606780a282bf057c6c15023862e408c1a5476790021d9a86fc1411b5543767f98ce2a1b71a647f950d99fe634da86ac0cb018e325a862c28d04e1430e81a8688a17f068c8375099830e0634676505384e20b863a1905305c5057e1708cdf012a0b8486188a905a619240ce8d950d32194c6ab860b20de33dc0af8fb11b1e14a46c58509184f13dc613415f9b2a025417090c311520b4c6ab860b213212340388d690576361c067815ea1530a2465d5099812a3512684d0370d11231e06590c091531a6c32a8649033a0cfc1d542e1812a22a417046eb9fe63522366c7fb0dd50b8617086298d323fcc6c1415f83da014c34d869918be2de484c815f0d8a028c3a586f905ce1b341d6873b07460c8c83542e1918e069c0bb8629012a365434f869d0d32182c1708cf10bae342441d8d07085a317c64685550b3e31c2170cd95118e182c0d3809505c242a441d8d4ea1531a6485f42e19b2a231c0d38177216a35a414682e0a1331bd43a080a302be09d282cc83b1b691b2641d8ccc85c307b4029860b05761a6c13887410e861b14364874b0e7241ac19183a3075a0b82463c1a702ee42d43148d951ad20aec04a869b0d3234fc67980531fe620ec82c8d5b1ac212340c8852901461bd437b86f90d8a1b24366874b0f1e1cec463822f064642a2463c6991fe6356c2468013089e186c6324629834e05dc6ca8d690576025434c8ff3107618a44548d3f1ac233cc6ad848f00e2416402981a71076358434d8191118e028c83386f9075a1b341d1873b064608d282cc0cf018e35742178c9c918f069c41d8d610a5206440388053050e231c05180bb018e030464e90cf197d231e143807100a61a6c37b86f90d921b34389878f0e7608d41188323001e004c82c83ab02ca1124057845d00fe024465f48a98d3601dc1698281050a4264108843104c118a60d3883b02ee36546b482bb012a18a4463860b215a33c44548d4ea15b01bc02981ed218a316e138873914631fec3a148a99b2a02546b481a70c52231c305848d04d601bc15d86a10d32194432481910a5222a462d8a310bd20aa412d90ad01461be43668d450e764312856c0c71945231e03781a710761a647f9817719fe35246d6819103da123c83f80cf018e36a42178ca68fb742b439d4629907605dc15d90d5091a182c31487db0d9a1cec4638d4f21af014c86248c78d32231c62f90c50a5233c286ac28b05120a1c037883b0d323fcc0bb82bb198e33fc6a48d371b5a014c8628045091e064439d86cd0df2028c0678da921a701cc06b808aa1a306140bc80a30106432e37a87f90dd1426634d807705a60a048659098a19f01cc01d808aa0f7124483d50cd8df2028a865c0730d360b4c140829f04bd432636982e2a18f079c14250c583da08c283dc0730d32)) (q (ReplayFast.packedGroup 6 0xc9c1618183016a02cc027869b22622b2c8ca87c70e7e08d48d0c5d50c3618d46e25195809e1c248a381411b7544c603682c3016602b4027869b068e05746b0828505020a740f38287199a08bc05e802f010244c439f5089864e0b0c08b8183009e01540cf8d35995a34d48a34d8b850e09ba69ac7070fba1cf48634cc39a0e067c6764abd864e45ec08b86490d36194c2a78d3519860dec55e4cc3a222330c27b8d029987153c08b86490ca6330a69ad17b15a60dec695c15d132d330e2848b0095a7153c08b86490d36194c5658abd8aba142455e46c38d321a6c8bd837506fe2da2314c6990d362b4c5d58383166908ce3618d450d3a1a6c119832307461a840d783d1035604f406291110306013c67b8d8f01d218a469986eb0dba1fe4380811d09ee362a314d11119ee01b409e80c50306013c8a78cc31aae422415e80a3091618a2375c04f23291b0e375813d018a44440c1804f0d8634ac8cf91a119f235ac074914722721c040bc87f9198a1b7402c912f006234d28d0c1830d8634ac09e80c50586420a695c6c3035e045c88881ad0dd604f406281830166013c6788d47228e46843828cbd0fd21dcc82f8d2b1a7e0afc8d5c34707151b0e37586c31a8934ae143804f053a0a7c6a08d2b057200c416f80572353439c3a751a1a22233c403686eb027a03140c180b3015a013c34d8179038e465c39583470fba34fc3778281050e00bc040519781d201b48d081628d8744441938cf900da445406281170306029c056804f0d86366c8d4802d005e00c40198cc51a6a365c045808d225e0a1c239916b1b320adc24290668dd704f406281172222060c05380ad009e1a6c1d686eb06460e8c8cb832719f201b488a86c31b3646a4016802f006200cc6628d351b2e0234897847322d6366415b848520cb419402f51a9a22233e407481af022e06b409e80c50306013c34f86990d3a016436e87f90e02047427985a90aed1b0e8888cf901d201b40d78117035a04f40628183016a02b40278699234e016436e87f90d861c0400a811d07a613cc22d85771b32160c8d451a7814e02b4016802f006633148d38d96a353444467c806d018a060c02780590dba1b843fc87e90d861ca400a81c907aa46a46cb5115816602b434d81e703da44528d4c0a7015a05e46628043234f11d404651a5818a468e027805ea3431a6438a87130fd21fec3828727023a46760e4919989e6160c2bb5197875a1a6c37583230746351c1ba837f222233c40d780a7015a1a7c34e869b134a05e40df8cbd16e2010c046915d897216a2375c13d018a44440c1804f046633c403691470e021c1c3fc87dd0dba1bec37580a322ba34ac8cac03100ad457606280a7015a013c02b802d005e32f4897808b1a820a7c87e50bd805e4672375c6eb1a9e06ac6a383af22ba3502119c13d018a44440c1919f232a33d41198cef229e465c6794233827a03148888183016a02cc02781e9210642f416287c71a161cfc11951958306467c8ca813d018a013c8a387010ff21b748cc8cc1005e015a8cfc13d018a0adc8415199809e04f40c191470e0e1f7439e87010ff21b7406280b5016646648418057058a001c018919b046708cc2ea8634a33b05e4040519b9aca453c69e5199827a060c0629197857a420a8cac04f027a060c8ca91470e021fe436e87070fba1cf409e80c5030602d4059804f2106015c15b82bd058a001c018909704660a742ea86351ac9465609e80c52222060c0599083056e0af467a829d19e5464e15f82b51ad5463e8c791919fe636b28c7c0b5016612348c18dc4a31b182c6d646eb8d321baa8c5c2c71ac946261d782e6a1b31a6486c51878c16355a853d0a71a59461605a80b32307179c31a51818b1212ba863c0b3015a1a6c835822f218e3442841c04f217a1f1c39f822f001e001c84150bd809e1b9438490bca2ff123c82e47db8fb608d28bec6311a5145ee34c869b161a0dec55f51799fe6346a8bbc0a3071e45d637d91738fba1dd2686cd11229e3432846c0a3211a07328b8c63119d545be14e8cb4a1bb1a6424590dca2db122c051516b9ad60c9c66d51698d360b348265167a1761c528b2cfe71675458e3e38748a12f1a6c6978d5300ee425a8b0d1611a15453e0f9914ea2c30d1c6b247898fd21e228afc2c91a7d0a76039869b053a0a028aec48321ca35448adc2cf0c61432e86580a2a2b31fec8abc6f701453efe05184af1f7e1bd28aacd53068e35aa8a9c0771a45454689483b6998705e48978cc2a29f1a6c03b829b0505453687481c6995b339c656514b8ca219248935149a1ce1bb28a3c0e9023545161a3826ea28713242a8852ca2831544636513f859a0e9a89ec06f04dd44ee1bd83b29a471a6c69147698ffa1da289cc04f018a061c0e3811b21761ca289bc7dd0e8d44d63ce87790de544ce3a491318f8e1bc2897c07301aa0a8c843512d83b216a2894c7ef0efd348e0fc82d10509339e6738cd30286324a673c141027e325a656cce71a4604f465650fb8d421a740a983caa14b1a8434e814d079541a6263851b20911b5e36b87a49fff3ffc2c74a478cce1a22500c8030f731ff43dc47ef8fe21fba41bc6fd01451eb63d687d1100d1e863fe87a0870b0bf418c41738d321a6c1c28a01148e20dc67b817721f635ac670805102e63464065818720d2) (ReplayFast.packedGroup 6 0x3364831c13d227136861d78d7a9a1b074c8a980b5016618c404a85690d3a1a840d783cd2222060c0278d0d216a1a6c8338bc9167a2f0c31091611b4934361d78da51a1a123488b4d0da222074c8a990b50306013c8604bc5827a451a448cd9f03523382362c6f5014515a68c982b91ab1074e05a80b30c62074a11ac34716bd074e0e981a7046a0e3e1c782c5058e351a1c7cd510586369211ac38f03a6066c0d382352222060c05980ad009e1a6c2b48d511a1634a46d28dc520ba01b405186f50ff21b743628d65050a07cc69e86eb028636fa362d1111a1601b40c1804f20ba028c37b87fb0e861c4c0538699068e07b4137828720c241dc0b34569871e074c0d3823522221a642b48d4f1b3e341c3628d61068e2244454c48d232122463628d6103da4444683806d0306013c34c80a30dee1fec3a182750ee7182c8c846c5a222341c0368183016a02cc056804f0d321a6c142802903e6116c69d8dad006212345bd4569871e074c0cd81a70d421a6434e8569079a1dcc44888a90d8a343c6a38d491a821ac45e246c58d8a1a7435081a703360f3405980ad0d321a6c0f381e9222a0a1484b86b11a22356c5e2c3af0a522eaa362c48f0306013c03680a30df21fa439d86f50ff21d2c34e86a1034e066c1e6822f064634343588bc50d8a346c29486c29a1b02cc056869b1ab235ac1408cbb850e0b8a5e2c6b10d8a0ebc5e286c28d8b01b4247869917561b145e2c5291ad9224634e86a103a6069c0cd83cd091e44440c18cf119f233b467a86b1075e2244362477383a6069c0cd8569091e44440c1806f0ee633c467c8ced19ea0ebc3624569891e0e3c88886990ad205cc5e28ff322112f1688881830166013c14e8cb700d600bc5bdc0a315a71bd43fc86dd00b515a6247838f03a6066c0d38183016602b4027869b00da028c37a86f90df61fe43f487dd0dba1cec3e2877311522b4c6878d191a36344468686b10a520a143758569004a431c09d84f3064604d2569c48f071e060c027806d01461dcc45486fb0fba1f1437a87f90dba1ba40e981a7016602b434d8b7b0d622b4c2948d5b05020a7414390bd198d2dee03680b3015a1a6c6ac8281053a0a1c85e8cc495a70e3c0c185650b0e357c0598699053a453c4ec81b902f21bac65d48a9816a02cc05686990d3610f422d8029050a43c23b9c48f071e060c027806d01461bdc3fd878f0e86074c0d386991fe601b424786d11a8e44546cc85290653182c19446d18d361ac41a3860716f508ce34c869b046634622b0c60b16c50e3e0e9819b034e08d488880b30d321a6c06280c7017a03246768d191a4e34a46898cb91a3e0a7483d8d110467346c1a3860b0a522d8a0e9c23503a644440c180b3015a013c34d8cd119ae33a4036823321ba0e3c66c828500522af467582c50ac208c406380bd22de336a2b0c0b50c92194c2ea8509084908c683a8230871f074c05a80b322e2074c66b82bd046a33a486e82332222334403681830166013c34c90db19c614a43058c610d6233844548cd3018a028c37b87fb0e861e3c194c2710c2e113211ac1d30352337a119c0b3015a1a6c0f381ed050a33620e9c6550c92045c1198d4506521b441b9832706862f1411a8561017a418c1b98117222206b46c780e9064e0b0c05980ad009e1a6c569834703a608bc0f381e9050a425c696912f197d074e0c186990e7e1cec3e387e90e121dcc090838f0ab2157431481d3160515861938bc501d201b41618183009e42246c78da103d208bc39f873b0f8e1fa437e87090ee6028c0908561071d42260c1832705862f1403680b50166013c0cf90c70e7e1f1c37e80a322fa34d634c848d22f108d61198d4506521b4419381170caa19241b98343178a013c0638abd1a6a418c11a8dc4a0c70c9c8448bc4846b01b4161869b20c635841a38acb046a2b12831c183016a02cc05686990d360a141408029050e116c833848d1b5934d602782c3064e031c55e8bc500da44440c180b3015a34d456990630d62123c8bb512ba2ea028a831c69b20c645841438280978b0b0c8888183016a02cc0568cc3178a1cec3f48773071e1ac43188d0a9b4302cc5698347212e355c8a78d3295a71a6434d8ad3157d1b463688d7a9a57182c6ac46c5858a013c06386c4957b02d405986308da302cc08b82331152345a1ecc61902bd0ca61198117222202cc55e83b1065233e44548cec8763067c0d58d18865302cc08b8233157a34ac1d68d45016a44c4895911501d201b40c1804f0d320ca46cd80c9090e028c37a86f70ff21fec36e86c70f1e3fcc6cc852907620f5e004805a8763029c056804f002a1124016802f08ba02346624329a2f60ca4192911501d2013c1eb82310e7e1f1c86d8d9909160ec21ebc0b50166175431a8da50bae10b46d043b180da060c02786fd0da2028c06391a7076200543be83d707b21f8e3fe87e30c7945ee88a8183009e45ec117873f0f8e1c248a381411b3945ee05a80b322570b1489551319a8a08cc08b80b501661a6c45483a3064634d4162917c9a6b013c08b818300aa34d2695cd9f1152349a55ecd450466045c888804f0caa192434d837305860c9c1a1917b1fce2af4661806d211244c46ba80c7046a34ac5654235830602d40599195046a1cfc3e386fd014618843188dc4a32b02d405991a0a263))) (q (q (ReplayFast.packedGroup 6 0x42d40c180a7009e1a6405186f50dee1fe43fd86dd0e261d0c3c78da11fe641840748169068e34646cc813d20e2113a830cce119c641742274773957a02cc05a81d319ea06ac44881a922a60ec43b94cf583a6454c67a8abd1b2a0b046ab4cf5957a074c8bd815b2222454c85a8183009e028c67a81a71b2a418468b86991fe644440e99153216a060c02780a30dee1fec3c786f50ff21b740ad8cdf027a41dc2278d82a0ef013c838c00900b141860e9905fa2a6355a67ac6fb0fba1f1437b87fb0f1e1d0c38990b503061a640d68cf502ce0594008905f068e36947f9844f1b31417e37d87dd0f8a35646888d611aca1ac42b285871abd33d60c180a7015a1a6467a8da120be34647f981791b3233143058043089a1174046505f8d321a6c1a38b6916c63fcc7e1c6b1231936866948da520c20d1c1438169001e09ba67ac6991ab234446b08d650d6215940df81b9175642944ab46ff8dfe028a0add11103a6454c85a8183016a02cc027869902b606740cf9177112245d48bd80a30dee1fec38987430f1e2af47f98161068e33d46d686b10c0e3f0a67ac347087f182c82e9076846733a42948ce282c33714294905a82b7074c0c180b501661a6411981ab0352056c448816119ea3fcc8c19113068e362c69e843e9b1733ac2468ce29a7b013c8444cf5a2a6460c1d8489191220afc16091831b4922468a98d592306425a0b0c15b046606a488881d322a642d40c180b50166013c34c80a30dee1fec38987431fe6460c1c6816102c6003c0748275216e33aa0b0c23302b60e3437c87e90e0a1bd43fc87250356153c0c1869902c20d1c4488d18871b1be43f487050dea1fe439281ab03a6454c6ac90dd1a21056e11981a9071a2af40ad843f9b4234a20adc1d322a60ec4050815d19ea444485a80a7009e05e40ad848d21b6338c663813d225e417c69b8287006207ac13787450fd21b8402c415b82f202840ad815d0d36416c8308ccf090a111421f8287054636dc5a582731a7a428c3a287e90d950ec6878848d1ac90e3611981ab03a6454c1c683b10eeb425c8b743b1846606ac0d4838d02ba44440e99153216a060c05380ad009e1a6405186f50dee1be43fc87fb0fd21b7439287130e861e3c38287731fe61dd469483b11a364174305844b04e6117403f8287012232e23bac15b02ba06a40d58cf52222074c8a990b50306013c34c81790eea04f4898914709e615dc2c181cd1b16181c09e911103a6454c85a804f04ea001c02c4d8b8646369482d86091fcd1dd665a912f1b151dce88881d322a642d40c1804f01461be43f487050dea1fe43928cf51ab243c46888cd91aca445489790a6846744440e99153216a060c027869b22ea45ec11981ad071a365416080a30dea1be43fc87e90e4a1c143b9877519d241c469347758ee6074c8a99175222208cc1c68d95058245ec85a81830d3214a47f98d1b19c604f48454773a222074c8a990b522f6060c0279175071a365416080a30dee1fec3a1869902ba45e40ae911103a6454c85a8cf522f6060c0279175071a365416080a30dee1fec3a186990a523fcc68d8179198e44bc82f828721b10e368c281d28467074c8bd915322ea444485a8183009e1a640d39177068e0afc05182330dee1fec3898743157a058c007826f04ea0a1c1c687731b890e3688881d322a642d40c1804f01461bec3ee877519ea029c059852920b61ac41c683ad05ed45ee05a80b30d3218c48bf918e8467074c8a99175034e45dc15f8347222242d40c1804f0d32028c37b86fb0ff61f743a18775157a08cc6e291799a4e3fcc0bc8dad199a182c82f828704e508ce8bb82bf068e1a64294905b0d620e348bc8ff3046545e634f869d0d3606fc2d18b70a2ef1a646cf8ff30a5236628bad0f10a5235828b8c60b1b3145be6ac82c11b492246448813d233a44c2838c13d038e41c48a350d9a222074c8a990b504de09cc0f58d3d0c1643626c5ccd9196a335482f81eb1b1544c6027813d0239445e0e99153222244260b991091a15113e305844ea1bb44440e9915319e6060c02790dca22b074c8a98d11222233cc0c1804f197e05e48638d6121bb06a466c813d228e465c1ba81c6a18f1a64358852913b1425e15f918aa11304f48cb4d0da1ce1e6267ac1d3016a02cc6868cf51ad6460c04a4cf59a1a02d40598cf5217218c46bb4cf583a6454c6868d53057e444467a8347216a060c05a80b3009e1a6405186f70ff61c4c3a1878f1fe635b482e91831aee182c83bc2730c2e112a82ec2bf068e00440098169088e09d2686c0b5016618c46864da1891a425a686c1d322a602542b48d0d222242d40c1804f0d3236848448d0b1a5245840cd819f19d63714074905d01461bdc3fd871320ee05a2844c04f2222074c686809522a615a46d090890c0e42f2862c6992321425e34c8d35091e425a85ec60521e1422685a869902e64224688819f1ac21ac4630852921e142260c18699068e3f0c358908920ea1d0c3fd86f7014634d484bc19f2321422624680a30dee1fec3a19075851a09ca6d0d153216a060c1d88cf91b4a35646cf911901461bdc3fd87430f1e445c3058529089e004c8624d0d8d3a1a840d781d3016a02cc3188095079a454c88886990d3634346d08bc9174e2cf45e1826d1aca33cc6ac86b102c205741c18d610352) (ReplayFast.packedGroup 6 0x1a6c0c290991a320cd41d551798d323ec48498d9aa2e31a6422dc07908b545ae24f8b5ca1b7182c5bc4b498d3e01ec231847d0d362d2c5a8861b1691245e5ae815b0d321954324869b06e6245c05d80c5018e02f4064911521de0d1c88b8073093e449486d916b1f62346c687883b22b60d0c6698d2922df0c9c3058ac4a2d7127c1b9854f0caa192434d8da920b235346a58343064e456c562860b1b6d449616580b8a22f1a646648fb11971445634c8d131f6235c2877c69921d23ec4688829d197143a6664829d1ab9437e6b2829d199d10fe38987430f1e10fa48bc6991fe6245a851c4891b57429c82d4d7380f21a6422d83dd08b20b2c6dd80b901aa079248bc917068e063c5ae806d02b6013c34c8d73090616042be84f30b06437c41d8ce31b5603a40a0811d0e021c143fc87e90e4a1c540b190a3214e36c42448da91f62346c0e68179075e331c6b6807305964372851cce3057e428c6a450df922e35cc1a3869b088a2de283fc3af1675017e02f9071a1d207326b9c917057e063c5ae806d02b6013c34c80a30dee1be43fd87e90e261d0c3c787051ae610fc41d849f19c6160407484f321be04726b9c917057e01b40c7804f01461be43f4870516ba127c66b90a71ae5335e34c815b093e1604279804f19ae03a408e81411b7d418e16586309ae71a645ae815b093e16042798917057e01b40c7804f01461be43f48705197607b466a8da119ad353682c8ce499af20ec6754cd5831e01b483f43d7809e0f5a21fc347057e063c036843e922f1a647f9818f16ba056c34c90a520c6245c244848d076220ec6d480771a46362c7d890e5064e346c8cf90ef1ad9245e83182c7031e2d74036815b009e1a6405186f90fd21c1448b91531076127c66c858101d213cc08e81411abd245e8318b5d21b244545ae818f058e01b402780a30df21fa438289171977056c02786991076127c66b858101d213cc08e81411a99245e03b82c7009e028c37c87e90e0a1bd43fc874b06e6056c34c869b122e02dc2c084f31076336c66a8cbb0505335637c87e90e761bd43fc86dd009e079c0f9822f064e41c466a4cdb809e45ac6b98cdb0282047a48bc07702b61a8434f86990d3a1a6c140828503e60ac424f857d0172245c06985a8a22b01dc5ae815b21df0b2486ec69f0d321a7424f857d0172038c06f85a8a1b30b1c036818f02b61a6469f883b093e436466c506396ba42941b9815b0d321954324869b1aca36c403b8d231aa243742428445107636dc1a18ceb1f623f9c07483271a522b140ae9062a1bb359403b8d231aa20dcc1c7818f00da056c34c883b093e33ac86cc58101d20c9c27990e2a16f1be43f4873b0dea1fe436e8d6500ee348c6a88373071e056c027869b23360b240f486eb050a08bc09d802506460c9c0988ceaa14b128c85290a785b218c2852c15b0946063c844909710760e3469f8d5f19b20504851c3272105425e15c82c31a81422e34c84a30b0213cc0c7806d10760e3469f907f19b14226251915aa0ff03a419390e2853b0b2414e4b5d96ba363a83bc275001e058a838c03100b536ee03c849101c602e25aec6991fe62d726d2c02f010934de6d4869f0d3a1a6c2d28d1b0b122dc20e9c04f0d3601dc69182851a9207cc16281d31a6d36860278c269a7b013c34d8d23050a353c0f982c303a634ea67ac0c7017a3302616c7950955309e88f8230922f1a8434d807705020a1405c81f3122d2d762948d8296b336d4036848516b2358415e90ee96b336d4242806d0d3601dc140907f05de35d2569c2db0c61245e06b82b08ee70acc318438d85aa18c20e9c0a300622b4a0adc0b3016a44440ad80bd0192074c65b8d0120f618c488b41d3816a02cc34c869b071a06740cf90db0ee618c40e989171b3e36b46e283470ac1245e0e9877321b60e340ce86990d362d745b18b69122e1ac48b849178ee61a6c34c8b5d016602d4318838d033633ac48b8b5909ee36fa5aec1d3016602d4318877321b60e340cf819d03361a643248653068e33846d28d990c1614246138d9c83a702cc05a81d30c621dcc1c6819f033a066c8a986991ab233646b08d650d62245c61684f71abd245e1c6819f0336192432985088ee7056c05e80c9016a436c1c6819f033a066c0e991530166192434d865322ee45d43b983470c62058448b8dad0d6214246d584f716b9245e1c6819f016602d40e9815b017a0324318816122a645d40ce9177068e066c3b986550c921a6c294860b1b76050448b81cf224a2cea3b9c233196a41ec672438d82b6031468b415b83a602d4059869902b63fcc8c1911682b744440e99153216a060c05a80b3009e056c1c6819b033a067c448917b01461bdc3fd87130e861e3c8c186991fe633d43b9906101d205a41a38d990c16113c22680130c2e09c23b9cceb0ee6369267ac6991ab243c46b08d650d621814630477381d20d1c0b4438d82b644440e99153216a060c05a80b3009e1a6434d8cf5035606a44488abd0ee63fcc1c68da10e261fec37b80a31b16444c1a38b6916c634f43108d289b4305940b380e9068e33821c6c0b3016a074c0d588912222454c85a8183009e0ec41c680a28ee72af467a81ab02b61a6434d87731b423fcc889834716d22d8c3108d949b431dcc55e80b3016a074c67a81ab112206a40ad911122a6)) (q (ReplayFast.packedGroup 6 0x35646ca8ff31b32182c230844c98c300248a984a10eea01b402780a307b21a6434d8da7160e318466bc34716c9318624f8d60960f454c34c869b0d622da4630834721791f6e0c781911b3d00260ad86550c921a6c00482cd07560cfc3ed8483160e456c1668d9522fe123482c8dbb107636b2583c483094a462c69e47db80120f6458387db22b63654166815b0d32361c7f980e31b0602e403b918711551f6e583800902b6424c1ec869f0d321a74252918b0b4a1f6c6878d4f0b1231423edd09306520b343ed8cbb8c623652583d0b301620024166815b21262c1c86e8328960f00242508d9501623514166815b21ba1f6e45484a502b60b3434d83ab0646424c34f869d0b4a1f6c6c748a9a126345a3edc06d009e0b141ec86990b123154627861b07af1f6c0514329832206146934091857a41aa004c69901220024241915b21f9002600480911b3601b40ad804f0d320ca46cf917b092a06148ad8581071e13cc05186f910761fa46708705232d0ca600480911b36038c6a383d900da056c027869903220f5c8ad838f1b2a028c37b87fb0e861e3c7f98d99089e02e41648d5903da0ca2227c69900ee34ac45543d7801202440e9c4931b35024600483d902b61a6432a8649031e024424181d30afa456c2c18ff310760d0c6c586c307ae43941938b0d0c422c1a1ebc0550d3236dc66b8dbf1f621c046738d290ff2466a0e9c69903a645fc4548dc483a7120c8ad4091831e01b40278091093e456c1c780a30df21fa43828cbb0122002424f818f00da013c0ad83d922b60e3c05186f50ff21c9434c857d0b061604279854f00aa19543248cd51a9a3ec441d834319a632b436181cc812300241ec815b0d321a6c227915b0122353c6a58d510d62038c5b488b501720d1c8af4091831e01b40278009089e456c1c780a30df61f743e286f70ff61e3c37a87f90dba0f6434c869b1fe602440e9834716c63f0c5b441d38d323fcc0c7806d02b61cbc1eb90f10592074a397cdb51ac2038c6ce43d7831e0f640ad86990d6222d42b2872f01720b246ae858307b201b41eb844908ba1302397c0e301be43a468f816782f2431a048c18f00da013c05186f70ff61e3c3a1871307b21a6434d8db7216e416c071834703da4174224886d02ce09bc22e807f050e0244667444f831e00241ec806d009e1a6434d80b1016e12841c780a30dea1fe436e872f092636d46db86b116d20d1c6ae90e9229e0a14140802f1a72006c01281e7050e1bac105813b062a042a004cfb9089e0024036815b009e1a6424f858122b613cc1c79182a0c31fec3c7444f889e3ee62418489090a456c82d444f831e002425283d900da056c027869f0d321a7422785810afa13cc8ad838f01461bdc37c87fb0fd21c4c3a1878f0e0a335c65d8ff31076335483085a921b2037c6cec077059202e222cc07908b1113e24f800987b201b40278699001234f42278d9f03223fcc6cc915b071e365405186f50dee1fe43fd86dd0f1e0f5c88b4d3d8d32121c2429190889f00248ad838f00da063c02780a30d323fcc37b87fb0f1e0f64036869b1b3a34f41a38b691b2a113c8894d3d8d323fcc37b87fb0f1e0f6403690b7197a3ee2009c04f01461bd43fc86dd00b6001c118400987b201b40278699016202dc2418d3d1b3e06447f984a11b320e3c6ca80a30dea1bdc3fc87fb0dd21d0c3c791170012004c8b583291ab145ae34d829d0502331414384630109445e22784491ab2118c14e8cc49a7b120c036804f031e12841c78d3d0145444e3588dac9f7336b46b08449053a118c6664da78dee1fec3a18713031e01b482d90b720ba369a69ec6991fe61bdc3fd878f07b236746d38cbd031e120c05b80b107b201b469e4da78dee1fec3c78483015602c41ec806d20b6112422e845f08c6369c6678047011934f669e8dad089e35826cec6f50ff21b741eb4cbd8d6231925aecd3f053a32f211ac4a50d3a1a7c2d283d90d321a6c6e28d29216e162411a4917998a0a746ac43d982b62d7448b83d90176031406380bd019245ec88a9117059a424c0398d1f0ee7125405c43d996ba0f643b98d9d05ae441c04a4d9d8ee60f648a9916b122e1a646b58ff3214e15a4889917c8ee70f643b9869916ba056c8b5857d122e015434d82cb22f236741d583351f72038c6568155224a20440ae880a9b3b45ac1ec82cb0c62056c34c8b5d0afa35cc48b9113231d0f666ce9185232a0f628cdc7250399465e0749130a32b461434c8b5d02b645ac2c086550c921a6c16683ab231b141419f51859b3a186448b8699231a43f67f991129b3b45ac6ca8ad316ba245c8b5869902b616042be877322b6160c279806d00aa351c6cd8d6b1b3a45ec7f9883b071a3ec487e8ce7030a36646708d5922fa111407481ed22621c0438387f90fba1c943a381c902ba09d23b9d16b122e1dcc8538d950912461404a8d6b057645f28c2d16b16ba1a640ad857d0ee6129434f869d059646148b58773214e3654244918f912245f23b9c4a516ba056c8b587731b2a12248c6918b02bd46361c7917ca3171a642be869f0d3a461684985a8a30720ec6708d9d01d206340a090af814642bc08e4773a2d61dcc48b916b0d322b4c8be8ff3090a36628becb5d02b6245c036804f107633846ce818d028241928bdc6991b363ec468c509982ae) (q (ReplayFast.packedGroup 6 0x1dd6193906a8ad3464c2b48d528e970bc405c472f8c163362380c2c31a7d0f66167910085cf125c8ad42318326065c67481771a0d00260ad80090176031c064823105ce33d46b8807302be0ec616d90fe85cf08c400480c5115108c61d883d90012031c05e80c904620b9c34c8701198a365483d878e8e030ec413583d90012031c05e80c904620b9c06286990d360d1c5b18ff30e02357c305844d1f62346a380c6991fe61a6c1ec83b1068e08c45b186091b610ec61ec8009018e032411880c50d320ec488a8d6b112235da1d8c009017a245c00480bd018a0324877823121be056c1ec8699076232f439743b187b2002406380bd019208c424982e78d321a6c6b88d9b1b6e43a41a38b630c161dd2118c009018e0f64350869d0462125c8ad8d6b1156056c118849722b6002405d8cf500e602e416c88348463002406480bd018e02ec0ad8d7119920b3c0398013894202e2004c0090462057c118801309062b4a118c01300120f6435086990d3a1a6c1d8823122fe1d2c3c982e7068e2d8c5b486211b8a3ec41e68d290d870ebc59a42e7802608c434c90fc8463004c11882d9090618c2118c6c30026027c241823102b6013c02a8699178a44646cf858122f63ec428284f319c232b407491310e021fe436e805700660b9a663c62918c320ec1a14bc587b20024583c6a10d3a20d4455c3c90c5120d632a864906751be60ee85a28d870ec4009848304620f640ad86990caa192434d8d9b214e0d1c6a58ff31b52122c6a69059064e0d0c55f46298d8618a21d8c01300120f640ad86a10d321954324869d0df245fc3a587931b2a12341d880771a4643147d883cd1a6a3fcc41d83431b320ebc3144793802608c434c8db7091a1dd67f98da88e9742e46bb46f9802615846ac90f1091642946b0456189060e3219ac497214d0b9e2138d968463004c2418489090a416c8518ad30912121482d8d3d09060f640ad86990caa192434d863105aa43c47f9883b1b3235241a18ce303cf0d1c1938abe80270024009815f00260f64036815b009e1a6434d81e70462454c3ba8c61031e028c37c87e90e0a0b9c4558b65089a0d1c2b0858085cf004c118915307b231840ab86990d362f12118c1e702b61a6441a8013071e0cd41ec806d009e1a6c1738d951a8e318411a80770baa430411882870f250b9e009838f00da013c05186f50ff21d2c19a83d90d321a6c6328b6506f60b9a0f3c01307b2079c8a98b0718c31a646ca8d591fe61e3a583d15300260f640ab86990d36127c2268b071789079e24f87db0d320f6400983351fe60e3c05b80b100da013c34d81e71b2a366462f90c10c160a1c1408d5883cf0f64009849f016e02c434d8c61050a0a040f38287198e35444558d4e998f01b402780a30df21fa439d83d920ce08bc19186c298c3004c1ec81570d321a6c22688ab178b45845b248ab8d3232f219ac00900260f64036804f0d3235ac6bb8335031e0b1c03b8d230146350437c87e90e0a22ac448815b0d32160428284f319b522ae00483d90d32127c448ccbd1ae9004e88180130942429a009c15b0d3212840098835831e063441a40139156128403680131a8e0e3415b88911ab1004e45582b907b21a6434d8cd7094218c416a8012915700240368d6b031e12841c690a71aa6350484b889183da3682009c06d1a7e447c009478f9b32182c62f43358d321a6c8aa8b64846b1a646328c5f0c363172004c3d902b61a6400482cb046a120c19a863122fe3654246878f01c602e445a862111551e3e34c8db51b5235cc2be4335890612242428daa846b0024165815b046a0cd40c79099212645e43ed4335846a0024165915307b201b40ad804f0d321a6c3c79093074e0eac1d68323066a2f143188d9518c20b0405186f90fd21c1444880e31b7602e403988ab0c16209c68d8179198d31860ad8d5d1a223364071813d01d202e489c807302f232fa5e2c06d009e339c69c82c101461be43f48705092622460278d1f178a33923c7c23500120b2c8a983d900da056c02781d30c62224405186f90fd21c14695878f18c2362a695cd9b1b2a038c6dd8d2b0171318634c869b18c1362e34c8d651ab2357435880e3116a02e20e9c49f0942339c69c81d3089a357e34c869b068e1ac45b44d398942124c6db4ce789263572630c34716d221b435880b901c636da11ac0090596056c34c8c61046a063c0c69099212620d63ed883519c108d611a800902b60b2c34d83ab066a0c8c8498c6122a6339c65d423598c2002416583d900da056c02786991122028c37c87e90e0a08d4853878f1b2a367c7f990dd1a57113c6cc478f8596454c1ec815b0d321a6c22685810ac20d1c43690dc8ac313cc027850519b2357c07481410239113634c869b1ac237147f983470ac236b211ac06d009e318400482cb1122028c37b87fb0f1e454c1ec86991a56113463080090596454c1ec815702b61a6434d823501be02e443688b50d62458211ac6fb0fba1f142a7800922a60f6434c869b046a1ac45b48565068e16246884d2b98c2418c004489588c62252630c0090596454c0ad869b18c20dcc84983ab21320c8c19a84a11b2a339e036804f1aae0b0405186f90fd21c1466f9147027a345a630cc61093e1f6a630c00922a612843ba83d900da013c34c80a30dee1fec3c78c61089b) (ReplayFast.packedGroup 6 0xab434f86990d3a1a6c2d28231068e1cfc294899f16862d7c59a8a0700fe06fc65c42318d3a1a7c2d28d53197e34446b08d5d08c60ebc2c48b8483cf425c0c7806d0012326c6548c9d193e014c0678485068e07b405186f70ff61d0c137828705160a246488c9900e601140f380d30115079e1a3869f0d321a743978161894616a42be407d8caa192434d865300fa02b4059818302c233e467f8cf100e2014c16181e72212342c8a7829d050212346778cb7050e00d411881d3017e330c676854f0d62066c1a18cd11a06142419384f7160108c60048c9508ce118c67d84351a01079e05a915a82c335ec6c18701071e01f432a8649087e0d0c0b0819f0462453c14e81e7085e01b400486991936324c6598c97193232440298327091a00d40bc80bf13224344221898e83cf1a6c03e80b3015a08c4142802500360a04143869f02c2067c14e914f04d61954324843f06861c0403681830c82194434e865303ce11f412e85e90b9a10ac34784f104661c1c1ec873d064e352c5a48b5c87b30e0c4fa815d0c5243ec08642339b6e333c6e384631fd508c603e81610caa192421f83430e020e3c119842f04610f5e3059164846308cc34d825d04620d1c86d869b1aa233ac1938ac68463359469f83d70bae358a0b0c6550c9210fc1a1870100fa060c05980ad0d360584135914f053a0a041438231085e002434c8c9b192632cc7da8cb1064e0f62118c06d0ca219240f3825d0bd208c20b0c44f068e11340b0444f9aca34fc66c8327089d10fe380807d033606a421f842f02cd058634c869b158a2afc305816082cf00246598fb51962325c6af8c9d053a059c648443f80fa06a40cd8701071e060c350869f0d3a20d421f829d08fa0f2c4558634887f01b434d87db068e213c6e28d271b6a1234305843f019a1fec37b88710145213e2948d5f189d1c0655e807c8c6b18a431a815d0e010f5e0cf806d030635746888d3f19b212140668053064e0f5a39ec69b19a6339439e8cb48fb71a7434f85a50d321a6c6ae8d1122ea35842c48b0318aa0e0c5af473f8d3633346938db50e7b05e4231899a8e5f1a7434f85a500121a6434d8fb5196232a464b858916bd18d634c869b158a2afc2218ab8888f22a43144233801232741a3873c80fb33dc119807d00ee0b240048447194a365486e863522ee08d2223c06d04661a6c03e807705920a04143829d229e09ac32a8649031e437439f87db0e5e0d0c31a825d046236bc6a48db1218a175c3588c8684631a7c23e8231109e1c1c22382348e0f1c1c593861b1659213e6a88327109d18d632886490c69213e34c8db721be05842318ae08fb700240f38ca68e7f038c83e472f80fa01dc34d82c9050a009432a86490676053c09841e7801232cc2468c9b00a6079a383c699160a2c842218ae68e031a6c4cb898b06f62632368c0e30ee508ce03e84a1059218c2118c69f08fa1a6434d823319ca32d42318b4317ae0e0c57041e78012326c6548c9919220b0c01a84630186074e865808480fb01f40e99109031e06343ed883b19c1074e0e98cf9211208c20e9d0890fb501f685a81d303ce44243688d7b0caa19241a187010d321a6c1a3807d1a92338c6d8805303da03a41938acb158a1ac430d8dad046e127c2c0873f09e61f1c384812080fb195432483430e020d1c39e80db00fa35141938cde889b111c2268d5f1b29111e2948233064e353a03ec3470d321a6c4278851157e2b1422285290e5e182c22380e91aa2371424f81ed0b0213cc66a81210e0e1f743678747002a09bc016807d050e022c667478f93160dfc4cc473d80121a6c64d8c9322de32ca368c1e72212195432481d306861c040048699193a356469f8cd91aca014c0748327089e127c2c084f302421c1c3ee873d04ae34b40f4822e8c6b09742f4444f8d3235848ba83d98d622c320f3c1e70f1e33fa0f3c2cf03a61a641ec84a10c6a079c20e858083cf0b9c16786550c920d0c34f869903ce036c05c807308fa113c6cc91771b362254662444f8d321a6c1a3885110da21cc434823308860c9c6a441e78caa19241a180090d321a6c64d8c93194a3ed40f343d985ce0b3c32a86490686002434f8699193a35646ad8d3f19b2036c19384a1017201cc42f885908fa110c42a41d39aae0f648848bc503a632f46ab83d92212074c41d8bc501b61c0434c86d11b3234648bb8d95089e182c05c891713aa05e466246d19076442485a8cd716c61b448624b63868e20ec06d86990d361234305887116c621cc294843f0172349c3fd86f7014602fc48b8ccc99af0d1c41d80db0d321a6c694816110da02e448b899f02f2333a627cdc50d3e1a746274cbd9fae054406d86550c920cec098801f195b0bb405c4c4f8b4a32b46db41d387b2355c34f869d178a074c24f84930b3e3f2a0e9cd5707b242d441d849303a636646d68db1068e1ac469b41d38d3a1a7c2d284830e02074c6cf8d4f1b8a349c6da8053019a456421f41d38d3214a40e98cad1a3236542c4860b189d32b634c869b068e357c5af85891a512f1600486990d3632946538cb3068e182c5b1883b1f69245e06d82e9219d1c0638082bf057a351a380c7011ab122ae19186291b0622a62948d8e9123452c316415b867e45a2004c15b20de002467b47938946429a397c72f19d51e3e679860902e5))))) (q (q (q (ReplayFast.packedGroup 6 0xd1c0f680e9017a00bc13a87450e861fa43fd86cb0e0a1cec37b8015024208dc05183d309e617542418424889b0b0c029806d089a11f61a381ed089f09d43a287e90e7641aa226c2c3031e0f361e68e4c888f156c05144459e063ccc74b8f1b1bfa38bc15b806d03da031c1459052887f39f47438e131d06014c161806b051644821ebc169079f0ca413a43cd9bce031c84181411e450f1e2be857f09a614fa194d1370e2d0b9e3e38776846b1a9435683c882ef0f3c35383c682e73bdc0b0c3271cb1056e00986550c9205840bb815a82c333dc0098161059a1a6c1d58167016a1944324817304ba18c411a417380260b3434d83ab035622a20b0c013059a1954324869b067e069c1d3816105de41ca0b0c1670026192432a833f034e0b9c0b0883b02e60b34328864904ae097444885e91b2a11146a78d61199a34ec6e082bd051e175c85642e781b6192432a833f219e004c0d390a082c3004c3248655067e069c41d869f0026424c34d82cd0c92195419f81a7074e1a740b08ced1a0e33cc8848cb705ce11f468085a50b12118c5a2826d05de28420b0c01321261a6c16686490caa0cfc0d383a7065202c40b08d110c1632ea0b0c6990d360584294882710da05e465f826d05de20ca0b0c0b10c620582194c0132126059c06d86490caa0cfc0d382cd01720ca4688860b09423652194c01302ce0b343248655067e069c19186510652097444882358bd208d46ca4329859a424c194869b074e14a46a78161199a014c17380bf16b10b663fc8710853b01ac0608293006a02020b0c43f1ac1004e8888cf71af6058400991530d421954324869d053a0b640b3824d07920aa46c183cd0f26113c19e83d6879b0d1c34c869b1ad2363c2948a07051234ca16cd05f00250a76009826f84a2059a0f3c19b0171059e0048ca282c335ec34e86a102ce0f3400991530d3605846b68d1b1ab60ebc14e41618d3a1a840b383cd0026058421781e70026059c34e86a1079a05848a9824d05520b6487c826e85b312142468db684df004c8a981670d3a1a841e681e705b20d1c34f86990d3611f4137886b10e2110c433426f8d42004c8a981670d3a0f340b0824d03ce0b640c78569216a09ba1ebc3d71b290b666a98d651a220ebc3028bc284df09bc16c8d13018232e216cc0cb017e3302137c0a30dea1fe4374826f1a2634bc6608179006a0a3c040426fa15243020f3c01305b2059c34e86a1079a429c251862d0486111a0b0d1530012327c0f3879302c1059e00980090ac2004c004826f02ce004c1288009196600248a9844c82cf004c1659107002600240b3856184a232920b3c0130012059c137c251194d059e009826f04a2059a24bd09504e909be009915305ce09440048c9d068e1cba009ccf71af6360c009807d0caa19241378d950676125c3028fe6892f1a6c59e8bc907062b6a227c19f10750f5e34d834707ad113634d8c9d068e436a222c529046910fe3058dc4853b0d1c59e416180121a6c6598c9d192e182c1a3907e802701f4350869b02c201dc16a8281050a07cc158829d01a6004c0b082d521ed0a760b0869b05aa01dc140828700fa425c0c7806d053a35246b68d1b00a60ebc065856120cd0a7603e816105aa43dc350807705aa1a6c140828503e60ac41439097031e01b40048561053a128c05c80d1087e327a14ec69d0d420f3484b818f00da0a7421f80d1002510fe0048c9b192e435402983af20cd0a76004869f0d321a7434d8c9f1a2635d406885290172125c2d28d710b122e8c5af837b18a9058655e81611b0508c606784870145058603e816104622c1c34c8fb1115109be350869d079108c60b0849700fa1a8434c869d0d360f341188d3f1a82343c1a383af16762cd422185291662353c25c857c84631a74350807d079a058484b818f00da014c118826f068e07b421f829d1a2e014c24b869b075e032c59d8445184d10fe03e8d6884df1a6424b857d0b061a7435083cd212e1a6c6a98d11075e032c14e826f16761114845429d8caa1924663426f831e01b432a864902ba072c39587dd0df6028c2228c6115b108ce37d80a2846301f44548b0683cf002434c869b193a327c64b8fb5068e1b0a0b0cd4500fa079c84b818f00da014c0b08231053a08cc1a381ed087e0a1c6b4826f0e921f1c37e8d87090a438221fc0d9219d08ce84b8d531aba033c119429d89461a642c084f30afa160c2a790970d421a7c34d82ad08fa0a741a3843f1ae233241458a09140e110c502443f890a10fc66080cf19aa1b2465a443f890a014c0c7806d0186118c1ecc0a30dea1fe41c7c79509510a7684b8d53197e35740608233890a422a118c053212e063c1188233068e07b414e8db5090a03640368d75019e0e3c0514233853a3582118c6a10d3e1a6434d82ad08fa08c41a383d9046635c46da828b0a52281a1eccccd053b14a458342338d321a6c2318a0516860a2c2948d7484631a6432a86490d3632fc6b08d5d0a52118c5a18bd707060cec570416180fa079c84b86a10d3e1a6434e83cd046205840688053031e01b4119834703da0a741c7c6f70ff61d0c1378287219d0a7614e8d711a3e36d4065916c853b121405180cf019a344a119c69d0d3e169434c8d531a2235846ae83af0a5216245d142318d3a1a8403e83cd0d3e1a6423e81610d42) (ReplayFast.packedGroup 6 0x1aba23bc0d708ee02323e2c6c518591ede182831302151dde1ed842485c30a1c04740a381461ddc77b80c705c10f3e0f6909b21d608bc13a8323068a0e82051c0a31d750ca60b1832904e9028e3bb80c71dee07b403780a3033a034c3db813b22160a1c1e741f783ee08aa3ded0e700b51ede06381ed056a442c14382710f671d1487391a288fb0b6c31943cf879e11f23bbc7770f66030471347b38eee3aec3d98df28f6b124c21247b38146067406780bb0076054c04681df09723d5a3c2cf5d0bae1e147af47779dee1ddc170c1ed1c4e0a2c17047b181e21d923bbcebb1dee1ddc06987a5050e0a246ef804501151dde3bb8ef70f4b07b4170c2b505c11e7601a81eb010244cc138479380de0a240f5847c8f1b03840ef478b856a07ac170c2e104e10f861f083df0cb91e1e24484aa8f0b0b6c1d44783833a07723bcc75f0ea91dd639987448d2f04f434b477184ea28c43b8434182661a0419d40a39dee028c19183411dee028c19187751e251dde14390f88eeb3a340f682b701221ce45188275068e3d0a1a0cf331d0e3c3415f834703da09d43a290ed045d0ce619c864f06810b9e0cb82e680bf013c02f447d856a11f21c8c2bf0721074e03581d2842f040c10b476f80de45123b1c0c909511d7624391808e9b0ae48c447498d363fea3a1c18722611d060358da48e7f0af4856405b809e016a02ec04f00b90166027805882c701b40b1422f80a608ba042c06b010909c6037827082cb01b40b2416980da05a2040c06b0101112e038844a846f014c11b412180a2048208ec0510239047e028811e8237014408d444980e21122041c06b010509d6037827487af197c1eb473d8fe21d8a386c7f10e191c763fe871c8e771fa43eb47358fd21ec2399c7e90e651b163fc86c48e631fe43c6472f8f0a1e0a395c7850edd1c8e3c2875c8e431e1439147178fa21f3a389c7d10f791c463e887a48e0f1f4439047058fbe1f5234fc8010d3d1c063bc87c88dfb1de43da46fb8ef21e7237bc7790f151bd63e387d88de31f1c39a46e18fba1f12367c7dd0f651b2e3ee872a8d3b1fec34e46c98ff61e1a363c7fb0e6118f63f3863c8d871f9431e469f8fc218f200ac6cf00291a76363801480af0314027805687170d1c0c782bf0715024602980908d2f03a4028909e8d2719e4349469580ee401a348c07720091a3e32f86968cef197c33b46418cbe3f3222ac07908a9024e0398092811f01cc04745cd8cc2173222bc07908ad0a1603b828484fb01dc13e427f80ee09fa140c077050118d603b8fac850701dc141435d8d360d7229ec6990a7914fe34c853e8a771a6429d408d80e60232045c0730115174e33085d28b9f19842e745d18cc21742278c66309e10c8633283208c53197c34845a58cbe1a521b1c69b06c50d7e34d835e86b71a6c1ad456980ea3e720b8c07502e105be03a816e82eb01d40ba45418d3215020adc43d02b515863328fd88abf0024653455b8012327a051c0a31e8511f63a08270889f050c0e44057a29a015a051cf2901463c4a02fc58b00bd0b9636086ae8147028c77b8e8d03da01bc15c834704ea1d0c3fd874d1d760a3417240a3814611360a6819b210911161b782a887af19e4347439180de0d1c13a87490f8e1bc41c8800501010b9615c80cb05c90f3e1d681dc872301bc0c78347079e058a118c06f0e561c9c3ee87fb0e8e1c4c83b40a3814608c47a14273850e442a118c2311d0e3bc47868e5300da063c1a380e900a60b0c0f6832704ea0f343a287430e921fa43fd87c70e0a1dc438c8447024246ac1c8816302760eb40db855d1d6e3cec06c819f03b908c61eb82311e260ae403781ed04e638f4706834704ea1d0c3fd874d051603041714273864e07b40378053057209cc709828b18b509ce19381ed00de014c15c8347089d08c615c8eed1cfa392c70d806f031e0d1c02880e901820a2c13987430e921fec3e386f70e9a1c640b181791d6203640a982df075a07740cf8f0b046211121ebc3d71e263a340f6806f00a60ae41a382750e8a1fa439d87751cb1111e0c78053064e451a1ebce7d07ae033c222c42f1e0d10fe2cb8fd087af3bb41a380d10572433c226828705c10b961d782e48147028c7a143cd80da0f5a051c43f079a3bc47768de31cfa392c15c806f068e013c063818f01d211140b481630a4e028c758813d075e111c785847d0e8a1d0c3f487fb0e0a1c9c8989199039911f6063804f00de0ae413a800700ae1b843f4874f2311111e074806f088e41d2051c04f00de0ae403d81af01a611343a287e90e0a028c2b0811d099214ac3db88010e360602051c7430ff61bdc3a287e90e0a028a226c06f00e609d413981eb050e421c76c44478e8a1d0c3f487fb0e0a1bdc223811c888b031c027834700de0ae438a87170fd21f74370874704ea09cc0038287221643cc75842e7888a438c090855f0e120b9c1c844458aba156c8958390879b10fc0b982c300a60f346ea8e871d0638f403781ed0326467c8358e750e761fa43a2910b050e09c21e6c2c300a601b423e818f05860f34786443f888a05cc21f40a3818e013c15c80a30ab6158408e443f888a10fc222806d031e11347788eed1bc6392c70d82b9068e013c14582730e8a1fa438291470ac30504784444d831e01b402982c3089a37ac7868e531c3e)) (q (ReplayFast.packedGroup 6 0x2f475d8f57001204ec71383c32216010c15282a303c21f943318fb680fb01f42178df280fb01f4433805280fb014c04b813b0146058467f8cfd1baa026403e8e1301863a820b0c0a3012e3bdc09d82751be5014e02981610716025a1e2c03100b50e46075839087171f5475d42e7804e03bc078842502e7178c2f2865c80a73a3405180df1dee025c09d838b0f06028c04b8ef707160f140c1819b033e3d0c15e81ed00a601bc1a381731eb60b9c72c43c581be0f121c5c2bd03da0ef41c543c5827607721c5c38b1e850f0e1e180df2216010c151808d0fca153433183c4879f0ef40ee42e781d20b9a194c0b303b905860b083291be50e462828132865310bc74680a3012e3bdc09d825706520af47138ebb1dba05e43ce432981b600f412b8391011a1f942a6840308f1058677b82bd03da025c09d80a301be058403e8dd507ca0ca40ee43cd859a0bda194c2bd03da014c0378183033a066c0cf8dfd1b9e381c1a380e9064e0b9e17383cc80fb3bdc04b813b014610d421c8257057a01f413a8e131cf23a7c7528035051e0ca20b0c0a301be3bdc15e81ed00a6025c09d83cf1baa380c0b081dd07cb0ef46fe838b868e1dc41c543cf9dee0af404b813b0146095c12e83cf19fe33f473c8ea50132384c01a828f0eea17142158e9e879f028c04b813b1dee09d612e825701be01f43fe83cf057a38bc7708f77006a0a3c3ba85c508563dba03ec03d04ae037c13a839100fa1f943318098879f0ef43c14161830606740cf8dfd02c2381a138c3e707ca19720b0c48700de0afc1a384968133036c01e82570722442c17787e503c202347db84030a9611e204bcf1302c2025c05e8e2702c2025c06280991dee028c1388ebb059a0ef40ce910b079e0a8c76e86dd00620172138c161012e031477b80991d7607b4885828704e21d148768091064611340b98f42878b0f141e186ae812f025c74643298b8a1dd204bc1611dee028c41980971be621a405d827485c3132c27840979be6010c0f6809901760e4404b81a701d6053c099825702620c8c198809106421ce40888a31099609c43b282e0812f02ec04c8785012e3aec06683291ead0e4615290f88653010c23b886b00e61f9c16681ed1cb23d6c074832921760e4408e486b87720efc6c18d810d5d21a671380bf1d750ca63a2832890cf3aec0668f568f0b06741de81ed21f20a1c138874521da097404890d706461e12419c83302c237cc75d80cd085e3d5a419cef7106637ca39bc737045d214632586288dd70c0c19041619e263bdc05186eb02c1213e24f84248f67122471b46eb8dd61eca41dc4870d891ece0f682bd0f6609c41488e268dd70af437586dd03da43ac138828701aa42c241ac1a701711bae375912f1db9200602c87e9a292020a3a3c6e70df612ba39fc1a9026108c616782f682c33bdc05181611d1a08c406d8df2846308c46f9432984e20a1c17b4231865208c2223d0ab211d0ca613a82bd106a05e475d4275833a0ef40a981dc846309d419482751c4e069c1668073017208c40c28191093e3b3a118c1a7059a0af40f6805304610ca67138329059a0af40f6806f00a642c41188287016a06ac138873f0e8a28c42ea90bb22ae111c735848f1f7a39b2223c0e9023a3d6c1c8c4f71eb10ca60c2818d1c8509d613a83bd1fad09d60ce82cd1cb20af40f68053031a389c118c06f00e643e405c8287090643d20b0cef7057a07b403780530146058406d80d501be038c6ea8dfd1bba37244008e03068e05e4118832904ea1fa40e4800514621ba48ab84a7010505867468ef703da028c0b08747088e20ec6fe8291072120ee15e88358f3a095c76e4447857a07b40bc8ddd1d8e00f41a382750e8a42ec39984471c8603ac0a7825702163ab418a8035051e082a3a3c2bd03da20cc6fe834704ea1d143a390bb22e6111c1c58dcf033605340ee48339e861ff615e81ed068e09d43a2874721da45cc3fe838b1fad1ff60b9809082c3028c77b82bd03da01bc02987fd106620040b08dfd1b920d1c03982750e8a28c485d9157088e120c6e780b90352381c24786311c1105867138801057a07b4037805321f20a1c1388a3122ae3d0c0398483017207b415e90f9050e09c43a290ed00760234897816108ea0af412e8edd1eba3d342e280390ee905860b081a91eb6121c7ab416182c20242419c7fd1dee0af40f6806f00a620cc6fe8dc9068e063c03982750e8a28c485d9157088e120c0f38dce90673bdc15e81ed00de014c05188331c5e0d1c0c782750e8a28c485d9157088e120c706819b02a23f5c05c881107860d7a419c2bd03da43e414382710e8a42ec1778fd71e86111c72c47fd9dee028c6f9842f059e0af40f68053122e1ff471a4801831e061476347fd80de38bc71b8347031e122424b47fb817a00bc02c438b875a0e2c191844d02e51fe624486c48fe3153435747e9868e0afc16c90eb0fd2003c13a47e9868e063c0b14397872e02e23f3c2cd03561b423bac1eb04e21dd410647e5821a045407783208fc3132c3b240a381463ca23efc0eb02710ec60d383b08fbb1b3439340a381463c4a3edc02f02f2015a3ecc4a308f91f5e8d18d0d09511f560a18f588f4b3e142478f828147028c77b80cb051a1e923cec28f0f391f4623580828f9f162c0e447c98152029c1d347c7854e) (ReplayFast.packedGroup 6 0x2b403e83c70756007c0568139203e20b403980751d16113465b43a1878e01f443b801f015a04e405783a10f3e207c447882d060202b4052807900ea2094395834b02ba22cc26980a308ee20842a081e311762264403854f037e1c5c2c884611d8d209603a8809104222cc0ae8e8a903b0dbc40e482180f201d42698541119e153c815481f816202bc05680a519761a9435d88250afa078c318881f10560574458481f80f201dc03a8e811d2e3a6474d8e731d3a161c30588b68f3f007c0568139014a218c65d86a50d7620940f1881f10b10f1e43b829100fa21dc3cf86bd078d1e7e056801f027201f465d88cc878f218c1c188ce85231e7c432837b10a501f603b8877052202c4057807900ea18c403e83c7104218143038e82904301d474a43c790be0e0c465407d90ee01f4148882b06e60574410807d015a007c09c8877052220ac1b980a500f20f1c051854503c6220465a4291852201f405680af07562082411c8c90c2220e2156c2ef0559208635686a5089a0f2a3b0c8c10c1a2322148c07d10ee0a443b08852903b086c15747618d5a01cc03b882710620ab415782dd040a0ecc3be87572236086c41e429180fa1ab443b811700e601dc180866d0522208c19687610e7a1da43bf8f9307660b7414682ad10390a4605680af074221dc00f8139014a01e40398291078e028c0f18cb700ea3a2a148c66d0602045c148481f80ea2084429885b02ba06fc73946d98cda1b623cfc375103d1dae80888048db30cb434586d90fed0a460ae834b20221daa03ec0ad015e0eac00f80ad0272209443b811700fa0a4442c83c706d6210c42a8778852321dc148879f1041209e308885e852301f443b811705221e7e0ae879e903f0e0c449479f815a007c098844d029e04ec44e42918522208c1b5881f0ef20e0c417429180e601dc1ba87791e22388c40f836f0522207203ec07d00f2004c1c086ae878f113442c83c7104d0e0600f80170cca198c089407d80fa0e021e3ccb311050e062268861105632cc44686bf117101f600f80ad0262113409c882510ee0e04083807d1042215c42c815d098e145c271879f20260f1c444c5550a5901f62c1882500e601d403e888910aa209c74c8ecb02f238c2412c07900ea134c29f407d80fa0e0c417815d078f02c4057807900ee01d445086310a2e3aac7518e850c16232a03ec07d02ba209428b8cbe80fb160c03c8013016202b403a8e991ce6161c1e3807c8703160c03c8013003e02b443b81390162005c03a8113099614fc1c0883d1086207c0ae884d078e0e0c2aa807c870302b400f8139002e044c26584f10262053c22688770276045c1c04855870622d21c0c07300ee21543bc8375070222741a38e1d1bca1f6c75a489d80f201cc03b80751ce23a347088e7f1ba611a405f829110bb00bc02c91490e812156201840710aa184c42e47798cda0c0418c87790659222644e851711492206444851711020dd442b488991120dd442d4cbf80ee01d47488f15068e3d1a65ec66d06020dd48134cbb8cf2406a65cc6ad07a132d603980751d2238ac0bc8ebe90db15544364cb380e632d46598cb79c4605e475c4cb580ea3a2c659c37506fe21fa658c4cb195310a427842018eae0a6418e41ff83fe080432e47cb8aa21ee43e5858e906f01bc15a8836994f038c2604ca581d22d7a651c45708b6151c56c4c9f80e2122c3624c9d83d2082a64dc141023d32660d1835702dd325e33786b4992b037c649c19f01712d660138b591f2e0432648cc7f0c2a29223ffc7ff0fd5318620a802a98b71dd47cc4a01940214b2291c5230dfa1b9a3d9c7b31c76123471a4c55805e118c04147b3890a1eca627c19d16c530b6305844a82c706340748162984f34342554bd7a29202025e2c07705a602e25d1c35507452d8e16683a896bf01448574b5d809a00aa147c1eb051e44f25acc5b5169319fc32e4b43815602a43184b3b834203cc09c4b358cf6406a047c0d5011d2c86805877e960f0e4c185835a960713145814b058b1e1c5c4034b038a1642fc27187a310092b9e10d832095c315242784ad989a614f208ac0ed02dd043e08a8019021d2b1620285ca957f13c4503c6570b952816266876493ab0b4c1d4499f899a13c24c7c6590ba1245e2aa858e91570c147f248a9898a1e84270434d86f60d3244ac6810679224617d837f065921ce20685d090e3402c1c2486b8d0204ac19e48698a1a4122433c37306b920ce2d885ca8ffb1a0409585088fcf101c2e547dd80d210ea3eac2d3074d1f363e587cd0f421fbc27186370d151e2e3c583188f3b16cc2d8802a8f1718e43454785899a14ea3c1c3690d5d1dd689483b48ee71d9c38d477185fa0d3a2f2c1f304fd178e17783c882fb01b403581bf02f9169e8a187bb0b431fbc3454573898e14c22b4c2d306ae413229ac07301a602e223bc5470a7d011e023808c88b3116422d83dd03c901f603e8e9a858f11dc6f482c71bdd125e0cf80e10ee511de15d82b91c0110e601d808c87cb15cc269853a87870684079816e871714d42b442898b4e1a942d0427581021f740e4416181f20c140b7411b8c821a3c0f140fb83260c9c08d40a389a6150c2b5853a813303b40cc816e812f030c01b846b010901f60b7906d01f614ea029c2890f15002678980970146014c03e80c50192))) (q (q (ReplayFast.packedGroup 6 0x37ba725c67f0b6e1972721c55d0aaa30ca71ecfe506ba0b4c13f4e3b8616217a71bc55d185d38d67ff868a9c5f16cc10a85cc9ae31a2c1028d7097df199c3348bee95cb183c5724867a072055c4334e23a002214a70fc60d17d1387630d866f0d6528ee1218a3a9c3706fc6f74e138a2e2c3a1e3c3c709d12a8628b8aa0941718445054e118cfe0cfa6e6cdcd1f31383603d81808f3f0f1c3cf4de38cd2378a45dc3e91175382630786111431381e2868517185d2fce6fe8c6c93f3184430789f8942b18344e34a13942628525f1c36506160e4c1ae4a3b8cfe342a50aca3b0c2a184c50a4a3b9476185c5f14a45948a185c5f94a138c1e18343088a1294f7185451b49fd93fa185c53d4e0385ba0aa26fec5171b0d37ce3098bb89b0f15046c34def86fe1b526f5c60f0c1a2f626f4c60d170d379e13484390561379626d816d0a79378e2f686889bbf40cc2734ddd87c6126422b4dd58c1a30ba6e9c60d0c1e26e264bc61b192d373e10f82a89b9b0bec891446f8a9a11bc24884f1099e133422d47838d361e0a6e4c0ab08b5371e1c2831905f62b0a6e2c1bf036e25626b0c36d1ac137066b8868a9ae735cc8284dbfa06a1a326ddc45b092212026a5cd4b135936e605a83a89b6f18dc35b4c258ab230926dac1b71b55168633385a09b6303b40854daf8132168a6adcd5b191536b61ba8c5a9b570dfc62d4da983460e9a6d3c60d19010c6e17d831a9b4b12ec05c4da189aa00aa6cfd1510d15366e339837f0d6936661f5845a8d3f16b4334869e9b2f0e1481a8a469b2b10142fa4d8f837a1f126c5c1a101e605c26c3c68b1a531fb43ab87a11a51360e1f685d08dab1b548104d7b87da139a6bbc39f06790a6e133829b04c935d630d8c189ae7186c5564d7199ae1fb26b6c60d135935ae06787c490d313144344b938c1a2e4a3efc7df02a935a63ff868a9acb0dec5ad4d638ab2163a6b0c2ef0561357e25c859e9abb17dc2e64d5b8c1a31fa434c66b10d1356617d90371f31355e2078d53845217426a8c1990171353e10f85d29a9b087c2e64d4b8372248a6a4c1bf02f5351e69989f09a8334e45e14d3f83f20b441424d3d8c1a30e269dc0ed022524de28889369a7318345dd4d378332078a69ac2f1056134ce30689e69a5f18346354c0d981618346064d219a4216142c58d249a5b183460a4d2b955a186c5594d29a066138a693c7ef0e3d348669085891b71348e5548d1f8c1a2aba3dec0c90f7909d605f827480bf032402f4ca3893a328a223c0c5088d346e26987fc919b01ac466444f818a113a173c4a105cd13f633584fc99d700d4675485f8cc6217a64ec03119391f4606187d08edf0afc3b7475d819a1d723a6c0cb0e99112624284489a33069467848b7833622da68bc37f20551d0605e87409a0f0c14683482f86de20ba689c6bb19750e2e0d2838a8c6b0b4431a4d1180da01bc3b84d0f89460b5405c46d78dae3e7a685c30b0675190630186409a0f0d9c1ad4d038cb60cfa680c30506ce0d72317c49d05aa18ba11bc1ab0af907b60f68236991301240894bf1991231ec3098bf09913183c3068be489fb143426284fc8ceb19d4335867119110fbe4b2893307de24ea67fc68123191a5e017869699fb14047d3443981a210e267dc03d01d6053c0864cf9899a14f267bc1a502292f5e333904f0d6511261ea845f08911a460fc86908d2f02f45eb8058888f063409e84470d2d33d601c85c507e5263e1b7898e918300744608303021518b60f882488c5718ac05b862c99e70ae40678fbe9823143c289851518211cce0ef885903b91a7e34f8688841b1bb4399820c89c3131c27046db8db61aca678c53702e12d7e0c380cb16bd20de89e9163106d33be33088588c173db47ad860b1e2d33b6340834299d70a4c0424ce98ac61c043854ce783d208ba672c66b0d15338e3ff8a4699c30a4c8604cdf8cda336e8619020903f207c1c24cd98eae408234fc69f0fd5335e3ab831c99ab199c3594cd386f640e2652c18d194933460198059199f0fcc36486de8d7b19ec35e4ccda3520b8a664c3730685331e30185a4998b37dc09f8dcc998704f47604cc186fe40ac65fc3b3196f1cbc4044cb58eae0c624c7c227131e0c82659c18d031e409a5f6c6570cb6080a5e7c30b160f0da41ae47bd89521ef43cc47918f121e42467c3dd08a9233615d80c12199232e0c680e90241230626a88bb87d6197245cc0a507ba012c01548b7829a04ca45ac5371fe908de15e823687cb151c22883e49167104402485d0914b1dd4346488391061972450c60f15d522767d4859e91332fc430b8a429127183c5f6488f81c2168a446c60f179d220e24e83eb08ad218e431876c9103183c5e9486586ca2c1a431c7130a59218634d83650d5d217e265885b8d02197242cc6bf1fbd1ed63da843a90af1a0428445418c6e18e42a04855833a2f12429c6670d0d17d62d785f4908700ac07f81dc907b0fec205802a90630dfc1da46bd8d7a18a2416c82d104520be0398077044e0aba416c07300ee0bbc10d82aa8beb17d42e547db830a1f6a415c7eb1f3d209e0ec83d0904b01a40aa46c38d861c4427048218632207e39187f70d151e9e26384e2875701e403a854507551e7e262850f09c5150627183c786321c8c3d343ab899a14fa1d0c07300ee0aba03ec3a1015e) (ReplayFast.packedGroup 6 0x247e48f81b9135127864f08bb5125206e44da49e1a1de27840db895ea1df070c0df88dca1d30fac29f853d0b9e3ade1ee8eb68b1b123c244858c9abb16bc6ae50e581d604d2870c1a7026d437e1b283971a0e36741e450dd82560552666c0c7199a016a86dc4850955436628e8dc0a1af1aec1eb50d58cf21692428c22321a20c8435388510b99434632c85cca19f090405c45a18a221682865c0fd00550fae32b853d0a7e0fac75b4a258cb6193c28448e191c22892863c54d090143161b586ea9153143445490308ed719cc3b5902aa17b033c255401587aa00e400a5091833a42425bdc04f16f542e622f8cf485a301dc16880b89003119c40050b78b0e062c22743c181e634621ddc3c107761aba85ac0d7092211c4046801d08a942a6854877c99f3151467c50b38ce21dac85f4cd999b2200a857d025070942b668b8e5f996e3fea2edc375214d08b611685da9987397c6618df8a1531da4853c2fd0695429628e8820a147055c88650a18ed20d2284fc54d09e138d628b8e34a133023415848a991521fb2826c54b1abd33ae0608cea96b3150c82648b781d622da014c02916b132ce0c28cb2a12f00cc02c4ca580da329201fc03f205d0bce17982eb017142562a485a895cf0dbc57350938b9638bc41e508f86de1aba031c0630171422e81e900da01a0e123bac7750d11406626384e3203240f2844c2cf19292c865908ffa9d2b0c3c18685af082e20f474a8f26a10f322c3078bf68fff1ffc429508385620abc1758284a0ff1554815507d80e601e423f507b80ea01e429f5077825a0cfa83ac123067d41ce11f8da8a0df04ac3fe865b112941ae20685caa0c716c420085caa0bf1964325833ca0bb0cfc19e823f074d19d63338674a0b7153c2d1490186f6240282cc1ab074d04a60948154a0a716cc10c85cc9c87012c0884c2b9c8630ac6295001a0022f2a827c30b1e19135634084d4979b14745e6504d8ad62b622add1050ab541262b585a29eab18e435b4f5180ea01dc7f24f419e823d443588f54a07f06ac1ae50338d3240ca81bc37b069540ce793885aa04f12542bf501f86ea295a140c2c90501216e269885aa037068409947d1806e1f42141c1f3050540460d080f30261003608e800d0d89401e1698284a00b45c40094c41867e0cec0d38132897b029c25e46758cea3102755ceab0a7d22463398890a0032e041ba8b2e9ff70dec1da4fe788a611e21a0c34106713ec67a38f650d623da25afc0e916bd2cfe7d88b3e9fbf0f6c7e64fd9867e03de07b865c9fa3173432c83209f9b0c1c184802a9e4f0c347934fcb83520552793c30f00553b4e3338ed29d533c9c7bf83471d511b6e33386da967f2cfc1c18adc9f873d142c58eb89857156461544d78d02135c187865c9f7f04ac19c46979bee1a5c7154fbb8cb60cea7d6cd9b1f5a1ad2796cf471e5a0ebc75f4fb986f60d224a7c375123525064a0894f0aba250a7dac957129b15444a64acf96660e0c5674fb186fe3eb61bd8ac89f4f2ea42aa8bb29f4b03bc078865c9f3b0c3c19d4f8d833e15fa7c3c19d074d0e5e1ca83969ef704ac4124a2f8a2a24ea471cc1f12e2143c62348e191c2143428d88e291c3286c28a88e0944b2894517850f11d53dde3338f6f8cd631227afc5ed15593d7632684f0966b1aec59a4c418cde31027adc0a9014e0ea227dc67109f53d0e59286869e77046472e4f339e220c82794c37f076530be65b86b4940341843cb46b38ce215742648a010d6512f60558580896b12f425a80b892b3256428a8c2e9993144428e894497ff14445ff44fb8f523e84264855d09f61adc08b8cc89e3715744334f158ce2046468b8f138f5a13ea433c7ed0fd61ee47d088670a5935a63f08a68900b199c6b445a1a17e168440245a78a22169a788c213044200aa786c681207d20de15a88369e17033c15d90c09e0f146c28689429e0708cc3708562960b2c1435b4a43948618443068a3c9de315542ac8c289ddb345c812831a928315542ac89409dc3186c5204b2196420c626d2c4b31b493b7613884249db3142424f857c8d2b1a6c34a4ed39f4a1a2a2d3c66b0b4d35ee2638d7b0ba13b3e65380e3016e0bda764c5fd07ad3b1e3008ebb8446173a26ac4d50cb927567f289d506b93ade24d84569ca7146c6c349fda0021a2a4fcc9f913f933b60958cec969319842d78b489113131c4444a119422394a75ac2250ba53ac660d861114453ab617d866d06553aae24d857e9d4b3e1c76985891f193a86189835a964b199c336866916493a7e2d982150ba13a761ae835f00ee0c4a2bcc0ab0af13a6e74d8f7b0b163b3274dc5870b0a3b2274bcecb1ef216247be431386220c4c0154ad18cda19ac5684dbb9b7611fa13fc2c904fd3a5611285ce8d2b0d6c34a865c9d1b0be4745c6671041285e64686111495226644c860f0c22285a743d0330a59382662f8611146529266458611149129167048a449d0b183c5ea4e838c22280a740c67f048616bc2fb85e8997f32fc35a4e7f8aba3352508c6110c1e284273ec5eb157d2f5e2ac851117ad39e620385f49ceb184451c45f98bf219da739c6851ce337f4645499f8a8a267a736c559208939ae1ee8fba948731ec30a8a429b7f36fc18e4e59837e163a729cbdb0c2e28da71dc69b1c75349e693817a984b15546124e4d836e)) (q (ReplayFast.packedGroup 6 0x373e1b682ef1b9d47e6632815d13e947de633815d13ed47d6642861b1915457e8af8df086830d040984fc39f863d1a8f9c4270b3d1af62ff86bca3e33abc724813d1bc147be12f91ed85ae09228f5c1a307511dce0ae81b706ea40f43b990f6a3d30c2c43551e78f42139a86cc66721b10526028804f0291479628e9030a143181c850519da33a17a28f1c37b217d478617a83d0a3bf061c0e451dd980616e4804801b0215476e20285d298c3215c0968c60a3b340e4821c8030ed21ee482151d782de05d40d2853a985b123461651d580360094086432981520ca28e9c6bf10c111562488454a3a308ec7864da181e23682823c1d5208d473e11f83991f7d4736309860f18f9472e3ce82270ba14726069808d808602328e3c04904bd47166158c76a38717ec13445cf8f3a173a8e0c39317c603cc19e5093836e1dd275ad0931c5e1e7441e8eb49aef049c1858d76a37f1a9424051bd809243128ddc30310d522960db88a4a3731a340a2870f0fe944f635386ad227946de3338c64a36b0dbc10d86ea9823075c1444c03804e00740854bfd9822300c28d851d17f9324e03c849b1925300e6088c03186546ce25c81e49807304428c8c02a3632f543098c569e0f1544624493998a23bc4632493786ca0f2a49ac971126a3c1c49c49358a2e24da495c92b125a145c49a51af9fba15fa6edc64d0cb60cf2662ccc51bb546b62659088a3571a642a3908f8cca423a887c69b221e0e9a8d4c64b0fcd3c6e2648f1aa04b40948154a298c2228a2454c3ed1151469e0d5857ea3431a9423c90d308fd467e0cc8910a33b1964325833aa337087c6ae4e6b890e065c362491388e639aa488c0ed02e12406480891106fe0e0c489483b819a20ea616c3d5185946662c485669c8300cc72046f18de21b92199c1fb0666092264fc18b193d43fe07190fea103420408e51978492109419184f311954656193822e88b7116c22b85470a79464e6868b38a32316142439174a1ff0b3c87f518f818a46360a180588ebb1b9c37d875ca10342048d1518b83fe0a128c4c0c916f5461e2508424a30b069c09c518381be079a85cc3d5217103de07a80f6801b1e643ca90bb0019460606d80b8a2ff062415c86c496bb01bc15f90cc87c30f845ae5167835204ca800c0311c81003e007822e9c83032402d4b39819e12ba1f4c49b07d12c7e2828b3a82c7232c8b381629587146c28e8c0a929f2c7c5de837516e924a64948ad707062ce2494c37f06f62b0a488c901129e24a2316c62d04d1240648089109bb73afc6ed81411c812cde59f900095ab2b541c18b3686c30da41b04a198c26286244acf27112945f60978856a2f704f408f40159fb60052029c0cb00a528c63818a310edd217605e885ca2f3010c08951778096044a86dc45f21b545d606484af1a1a01628b9c2bf0f8934060b58d0086c30d840d1835aa2e30744144490383a2168a480c90112052b061bd837f158145be07c816ea2db2bdc5ab83751735228e0df903c9047109c2e547618ec2228c41148c98486099a451c5eb043e174c2028896913f088c6ae4897912e183c464489b9136143428b88a29137226c288889e89c7131428684e286c701e403b807506be0d8c356865b0a7d20760398077103945ae2038a0715c145a62a6840d20f9459620382e09bdb37b468b516380e601dc35382aea2c3100c23f515f9d7204f472b4b2185fa2c828adc67b0b49456603b807506160d828abc0af014a0bda87ac17903910ab6039807710460db415645e386da178a455c07700ea0da41af483980ee01d41b388aa84db20e4464826d10ed11de01384d908ee43d429d515586d23a7413c8ea09d3b00ac0b68e9c9aa710446a95153855e035404651518b6608644394c2f86f630bc7fd50a986f642a47fd514f8bda25aa8a6cf5f1551452e0ce88949adf03240638d6e862f44942f441ef83d207bc18b51498cda430c18d4db38c7e19142ba812f0a11227635486a3113a02e2690c505093e15fa68ecd211a3a161c2c58db288eb11d402351478492097a84bc0c9212d451635486a3227b074489cc5710b451dd633687749ddb170c77651378c7e19140cf819b0a1122762b7889ca267145c28d895aa26319843318fb5982a17b460c4e038d521a8c25f81d70b5125064a08fb512bd1a5633f83428a670d641c5869484d70dd47c983b304d6380a1f4c3e90a66116a049c043012544be06c81dea113153420684f08947128c844512b8cf618a281fc1a5207d0bfe17f8318839716240e54233809e031c15a8232a247155466a4f138ce23c4c35b47918a8605c2225c3d508961e441f9512189961ff288fc5492233012c278500f9ffa1314807511781da03c429e4fbb8c9a3eea667c03307aa119c6679115817a016a889c2d50509444612182609bdb32dc418488f911e167a6b2cba11aca3122106c0350526083467547518d961d42662ccc5028604f472e4dcb9b96050c09e8e549b97372c09f8deca21300940855107805e0202882c0e90239440e0748164a203109c2d450fd83fe09f287dc49b0a6e233a87cc28b056a0b7a84ac427035e1afc84a50f786020d2a87ac1a502dd43ce0d481369d3719ec66347cf819a1f3a74bce9b1d2d406e079901a9fdb00f47f650f1807a0442877c49907c6109248fc55911a7247c0e181bf11a5) (q (ReplayFast.packedGroup 6 0xdd44cb492b837e3fea2fac65920b90c6e18d8e9b132215ac2a7836913722dd41b7836d137e17d44958b4f083a2fbc4db899b1706145c5c2499b8bd61a243f58fa11336334c53b49b79682145c5a2499b94b6334c540492b969e17ac527899b12562e0c5a089b7037e29fa4cdcb8515922d12495c5eb1bfa293a2fac9bf132215d42b5854f06d20c6c4dc8b7509a61ab483d836f06da1aac4e090530bea24ac20a812b0d0240cc82e804921a124ae4cd892b169e29a628d8bcc9337266c5a78bef0d161fb43fa87570e2e2bdc598838514d117d635085f516920c3c41e4af7959239645a24ac9959248ec53b49c197e226fe4c8856b13720dbc353920d137d14666398519183d26fe69192370c1a306c7388c709337266c4be89c1137e2bb617e8e8a9593296c91d8a8094ff1ae453bcbe11bfa2f42527ca6914b62a0453f837b0ffd264618d84d306d21ab456c83c310ad1ae68fe90308bb717fc6a6434996ae37f45c0431b96ea0dbc1b4836d0d5a1a9c1a4831b167a1ae42ed8a5b1336386c6f78bfb16891ae635386ad19162db45bf89a11c36299218dc34906360da41b686ad16ea0dbc35c8bc913220e0c5348a4f0a9e40941c246b986d21ab41a486b906360dd4527854f159215ac53b8c74959342bc68b4a778d5a0da418d834906ea1ae4527854f14ee2ae666c8d1694ef27d436ac1bf0da9293e56c81570786408c7e982050ba210a42e646b986920dd43568b7506de1ae44c88a8112fa29dc0df854f10622b643be8157243d2646906831a8d731ab43538a7d19162a8a1a4c36f14a60db41b4836f16ea26e418d8a4f0d4e0d2455d8dfd1d922b221a4c36d06d20dbc5ba89b90636293c353834915ee37f47648b2e86930db456d836d06d20dbc5ba8a4f09a61ab41bd82fd06322c843aa81bf1f421d9c1a5834902ae14f42a789910c0e1ae2527c6ad0d4e347c5768acd149e2ae4571856b0b4606bc5904d1f8d5a1a9c5898c8b8ad6357a18dcb7506de0da41b686ad0d4e0c6a2edc9c115022d4457682fb06ea0c643aa87570ece1df42ed83b502ae06fc5ac8be094ef345c90c880314ee1da48518b5897f706bc824431b86362fce6d38c8c863735042698bf30a9e2b640ab83c30a1219f433c8d1f17f6183418d8aae97f741046af8be4863718345fd87550fd60c6c2e18a4719152fee3b38bfb16f1347e58e8ac714a62c8c9138b2a97e72fcc40187571a4640845f54ca9a1921c225fdcbbd24712fce68b8beb963a183459349b98fc226e25f4c60d12d92f664b68b8d8c1a25925a5c0890215018e031825e968f34fc15549b986d21ab43538daf171a0f5c8398b7506de0da41b68b4f13722d1c3068b4a93732dd45f9836d17d62e1c4dc8be9164206fc5ec4beb870a1c8c3fb8b750c1a378c20e8bea97e70dbc68f8a78971b1ab42698ca8969f29fc4df8b4f171a2f7c5f98bfaa0e71ab48b242bf85860afc77550338d02134c83d90331e4e22541f59073067d2dd63568b7522ca2dd491986a71d9148ce3078369247a2de491f860f08ba0db435686a7246627cc5e38c8f164206bc0df904918e548ce1b68c1b0a2e48cc2a7856b176231d4920d0af19a548fe91f92410c1e361c60d52418c1e322a91fc60f247b0dbc557523b86f6201291cd10d14a548d65548c151b0e31fa5f9c1bf1641253e5f98c16925324a44a74b758d4e0dbc3098b75246a15ac91bcaa9182a31ac6fe8cbb18fd41064f3904116e548d622e923389a61ab4853cddd0a7541065dd8aa918d632040df90a896eb1a9c35683691b5e134c2788613239a41042a78b74a0831ab41b6836906de1a9c6d78c6b15b2445c08a809921da346c21381a312523a5a6d7cb590ad636ba5dec37b214d2dd6309836f06d20db45ba8c6b13ce0dbc1b68bbb15520da40df8b2116e52dd63098bbd16ea27a46368aab037e0e143ad87070e2e41040c0518b8c9e191c32a865b2315461607a918483ff196432786550cb607fc69f91130bd1475e8eb853ea46303e40ba522f8992157427c4b018cda199c580522d9856319a915c0ff020a00aa87ac18521e947ce2a491f2a443070c91051c1861e47028cac2c3232945ee0c3917a88ef114c23b50f9818243e2119c06f046548a606391a2a17b122485e4c11897e30427f6c14f1fd944560179114a1230b3484847858a8a1e1288fc4cb223d21462ff885088eb128434c8ff315a6004a014c0d708e9008e011802891831a044604fd9861e3f62841c36d21053c2e2448f0a80bf050c02f4fe78a8e3f9a42dc69910b545762a5915c9c970c3472552278bda365a316c62d04cd40be024902ea1eb02fc87a510585963252876c10b021e012c4cf40fb831a4412007d0bb21da003c07d51078516441a670c07503423ea21dfc0c119c10ee61dc83bf0d5d489616a85e49a07193468152238a9612e420284788237046c3ef52219ff644a48f251b9823246e290fc76921ed3ffe7ff8ce4a43b17ec21d521b8eee10ea8d7c19f235d48660df8deca42f151476c52158bfe1692909ccb70d6d484607581329d6b180475a520f87f213c2906c4051a9f18046a7520b8c02476a904c3ed09d1481e10f920590e6195c84449f99b2a466c4fc52038a961e0a900c5490b3d3cee28a8f3aa3e7132c8f98ae08daf1b5c27151ff836e3e7c8fed1291ff547ee0ae837b23b1) (ReplayFast.packedGroup 6 0xdb41438d130d4e44f41d186ad0b5206bc2cf854f20da00b40a78ab714b23564507414f958e37b45338d59170100b60d7802d029e0dd462d8e99215a47da0a7c02d029e2c344cb815d1d21053e91d837b132a2c2c0ae8e98805b00b456f8add15da2932016ce911e8e05141c1815d175500560a2878e80130da418d8121227a41b474886a702421ab400a85a3001204ac22640098012048435386ad002a240c447814f0276160c18d84f306de3fcc01682e9092602e40a8c017003e044a016cf3f1e72054472a400982421a9c35680151206168c44781570276160c18d84f306d20db4016818502e6124c7f98f831cd221540c880fb1e461c2438590790e020e8c19183a705ae0b6c78480090f4a3e140f6861b0acd061609583a282e73974279813b031a03ec385870102e63d920a8c19107b100b609086ad0d4e00542d1813b0b060c6c279836d050e00b485a82a1054e06140c78151065211041eb8f2507b2393a220cee91c8e0f66294848b19d203ea1ebc13b09e607ac3b78745217603ec72e43299e463b9c73481eb146203ea0a8c4f302a23d6415c818f1bee013c0638f65054b01b4294848b1e0506167be8f751e3a0644294848b0ac61f0c37090bb046603ec6ff8fd71cc500b60168f4682e714a42458562805b048435386ad002a168c09d84f31c560304837802d02e6113472e4173857232942458f648077084410e802a805b0c6c7f98f58802b00b47158121029e165c75f856f0ae2160c18d836f06d20db41438073216a0a8415382a50052035c0b9803b017245e41598185027613cc01380e7024a03bc16383a31e5a0ca472a805100290ca606582df0ea207320b9c155024a45e200ac06d1e1e3b6c79c8f371caa07ac00a80fa828b26440a289b4805b165c0a781210b0604ec279802d02e50b1e340909d112900b61b7813b050e049475f8179030a09d40168112829f048409d83690d4e0a1c8f9815919ee165c01482c7029e3a4475f8e2b02f21a5a163c6a723e633dc7488159005238ac35391f30b2e04ec2c184f302e7397407d90bb0e5243d475f414587062632090c31b06de0da41b686ad0d4e0a1c0b1911f0216300c012801f01d603b40908e3f150201440ac911f0b3e16a475385710ade0ca44218535074e325405d80d91c2a3a647448dd70572064c01781451d461f84467412186da0a1c1b7831b02c60f5c19486a70d5a048488f810b01d62a042cf856f0ae214d41b483a70d3a0094601801f1086036464a806d01de132c2c182c702e6116422042c7817613cc5a1843d0d3a01b41638e391c1e388471887b300a233ca163c3d901420b1c36884630e821bcc37d84ac8da33de415c8f3c88833ce47028f851f02013c78543d98d3a0f6424284408d3b063c0c68e62888339bc7058f89031a123422041738d561a840b9863287b301b42208e0b1ba2118c02883d8888301b4027802f219a051485d8e6f1ef23cf4465837f20cd0f5e0ac86ad0d4e44020b1c36f021d04861b786ad0d4e0484539415989962b82090c6ad0d4e04842d4836f13dd0516236848503a504860b1831b06d21a9c35086ab0d5a0db41b786f90ae21ccc06980df07ae2da42a781af12361dcc0ac80bb0652165c279810f09962b8488f810b1fde039c077844103021a743ad87230e1e1fdc0a58145005e04847cc86d11701048627981211fb61b8c02d469d86da0da42b883a720420c7456582050d022d1c1a144418ee6056443d887d0e3e1c6c805870d20260c6417f9021063a052c0a2863b024200c42958703087a1a747ea844116a11dce0bd871f0e36402c8098e8687af043c0d784cb15c20bf4845842907ae319c8db88208df3058c18d84f306de0da41b686ad0d561a8437c854f0ae215bc8368a75153a213447f8a67109606dc80c815d151a39dc88f83290b2e1ccc0858fef192a0e9c75380bb01ce1dcc81e8e3f1d123a6438d82b906f2404c87184850a5d1be60b1831b06de0da41b686ad0d421a9c52785a3088e06bc0cd819d144a3f4c53a8a9d14ce40640ae8a8d1d32217c4e0416386de0da41b68163131225e44bd86f91a26261a37cc6ad0d4e29fa223c88f0df1058e18d83690d4e2764564854f02c60dcc22388051976268a223c6a715920da418d89d90a9e111c91d86a7197627ca223c6ad0d4e2b242b8836d06d21a84355836f0636058c3e481dd0b520e9c16683a30faa26ac2658ae1223e00a408582ab09ae26bc2e48d6c82c70da418d8ac90ae241b42a786a70d5a0db41b789d911b2160c57b85a9021e132c570911f086a042c00f80eb01de058c1c287550e461d5c7d087670fee1df4818844713661b4621490d6888f0dec68b8bbd1ff637fc2238e6282c713cc4cc86d11d9639dc0b18e448da31b446ff813d1cc51b461d7837f1b96262c368868105960d0a57bc36906361a9c1b6836f13b2043c2658ae1035e1a9c21483d713420bf45908e8b13652b2635386ad06de29ce2cf89ef9502043a4d5c9ab14e6269a0b1c37f02c527664ec89a505fa29cc4e684cb15c210a41eb89f7104219a420e89ee9503132c2138ae094ff1ae491d8a77835e416a3c5c3b50efa1dfc3ab87ef0f1529ce81d87a6949f1ab435586a10d4e223c2d181990e65270680f8a66936f402c4db49bfa09633b24dccf55206d26de1c28a7293370dd487b499186f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4740b9800906360dbc1b682d714de2a4c0db903d0e0e1e047fd8aa485af05cc18d836f06da0aac536922115390aae0dc851d02ba40f438f871b0e421fbc38690130ece1f4c3458149029641142c986370c7203242ab85530a620d2c1a7807108c245ca0fec5170f4d0716170810507f20a849158f2703fa3c320b9c00906de1ab44c081c50a2e25fc3f0916502e507161b7800913020da44bc836d12f613cc14382d712ee0dd41808f9918b61b643f687f7038607143b4872f1f2643dc1d982b505550b5e16b836f06d225e41b6897b0d72262216bc36f001226041b6897b035e070c7bd88d0858f2a4c28b8a8280432a341bd802103d90b063078a7882e7260c309897c82c70d3c16d852f0aaa2e6a0a7c37b05ad04864468c1a823b0da41b78a64805b245c5334021950a15545414009805a04840a7837506021a9c356836900120084689831b09e60dbc08e816306321d543ab8fa10ebe1d9c3be8f9321ee34448fb867316423eb468b88912276123c160813f16bd058e55a8a9b130e0574886876d0e561c1c40482c714ee345a08ec02d0242053c1ba830106361a9c35680091a2613cc1b782870cda04740b18ab302e61da487b8347035e3fec617848b197a1dfc2a781170e7a167c7e9832b083a0ca42eb8f5f154d0d1e3b08375060213cc2d185a90a9e15c47d4848b19821dac15980cb027e0aae65480fa82e71ab4353877d10060ed453b8cd282c719b41ba87750d1206bc3f687eb0b461da47d0854f21ee334c4c4815d15390476336837506021de418c87550eae1d7c3b3877d1d5a43dc1da83b3056e32cc074813f019632a408e414f8d4e1ab4010814f0a9e167c2d1844d1fa60aaa0a7c121005a0dbc1b48b7f15722992016c12106de008418d8d13005a0da4563402d8d4e1ab40a7837b02c6153c0b99241132a2c2c0ae802d177905ce528897703da29520b1c6a70d5a168c0d7837b164229444bb8a5502ba40f4333871b1f421d9c35a834d0c0e2aba0a7cb0d132e295c0ae83850eaa1d6c80987670e0e1dc40bd81af0b46153c2978609165100b63b6872b0e2620246db852c8043053c0048583063613cc1b4836d0d5a1a9c0b1813b227a04ac836817309be05648f983db0ade116465884270b521f84215802d03ae147c04683a701720ce43d786cf004201dc3b090ab0dc60d1c70b87fb1bb10d1e8cb8e67068e394222cc16302e605641ed80ff223e132c1b4913d06da1aac3508e4b005602bc1d382431f7d0b5e1da9129148d05ce1b6836902c644f41b782d706de0c6c0a78459035e05cc4fa445986da0da40b1913d06de116416b44418c1e29f216bc441061e0b5a22cc14f024211643538cbb0a9e0c6c1b781af09170dec59083b50efa1dec38e8fa120720b1a22cc36902c644f4095836d144a0b5a163ca9b207a261a0b9cab305fa0c643ad870708b1058e0a7812100120c6c1b7836d0d5a1a9c1ec848b095a058c2a7817311ba273428d89f682e705cc4ab893f058e23fa0b9c1b702e6146c633908b156905ce5468173181112b60a7812106de0db418d800907b2122c35686a7095a153c0b1c5a3088e04bc0b144ad86f617d425686970a36159c4bf44ad9536261c47e81b7095917d692085f5127a236c4aa815d098e218c5de45f5a4821a72245c6810996447c08580eb0a12153c24585f5248225c434ecb21036e27ca2fac37b0bea23f434bc8d103da23d22fac9850acf0dec0db84ad1536397c81c44ad86f6057481e871b1f421d9c4dc448b9566056435686a7070a1d6c383848b11ba255c81e81af2201122e1c289f50eb61c1c0db8459a07a31921ecc6a71975053e1b48877029d0f5e013801d0225079604481e4855712e4155414f8d5a1a9c0a78571025e168c0b1ca252295053e0a7868106de0da41b68163223e300c0858f2701d641720b1c163029f0dbc1b4836d0d4244f409583d907ae0b5c1878a25088215bc0a74441a1ba00f408943d98d5a1a9c0eb85a901ba437216bc86b1e1a0b5c1d343d782561a0488f81590bea0a8642f83db1e4d04963098b8a824304940ac82a10d4e1ab41b683690636109c2d481af167a0e143ad812113610b468db8d0885430dbc1b68a70824b0dbc08782a10d4e4134168812b024a0da4168807d1d6a2fc2194c42d10450b4635386ad0b3e3f4c155c42d084e172c5f842a186da2f241b6831b174e0a842a7836d055618ec26389a702ba0b44297836d0d4e32ec5cc82a10a9e0b6c1a7872b101233543028b9485b718245ca42d186de0db453586a719762e64150854f0f7e1c4c39588070ee233543038b9485570a841b7836d0a9e26c4538815d05550b1e0ae84c7055714b443887ba85430da41b68b3c83db05748ec417382ba1dca090c707207a2e9a016c0af0256447c0ac83db02e500260f68121227a1a9c35680090b3e16a42b781d7005a0db41b4831b20da0a840a742a79bb60b5c68142a18256075c88f815907b606141d380b900ee1d842148ea883db0484016812b0d4e32ec34086ad001216a40eb859f0ade44f41b7836906da053c88f815907b606141d380b9067a20fc43c8e8d10fd061605781739e4e0b1a0a7c36d06d20dbc0a79091074e1f5416b8f0d061e45e464482aa829f04ac1b786ab0d42417c7df84d705a2044c8bc8c89002e4414155402d824200241b4831b06de) (ReplayFast.packedGroup 6 0x22fc34d813b00d207140df8d9f0d1637dc3fa87f70aae468c38b872f0dba164c72c8759057239aa0e2c51118721a040e2812b099635dc90b477f848628ec1b98393177632043ac85a10efe30e43f7904f23ca25923bdc3670cca0c2c34d87610cfe090c19f80eb04e23cca2d3c5a71a6627922d3cc6b0ef21c845f887e1140a169a3bcd1b514851dce20b82430cfe1d842f5830306760cfc0d3913f04c203ac788477186061d2c3b7c0eb067d1db633f91268ed70bbc52147679fb231023a8c39b01710d36640854f0aaa0d3468d8c568db7156428886da8e973c4486247458eca3faa39ec03b22211cce30b8a3c8e4330546fe8aa88b4f2dcc61c85a718ad085e1b78303042e0c820edc1db23c11c7e076810c8e370e5c7504713870641fc2aa815d20851c360ce905503bd1c2684a817a8df307640bb42a18ad60a8236cc51b103d1b4608c90b28d871afc41346b98a96423a2d3c15d0b4d1ad6174874a8d3b02a47e24697833604da349c0ab016a077233ec67d0d26118c22f8e248d273d342358e268cfb38a47ab84671e9d0bd617a8cac8cf3076c2d4445188a2114c22d4673a0360cf231cc30515cd16f62de85c10d8518de039917900563e5c314c3fd213d18268e4810b0f62043a2fac35720d903de07b81328b3f14548dc4591844e3f422bac0e90a4e05922b7d0c10c2e1f122b3c2fb0f3d155e06280c71b3d154e28a90308a6319741ac90fc8a5f0b4c8c5450b8bfa101c31486a5157d137633c921489b713b481744ad861e21aa24ecd3f0551122e03a8d5088d31a8c354859e88cb3b542c58f8a88b30024158445786d20d6a225c66b16010f662428463095244d404243bf97fa24d21dbc4db09b200aa1bcc489095d0dde2d4819f0b3d0d5627684dc81cb075c072434f9f3631cc623850b183d0d366358c390ab232021a5c14121010d262868a2e868f127422b432b819e436a194c0771a1d0c6e27b80fa828b068c1aa916e802b00540a289a485ff38dc63642db8cc61fc216bcf991f46366a163c2c71da2161475242c78b0e3a92155c57515b10a862698508841b12246b541d387463d120c7d2310a8e11dc7e64173a3ea323a0b1c64f0cb217a2092c12517ce185c51f41258c2a286208ecae10fba00b6268810a804313445a5400b84760992004c3d9001627cc004800b06360f640c781d306d200845b78c5302ba0e143aa875b0ece1c1c08e402186360f640058c6307b2002c1b4802102ba2df2010c1d30042137c0c781bf00160c6c1ec836902f61c7c38d900b0f46404c3b3802d11120d2488d81250ee100b61c28b668043063c0df800b06360f641b4802d180e2d540ae836900160f640c78b550042074a016c02d031e002c18d83d903a606fc0b18172831f0c6c1b6800b0d4e063c65d8ba8831f002c1b68bc70d4e0db40c78693172d063e3538cbb0016002418d836f06da0a1c50789b302ba063c81689b70f75074e3538cbb06de002c558418f9f4e2f2a0b9cb2118cd058e80688a2824b131c816857309ce154c30484650b8e00e4225411d977a352463b4021a152308a005c6ad00164594038400b8042002c09283850eb61c1c08e831b02e6228c0b14173804204746fe89ca82c737f41c287570efa270c4958c08824b0474010836d02c637f45cb802100160e143aa876706360db417e86ad0d561a8417087e1031e05cc09289ad174a222c155815d12460d2c1b982a0831f0e143ad87070eaa404c17e836d0cda208409289ad174a2e1c0ae903d02fe161c234852e82e72b5c3098acc82c70c6c1b6811d0042002c35691651bfa0e143aa876720260bf45c789a702ba058a08ec00906da2ec4010800b070a1d543b380090636277408e815d18a104765de8c7480170da40048b6d023a0da401680210016145c5a9400b86d2361c4ce81bf00150476016836900420db46fe8b328183483c91540718fc22fc2005c00b076e367c3be86391969002e1b48071001637043338b7e801706fc3c582b90b860304345863906321d6c383871702f606040be8e590b26063c243846d077e002c10640c18fda1fd438e87570e2e060417f859308da0832038c1bf0f160ae41b482870d1a36fc3f687f50e3a1c5c0bd81811cb2164c0c780350182121c236887503a500b635683690fc245945b983690c262d32010c00906360dbc1b4836d0d5a05cc0108a6114b2297c0168a5d0fc2459452d861314c500b60df85170f9a00b2010c36f00122a8c08e817306360dbc1b68685004229b40df8071058e153c2458a9c858f132c8908a5106ea32f43ba83b5022e17ac3bf85090fde19f48d48a971bc62a52038c17306360dbc1b6802114da06fc00482c70d722a72010c11d02e6002418d836f06da057401081bf00e20b5c53585170f4e405481642d786da0dbc0048173023a0c6c0108071037e210435686ab0d42132c27882d706e60a84526838314e90a8608284cb0d020a841ed8659137e48aa16bc36d06de05cc0f68a7480e306fc16b402182ba40f438f871b0e421c1c3d190130fa61e040fe802114d601c416bc55514e901c6297859108c235a2010c15d12560ed41db837506f20ddc010854f00e10086010912114ad01c6297859100e2118424280cf108a1f1208ec17300120c6c1b7836d06d2047447788f511ee23c40ae8d490e0e1e0449588fe823b)) (q (ReplayFast.packedGroup 6 0x58c00588fb236a185447442098046155c2d3416383da19fc00580231eee0c5410481bd02c62d6c2ab83850eb61c1c12386630a920fac614815d0e1218542e08d7f10b228b20b1c00b1eee058c28a85bc82eb03b40ba4163868608240de81ed062a19fc00580231eee17ac48c829706920fac4a984c902ba16e44b982430d66058c27f42978686002c10481bd12320bf418a82430cfe008c7bb85eb052e24ec1f5895312e6132433f878f0aba196427243438aae08260f68315048619fc011800b09f62e842d38949036e082428d8c0107d630a48458b5b0c2a28b41a18373076a1df42e18cd689f7008c2d384fb0a2a2f6227fc55d0992090c3d588030d6e0dcc34a811709fd16862ae8cd289f7002c104cf770b79052e0db8dc11b3e0ed40a58209040e0ae466641ed848619fc3b084fb13a607b44c284170ee107b62d081ed0a2a23620f6c3150b4213ec0de867f0016008c7bb89a103da272c1f589d7099216e43f6903113e916862ab84fb93a6008c00585a111b23e7c3f584fb0f02261227dc8d90a2a19ac121867f062a07b44e583eb103e275c4d0830b09f627d22dfc4fb156516e63ab82fd223616fc3f141ed898a19ac67287ed0f4207b46e0456b99ca1fb43d0856a8b43169c011c00b0bda008c6378c3f0cd614442de834c89f3184c7f4434d9ebe46d430a8a408047008c0d984f90cfe1d8412184170b4230c4335834d037a1dc45b6881f15450d364ad8bb11f3e06dc3fb872f076a0dcc1a645a18016008c2d089490b72186654891b50c2a28b22dcc5c321b231222d0c4f9082e090c0058023036619fc3b085eb0cd616e40de877117b206e42d08ab30ab22c1430a837313fe3e74177873c8b4319ac40f85a116fd16e627c800b004606cc30c85b911f606e47ff85591565186633585bd8b8637022dcc77b0ee5136e54586d711f5008e33f87610bd6090c20b80690c4a232413286271e2200ec2ab82f7014e02ac07185b90046198c26d87dc8047008c6188869181d16e688790048047008c6008dfd1521008e00582430bd61684011456b8b823ff227cc5eb048627d44ee85a113a51396333867f0bd2186427c87ad19a90a5e26285bc848f300454889490db22d6a0f6c5c509c906ce0d98c310a2a256a0d9c51d0a222522011c6151495002e3b081b300161a0401189e71902154c14b854909960b8488f83f91e4e15ac5dd82470216009409691c118c20a8419e8b730a9e07b22b5c9e712ca06dc2b5802502022aa45908b730b7238ea2b5c77902150a5e4b28c790cd215ac14b41ed83da315a2b5cc1512ca41a462b810f23aa15ac26991bd18c10a5e4f38c150a361a145dd9235036e46d46cf8ebf147a442c14b8e2a8aa717ac095806921ba07640eb81d10aa608fc19c904f227e099a2a9c7610a5b106405c424782021d2a0f6c37303d9008e20e800b990230e400589650a2a008c4f38761048e2eec2968c57105619ac3d4922e8a5b259428a866b0dae30543d18aa921da207c07687a4848f14543358f9f0dae06dc8ff87eb0fee30545b987a90e5e0ed41b98247245e315a123c6850ec228144cf8feb00960fe48aa8732801706cc34280230016279c64086f91776315c61c855d23f62dcc4348c150f1619343b28feb0c1e31ea005c6851872002c1238c150a1a48d431c8a42848f008c34280690ec217ac502899f1fd60fe4915823b04ca0844399400b8366008c005864d0a8630e44348c1501fe43bc8eb400b987221a434c802300d21d842f58c15226213344cf810501fe0fe4015902f0015008e640879f1872091c0d9876112ca14544f3802318ae13242ae85530fda1ee4296815702ba1e965f18b72804719fc0118aa907d6361c60a40238d3219fc3328303237a008c12187708f3f091c4b28bbb13ce06dc61c8f9f0fee1cbc1da8373190247fc51d8b728adb040401542478f4a06cc35f81d90f3e2dcc2f582471872279c3b08c8103b21afc8ae856d17ca315c2ae81ed0c2e0dcc51e836d07951e962d381b28f4704044cf83f90e951be63b085eb03b201a40aa81270df23ea43ee8289109e104c3bb46f987320bb437c478b80d21d842f58d770f4608fc11d8fa90f161f723d1c2671a160b741b983b3196e40e23cfc393126d15b62a185a90b4615b47d442478732091c313817682c718640b145578cfe090c31287610bd6105c2ab80690cae1944321877fa05e09921a1c30b0f3e0d0a2d3c5a70efd1e7e80d8b068f1f1574264833b067e0dcc08b8f128f170fe49154781848619fc3b6c30306761db419f477f882e090c33f87610bd601a431288c904ca00ec31382f7097a3042313c67f0c4d0fae2a186990cc6281487680ed07d63e923b6c1a72421169e20b82430cfe1d842f5806904ca169c3128f111911189e16682cf2339189618790748b4f1a6433184cd01fe40ba2d0c67f0b421b6c30c83732339155e2f5806911920bb4121876c869b090c19c867f06763e742f58761082e1074793813300c202cc05388c904ca00ec17b41c586f63b4a0d9c1b318d506f61c98a3a83671de44f385a70efe31e418581c507262f8c0ab8c81036625940dc8d2723c906ce64088bd117e04ec034886b069a30e42888fff0db637dc0d981bd0c4e189483241c58b4e279c3bf8c790cd21d845dd81bf038a25940f0851d1d7d07164f38721117a) (ReplayFast.packedGroup 6 0x15343b28a05099e13445a58dba829712cc3b0876501fe133c01d814a871b0bec563414b8c9a1d84915823d17da0e340a5477d9cae05046f8477ba3361dec25c8bf08ef710748cd8f9b0ef3002c3428d23246a170e2e1860d1b9a2c9a3b9d19b17e11dc62018480835b0e8c0f081ac8bd317a42138f5c85ff309417f473d8e7a17b454f8517150d127633686691631098e24e82628423006c10890988edb17b44a243fd9c0e0ff23a5cc131bfa31a2384c6690e111d26484851b15dd1d161bf8d9b0c36175c7568aae8e7b2a84544440988120fe47e64733860a0d9c2b0873323d61d22399c30506ce15842f2835a8e430124015471b86ca1c6a2c8c36f0b211c26335866d15f51c1e60c8dfd18dd1be65dd8695963a22f445f82870d2a320236dd1f916fd1b662d7906b11311ace0a9817689c3138454c469586fe0b5c40286231f321fdc39782d7091e36ac794818b118d19e63908c6a8c4b37f460a45cd81560bda2dacfa502191356015879d09a904b64498c828247101c2a48e7c8017002c09184070b9204b420385b4838b299455981c514e1172611185cc825b002c091812d0b92101c6a785eb1eee04ec44c91db22d608140d98dc08b93048c00584070fc20b866a78898825b04b418a812300161d842f582e1080e15ac4b9896d12d6252430d86db12b6170657085d3099e168626886788ad7101c03488330f690b86091800b0bd61a0426584070b962b8432c856b0b420b8419e412d825a002a091c00b0bd6048c11191b523b62262091c00b02462abc2da85bd880a11022dacaaf1a9e0a5a23acaaf052f18444ff418581fa1e72096ce810bd619fc12184a115a61d8474a833a8247048c18a813b021d048e14b812d0016061409185a70241048e09188691891048e00581230a1a310c2d38880824711d42f5800b0b4e3ddc3b088991d6a087c6a686270b7a01a437c812305ba417c0aa8373035e16d46cf8bc28b4f43bc9114475987e002c2f585c1043e22a42e94185852e04b423a8c0f1842306c6ba818488eb002c2f585a708ea125c10f86268b4f323450b860f241a2fe223ac12d1f360a5c00587610bd611d42d388991d6a048c2e48d4d06e6417a2e4c5b518862c0c63845b58c363b4a2d3cf77001617ac6b891da88eb04b47cd8f77001617ac61f8c6f0ab2170410f85d307da403a14bc12d001619843b0867f0b5e090c740847516862af425080b915a60b3c14b80f706710a5e2f5867f048616bc3b0862504c216d433c41858db63002096c00b052e06140968899236a110a096c6810ec2186475a812d054106160058185043e169a211cddd014506160058185084617ac2e983ed0b921acc313851b0d291ace334868b0fda1e842748695a3b60482313c96d0c1e476c49945c99832394c4b545a7830a1424758851b092d0a5e00582971f2a002c0c28297043e0854284cd871d61125e4b6861111d10a5e00585eb23b6061410a8297236a226214bc00b0bd6476c14b84438b4e29f214bc00b0bd6476c6c38120844b24cc307896c842b44cc607851d1275082653e8aaf08862a620c2c12b0d02002c33087610bd6082411282150aa601a40aa8da10a12106420a819f1e4e06142be885b092e172421d420982561a042f5855300d20a5c2de826502aa08fc06f82091aee078a211c6610b5e3a04211847509ae189a33cc225042a00aa313c7610bd635747178225005518667f992228b9b17ac2e945c19906184452045bf815202dc26045b9994e405c26042e185c215142dc85088b7b01a413445b983563b622dbc39b024e0ce22dac3db0b95169e3078aae8b4303ac08580490b4115ae2f590630ec215aa2d0c7610bd6174c2e684110f3915be2068a07211115b61ff85ca8ad7172c2d9922a8aaf02ac05a81e280ff235c497807f11c914fe3f08dea8a5b402426b44ff8a3a1a2c3fb872f0fea1c5c0e190450b26367c1da8487019e065c15c856e841301a43b085eb041243747c391bb095a41bc24b91770fb913ee4fd8a1d1bfa28d217fc2ff189913e645b833889cb13342a291d701da14fa26dce4321e210ea0a5c7610bd6052c2f444c9881200f421d43fd97fe302a1f5c39d073e02e219fc33b067e0e7441a434d821215b21a1c54d048e13c41fe922a848f133c915414b8b6e052a0b1c57f034a14fa0a5c5b52455008e41a81548017002c011814b02c617b434282470bda154c4b58e530699058e0a5800b02c6008a14bc761025601a48e7904721ba073c29641638bda1a140b1824798321f8427c42098ec217ac034912101fe041486e8419082a00ac34e8c950476099a0b1c5ed18de37f41a6414b883a008e00585ed00463ddc0b18c3f02961be41a685ed12d6145435f881f1b822ddc10383930bc629020a5c00b0bda058c1a6800b02c617b45e08c3f041225ac7cf87f70e5e1fd438785151eee052c4f642098016058c2f68bc1187e1a1401182091832041c7af829716ee091c62e8c870aba1e2c32686130e890a5e2f68c3f1eee1a141238c5d099216e440185a1190d091e50284f88413058c00585ed187e14342b541ed9f5219e405c41638016058c30c816303da1d8433f8243082e1dc469141ed848e1454104816303da090c33f8023052e1db41f583431f3e2a6453287eb061616fa1a1ca7123fe2aca14bc20902c61de426d42478412))) (q (q (ReplayFast.packedGroup 6 0x17662d6861d0bb108b62d6861f0459207e415881e90031b64421883b01461b64421884b0c1a278c400896090bf09e45f64843908627aa42dc60d1739212e3068c349087028c61e896910022efa41ec60d121520ee3068bb6906b20bc208c833080210447e683209067040408487788df31be46e28d4b175920ae3068bd9178627c46da8bf2903f028c4f28963177230dc400c1b70b3d164e05e880086f318042c9414b8c02052a067c0cf06f117d605e91068b63121c40f41cb819a072a2b8c1a30be915b62b8917087bf17f48d4435587be0d5223bc54708ed14be2d8856c86a70d4c2974533866246121abc3570a65209e01388c0801b0144006420d85760832411c83921bd200601b88008197032c8bf4821831620ea40fc18b23310d8e1b18e9c8397062c0e54779905e472a388c8ab22a91b663b986d9021d1be64d688d70386276a36cc6f9148617dc36c46f98ee6466c37c8aaf1ab224343888b1a8df3183437c46b380961f92222cae70c72086c17784451a7e14bc359825e8ee71de43b9810306de207420b862684830904174825e9007021c69a47738ef218e43b9426381da03ac1314711814618346a38b270e222f0a3f1c9bb15d21f360db88308ee71de43b987cd04360dbc57383070fca02243e9c2b1055e0ba414247cd8ef21dcc40e87c995ce042432d86291f991dce3b98779913e290a3adc5ed15c11d561bf88a48e8b45b4567837f1582488455d428185020982388c8a5036e0dfc2cf8c488c4f3f3431345ed87f20d322b7c21f05de09a2131cfd30ae227520bed0e51e75052602a8264824733244ac40a38016028c2f68bea814705242f681230146052408380a3029217b403487c90ade1de433685eb1f6a145c131817d037e367c16e82690436290a131c5ed0146052403485eb04c5189e86580251e65098e1b58a430c72086c17782628bdb1d840a48451014515be2b780a28b931a9c15445bd8c1e2e2a2b7c1490ec217ac2b78bf1148612e457387dd02063f7a2c9c4b90fc515be0a4876108a303f475a42e1990217b464342a380d20f1a112cc7b18f232040ffc61b05ad063e6958aae829719641838309107a3aea047c2a3011d05260a480a30bd6088c8ed814b00161f320a5c1490bd6028c11191db03fe052c0c7851b024107fe20385c8831f05242f591db1f321fb43d082e1241204820a5c0a3029217ac11186268293351c2de814b029105f65dd85ed1781052e2a48bf10972100c50282248293002c5f5866d029616f403881b317b205246978c7082931a2c3fa870f0fda1c740dc81491a8205f427f414b9a8e002c5f58761014616f40c7814b0d7e0dac0ff845082970dac88f815902020fe40a544518e22002c22881190a2a397409b90e103360f2a228cc390bda30fa0c7c0a30b7a1d840ff87790ade1c4428e8faf03721fd438b90450b26153c2528bf114862fcc2a684030fc218e457384791de2042432d818f08a11c468a7896483ff17ac0518a4306d6199410d82ef0c722b9c0ff82a88b7b16f4051836b1486086c6b080430fc9170e08c84fc8b7b028c0058a4317b20dbc10d85c30a3616f233ccaf50a36243a2e1cbd91a82351c0db8beb0cda139a2decd2d1835139e3458d9f0fda0b7438e8e0d05610f1e3ef81a702a9048e09180a282973f3479941238ec2290c57383070612040c20b802a8147052c05183c70cf24534091810e8297028c1e3914d155e052c2f585bd0fb90f1e1e380a313f10f1e0518d22844b3fcc23c40a38cf2028c2f5814b0992048c08e840317e1028e2e180a3183217b460a8eb1241a0482051c0a3044a0f1c6ac851b1006483424b43c78016394c48742258146002c3e9851b0449028e33c85c3029617ac3ee881f014617ac0a587dd0b8630642f68c15080a0482051c2fb07da40841e387550eb63e843af871109ce131c05184050fe235043a285ed0c1a320a3a2cc790e8a2fca051cddd0f3e028c5ea860f18bd207e2f5814b0fba002c2e18b270ade101445048058d7e44b22e1c5c31b2a1eb2401c51b17b1170e20e85c30f4a183460d886918851fc635f81d922b9170e34285c324690d261a48c010a3625223f1c4050fb91eb68cd88988e931d2428b851d120d19e60a586790f5a1f8c3f08d9521de400a3f1c6790f5a1f5620382e08f5b19e42f587ad0faa3e548ed47d588861eb633c87d5241a1eb23eac7d50f5f048428b87ae8fab002c3e9cd590f9b2bac3078b268cf319e4691477998d617b46374679829619e45f887e108061f3400585c30ef11f362f587dd03651f264f685ed13cd1eb600587cc8adf002c58e85ed1645052e3d687c90bd615bc3d687c90bd6476c25c814b00163e543e6c7cd183639cc63847cd9d6239d430885171ab2280a3e4c14b11311f166fe8af48f5b052c52147798ef21eb23d9caf90a2a242a3d8caff0a2a243a361c36d05de1b0a3d7cbdd0c1e31c23d6caa91ab22c722e1c00b0b851de66358511187119e63bc86790c1a306c28b8c708f4b30542868c388e7b2a8c28b8a8a8e0f19ac3368af88297052c3d284b90e0e100c3f085eb0e7a1d9426787b48e7b01a43c04707a41a1de439e87070bda19e23d5c4071a9d1e965f884271a9d1e8e5a9916d06f62b3a3cfc1210a1a1e3e5e9860f18851e2e07581548ef70da44ea414b8ef61dcc0a587818806) (ReplayFast.packedGroup 6 0x1da41fe860d17e60dec5b943fd8c72102a1bdcf930c0e366a188c82f020603f43bc83ff0c4d089e265909e830b22641168147062219b405186890fda1e845f88411020e20bc11384230c1e04845ea8103030a35ea188c311028e104408387ae862316f47cc87f70e5e183c5ee89bd0eb20dfc5fc422d828e08b4188837b07fa13a41888147045a041c284c60d0f490ff61fe8107113611421fec1070c1a0ff21bdc899028e08b45f8882f08a10c461bd83110cda028c34487ed0f42184475884e314590dee188822d04c6142433680a306f51426131860d0d29125e111856086f71a243fb872f0fda1e843b4836f044e09ac31c8b5309c62d6a188c311045b051c205822d06f610441b08a8b0a1a2a42208c37b088108b624b82970816125c208919b014608b454544978816104413184970a1113a66ca85a6892f361c8cd85c2845b19b434487eb0f521fcc3828a91045a2ab2208c40b028e0dec1b0844082fb0da47a8817d2455102e1bd8d2284c734e41318411028d0fee113882f06de263c19083fb08163f32208c22300d2180422882690b22455a123d16922a2091c8444361a2d210348448e9f048d0cb61b4817c8623041c0a342638146337c538417d862209e47f283611221051e0a3826302fa243428a851b0a3a2bf45798b110fc2152457491650c262c6a0bec26312da098c0a380a30a3605f45ca89c9036e1dd41bf8c1c82fb0cb40a3851d04c6125c20885490cda028c34487f70e5e1f848b2817d0c2627943e68c7c882319b405186890fda1d5c81087e1155e2f6c5088613082231a224bc263175e1f842a48b8922ca37ca196c1470a2a098c33680a3173e1a243fb872f13a206dc4188c4484c7051c131867904c60cb424b84e9235a183c48244e984c61ec40a3449784c620f4196c263028e19e40a3851d04c60cb43d884970a92459224bd1ad0c1e2b8a196c14704c60cb43f0860d15c90cb630687b284c7125c131866d014613a434487eb1f420cb430888ed1b36186c20e88e6865b0cb413181470d0a184447044e989d2125e19682630cda051c051851b092e1a243f58fa10a7e18442cf453f8a3614fa2cfca271b36186c20e8a1e8a7f14543088a1a892f051c28d832d04c6282a196c263065a125a274c2630c22237a196c263028e145428e832d09d215248b2814704c614543088a2c89d328a48d68a10865b098c16081470a2a34f2160c7e11425098e13182c10c1e48344994325923a145c49042c1971a098e160853f09d20c940a3851b0a2a028c2cf832d0b5a098c60045ad8cda1a243fb872f133a06dc3ba883122d9098e417836f060a180475a82631a99167e113860f24162e0a29fc0a3028e14fc33686890fee1cbc274851b142a06dc418860d182d14fe27481470a362e4a274c2c106de13a4113883489d319b405184e90d121fdc397853f036e183c418859f0fc2387a2cfc53f09d219b405186890fee1cbc0db8831028e14543068c3a8a7f051c28a853f0fc2374a29fc60d139d13a616084110c1e13a43f08de889d3051c28a885a864b051c16084e90c1e29a4273832489d3051c28e85150582104429f8dd48823101c41942c181460b0466f860f0c1a23cc90688f886f719b40518cda8583051c05182c106f6146c33686890fee1cbc66f897f036e20c4546437b8a3619b466d8a6a85831eac33680a30d121fb43ab860d20421e04160432d8cda1a243f5875f06020dd4196813f0ee90c9628e851b18190b5e10c85d083ff0ffc7f341b5958e2c8c596837b192d051e0518147036a2faa0a3c14703fe028c4b689f10eaa32320ffc147178505f649887e317e9051e33680a305ae1dcc34387eb0fee3e84397814702fa18440ff8a1682fb08940a3c14702fa0b5c051866d0d0e1fb43d084110012167c30082231f660fb4274893b064a272a2cfc41102fa028c33682d70d0e1fb43d0859f172d10460be82d7103a051c004822308210b5e16b80a30cda1a1c3f687570b590b5e16b80a30cda1a1c3f6875702fa051c10f80090cda40844c2832511f50b5e051866d0d0e1fb43ab902114e107fe68b82d703fe36ac79486210c46062c46288c3118d170e61081ff183116b6308902113fd063e0c78d9b156513f63158f68844b1844506417d82fa1dcc1128d38898b10547e6417d814619b434387ed0eae40846914147828e05f42628af3121a1b5c57e44c582fa310c0a3817d09fa1dcc3848c1b12da028c34387eb0f52170a0bec17d028e070657f886915e905f60be81c10b5908b6262866d045916b67cc87eb0f52184424b85c31459070627e81c102fa3e643f687a10b3f48244c741c1838213f60a3810e82fb051c49d817d1801139e300822323b50c960db84e6838307043b982258c1a08920e0cadb014607047b385f7064a05f442d43258c1a248a0e0cba1028e2b4405186870fd61ea43f987050382247449284c5045b16b434f85dd064a13f20e0c14715a2028c34387eb0f52046427e8b96828f051c05181b4828f2fac0518147036b18047b34147948606d405186d91002207c0a387090d0e1fb43ab81c102fa356447c41c1a0422a3a0dac60d103d051e69c821b06de1c2434387f30e0a08b43fb872f0fda1da469e85d90c1a051c13585611229051e08081350d0e1fd438781191c8e167c0a381b7036a0704018882916f5)) (q (ReplayFast.packedGroup 6 0x10c8d985dd002a01f411680fd04361f940308ae702960e8c0ad8b3702ea43940574175861202bc20e844d0e7e421414480b3085a0ccc132415b829601ea080c55f11d103f60a581ac81630b8464740af8efa3d1a00ac53f002902b60dc81b71765005603e832123aa1acc3f2804300c202b400a826904ca0ba41208248802b01f43f2832123aa1acc05680610cb23b1c0a585fb0c0600542b083a3120202bc2c88ee30b8e3dc200ac5eb0ac20e8c190830903c2331439f842d002a3d1c74b85190a361d2407e90931389005659b80150a361d12057c3a303c20aba00ac6c1002a24a459b8745164a3d0c3f687a10f4e02bc8d585d8815f314445788ad09fe2e9a056c0610cb23b1c0a585610746193c0f080ad04d209941658249083a43946628cc712020efc7718f711d963dfc2e286f8815b052c0f085fb0c0602b484285f6815b02cc053845080fb05d41098221020202bc41c81750426088408080af075602c405682230436052c12d807d00ce07741608581027b170414440af9f2e1d6a03ec68f07460c7c0ad807700e6029405680af0ec201f40ee813d1202203417b829084b704040ba82210446086c109814b0bf6180c12d831f0582439434182e5198a10143ad83ab076510167cb807b10310ece2a484f10eb610cc05680b10b020a22172c6650d260b942f680a5015a0772172cae10ca63b72157c6f91d710a4678f8f35051638ca0adc665069a3e5c0ad4101829605d4111821b0426183c080840902961994148864d0ca613ac66382e48523052c1d1817504360abc12d821308260ecc3b08f4b052221da1d9c101026a0e8c0f0834d07f2267c27885770d4a3f1c03d8405166e14741d98ecd1efa144c469441382960e8c0ba82af04b6084c86a8415069a1d842be8f4a855f05d411082230436084c0a5831f02020abc204c839069a0fe44cf85b501661cca157c2af069a3e5c3148a12835b01ec524417582960c8432d83070c3605d42a48ae10eb60294056916303ba44020bac3210c3605d440e840882eb0c8432d861b0296158408484c521ca11143b284390c3e0c1c4cf81750aee06b440e8de7069a0ba420991808c3f0974158444583c20e8c1578cc5081224044cf84448c3b25740df89268c370c8432c860f0c021f9a307c65b0eca284a262c64f0cb61314056807d07563b621d9c577186614741d98e64855f0e8c1d582ae8c0f0c1438f89d48bef331420245dd9266184c4b245d98c262bac5fc8383169915f603d8b36855f01f405880ad03c215f4157915f19860a44437886d10fd0abe4078817103620444058713102909065738305060e086c1208285055d101603d84048b9b02dc2e645c38166029c17b45b582e22752228c2f7228d11162bb89411e911016202896e84ff09fc348826687a305cc7b6414b829611140a5882d08a2290a1e4d14118b1052e29f814a86d7106c05c414b87a21afc3328ff10cb619543278659060e0ab43ad85b500c2052c1b586eb23860f222e0c4b9142516f627c81768b5b3aac29e45198a3225c22cfcbf70c2631fa2c8c21512e104f66fd8ec3027a39821e8c3d10a7f086c29f43e78c2a31fa0adc415082e43bc1f3868302b6197228ecc2b238a48b42a88c4a87a33fc40a5836b218a20b428e80610cb615841e887e50d4a1024278451d9fe24314183814b04d2097c2fd851c8abf18544b2414b85de3fc4416814b1485156e5928688883f107c05c415b8026157c2ad824b02b50f261b583c88a3b47b428e82488adb2f8c1c9901b067114fe1118a428a3b102c0bb44fd8a9a11fa274cefb0282392223bd18916f602f471444239f6e1e321e4cff1060e0f2205fc0bf211910464288a42878f0f1c1e5401d804e0074086440b815202cc0ef420f8de2083a202c61111d50ff606281cc879347bc1e443d187a21c341e441db8d7e076a192d10b23c2022a150c2a106490ece4ae811916290c966188c750aba24e2150cef11e0e24e2146c0e1098109ae0b984fc845b180c34741c18d0204ac15041b58c02101c2e04185897a0a220bfc4b90765051e18584771e4d03f6192851d0a362e4203dc185164e06140a3826300f603f4116407b830a3a0c0c281c104c60a340a380a31142365420284b9164a46cc2b6868900f61fb43f5899314a62b6c38e8fa102fe34240da815705f21dea0e0c18504d607021d9c7dd0bf60dee8778478862345a443980ff020a1e72146c185028e08b4146826301fb3a0c07e8103080a1de2146c1851626061452981850f8a09ae0c282631d06051c123822c84c706145f5422d830a22820c7ce1315e10616188826b04c606143368147014608b40c786890fda1fdc3b4872f06f6125c5bc8c8d1f260a3489d437b820e19b405186890fda1e843b489751442125c504899b02ae057470484e316b228aa188c263030a08b4135866d028e028c0c786890fda1fdc3b4872f020e125c1bd8b6b062228da1bdceb10a2e27c40df8dad16f10c461ba8f93051a0eca135ca4304c719b40c2822d06de063c31c80a30d121fdc39787ed0ed22de410d826a845b06140518cdf155d063e5e1818584c6063c11681850cda028c34487eb1f42184450b8d9b1b2a3b82116ca43031f0614116814700120dec18880a304c60dec33686890fd63e8466f919b031d0dee336826301461a243f58fa10fda) (q (ReplayFast.packedGroup 6 0x1d5c219424b8e460e12122c2290e2108661148219005508d634d8e4b048a217a110c51d07be048609082ff187507b60f980150455076e0da8a01089106d6242845f0ec504960198059212e0314759412185fe0f2208ac95f12120dfc49040c79806042c793876e808b045433080c708460112048d20b0241011608786010ada16ec19184df080e39e46a781b503da002c0928eff1ea63c64048873921361b2436e804504ae019c11a84f0808b099c6fd8033222a0fd4716845d008906d61418280818f045411d8243018e094412a824d00c2019c9058121036a08840ed84d88443090c35e83bf04d506d690581210d7a06d42038f97046a173c1b680ed21d1031e08a810f0c0215bc121823b0b760eb426f840704fe07b400581251bf63c647a9824b00663cc4063805b0dbe1b9436486d307ea43e422e80931c5907b635e8a48824b048420685d2822b043c08a86bf0cc6152409284232232042c075833907320e6c7d481ed093e48020bfd0c30639049608a823f0a92198c35f812507360eec29f41258d7e178c5214115821e05fc0308115082e090c7938290822b198c0bf8067203a049408a82511fda0ee419c411584ca05fc80e8067024a198c21182210b7a0e6c1b9856d022a12042bb82e500160a847b5426582fe198c030823b1f2e0994197833723ba1972132c35502ed04962a6823505de049211acff7080905fe11a867f0486125c2fd817f05de11ec13242358ed608d21aacc031fba109211ac10f203a0d5413385eb046a0e4c1cd811509020f42211c64d09c10f461b9906d05ca15dc1508e9319c61b6a1aac10f07a2101411a8393066e0cbc1cd8399203a0454240866323ba0db432e832706aa36941bd44058d4a32e21b6c62b0aee0db21e8c235066e0cbc3318fdd1db908d60bb84f9021e08d405a8c0308490db615083d0846b08d41b6823f02ee10143318fdd0846486a202c24f1ac23f7429a42358a86376c11f823b046a05dc80e83ad08f6442c2a280b50332067c202863318062f8c31a845b0a8214748b083268a8b05dc11a823f1fba14d40ef80e10ee24074193859e8a8722dc0bb4125864e04922a0cdf91e5e031c3058f2f1e2e1e4c76f43ab85ae0c3c57043a7803608a4044908285af16cc16b430f8cae354c7cb42a7854e0e9a108c681061d076e35f836d05de373c2f181db04220eaa29fc549058114c6877878489b340742d38a4488a7114c26c451986ae48142d090888a1717f48ad4225844a2f0a27fc30b0ce60d7226cc4d91fce151c813853a852319fc14844fd8f96450a187c30f20ed0b9627e88070e2e31cc4b88c8f188e0b944f944fd8a3a323c33a86b6880b46bc20244eb85de3242273c1eb0059138632b865b0ecd133e30190d4898b049c0e881548903151424044bf97da13c210dc54d043613f224bc5fb1191120626685ac88f701241154455861a4742228c0ab08490e9e1d38dda82ff0094186823b188100b601687648043152400a87e108061d948d9817f0041111668691a2888737ec42e8e2c87bf028c1ef43e98972152c201920115c216a41f4910b08f50f7e1ef85bb17e50f7e3068015155e291c3f6875707bd0e3e398838e886f2a6454581fd15450e3617e838c86e300241b840fd81fa1f4a219c31d0b8e377a210ca9f20422c3a100c20103010c560ec86bf00d20c521efd021164d0c9e1ec8bf0801f0c9c0074357899e18a2137c3df0a15025688780b50d360e8c121847d04de02521a8c35106ad07de00a81f68827010c31b44118ea614c2152c19105491026300856a858f010c30442c38a9e0b1a007c2c3001d10160cc8cf887f740fc2bf43f78c2629f2170c2e112e5039625f806501c90f663d68120825b030c1ec40fd808603f2090c7d5113204840968d4f014619a434487ed0f421d5c00a844307da377a1d9c015021d0eae1c9900687533e748b3833882bf0bbc0af436f89c22a2a199c5411a521a1a190c4370f1645da18ac3c702961ab42d1428597aa185c51940fd81fa0234054828484f709ec38d43098a8614f2172c5131cd90b8628a8c4882b73694240413d9922056c09e85171829096e0538578811f1c441fb825a808b011404742c19f5216a2157c4b908a90a4670880eb1881096e41c8d070e22340413b8da51fcd092624f921a802b09248da80148493290c2738898848336ec02190d3011611e40558d98844736a482c853c844310dc278421ba1a611e209ec13d0c2a084e28b8a2280fb01f45608ad4815b02b410981c313bd084e49380ad1365082e20190c683d7012c02191b2836f0d6c1d4835b03463f920d6c34911c505d630e88da82b731ac09ec6151471005609e88510029052e7e587de802b00541b78a42827b052c00a836f0359040e05b8db880fb2dc45da8375162d00e605480ab0c65005600a8639092e290a00ac015020601f401c882f131e0f6c313403980fa2b9c3278cc7007103f68a982a880730054081807d17e220743138ae7060e086c143814b074604ec18a806907ee01ec09e8b37082e05cc7728f731c0200e407e413d8c56444c15482e9084218c207ec05d0dbe1b1c1058c9d03d63c147c88f20815f3ed460f407d882203f200ac14b00fa005405783050ac2088438f860706ba40fc2b0819d060a2b9c111813c815f0054116807d01fa086c1fd86b30fca) (ReplayFast.packedGroup 6 0x3abc035846b0a0a3bec724858b00a2061c1068f01007a025c37690bb0e6a03ec28f8e7b09be058469d40978006193c01c8ef91a861f4404b8179050e0a2c73d8eeb06a233da02fc05f01b23abc282809f9df604fc724405f9bc21414274400589e600e477c80050142027c2428ef70a0a3bec724842b1bc213a400186590c9e196c05d80ab014e02a40528d431bc2017c7578535192a3864777802f069633340748287051639ec067c4111dd5017e6f080410dba42ac3a180fb01ce0372020d1a51bc1001677d805f000601046f08005028613a475783310899010600180a500820f6c1898f2720ad001602f8de1000a039205fc0150225001605f8eaf000a3f6c37191a4800b02fc757818709e6000c01c8ef9017645ec3a180fb0646001473d8ba3075a033a05fc4f3000602ac05380a90a6a38643fd86dd215602fc72480fb028a39ea05fc003066203d439f81d51eb5017e05580a9014a3bcc02f8e19017e3abc06c8c951dde0ae414e819301c90b7e09d90110616026214ecde1005e01ac05d8b7a817f3bcc0d7829d1bc2036c0bb8efb053a378406d8eef075e0ae40c4805f1c3200e477c858b017e04fc072c5051c9102fe03580bf110a0394409429d8312017c70c806b09e6000c01c8ef90176013c0178efb0b16050c067918f0dba1b8c85586c50d960afc1be90f5193639ec72483590785017e01c8ef901a203540698de11dde3abc1d7818900be3bea067c58b028641c48c7400380723be400180f31c32033c77a829d05be350c6a28489090a3c0477b85010a0611cc44142df81e6386477d83471bc2034c757814300723be42c59175000a0a7427980f31c32034c75783471bc23bec00180bb0a0a39240c3834a853b033c77a8efb068e37840798e1901a63abc0a180d51dde000c1ed884f0baa10a477f92290dca1bd42f782e50be1033e77d83471bc203cc70c80d31d5e050c01c8ef90b160354777800307da049437186e70d961bec06781b51e023bdc1f1829d013e0ff41d683af1de63d6c67f884f0bbe10ea079c32f014a02ac00180a901e63abc64a8eef068e37841c782df10b90e462428ef6871f000c1a383559bc2029c09d839109d10cbe01c846d1df103ce1a38de1005e3bec00180391df2162c8c781430dbe1b8c37386cd0d961bec87a8e7b06aa3bd4079845d08c60cba079c0391df202ec0538083095212140794355868e378477d802f231e1b9c37d86df0d9a00e477c858b0006029c3e881b501e50d1e77d800300723be405d80a701a2036470c8eaf0b1610ac77a846b068e05e473d80e312223bdc2938485071e11221a3c0d11c3200e477c842b1dea11ac77d80d91d5e162c05d87d10de61bec25843399cf60cbe87d8ef6861f0354133400380723be477e8003053f161477d41f3805e439c197400380723be477e848700060a7c77b83e303e6386406880d51bc23bbc15d829d1e021e641a390e708e60c3a0f9cefd00723be424381f30dda1bcc87386fb053a3bbc06f80db06a907ce77e8003053e3bdc1f180a50672378406d8eef05760ad47808eeb068e11747f98ceb0a8e3b5c88b81f30e410ce601c8ef9090e0eec77780df06710eee14e8799070b439c88a433980723be424380bb0e8e0ce21b6c1791cf50ce619c8eae853f00e477c848700b21e643cb90e720c20a7c77780d501be036c70c83559d5e378419cc02f065f463c77d429f80723be415c82b51de63bac14f8e19065e3bd488a833788563782197c4490a4e14a42b88e7a853f3bac01c8ef901a237848008ed7053e3fe2187ce411de9016601c8ef9017612a42318e1901aa2ce4777400380723be477e848700b6386406880d501a63bbc14e8de11d5e00e477c80bb0196013c3cc879521ce20840018058853b00e459c8ef880b700e477c8efd090e02ec035805b1c9201440ca86c50dfe1e5438084a908ba118c77b8ff50a4e158c0b3c4f71df5016e01c8ef91dfa121c05d80ab015202940b38eaf01b2460c6f08eef005e464c02d416780d600e477c8efd090e0a740b3882085bf0a1c149828b1dae1794775429d80723be405d86dd0f2a12a42358ef51df610ac6f0802f2319059e02780671bc103ce77b80e382f239ec0768cf081bb346473d40d790ba33ac143828b1dae02069128eea8073020478080dd01c6099c2ef80388197050c77d40819df6038c77782bb01ba378402780d71c3200bc03580e11d5e02ec8c786dd01023bf4247818b0d89020605d80e301ba035c70c80e11d5e109c77a8de1005e463c0b386df0d9a3bbc05480cb1cf605e42fa80811dd60a1c2f240cb8dbe1b3436e84271dea038c77782bb01ba378402780d71c3200bc03580e11d5e02ec14e80cb0d8a3bcc0c38e4901e60b7c23383c11ded0b7e042828b19323baa14ec0a7015202942468ef7116a14dc25a8fe282cf1b9436986df0d9a439c77782bb1bc2013c76b8ceb053a0a4c233817905be3bdc73d81b101da233468c848f1df9057e84291f0812b194434c86a12336087c6a6862b0ba202540098913056209740b340958caa192434d815f221e0e8c04a911c85ff144c27e4239966e0f7c49441fb847207ec0db401b80364422172c00b07bd0a4659583df16390a0e293857680c70bd4031428181460e9213fc66109a909ae8a8830f211109962ff868e84ab397c8f1424d8f42))))) (q (q (q (ReplayFast.packedGroup 6 0x1347f784e8800738642358037007200fc001805700f23bdc1ea83f1002a137c00f80170276044202bcde108d6030c01a8eaf0082309c72040038072378470c86f7000500fe01c8de11dde38641c2846b0dda1e643a08ceb217a0a1c1458ed701023c0201cc03d08623864235803701863bfc01c82571dae171401f8f010f0e1e643c4873b07ea17cc28d8efa807f00d47578eff0ec204ec01c8e1904ae3b5c01f85c5002a11ac01b84a51a86351425180570f1233d485c83f507a63bdc26f8ca305ce136a02bc46b006e030c37682990109010624484871e02128c77e403f806a3abc0cc801507da129409d8001007d00e600a8e191dde00e4130403f83be047469d403988d6030c01a8eaf0276000401c832b096212ac77b8583090e3bf42058c92807311ac01b80c30f321e5c3c486cd010a0a1c1458eeb021e07b426f85bb07e900d604f80cb1bc204ec01e80eb000f0054085400588c612a2001c6e72229000605280a70006193c00280f31c320344000813b02be0c0c02180c6800303cc70c80d11bc2000477e80051d5e00e477c875d2349001600280011dfa467c73d81910006029c05480ab0a6a386403580d91bc200bc06f8eef00723be40008efd090e11dc15c82b51de60d4c77540058a4e00140038e7b006a38640bc8eaf01b2037c8e380030a4e001c077800119f202fa01ac0010006196c29380070a7a151c3568cf901de024c8bc831f060a0c1c07e400780723be40008efd090e000c05380f9028a05bc77983590616065c77580071c32034406a80d31bc23bbc75782330b120ebc36583fd0276057a003c003028a3bcc07c80a702de0d6477580011dfa065c01c8ef9090e02ec0038eef01be036c7578de1009e07cc5ae4007800603e4053816f06b23bac03781451de60afc0008efd032e00e477c80bb000e378406c8eaf0b1200d41d781cd027600f43db400780723be40008efd090e00bc8c4400580723be40008efd053e001470c8001000e027402d400780723be40008efd090e001470c80071d5e03646f080df1dde00fc001856309e6010472485331de60ae414e403f870a1f0a003c0391df2000477e8487000602ec0538589031600fc77980071c9201042b187010e5a072409f8efa808300040b38efc807f000477e80391df200d40e583af1dde036c6f090b71df500d60008efd031600e477c8589090e1c943e085650d622d0c780400580723be40008efd090e000c05d80a701a203540698de11dde3abc0278589000a001c7798177075e0ae40e587251cd60a24443400781ea062c299833109e604c42b1813b0e021cb40e4400580723be40008efd01a63abc2c480d1017639248f891df0e52439c0204001800600e477c80bb000a0374757813900023bd40038de106aa049401986dd0dbe1b8c16c86cd0d96016473d80350fa2015c0e48e190b06035412d8eef0a4e0ebc0b28ef301d200fa01ac005097a00d470c80dd0086000c07780011dea001c1aa80391bc2049436e87311df2029429384491dee0f8c7e6899f22f101660008ef50072037400383551bc2049436e873100063be405380f902e23464067403580023bd401c80dd000e0d546f081250dba1cc475780031df2029c0bc80e31cf63bdc07c81710a4e1122003c00101ba3abc00180a701a2386400381791cf603e40b08171007a267c089400780023bd401c8ef901a23864001800501ba3abc09c87d10dd20b640038533028a12f472485751cf5001e01c8ef901a238640008ef50fa21bbc36580db1dde000c00280dd1d5e04e432c864f0176029c6a18d451de605dc1d780651352071c07b83a91c9204644c640019df601646f080d11c32036c7778003000a0374757813900723be405d80a70b1600d40bc80e31cf63bdc02f916f090a04b41a283590002001c41b8eea806b01646f080e507b600d2072c0391df2039406e8eaf0006001409c87cf0e4e1b342c580591bc2034470c80db1dde02ec13a808303ea118c1ee8ef6827306240c38ef3007f14cc724403581a23864001864f0cb602946a18d45006a3b5c077803e81cb037475780050006196432780a71a86351409d813f01ee392202cc0dd1d5e00e477c80a700aa0d540728e49030e3bec2c5842900821b8c37386cb0df6113c02c8ef701c60c3c70c405980723be4242805881cb000c00280a701ea04e4181830d061622e48bb84e50979037600280030cb2193c0538d431a8a03646f080dd01ca3bd405280ab0152325477780a70a6a386406c8de100723be40c9845d08c63adc77b41f5800602a4052828705260a2c76b8eeb03ea0134189827c83271fec36f86cd0006193c32d80a9014a350c6a2885d19d60a1c1458ed71dd607d402681f704fa0c4c200830507ad039605280ab0152325477780a70a6a386406c8de10006193c32d80391df202ec6a18d4508d6039442e828705263b5c0778049205e07dc1e985bb19a1039605380d91bc2001400186590c9e350c6a280dd827603dc27440cf8a4e039204bc2df09d1017e00186590c9e196c0548d43050e0a2c0674005800600e477c84f3000a3bd402f80971bc2425c36e86e721561cc437d85051df6392407d8e7b01f2037475780e7a33e149c29b80e588923bda06ec58b036a346477b409780be001477a84f3000600e477c80a701b6034406c8eef1c32) (ReplayFast.packedGroup 6 0x4682016cde100060172006c427000b004477c8efb001a3bd402580050b163abc7e4800d1dea00b43b084291dfd00b67248ef9001a3bd40028efb0b163abc023802d1dfa127c01c84f31f19011e00180a10136122425380411e023bbc2158de124521b7c37286cd0da6035c17182731c3100160068ef51df20044002805b1c92011c2428ef7085210ac03c804104cd016e0258fc8808f00b477e8005008e13cc24f8f8c808f001401cc02d1dfa067c0068ef500963be4001800107b610a4215849f1dfe37843b080c901720acc6528e7b01da026469b827b005500160268ef91d5e03340168efd001a3bd402580031bc2016c70c80390ff6011c0aa86e703521bec0718ef7090a001202dc0cd00060004046805988ba11cc77b84850fad011e0668003005e1fec36f86e30d9a1b2c0418c5521ea117419c402d9df2121c77d8585001a3bd40258011005a3abc7e48e4900b20cdc001804680b313dc0ca800321561f0418d85631cf6149c8cf404781921b748d1402d802200b41d981af104900e600880030e3e0db446a402d801a3bd400880eb0059003677d8ef90022000c01c8efd0b0a121c0238eaf001a392467d8de100af425c37386fb006e1d8a006c18b019a121c2c2800309ee01642d885630a4e003473d831b0e161bec02b400d800603b401b81710952068c3cc800d1de642ec1c3811e80b30334370879b00af00dc25440479df200e477e84871df616140018001008e392427b8057032a39ec8cf81990a4e077c2b181530f863784873909680af00e477e8efb1df2011c72484f7090e1614001819106361c2c38085630a4e14a47f98ef6808f00040a6805e8073011c757819f0072054c89740398002011c75780571c92067c77c80031bc2425c0ef86dd21561cc40738e7b01f613cc01c40578a0a22da023c0471c9206a46904047808e3784026c06900220eca023c117035e004402a8155076500de000845d08d600da01cc5770a4e000c6f090970dba1cc42248ef709363e347e5857e806b161c291918e805b00548bb40119df6004477c802d006a00e477a899f000610c46f090970dce1bec02381b51dee43bc7fa85df08ba3c042448762808f162c2c28eaf1dfa127c7e74039885200b201bc08d1c3100d6008802d0fc23be426f8003000210c42148de11dea267c01990971fea023436f8ef70cfa1b2401a402d9df6004477c84df0006000401680370fc243540468e19008e1b3c37187fb1bc210ac0a9899f1d5e162c01c404789e6000c1938520806f00b400880370fb900e621c8ff50cfa0c9c5ef4037805a3bfc0088ef90006000420184ed09de0fe4023842b1c32378406187fb0dce1bec01b90ef230e3bdc78084630f0d00de6f08003005e1d840608efb1a86351420d8e4b006e464477e40379f1a052a016cefb00223be40018037009a101c02b842b005a00e420d80590b1616147578f8d1df901660d9895c80733bfc77d80032436092401c80b51dfa484427b8e48805b19dc01682490a61015e0088037009a101c77f8efb1df2137c00080471c3213cc0018d431a8a10ac6f087fb0dc61b3c290851f00160f7c2c5858500fe3abc77e80090af5013677d8ef900063bd421d899f1fea3bdc22f892d0b1616147578efd033e44ba01bc0110a9a100c264804c8023109c77a80591dee0f5400884df000600040468e19006e119c1f886f70dce1fec02b40598022000402c402d800615dc01640598922130201ac3d507e10046008854d08ba137c00180011a86351477d84031dea089c83e909f133e193432b865b096610bc2168edd1bc217a40198035029a3f841d88eaf1dfa3eec2c3918f0dbe1b8c36486cf07ea0f7c29240359bc200cc77d80031c92340c0aa843f233e3bf473d84f701f61c0c38586c90dfa0fd41ef8520802300d475784031a86351477a909f133e132c0788423026a39240088057885e378201cc9470eda252a008cefb08ba137c019918f0dba1b7c85586c907e200443a184f70aee3bf201ac7e10006281421f802d92823bf2001c0351d5e00b46f084e9089a03ac0cd80031df2000402b84b700b200e403a83eb02dd00e602d8eef006a3abc0168de109d2066c0018ef900ae12dc0008059178a3bac15a85971dfa160c45b84f3089a00e470c80bd009e04ec6a18d451cf62d641528ef7104e0aba02cc0031df200d475780570b2e3bf425c858300b63bbc0168de109d222dc279844d01d6066c01c8e19017a013c09d8ef306823eec15c805880bf066c0ef405b806a3abc0168de109d2066c0018ef90276000402b84b9096e36741e780031df200d475785971dfa160c0168de109d222dc279844d01d6066c01c8e19017a013c09d8ef306823eec15f8059812e0c247fa8e7b054a3bda02bc0351d5e00b46f084e9033604ec00081de805b000c77c813b086a00d4757802d0b3600f4026c015007d00b60018ef9027610d401a8eaf007a0054016803e808b0b54775403f821e042c07884f0805b005435286ad03c23f74087802d0b71000e0018039806a3abc09d8015058d000e01c80031dea13a419b4039807204ec01a8eaf033604cc00f8d45026e000400a804503b900e601a8eaf033604ec8428211006a3abc0cd803900063bd409d80010096077408583bd06060d0201cc0031dea10ac0018ef5002a00d47578de104be)) (q (ReplayFast.packedGroup 6 0xb61f283650a8e00b401b803515b202e4179854f010e40ac1588373048900e642987f50e2e1fac7d090bf0ab22f5c6b183870712388c2c68d8e806f0d9413b839506bd00b62a3866110c2474c0b6802d04ee0bac2e4821907fe1054229402d82da00bc1b286610a8e1a6401680350e2208641dc8569055100d66d281fe805f19842a391d30d320c2c5f18865072605b40b58279005a1c4413f83ff08a500b611480891ac100a66918025155e151c3308685109201ec14b87830d822acc014816b073e2f3a014c369061600a422b827904ee12d40ff8363081e0792014c30b01462abc2a386990cc20dcc1ce87ff1ae612d42a785af169207fc6f28d57076e086411a402594ca0094529830101462abc559885307061fb48509050804b2acc0128aa3155e007453280a30d1a1fb44c282970fee1cbc3fa87170f421c742a38d2315162124333892b14e20e9c0a3802906e600b471a8d630a9e2a4456c815702f500b600e8a8b037223ec43584e3152100a6051868d0fd63e8455786991a4642fc6b98a9109a62d22012caaf003a2994051868d0fda261414b87a10a8e348c34c85270cc22a2c42288470b0621645388ab3038a48ec0a786210c4606ec0d884e31e0500760128aa9003a0f62012c3f7003b0074691401f9b76022c6e4821a803b2abc14b884904d500460058a52801b010c6d8400785861194752400581520b3c18b400382c615da000c001000a003477a80071c9203ac0018ef9006e004467d8de1003e007470c8487090a01cc02190b122f23bf477b8fc9021a14141f18217029500462a4815909e2267c45b8289035233f2001c00d1dea000c2178de1006600b2001c6df0d92003477a8005000210bc25c842d1bc2023477f868f0066386400183d307c6105c77b84671fd20fca001c42d1dfe1d8421780071c9203ac6a18d450006196c327877e800710bc6f08001000a12e40468e19017a10b477f8761009e1b8c36586dd0926001c72485830006004475790f51cf6362c1e18ce1056600a477e8025193e14e477b40298a0a2c7c427867f067d00960038e49000a03ac0d087911b1612e485340118926066c45b81e7089a05342cb859b0b3a111c28383990675001e0068ef51df600142c180030002001c0768e7b0022378401980251df200b436e86e321561b2c18d8efd0972165c0468eaf21ea3862012c0111bc2001c0768e7b001a3bd40018d431a8a007484b84890dba3c0485582e709e603ea008c007000a00340788ae10049001e08b80291cf6001c0088de1007a0054034810a80233abc0068ef51df600142c180030002015400881550dc61b2c87a8e1900e6010c858808d021a1f240854007801a3bd400280011a8635140178efd0b32067c2cb85951df200dc0038de1003e007470c84892162023478086b90f8e0ca48bc84bf0825001e01e8153000d00be0148e7b1df600142c1800309ee0c6c3858fdb0dfa1b8c28f84df005e37840a983b2805f003477a8005000600046a290970ff63be470c859d2162023435c9178805301440068ef51df600bc77e84f7032a00d48cf8099133e00a40a98de100723be4243801c80730264006919f133e00a40a98de1000a0d1429380011a863514249848b0072044c1b38fb680730acc00285830006010c0248e191dae01ac3fd80bd0dba3c0c875848f051e01147804035805e3bf40ca8efb09ee003477a80050b06000c7578289085e37840198011006a1b7437190ab0d96047c1fe8323075a01ea017c117001a00140d28d19071633dc4888ef715c2149c014802f02aa00f405f402f801a3bd400285830b2e054c77c81db1bc100a6087810d00921582008c033231d003619b800d084e3be2006c0111c32003400f845d08c6377477b401f80061fec37386fb0dc61b2c36f86cd017a00142c184a9090e12242428efd1e023bdc68c807901ae39ec77790f500823aba008c00300523be42158de101921114008400d800a160c000800d1c320234014801f1df100460148ef90002023400285830192004200fc003085637840648058801b03ac72480ed1cf606340368051003e3bec0028583000600046a18d450856109c6f08ef9017a1fec00686dd02f242ac757831b01f63bf4279819f093e0b9c05c8f0105661fe200ec0050b06000c02b401188ba11cc1c884a8801b063401780bd000600343fd845d08c61b743738ef705b21bec8818527119e120c257400d8ff602f43f44005803a0014000800d08e20232006c011001a3784012c06907650036002842d1c32000c3fd86dd2156001400e8491000200e40128019004e03ac0768e491cf603ec2798149002a13040018055001a117442e8287045636543da40398022052400a8c88803b007401c8e18803b011c77f87610022007467d800d1bc23bd477b83d5000a000c2c987fb017a119c36e885d19a21cc414385bb0b8a3b5c0248fc903da3abc7758179051630b473d8eef1e02068487f4047885a001201cc0430022007407580be803b00142168ef7001a3bd477f8efb003a010c01e80491c32378476b85c5199d00767248005002200e427984f71dfa1254217801d1f1a055200ec01d077e19dc2124039809a3bfc3b08e49001a3bd40028011000600046f08033092600b436e90ab01f639ec38f8d3b02aa06648cf80991a6e208c1cb84c1011e) (q (ReplayFast.packedGroup 6 0xdc04a800504b2019403185b700b90256034809e80cb17ec0024063800a17ec12980630136025a031c00504b2094c2fd809f00d200dc01a8065006a1aa4322815500ba06a40d081a7024e14f403180a880bb00d43ef805d064634540008ca11a623624062809d0062028415e82c51aaa364c87f862f0fb236146c08d1d08c21ef2032c6a90d46168c0a584c50581017631f864706761f7a01bc037013e04ec002803500d217ec12982591942000469881e90062017436e909b00ca35e48ca88b719b90196627832319ce18ac1628d92806f027c0ec81cf0c7e0ef409d8005006a1aa432386451af210c4650825304b20cec0008d3103d200c402e86dd2136465466e8b3b0b5a15dc0318d8c800b19940028663021d001601a8069000a00dc24f86a90cbe191420d8499094214ec032851d02e6370a032c047014636f201bc0b5015602dc25b836b049211a2002c0370c7e191c0328e03000a02542e183cd224a026204ac06500d21aa435186b503a23f2c481400580ca380c01b86610d46197c00286b503a245742cf40058c8618fc32386ab0cbe170c17b83cd046244946ce80050129019603286b50cc2290a032c037006a1aa431f86470cbe191405980651aee049c6c8833d001606ac111851d1b19019605380b3006e00d435486610cbe1914032819d192a122c29e82210151019601b8069006a0a8c03240a98cc2191c355865f1af2363481f823880cb35e433086470d56197c0aa81a106ba08e201bc069006a1aac351806505ea073c1e5839b062a00da032c2ed0d5202d40328fa91009019601a841b0d521914877849f0a760a846c6403785de0eb409d80350d521aac351864505ea073c1e591a7034614f40318d25195e34143ed80371995018e330865f0441014612c8d90806b1074032825300a2018c04b8034814b18ac05740978c7e191c355865f059a0b24167809586760d6c59b81731b4500d6032805100c6025c04f825d012a00d406f81e2806b027c04a86630cca1aa43c5832122f200d4330865f0b3d025e032825900a2025c05280ad0151029635486a3226e44e2031c06504b2014404b825d04a61a8c04d8063064e457489b80ad1f81018e32380a51e1a018c6c440a58cc617ac33083df1a6200046508083006207a43f687571b122b0c0c7805d2042083a04dc63f0c8e0b3404c40638cc60852028c6630cca043c03282ed04ba094c12c8051055a106403140658cc2197c04d84eb1b22026c052865f190a191c35580b116c635e459b80650002175c6c984a11f7902c632f80b51f7a02be0b98d92814b02bc17482f1014a0e0431f86470c8a106405c812f1b6645f411b833c815f198432f809b19210296052809e815b0bc4174889c81531aa43518fc10581029632f809b190a19846c880b10cde0b7432386ab228a154c701841916c636741ad91f5167e32fc5e3409f8cc61994087409d83d21cdc1e2409b8146364204cc33b00f5025e35583a122ad025689b812881271d2c5574091802a361c008408f87be12743458685015e145c635408d9446185460a4055802a0042014c02906221534206805481171e2c089408780220ccc60a4085802235641484083809e156a040c1b902ba0bfa03fc54b012a33ba027c00b148e01fc7b7804e80ff013c334800b148e107464340798206469a03acdfd180901ce519861518ad01be3068c5e80db087c022406b863a46dc861402385a601dc42a802280cb0b2c7c881b680bf0d9471e401d881a174c2e5852f003a090202dc205063901661cc875080af1f843d58bf0809b02b40ba4047809a015c0108bf1112e011c44c405780b2143460d860d00b2143402b85091825016602b85091885015e026805706f21e7a026cf9b002a015c0518059155e310c288866b00b6342410282f905fa01341938b6d18d20d5c502817d14f50166306805918721444697405980ae0054051804d040a016c308805880b71444335817f154501663c782471459015e170834900b2013410280a30d0a291c3f68757063a015a02cc05912ca145461c40598c1a2fa428a8c4280af005401e4021804200b202acc03048101460e78128809f002c344404da40a0f62025c1c304a9011e20383aa808b35740484041a2d2146201ec011156100e686a811a806f010c1924035a0fa056a017c6d10c763c52016c4030fc212e457083e9237e1334858910b030900a643983d8804b00fc32b88b2803b133429e80491b61004e21a862c802311d40088ab30146291c3f58fa1004a2a648918e7f15462a44004801d0025004655786050021004e559802505020dcc009802904120042014c02d1a4619840148fab0d7e071200ec43d00232acc333802d14ca009454c801d151626140ae85730f761efc3f7872b0d124434008402d955e00b400e873d01461a343f687a1004a10da016c0a30d36007454580251532131c6918661109200b403d830b052e0da45598667148e1fb478d88670f422a442a78681088241a447d812b1fa63fcc13884d7005208646c1836e805b348c330869b06ca1afc7d58440804b348c01283d88053348c00e92230e79009600e8a8b004a1cf428d850d11f62a443f881c100f500960518aaf0a8e348c22e8661108a211c4248025130a00a48e98aa31566214c3f586111f4227fc0178a5300722a44016816b0555) (ReplayFast.packedGroup 6 0x9401385570056008434d830b0066034c06c80e1003600241438681001604ec786802d0076006412780050cfa110a016c803064d0086013869d003e00540108f87095a3224013801f0d3a3e1c0958ddb00460024193880303c6067c3fe402b88aa007a013c01f08aa008c013821d05de0c9c0448458804f075400f8025025600ac013889508320162015c01f004a00ac0e781d5239e107a012c01500420542011c0150042007c02787ed0e3a06bc011854f1a3600a401284fb005a1554551820113b500b64a78aaa804b013c3f687a10c2a00942aa81fd144d0096027802d0fd9008e0d7801f0042013c3fa87170fda1d5c38e802509f600d40118aa313b60c7414c8180806b1c744e38201150d009602787f50e2e1fb430a8025005b2a8c1268c0e804b084c2c740238a2e163a010c7e1064d007e00f81d904c5007e03883df002a2aa41ef80150c4a0f7c5878aa32042337c39187f7083a023a00ecab312e62cb462485671841001600288ba803700142964019800a0f82008c0050d5d003600687650c9a331a006c015003600643f08021001a0f7c3838a050022048c00a802908061534110868b0fda1d5c3dc802280370044201854d004a13c2006c7e1004200444b8800d140a00a45be89f318e60204623401180220064010801d07be100c082801b043610f4006854d09e2130c50280290fc20104110852b0f76402c6e34011803a041c008401d8082324400dc54d080641f41a182d7020e00643f08d5b008e0212006ca05080600340168ae106ae46cc19684d1003e104a006ca050fc215dc201854d20fa003428e801b003a00d41a1832d192100d602681e11d81007600a801c803f04242a6907d069a0cb400f401d8a9a006c0068403003a00fc02480431ac2324200ec54d080641f45028343065a292200dca050fc215dc00a92071b2a15343f084090c020072006c0050a9a0064006886100f5003635380190fc2112c1ef854d080641f450280290d82011c05186870fda1d5c3dc800d0242006c0118343065a290a00dc7f50e2e011c083830518723c6c63689e9208a259a006ca0506c200542a6840320fa006c6018dbb008600341898d4f00bd008e091842113fa129423c843d0a563e3c31d8a8f214a2512001c49f00050066201854d0fc241f401b800b008e0064034899f01fe3d9c2788357006a0d0c6dd85fb0c9a195c32d823b21620dec19d803b0966008c1014019802a100c2a6803d003200fa01ec0150a9a100c0858043041611bc23f4037880600dc6a78e9b1ab500de74d8a48806b100c3f08067097648742284033a2b20fac8f44031809e1fac7d0830b1e4e210441f8cd3109900a67048031006e00a435d8c62805300c46318037005200cc01a91b0805300f40188c63006a005454c80290bf23172014c037166a00a463283a30cde315c5848b65071a16ac1ba824b1a2618f44048c291e8e13d435b403584ca00da018c05112a600c401a804f00a601743f68c57049a301202ec0370c320c9a01ac037006a0de41934053864e014c02e88b106850176028895280a701444a9805300c60f7c18685bb00ba01ca029cb650062018c1ef804f0fda1d5c88d82fd0c1a00a46328ba70fee1cbc3f687691ff644ec0298fb880c7005454c806300ca481c1934065850a01441b0895280c701cc01a805112a2229c8d88343061a013c3fb805d04962d8202ec35702f9014601b80150276014402e84e7064d017602880311ca63012028cc6313ae00f401b8031166a31947268b08806f00dc628801515322d940148ba713ae06fc5908c64806f00dc628403d80522e9a01bc9d7006e005454c8029174e1b541bf8c64806f2c2401b8e9b18c500de6288685002a382401486c10d360da401e8dfd18be301416d8e84805300a47044033800a480a014c033006e00a435f83930bc500de0378051006e1904631802900fe0c9a014cc5100661904631800b18ca00a400a805d153100a6014806318bd00a601485830541018e019864118c6013c3f58fa118ca38740de8c5c80bb365c5b240518c82015463140298c82318c00a801100a2015c039864118c600cc005801500d60814014832680a3190403a8c62806f1904631803300162d8417e82d0806b0f7c62b40338c82318c0188b0901460bec1684031802a2a62002c0950cbe199401e8005006632846b780350062198412f8267040a17ac2fd8001056e027c09d91a30dba1b9484d86d305c60f9c8a4822f010640d40f74035800a359a018c0331b0a00d40028033194235bc13485eb000a359c6988037052a0f1437386fb006200146b38661199a028415d82b909560e948e640379a6200146b383c50dce1bec01886610cbe199401e8c7f040e33340508613095500d601a824f1b22028c32f80a4806b00d42f08d90806b00146b380350576179c6c94035806a00cc11e82430cca00146b785eb0cc209a4028873b0e9e00dc17140518baa17c41ef85ee806b32ac3b080330d521a8c32f8663083a106c0d6834f06ee380c8674033806610b40028268806700cc2138d7c806700d400286610cca359c6508d93057600cc216826703e2333401bc28708f500d6002842d066a099a002c6ab000a1d8401a8051074100d600280770d56191c7a8826d1aa90016002825300c600dc04f80350d561a8c04a83c7013e)))) (q (q (ReplayFast.packedGroup 5 0x109c009c3d70f690026004802d004200bc01f864b00a6172c5628013003e011c1d940138b7e015c009402392d600ac011405780563b3a004c50b00110156015807880a7176c004401b8056006a028d0d50011013e2678008809b00ac081404b805601f2024c02b0aad011e1378008808b00ac480404380561e8a020c02b1ac900fe3478008807b3f1c004403b80562e8201bc02b172d00d601583a280431694004401780562ec2007c02b0b99002e01581e0800b0024015822d003e0784004800b1d360012005c009001600dc030822d099e007c00b80150042042a002c02b003e001448081d280170024007822d099e007c00b800b0069003e004802b1d7a00ec01b822d099e007c00b8005234e15fc7a28183034a06a47478e5b01d200e4480834502d21c5438c800f0da60004128874d1e5500ee0048e9b0056002411684cf003e00140818f45022a278448f849f1ec500e674d8008806f002411684cf003e005c0124035802a007c08740258012180c26785f90b4a3f1c124864d21de1a94008401f8012180c26780690bf2486c05580b5003d005e0028025002d001600480051bea04ec2678035006e396c0a08f60806f002474d8696806b00146fa80351d7900160048015006e3af409d8f61027e396c07590f1000a3a6c8724037801208b4015813b03c100d60a18f608067109c2784031845a0022017c5f9001100b62ff80088057190400440238012321c5e08c3f0ab2012c011867116ee2c8c33d912b0d4e13fc1b99213205100a67b485871ed90096012894d12bd00962ae8024804f144c2878c0e804b15544a140198c06002200bc2831ec5002600b8009241a0062002c057001a001426e80708047144c2ac837f005d00860b68028803707e400d401fa2b600e200dc23b03f500160028a44803300145244017800a421a004cd5b000b0c9c006800500da002400b896500aa394c00c4009800a01b400d807b0146005400b8009008e021a00dc0170036001402a80150d86024c6fe8d2e8037001400b806d1829006600b8c14800b285c0518a470fda1d5c02a805b008a02340488a130d0a04f400c800500d200540f5808a800b00642868017000a30e200cc0910a36040200bc0170b762fc200bc00d07be013c3f6805519ae1d5c18c863b0c1a171c8f38c1a802314ec014400b99f200a2004cf7b000b007c002804f00120c2c435837303b2075c3fb872f035e0ed420c8033044900260ec801503ae074402787ed0eae04ac34082a710ae127c2a78009067a3efc17c823f0172105400b83190061002609581d903a20a9c42b85950b3200541b8910f0021001620e801f0046) (ReplayFast.packedGroup 3 0x11f400880010bae00a47624011806a006c8f6400f8072129400f90f300620154001800b1e8e3ae47e18e57027e256a006c0190062129400f802f004631ba001c00d00060dcc00c80210c9e00f43538039094a007c018802f00220d6c7c8842b0eee099c14d800e80230a0c0208045009615442898f64801b000c252842b0049000e00c80210c9a00f43528031005e43bc00680030021003600c8039094a007c01e86a5005e43bc23c80210c561934278837300620024141800d06e6005400e8f4107de009c01d837f15fd003600a8fb10039002e00c803f001600fc00f802b001a0124146402b805e0144034801f002a)) (q (ReplayFast.packedGroup 2 0x40028009002a000c6078007001a3dac24a805507f6010c7a5400d806e308457a8a8b1dda3052003c5591841000e00c80210c9a00f4352800100660012000c04f0062000400b8039094a007c018800118ea2c4c00a8aa312b639344ee4001807200642528003001a003c01e86a7001600bc0038e97009a) (q (ReplayFast.packedGroup 1 0x1a43c591770002137c00c804f005e0054034801280030064010864d007a1a940278001000a000c0198c0080070064010864f007a1a9c01c8031009e) (ReplayFast.packedGroup 0 0x6000426f83b28007000426f800b002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31926 : (runProg 6 (evenMask 217) (s31926,get4 s31926 0) p31926).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h74 h78 h84 h92 h99 h100 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u36 := (R u100 Z1818 100)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s31926 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z856 65),(R Z5218 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1746,(R (R Z5758 u56 56) u120 120),Z1746,Z1746⟩,⟨(R u100 (R u84 Z2708 84) 100),Z6855,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨Z268,Z4432,Z268,Z268⟩,⟨(R Z1073 u117 117),(R Z5372 u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1976 u118 118),(R (R (R Z5861 u56 56) u120 120) u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z3060 121),Z7334,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u74 Z476 74),Z4799,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u57 Z1248 57),(R Z5480 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u99 Z2226 99),Z6276,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3422,(R (R Z7596 u28 28) u92 92),Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),(R Z4945 u78 78),(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨Z1565,(R Z5586 u127 127),Z1565,Z1565⟩,⟨(R Z2453 u127 127),(R (R Z6546 u28 28) u92 92),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3618,(R Z7833 u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4064 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z904 84),(R Z5273 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u99 Z1803 99),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2839,(R Z6988 u108 108),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z316 7),(R Z4588 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1110,Z5398,Z1110,Z1110⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R Z5990 u28 28) u92 92),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u126 Z3199 126),Z7383,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z519,Z4831,Z519,Z519⟩,⟨(R Z1336 u92 92),(R Z5499 u117 117),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R Z2266 u36 36),(R Z6334 u108 108),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3456,Z7659,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4976 u56 56) u78 78) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1600,(R (R Z5622 u56 56) u120 120),Z1600,Z1600⟩,⟨(R Z2502 u108 108),Z6596,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4264,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z950 84),(R (R Z5304 u56 56) u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1876,Z5809,Z1876,Z1876⟩,⟨(R u121 Z2950 121),(R (R Z7192 u28 28) u92 92),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4684 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),Z5424,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2080 u120 120),Z6060,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7450 u28 28) u92 92),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z555,Z4868,Z555,Z555⟩,⟨(R Z1392 u92 92),Z5532,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2347,Z6408,Z2347,Z2347⟩,⟨Z3517,(R (R Z7733 u28 28) u92 92),Z3517,Z3517⟩⟩,⟨⟨Z775,(R (R Z5011 u78 78) u127 127),Z775,Z775⟩,⟨Z1642,(R (R Z5644 u56 56) u120 120),Z1642,Z1642⟩,⟨(R u54 Z2572 54),Z6704,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3750⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z4360 u56 56) u120 120),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R u84 Z1018 84) u92 92),Z5333,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u54 Z1927 54),(R (R Z5834 u117 117) u127 127),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7255 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4774,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1204 u20 20) u56 56),Z5456,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6200,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3353,Z7533,Z3353,Z3353⟩⟩,⟨⟨Z618,Z4889,Z618,Z618⟩,⟨Z1498,Z5560,Z1498,Z1498⟩,⟨Z2418,Z6484,Z2418,Z2418⟩,⟨Z3574,(R (R (R Z7759 u28 28) u92 92) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R Z807 u78 78),(R (R Z5041 u78 78) u127 127),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u65 Z1695 65),(R Z5737 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u99 Z2649 99),(R (R Z6808 u28 28) u92 92),(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3886,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z884,(R Z5231 u117 117),Z884,Z884⟩,⟨(R u100 Z1753 100),(R Z5767 u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u54 Z2729 54),Z6873,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z292,Z4444,Z292,Z292⟩,⟨Z1077,Z5377,Z1077,Z1077⟩,⟨(R u7 Z1987 7),(R Z5868 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7349 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u74 Z486 74),Z4806,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u121 Z1271 121),(R (R Z5485 u56 56) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2238 u108 108),Z6288,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3428,(R Z7619 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4951 u78 78) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1572,(R Z5604 u117 117),Z1572,Z1572⟩,⟨Z2463,(R (R (R Z6554 u28 28) u92 92) u108 108),Z2463,Z2463⟩,⟨Z3635,(R Z7845 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4099 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z909,Z5278,Z909,Z909⟩,⟨(R u100 (R u99 Z1847 99) 100),(R (R Z5793 u56 56) u120 120),(R u100 (R u99 Z1847 99) 100),(R u100 (R u99 Z1847 99) 100)⟩,⟨(R Z2848 u56 56),(R (R Z6996 u28 28) u92 92),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4633 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1124 u118 118),(R (R Z5405 u56 56) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2052 u36 36),Z6012,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z3205 126),(R Z7393 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z526,(R Z4837 u127 127),Z526,Z526⟩,⟨Z1361,(R (R Z5505 u117 117) u127 127),Z1361,Z1361⟩,⟨Z2310,Z6348,Z2310,Z2310⟩,⟨Z3471,(R (R Z7691 u28 28) u92 92),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z749 71),(R Z4982 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1604 u127 127),Z5630,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2506 u108 108),Z6656,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3716⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4304 u56 56) u120 120),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z969 u67 67),(R (R Z5310 u56 56) u120 120),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1893,(R (R (R Z5815 u56 56) u120 120) u127 127),Z1893,Z1893⟩,⟨(R u121 Z2954 121),(R (R Z7217 u28 28) u92 92),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),Z5429,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),Z6084,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3320,Z7456,Z3320,Z3320⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4873 u56 56) u120 120),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5537,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),Z6428,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3524,(R (R Z7738 u28 28) u92 92),Z3524,Z3524⟩⟩,⟨⟨Z780,(R (R Z5017 u78 78) u117 117),Z780,Z780⟩,⟨(R Z1654 u92 92),(R (R (R Z5651 u56 56) u120 120) u127 127),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2596,Z6725,Z2596,Z2596⟩,Z3757⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4380,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5341,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u54 Z1934 54),(R Z5839 u117 117),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u57 Z3020 57),(R Z7279 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4781 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1209 84),(R Z5460 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),Z6224,(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,⟨Z3372,(R Z7561 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z625,(R Z4894 u117 117),Z625,Z625⟩,⟨(R u126 Z1535 126),(R Z5565 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2427,(R (R Z6496 u28 28) u92 92),Z2427,Z2427⟩,⟨Z3591,(R (R (R Z7765 u28 28) u92 92) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5046 u78 78) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R Z5742 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2661,Z6830,Z2661,Z2661⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3996,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z891 84),Z5261,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1758,Z5772,Z1758,Z1758⟩,⟨(R u62 (R u54 Z2781 54) 62),(R (R Z6922 u28 28) u92 92),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4467 u127 127),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u54 Z1086 54),(R (R Z5387 u56 56) u120 120),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u71 Z2007 71),Z5956,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3119 u92 92),(R (R (R Z7358 u28 28) u92 92) u108 108),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u74 Z490 74),(R Z4812 u127 127),(R u74 Z490 74),(R u74 Z490 74)⟩,⟨(R u121 Z1279 121),(R Z5490 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2248,Z6304,Z2248,Z2248⟩,⟨Z3441,(R (R Z7643 u28 28) u92 92),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4962 u78 78) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1579,Z5610,Z1579,Z1579⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6562 u28 28) u92 92),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4196,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z940 u20 20),(R Z5288 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 (R u99 Z1854 99) 100),(R (R Z5799 u56 56) u120 120),(R u100 (R u99 Z1854 99) 100),(R u100 (R u99 Z1854 99) 100)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7005 u108 108),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4640 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1128 u118 118),(R (R Z5415 u56 56) u120 120),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z2056 u36 36) u56 56),Z6020,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨Z3231,Z7417,Z3231,Z3231⟩⟩,⟨⟨(R Z540 u67 67),(R Z4855 u117 117),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1379,Z5510,Z1379,Z1379⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6362 u28 28) u92 92),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3489,(R (R Z7695 u28 28) u92 92),Z3489,Z3489⟩⟩,⟨⟨Z761,(R (R (R Z4988 u56 56) u78 78) u120 120),Z761,Z761⟩,⟨(R (R Z1627 u28 28) u30 30),(R (R Z5635 u56 56) u120 120),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u121 Z2541 121),Z6672,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3727⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4316,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1002 84),Z5319,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1899,(R (R Z5820 u56 56) u120 120),Z1899,Z1899⟩,⟨(R u121 Z2958 121),Z7236,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4735 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),Z5434,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),Z6172,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3325,Z7481,Z3325,Z3325⟩⟩,⟨⟨Z577,Z4877,Z577,Z577⟩,⟨Z1481,(R Z5541 u127 127),Z1481,Z1481⟩,⟨Z2402,Z6448,Z2402,Z2402⟩,⟨Z3548,(R (R Z7745 u28 28) u92 92),Z3548,Z3548⟩⟩,⟨⟨Z791,(R (R Z5025 u78 78) u117 117),Z791,Z791⟩,⟨(R Z1658 u92 92),(R Z5716 u127 127),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R Z2611 u118 118),(R Z6760 u108 108),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4405 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,(R (R Z5349 u56 56) u120 120),Z1046,Z1046⟩,⟨Z1954,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1954,Z1954⟩,⟨(R u57 Z3030 57),(R (R Z7297 u28 28) u92 92),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4786,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u84 Z1220 84),Z5467,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2183 u108 108),Z6244,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3378,Z7582,Z3378,Z3378⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4901 u56 56) u120 120),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1547 u78 78),(R Z5571 u127 127),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2434,Z6516,Z2434,Z2434⟩,⟨Z3608,(R Z7772 u108 108),Z3608,Z3608⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z5051 u56 56) u78 78) u117 117) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1734 u36 36),(R (R (R Z5747 u56 56) u117 117) u120 120),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R (R Z2691 u20 20) u36 36) u56 56),(R (R Z6839 u28 28) u92 92),(R (R (R Z2691 u20 20) u36 36) u56 56),(R (R (R Z2691 u20 20) u36 36) u56 56)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4044,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,Z5266,Z897,Z897⟩,⟨(R u100 (R u99 Z1796 99) 100),(R (R Z5780 u56 56) u120 120),(R u100 (R u99 Z1796 99) 100),(R u100 (R u99 Z1796 99) 100)⟩,⟨Z2825,(R (R Z6961 u28 28) u92 92),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z305 7),Z4548,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u54 Z1095 54),(R (R Z5394 u56 56) u120 120),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5976,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7366 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z503,(R (R Z4823 u56 56) u120 120),Z503,Z503⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z5494,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2255,Z6316,Z2255,Z2255⟩,⟨Z3447,(R (R Z7650 u28 28) u92 92),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z733 71),(R Z4966 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1584,Z5615,Z1584,Z1584⟩,⟨Z2490,Z6580,Z2490,Z2490⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4244 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z944 84),(R (R Z5295 u56 56) u120 120),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u100 Z1863 100),(R (R Z5804 u56 56) u120 120),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u57 Z2941 57),(R Z7027 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4664 u56 56) u120 120),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u7 Z1137 7),Z5420,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2067 100),Z6044,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7444 u28 28) u92 92),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z545 u67 67),Z4861,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R Z1388 u92 92),Z5515,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2339,Z6384,Z2339,Z2339⟩,⟨Z3500,(R Z7719 u108 108),Z3500,Z3500⟩⟩,⟨⟨Z771,(R Z5006 u78 78),Z771,Z771⟩,⟨Z1634,(R Z5639 u117 117),Z1634,Z1634⟩,⟨(R Z2556 u117 117),(R Z6690 u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3735⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4340,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z1009 84),Z5327,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1921 u117 117),(R Z5827 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2962 121),(R (R Z7251 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4748 u56 56) u78 78) u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),(R Z5439 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),Z6188,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3339,Z7495,Z3339,Z3339⟩⟩,⟨⟨Z603,Z4883,Z603,Z603⟩,⟨Z1490,Z5551,Z1490,Z1490⟩,⟨Z2407,Z6460,Z2407,Z2407⟩,⟨Z3566,(R (R (R Z7755 u28 28) u92 92) u108 108),Z3566,Z3566⟩⟩,⟨⟨Z803,(R (R Z5035 u78 78) u127 127),Z803,Z803⟩,⟨(R u1 Z1678 1),Z5732,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2634 u35 35),Z6777,(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3799⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4416,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1054,Z5367,Z1054,Z1054⟩,⟨(R Z1971 u118 118),(R (R Z5854 u56 56) u120 120),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z3047 121),Z7314,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4793,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,Z5475,Z1235,Z1235⟩,⟨(R Z2210 u35 35),Z6260,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3385,(R (R Z7592 u28 28) u92 92),Z3385,Z3385⟩⟩,⟨⟨Z654,(R Z4938 u78 78),Z654,Z654⟩,⟨Z1556,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1556,Z1556⟩,⟨Z2449,(R (R Z6534 u28 28) u92 92),Z2449,Z2449⟩,⟨Z3613,(R Z7787 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z849 65),Z5197,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1740 100),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u84 Z2701 84),(R (R Z6845 u28 28) u92 92),(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,(R (R Z5219 u56 56) u120 120),Z859,Z859⟩,⟨(R u100 Z1749 100),Z5759,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u100 (R u84 Z2712 84) 100),Z6869,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨Z269,Z4440,Z269,Z269⟩,⟨(R Z1074 u117 117),Z5374,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1977,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1977,Z1977⟩,⟨(R Z3069 u127 127),Z7337,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u74 Z480 74),Z4800,(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R u121 Z1265 121),Z5481,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u99 Z2232 99),(R Z6280 u108 108),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3424,Z7599,Z3424,Z3424⟩⟩,⟨⟨Z705,(R Z4946 u78 78),Z705,Z705⟩,⟨Z1566,Z5598,Z1566,Z1566⟩,⟨Z2454,(R (R Z6548 u28 28) u92 92),Z2454,Z2454⟩,⟨Z3619,(R Z7837 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4072 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z905 84),(R (R Z5274 u56 56) u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u99 Z1805 99),(R Z5788 u127 127),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2840,(R (R Z6992 u28 28) u92 92),Z2840,Z2840⟩⟩,⟨⟨(R u7 Z317 7),Z4596,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1114,(R (R Z5400 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u71 Z2023 71),(R (R Z5992 u28 28) u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3200 126),(R Z7384 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z522,Z4832,Z522,Z522⟩,⟨Z1341,(R (R Z5500 u56 56) u120 120),Z1341,Z1341⟩,⟨(R Z2267 u36 36),(R Z6336 u108 108),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3458,(R Z7674 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z745 71),(R Z4977 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1601 u127 127),Z5625,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2503 u108 108),Z6598,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3710⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4284,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u84 Z952 84),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1879,(R (R (R Z5811 u56 56) u117 117) u120 120),Z1879,Z1879⟩,⟨(R u121 Z2951 121),Z7196,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4697 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),Z5425,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,(R (R Z6064 u28 28) u92 92),Z2083,Z2083⟩,⟨Z3317,(R (R Z7451 u28 28) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z564,Z4869,Z564,Z564⟩,⟨Z1393,Z5534,Z1393,Z1393⟩,⟨(R u126 Z2377 126),(R (R Z6410 u28 28) u92 92),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3519,(R (R Z7735 u28 28) u92 92),Z3519,Z3519⟩⟩,⟨⟨Z777,(R Z5013 u78 78),Z777,Z777⟩,⟨Z1646,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1646,Z1646⟩,⟨(R u54 Z2573 54),Z6706,(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3753⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4364,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1019 84),Z5334,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1928,(R (R Z5835 u56 56) u120 120),Z1928,Z1928⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7261 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4775,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5457,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),Z6212,(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,⟨Z3355,(R Z7535 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z620,(R Z4890 u117 117),Z620,Z620⟩,⟨Z1499,(R Z5562 u117 117),Z1499,Z1499⟩,⟨Z2423,Z6488,Z2423,Z2423⟩,⟨Z3575,(R (R Z7760 u28 28) u92 92),Z3575,Z3575⟩⟩,⟨⟨(R Z808 u78 78),(R Z5042 u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5739 u117 117),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u99 Z2651 99),Z6812,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3976 u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z885 u20 20),Z5237,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1754 100),Z5768,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2735,(R Z6874 u108 108),Z2735,Z2735⟩⟩,⟨⟨(R Z294 u78 78),Z4448,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1079,(R (R Z5379 u56 56) u120 120),Z1079,Z1079⟩,⟨(R u7 Z1992 7),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7353 u28 28) u92 92),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R u74 Z487 74) u78 78),Z4807,(R (R u74 Z487 74) u78 78),(R (R u74 Z487 74) u78 78)⟩,⟨(R u121 Z1274 121),Z5486,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2243,Z6292,Z2243,Z2243⟩,⟨Z3430,Z7620,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z714 7),(R Z4952 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1574,(R (R Z5605 u56 56) u120 120),Z1574,Z1574⟩,⟨Z2472,(R (R (R Z6556 u28 28) u92 92) u108 108),Z2472,Z2472⟩,⟨Z3641,Z7846,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z4112 u56 56) u78 78) u120 120),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z915,(R Z5281 u117 117),Z915,Z915⟩,⟨(R u100 (R u99 Z1848 99) 100),Z5794,(R u100 (R u99 Z1848 99) 100),(R u100 (R u99 Z1848 99) 100)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z6997 u28 28) u92 92) u108 108),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4636 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1125 u118 118),(R Z5407 u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2053 u36 36) u56 56),(R Z6014 u108 108),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u126 Z3206 126),(R Z7394 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z529,Z4849,Z529,Z529⟩,⟨(R Z1363 u28 28),(R (R Z5506 u56 56) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6352,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3472,(R (R Z7692 u28 28) u92 92),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z751 71),(R Z4983 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1605 u127 127),(R Z5631 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2509 57),(R Z6660 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3718⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4311 u127 127),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u84 Z997 84),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1894,(R Z5816 u127 127),Z1894,Z1894⟩,⟨(R u121 Z2955 121),Z7221,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4720 u117 117) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),(R Z5430 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2112 121),Z6090,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3321,(R Z7457 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z4874,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5538 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2388 126),Z6432,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3545,(R (R Z7739 u28 28) u92 92),Z3545,Z3545⟩⟩,⟨⟨Z782,(R (R (R Z5018 u56 56) u78 78) u120 120),Z782,Z782⟩,⟨(R Z1655 u92 92),(R Z5652 u127 127),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R Z2607 u118 118),Z6753,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4389,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,Z5342,Z1023,Z1023⟩,⟨Z1937,(R (R Z5840 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u57 Z3021 57),Z7280,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4782,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1210,(R (R Z5461 u56 56) u120 120),Z1210,Z1210⟩,⟨(R u74 Z2169 74),Z6232,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3373,(R (R Z7568 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨Z641,(R (R Z4895 u56 56) u120 120),Z641,Z641⟩,⟨(R u126 Z1539 126),(R Z5568 u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2428,Z6500,Z2428,Z2428⟩,⟨Z3593,(R (R Z7766 u28 28) u92 92),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5047 u78 78) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),(R Z5743 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2666,Z6833,Z2666,Z2666⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3997,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z892 84),Z5262,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 (R u99 Z1792 99) 100),(R Z5775 u117 117),(R u100 (R u99 Z1792 99) 100),(R u100 (R u99 Z1792 99) 100)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6926,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4468 u127 127),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1088,Z5390,Z1088,Z1088⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5964,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R Z7359 u28 28) u92 92),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R (R u74 Z491 74) u78 78),Z4813,(R (R u74 Z491 74) u78 78),(R (R u74 Z491 74) u78 78)⟩,⟨(R u121 Z1280 121),(R (R Z5491 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2249,Z6308,Z2249,Z2249⟩,⟨Z3443,(R (R Z7646 u28 28) u92 92),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4963 u56 56) u78 78) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1580,Z5611,Z1580,Z1580⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6566 u28 28) u92 92),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4224,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z941 u20 20),(R (R Z5289 u56 56) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u100 Z1856 100),Z5800,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7007,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4644,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1129,(R (R (R Z5416 u56 56) u120 120) u127 127),Z1129,Z1129⟩,⟨(R u100 Z2057 100),Z6028,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7418,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z541 u67 67),(R (R Z4856 u56 56) u120 120),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z1381,Z5511,Z1381,Z1381⟩,⟨Z2332,(R (R Z6364 u28 28) u92 92),Z2332,Z2332⟩,⟨Z3491,Z7699,Z3491,Z3491⟩⟩,⟨⟨Z762,(R Z4989 u78 78),Z762,Z762⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5636,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z6678,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4320,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1003 84),(R (R Z5324 u56 56) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1902,Z5821,Z1902,Z1902⟩,⟨(R u121 Z2959 121),Z7242,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4742 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),Z5435,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2121 121),Z6176,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3326,(R Z7484 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u74 Z583 74),(R (R Z4880 u56 56) u120 120),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1484,(R (R Z5548 u56 56) u120 120),Z1484,Z1484⟩,⟨Z2403,Z6452,Z2403,Z2403⟩,⟨Z3550,(R (R Z7746 u28 28) u92 92),Z3550,Z3550⟩⟩,⟨⟨Z794,(R (R (R Z5026 u56 56) u78 78) u120 120),Z794,Z794⟩,⟨Z1659,(R (R Z5722 u56 56) u120 120),Z1659,Z1659⟩,⟨(R Z2612 u118 118),(R (R Z6769 u28 28) u92 92),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3764⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4408 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1047,Z5350,Z1047,Z1047⟩,⟨Z1957,(R (R Z5850 u56 56) u120 120),Z1957,Z1957⟩,⟨(R u57 Z3031 57),Z7298,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4788,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1222,(R Z5469 u117 117),Z1222,Z1222⟩,⟨Z2189,Z6248,Z2189,Z2189⟩,⟨Z3380,(R (R Z7588 u28 28) u92 92),Z3380,Z3380⟩⟩,⟨⟨(R Z649 u78 78),(R (R (R Z4902 u56 56) u120 120) u127 127),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1553,(R (R Z5574 u56 56) u120 120),Z1553,Z1553⟩,⟨Z2438,(R Z6520 u108 108),Z2438,Z2438⟩,⟨Z3609,Z7775,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5054 u56 56) u78 78) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1735 u36 36),(R Z5748 u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R (R Z2692 u20 20) u36 36) u56 56),(R (R Z6842 u28 28) u92 92),(R (R (R Z2692 u20 20) u36 36) u56 56),(R (R (R Z2692 u20 20) u36 36) u56 56)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4048 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z901 84),Z5268,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 (R u99 Z1797 99) 100),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u100 (R u99 Z1797 99) 100),(R u100 (R u99 Z1797 99) 100)⟩,⟨Z2836,Z6965,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z306 7),Z4556,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1103,Z5395,Z1103,Z1103⟩,⟨(R u71 Z2018 71),Z5980,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7367,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z514,(R Z4825 u127 127),Z514,Z514⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R Z5495 u117 117),(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨Z2258,Z6328,Z2258,Z2258⟩,⟨Z3451,Z7654,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z736 71),(R Z4968 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1585,(R Z5616 u127 127),Z1585,Z1585⟩,⟨Z2495,Z6584,Z2495,Z2495⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4252 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z945 84),(R Z5299 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R u100 Z1870 100) u108 108),(R Z5806 u127 127),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨(R u57 Z2947 57),Z7030,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z334,Z4668,Z334,Z334⟩,⟨(R u7 Z1139 7),Z5421,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2069 100),Z6048,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u126 Z3302 126),(R (R Z7447 u28 28) u92 92),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z546,(R (R Z4865 u56 56) u120 120),Z546,Z546⟩,⟨(R Z1389 u92 92),(R Z5517 u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2342,Z6392,Z2342,Z2342⟩,⟨Z3501,Z7720,Z3501,Z3501⟩⟩,⟨⟨Z772,(R (R Z5008 u78 78) u117 117),Z772,Z772⟩,⟨Z1635,(R (R Z5640 u56 56) u120 120),Z1635,Z1635⟩,⟨Z2560,(R Z6692 u108 108),Z2560,Z2560⟩,Z3737⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4344,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1012 84),Z5329,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1923 u117 117),(R Z5828 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2963 121),(R (R Z7252 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4749 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),(R (R Z5440 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),Z6192,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3341,(R Z7518 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z606,(R (R Z4886 u56 56) u120 120),Z606,Z606⟩,⟨Z1495,(R (R Z5556 u56 56) u120 120),Z1495,Z1495⟩,⟨Z2412,Z6472,Z2412,Z2412⟩,⟨Z3569,(R (R Z7756 u28 28) u92 92),Z3569,Z3569⟩⟩,⟨⟨Z804,(R Z5036 u78 78),Z804,Z804⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5734 u117 117),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2635,(R (R Z6783 u28 28) u92 92),Z2635,Z2635⟩,Z3821⟩⟩,⟨⟨⟨Z247,(R Z4417 u127 127),Z247,Z247⟩,⟨Z1060,(R Z5369 u117 117),Z1060,Z1060⟩,⟨(R Z1973 u118 118),(R (R (R Z5857 u56 56) u117 117) u120 120),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z3048 121),(R (R Z7322 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4796 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),Z5476,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2212,Z6264,Z2212,Z2212⟩,⟨Z3386,(R (R (R Z7593 u28 28) u92 92) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),(R Z4939 u78 78),(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨Z1557,(R (R Z5583 u117 117) u127 127),Z1557,Z1557⟩,⟨(R Z2450 u127 127),(R (R Z6536 u28 28) u92 92),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3614,Z7788,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z851 65),Z5202,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1741 100),(R Z5752 u127 127),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u100 (R u84 Z2702 84) 100),(R (R Z6846 u28 28) u92 92),(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,Z5224,Z864,Z864⟩,⟨(R u100 Z1750 100),(R (R Z5765 u56 56) u120 120),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u54 Z2722 54),(R Z6870 u108 108),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z270,Z4441,Z270,Z270⟩,⟨(R Z1075 u117 117),Z5375,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1981 7),(R (R Z5866 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3071,(R Z7339 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u74 Z481 74),Z4802,(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R u121 Z1268 121),Z5483,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u99 Z2233 99),Z6282,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3425,Z7604,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4949 u56 56) u78 78) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1569,Z5601,Z1569,Z1569⟩,⟨Z2459,(R (R Z6550 u28 28) u92 92),Z2459,Z2459⟩,⟨Z3620,(R Z7839 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4084 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z906 84),Z5275,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5790,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2842,(R (R Z6993 u28 28) u92 92),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z318 71),Z4624,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1116,(R Z5402 u127 127),Z1116,Z1116⟩,⟨Z2030,Z5996,Z2030,Z2030⟩,⟨(R u126 Z3202 126),Z7386,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z523,Z4833,Z523,Z523⟩,⟨Z1355,(R Z5502 u127 127),Z1355,Z1355⟩,⟨(R Z2268 u36 36),Z6338,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3469,(R Z7682 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4978 u78 78) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1602 u127 127),Z5626,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2504,Z6600,Z2504,Z2504⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4301 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z958,(R Z5308 u117 117),Z958,Z958⟩,⟨Z1885,(R (R Z5813 u117 117) u127 127),Z1885,Z1885⟩,⟨(R u121 Z2952 121),(R Z7198 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4699 u56 56) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),(R Z5427 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),Z6068,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3318,(R (R Z7452 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z4870,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨Z1447,Z5535,Z1447,Z1447⟩,⟨(R u126 Z2380 126),(R (R Z6412 u28 28) u92 92),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3521,(R (R Z7736 u28 28) u92 92),Z3521,Z3521⟩⟩,⟨⟨Z778,(R Z5014 u78 78),Z778,Z778⟩,⟨Z1652,(R (R Z5649 u117 117) u127 127),Z1652,Z1652⟩,⟨Z2576,Z6708,Z2576,Z2576⟩,Z3754⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4368 u127 127),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R Z5337 u56 56) u120 120),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u54 Z1930 54),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7262,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z386,Z4778,Z386,Z386⟩,⟨(R Z1206 u56 56),Z5458,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2160 u10 10) u58 58),Z6216,(R (R Z2160 u10 10) u58 58),(R (R Z2160 u10 10) u58 58)⟩,⟨Z3357,Z7538,Z3357,Z3357⟩⟩,⟨⟨Z621,(R (R Z4891 u56 56) u120 120),Z621,Z621⟩,⟨(R u126 Z1530 126),(R (R Z5563 u56 56) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2425,Z6492,Z2425,Z2425⟩,⟨Z3579,(R (R (R Z7763 u28 28) u92 92) u108 108),Z3579,Z3579⟩⟩,⟨⟨(R Z810 u78 78),(R (R Z5043 u78 78) u117 117),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5740 u56 56) u120 120),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u99 Z2656 99),(R (R Z6819 u28 28) u92 92),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3984,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z887 u20 20),(R (R Z5244 u56 56) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1755,(R Z5770 u117 117),Z1755,Z1755⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6911,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4460 u56 56) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u54 Z1080 54),(R Z5381 u127 127),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u7 Z1993 7),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z7356 u28 28) u92 92),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R u74 Z488 74) u78 78),(R Z4809 u117 117),(R (R u74 Z488 74) u78 78),(R (R u74 Z488 74) u78 78)⟩,⟨(R u121 Z1276 121),(R Z5487 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2245,Z6296,Z2245,Z2245⟩,⟨Z3434,Z7637,Z3434,Z3434⟩⟩,⟨⟨(R u7 Z716 7),(R Z4953 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1577,Z5606,Z1577,Z1577⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z6558 u28 28) u92 92),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3661,(R Z7849 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z35,(R Z4116 u78 78),Z35,Z35⟩,⟨Z935,(R (R Z5282 u56 56) u120 120),Z935,Z935⟩,⟨(R u100 (R u99 Z1850 99) 100),(R Z5795 u127 127),(R u100 (R u99 Z1850 99) 100),(R u100 (R u99 Z1850 99) 100)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z6999 u28 28) u92 92),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4637 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1126 u118 118),(R (R Z5409 u56 56) u120 120),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2054 u56 56),(R Z6016 u108 108),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3209 126),Z7405,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z535,Z4852,Z535,Z535⟩,⟨(R Z1364 u28 28),(R (R (R Z5507 u56 56) u120 120) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6356,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3475,(R (R (R Z7693 u28 28) u92 92) u108 108),Z3475,Z3475⟩⟩,⟨⟨Z754,(R Z4985 u78 78),Z754,Z754⟩,⟨Z1606,Z5632,Z1606,Z1606⟩,⟨(R u57 Z2518 57),Z6664,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4312 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z999 84),Z5314,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1895,Z5817,Z1895,Z1895⟩,⟨(R u121 Z2956 121),Z7232,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4724 u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1163 71),Z5432,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2115 121),Z6092,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3322,Z7458,Z3322,Z3322⟩⟩,⟨⟨(R u74 Z573 74),(R Z4875 u127 127),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5539 u56 56) u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2391 126),(R Z6436 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3546,(R (R Z7742 u28 28) u92 92),Z3546,Z3546⟩⟩,⟨⟨Z783,(R (R Z5020 u78 78) u127 127),Z783,Z783⟩,⟨Z1656,Z5710,Z1656,Z1656⟩,⟨(R Z2608 u118 118),(R (R Z6754 u28 28) u92 92),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4392,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,Z5344,Z1032,Z1032⟩,⟨(R u54 Z1940 54),(R Z5842 u127 127),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u57 Z3022 57),Z7282,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4783 u127 127),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u84 Z1213 84),(R Z5463 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u74 Z2171 74),Z6236,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3375,Z7572,Z3375,Z3375⟩⟩,⟨⟨Z644,(R (R (R Z4898 u56 56) u117 117) u120 120),Z644,Z644⟩,⟨(R u126 Z1541 126),(R (R Z5569 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2431,Z6512,Z2431,Z2431⟩,⟨Z3595,(R (R Z7767 u28 28) u92 92),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5048 u56 56) u78 78) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,(R (R Z5744 u56 56) u120 120),Z1712,Z1712⟩,⟨Z2668,(R Z6835 u108 108),Z2668,Z2668⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4020,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z894 84),(R Z5264 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 (R u99 Z1793 99) 100),(R (R Z5776 u56 56) u120 120),(R u100 (R u99 Z1793 99) 100),(R u100 (R u99 Z1793 99) 100)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6928 u108 108),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z303 7),Z4524,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u54 Z1089 54),Z5391,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u71 Z2012 71),Z5968,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3121 u92 92) u108 108),(R (R Z7361 u28 28) u92 92),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R (R u74 Z492 74) u78 78),Z4820,(R (R u74 Z492 74) u78 78),(R (R u74 Z492 74) u78 78)⟩,⟨Z1288,Z5492,Z1288,Z1288⟩,⟨Z2252,(R (R Z6310 u28 28) u92 92),Z2252,Z2252⟩,⟨Z3445,(R (R (R Z7648 u28 28) u92 92) u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z723 7),(R Z4964 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1581,(R Z5613 u117 117),Z1581,Z1581⟩,⟨Z2484,(R (R Z6568 u28 28) u92 92),Z2484,Z2484⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4236,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z942 u20 20),Z5292,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u100 Z1857 100),Z5802,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7022,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4648 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),(R Z5417 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2058,Z6036,Z2058,Z2058⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7424 u28 28) u92 92),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z543 u67 67),Z4857,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1384,Z5513,Z1384,Z1384⟩,⟨Z2334,Z6368,Z2334,Z2334⟩,⟨Z3495,Z7703,Z3495,Z3495⟩⟩,⟨⟨Z764,(R (R Z4990 u78 78) u127 127),Z764,Z764⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5637 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z6680,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3732⟩⟩,⟨⟨⟨Z141,Z4328,Z141,Z141⟩,⟨(R u84 Z1006 84),Z5325,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1919,(R Z5822 u127 127),Z1919,Z1919⟩,⟨(R u121 Z2960 121),(R Z7244 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4744 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),Z5436,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2123 121),Z6180,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3333,Z7486,Z3333,Z3333⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4881,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1485,Z5549,Z1485,Z1485⟩,⟨Z2404,(R (R Z6454 u28 28) u92 92),Z2404,Z2404⟩,⟨Z3563,(R (R Z7747 u28 28) u92 92),Z3563,Z3563⟩⟩,⟨⟨Z801,(R (R Z5032 u78 78) u117 117),Z801,Z801⟩,⟨(R u1 Z1666 1),(R (R Z5729 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,Z6773,Z2613,Z2613⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4409 u56 56) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1049,(R Z5351 u127 127),Z1049,Z1049⟩,⟨Z1963,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1963,Z1963⟩,⟨(R u57 Z3032 57),Z7301,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4791,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1225 84),(R (R Z5470 u56 56) u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2190,Z6252,Z2190,Z2190⟩,⟨Z3382,(R (R Z7589 u28 28) u92 92),Z3382,Z3382⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4933 u78 78) u117 117),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1554,(R Z5576 u127 127),Z1554,Z1554⟩,⟨Z2440,Z6524,Z2440,Z2440⟩,⟨Z3610,(R Z7783 u108 108),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1738 u36 36),(R (R Z5749 u117 117) u127 127),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u100 Z2695 100),(R (R Z6843 u28 28) u92 92),(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4056 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z902 84),Z5271,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 (R u99 Z1799 99) 100),(R (R Z5785 u117 117) u127 127),(R u100 (R u99 Z1799 99) 100),(R u100 (R u99 Z1799 99) 100)⟩,⟨Z2837,(R (R Z6972 u28 28) u92 92),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z314 7),Z4560,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1105,(R Z5396 u127 127),Z1105,Z1105⟩,⟨(R u71 Z2019 71),Z5984,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3195 126),Z7369,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z515,Z4828,Z515,Z515⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R Z5496 u56 56) u120 120),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2261,Z6330,Z2261,Z2261⟩,⟨Z3452,(R Z7656 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z739 71),(R Z4969 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1590,Z5619,Z1590,Z1590⟩,⟨Z2500,(R Z6588 u108 108),Z2500,Z2500⟩,Z3696⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4256,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u84 Z947 84),(R (R Z5300 u56 56) u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1871,(R Z5807 u117 117),Z1871,Z1871⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7182,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4681 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),Z5422,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2071,Z6052,Z2071,Z2071⟩,⟨(R u126 Z3303 126),(R (R Z7448 u28 28) u92 92),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z551,Z4866,Z551,Z551⟩,⟨(R Z1390 u92 92),(R (R Z5518 u56 56) u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2344,Z6400,Z2344,Z2344⟩,⟨Z3503,(R Z7723 u108 108),Z3503,Z3503⟩⟩,⟨⟨Z773,(R (R (R Z5009 u56 56) u78 78) u120 120),Z773,Z773⟩,⟨Z1640,(R Z5642 u127 127),Z1640,Z1640⟩,⟨(R u54 Z2561 54),(R Z6694 u108 108),(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z3739⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4348,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1015 84),Z5330,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1924,(R (R Z5829 u56 56) u120 120),Z1924,Z1924⟩,⟨(R u121 Z2964 121),(R (R (R Z7253 u28 28) u92 92) u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4750 u78 78) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1182,Z5441,Z1182,Z1182⟩,⟨Z2131,(R (R Z6194 u28 28) u92 92),Z2131,Z2131⟩,⟨Z3351,(R (R Z7525 u28 28) u92 92),Z3351,Z3351⟩⟩,⟨⟨Z609,Z4887,Z609,Z609⟩,⟨Z1496,(R Z5558 u127 127),Z1496,Z1496⟩,⟨Z2413,Z6476,Z2413,Z2413⟩,⟨Z3570,(R (R Z7757 u28 28) u92 92),Z3570,Z3570⟩⟩,⟨⟨(R Z805 u78 78),(R (R (R Z5039 u56 56) u78 78) u120 120),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u65 Z1692 65),(R (R Z5735 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2637 u35 35),Z6787,(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z3823⟩⟩,⟨⟨⟨Z259,(R Z4419 u127 127),Z259,Z259⟩,⟨Z1070,(R (R Z5370 u56 56) u120 120),Z1070,Z1070⟩,⟨(R Z1974 u118 118),(R (R Z5859 u117 117) u127 127),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z3058 121),Z7326,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u74 Z469 74),Z4797,(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R u57 Z1242 57),(R Z5477 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2213 u35 35),Z6270,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3388,(R (R Z7594 u28 28) u92 92),Z3388,Z3388⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4941 u78 78),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1558,(R (R Z5584 u56 56) u120 120),Z1558,Z1558⟩,⟨(R Z2451 u127 127),(R (R Z6538 u28 28) u92 92),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3615,(R Z7791 u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z853 65),(R Z5204 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1743,Z5754,Z1743,Z1743⟩,⟨(R u100 Z2706 100),Z6850,(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3885,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,Z5227,Z882,Z882⟩,⟨(R u100 Z1752 100),Z5766,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u54 Z2723 54),Z6871,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z289,Z4443,Z289,Z289⟩,⟨Z1076,Z5376,Z1076,Z1076⟩,⟨(R u7 Z1986 7),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7347,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u74 Z482 74),Z4803,(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R u121 Z1270 121),(R Z5484 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u99 Z2235 99),Z6284,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3427,Z7618,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z710 7),(R Z4950 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1571,Z5602,Z1571,Z1571⟩,⟨Z2461,(R (R Z6552 u28 28) u92 92),Z2461,Z2461⟩,⟨Z3633,(R Z7844 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4092 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z908,(R Z5276 u127 127),Z908,Z908⟩,⟨(R u100 (R u99 Z1845 99) 100),(R Z5792 u117 117),(R u100 (R u99 Z1845 99) 100),(R u100 (R u99 Z1845 99) 100)⟩,⟨Z2843,(R (R Z6995 u28 28) u92 92),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z320 71),Z4628,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1119,Z5403,Z1119,Z1119⟩,⟨Z2032,Z6008,Z2032,Z2032⟩,⟨(R u126 Z3203 126),(R Z7388 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z525,Z4836,Z525,Z525⟩,⟨Z1358,(R (R (R Z5503 u56 56) u117 117) u120 120),Z1358,Z1358⟩,⟨Z2295,Z6340,Z2295,Z2295⟩,⟨Z3470,(R Z7683 u108 108),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z748 71),(R Z4981 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1603 u127 127),(R (R Z5629 u56 56) u120 120),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2505 u108 108),Z6628,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4303 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z961,(R (R Z5309 u117 117) u127 127),Z961,Z961⟩,⟨Z1888,(R (R Z5814 u56 56) u120 120),Z1888,Z1888⟩,⟨(R u121 Z2953 121),(R Z7211 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4709 u56 56) u117 117) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),(R (R Z5428 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),Z6080,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3319,Z7455,Z3319,Z3319⟩⟩,⟨⟨(R (R Z570 u10 10) u28 28),Z4871,(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨Z1461,Z5536,Z1461,Z1461⟩,⟨(R u126 Z2382 126),Z6416,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3522,(R (R (R Z7737 u28 28) u92 92) u108 108),Z3522,Z3522⟩⟩,⟨⟨Z779,(R Z5015 u78 78),Z779,Z779⟩,⟨(R Z1653 u92 92),(R (R Z5650 u56 56) u120 120),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R u54 Z2579 54),Z6712,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3756⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4377,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5339 u127 127),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1931,(R Z5837 u127 127),Z1931,Z1931⟩,⟨(R u57 Z3019 57),Z7263,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z387,Z4779,Z387,Z387⟩,⟨(R (R Z1207 u20 20) u56 56),Z5459,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R Z6220 u108 108),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨Z3359,(R Z7553 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z623,(R Z4893 u127 127),Z623,Z623⟩,⟨(R u126 Z1533 126),Z5564,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2426,(R (R Z6494 u28 28) u92 92),Z2426,Z2426⟩,⟨Z3589,(R (R (R Z7764 u28 28) u92 92) u108 108),Z3589,Z3589⟩⟩,⟨⟨Z811,(R (R (R Z5044 u56 56) u78 78) u120 120),Z811,Z811⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5741,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u99 Z2658 99),Z6823,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3992,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z888 u20 20),Z5245,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1757,(R (R Z5771 u56 56) u120 120),Z1757,Z1757⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6913 u108 108),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z296,Z4464,Z296,Z296⟩,⟨Z1082,Z5384,Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3118 u108 108),(R (R Z7357 u28 28) u92 92),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R u74 Z489 74) u78 78),(R (R Z4810 u56 56) u120 120),(R (R u74 Z489 74) u78 78),(R (R u74 Z489 74) u78 78)⟩,⟨(R u121 Z1277 121),Z5488,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2246,Z6300,Z2246,Z2246⟩,⟨Z3437,(R Z7639 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z719 7),(R Z4958 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1578,Z5609,Z1578,Z1578⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6560 u28 28) u92 92),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4120 u78 78) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z938 u20 20),Z5283,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u100 (R u99 Z1851 99) 100),Z5796,(R u100 (R u99 Z1851 99) 100),(R u100 (R u99 Z1851 99) 100)⟩,⟨(R (R Z2874 u117 117) u120 120),Z7003,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4639 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1127 u118 118),(R (R (R Z5412 u56 56) u117 117) u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z2055 u36 36) u56 56),Z6018,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R (R Z7413 u28 28) u92 92),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z538,Z4853,Z538,Z538⟩,⟨Z1378,(R Z5508 u127 127),Z1378,Z1378⟩,⟨(R (R Z2319 u46 46) u61 61),Z6360,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3488,(R (R Z7694 u28 28) u92 92),Z3488,Z3488⟩⟩,⟨⟨Z758,(R (R Z4987 u78 78) u117 117),Z758,Z758⟩,⟨Z1614,(R Z5634 u117 117),Z1614,Z1614⟩,⟨(R u121 Z2535 121),Z6668,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3725⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4313,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1000 84),Z5316,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1897,(R Z5819 u117 117),Z1897,Z1897⟩,⟨(R u121 Z2957 121),(R Z7234 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4732 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),Z5433,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),Z6100,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3323,Z7476,Z3323,Z3323⟩⟩,⟨⟨(R u74 Z574 74),Z4876,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5540,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2401,Z6440,Z2401,Z2401⟩,⟨Z3547,(R (R Z7743 u28 28) u92 92),Z3547,Z3547⟩⟩,⟨⟨Z790,(R Z5023 u78 78),Z790,Z790⟩,⟨(R Z1657 u92 92),(R (R Z5714 u56 56) u120 120),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2610,Z6758,Z2610,Z2610⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4396,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,Z5345,Z1044,Z1044⟩,⟨Z1951,(R (R Z5844 u56 56) u120 120),Z1951,Z1951⟩,⟨(R u57 Z3029 57),(R Z7283 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4785,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u84 Z1219 84),Z5466,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u74 Z2180 74),Z6240,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3376,(R (R Z7578 u28 28) u92 92),Z3376,Z3376⟩⟩,⟨⟨(R Z646 u78 78),(R Z4899 u117 117),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u126 Z1544 126),Z5570,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2432,Z6514,Z2432,Z2432⟩,⟨Z3596,Z7770,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5050 u78 78) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1729,(R Z5746 u127 127),Z1729,Z1729⟩,⟨(R (R (R Z2689 u20 20) u36 36) u56 56),Z6838,(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R (R Z2689 u20 20) u36 36) u56 56)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4024,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z895,(R (R Z5265 u56 56) u120 120),Z895,Z895⟩,⟨(R u100 (R u99 Z1794 99) 100),(R Z5778 u127 127),(R u100 (R u99 Z1794 99) 100),(R u100 (R u99 Z1794 99) 100)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6930,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4544 u56 56) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u54 Z1092 54),Z5392,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u71 Z2013 71),Z5972,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3123 u92 92) u108 108),Z7364,(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨Z493,(R Z4822 u117 117),Z493,Z493⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5493 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2254,(R (R Z6312 u28 28) u92 92),Z2254,Z2254⟩,⟨Z3446,(R (R Z7649 u28 28) u92 92),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4965 u78 78) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1582,(R (R Z5614 u56 56) u120 120),Z1582,Z1582⟩,⟨Z2489,Z6572,Z2489,Z2489⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4240 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,(R Z5294 u117 117),Z943,Z943⟩,⟨(R u100 Z1860 100),(R Z5803 u117 117),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u57 Z2940 57),Z7026,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4660 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),Z5418,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2061 100),Z6040,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7438,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z544 u67 67),Z4859,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1385,Z5514,Z1385,Z1385⟩,⟨Z2336,Z6380,Z2336,Z2336⟩,⟨Z3498,(R Z7708 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z770,(R Z5002 u78 78),Z770,Z770⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5638,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6688,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3733⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4332,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1008 84),(R Z5326 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1920 u117 117),(R (R Z5825 u56 56) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2961 121),(R (R Z7248 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4745 u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),Z5437,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2125 121),Z6184,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3337,(R (R Z7491 u28 28) u92 92),Z3337,Z3337⟩⟩,⟨⟨Z599,(R Z4882 u127 127),Z599,Z599⟩,⟨Z1487,(R Z5550 u127 127),Z1487,Z1487⟩,⟨Z2405,(R (R Z6456 u28 28) u92 92),Z2405,Z2405⟩,⟨Z3564,(R (R Z7754 u28 28) u92 92),Z3564,Z3564⟩⟩,⟨⟨Z802,(R (R (R Z5033 u56 56) u78 78) u120 120),Z802,Z802⟩,⟨(R u1 Z1677 1),(R Z5731 u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2620,(R Z6775 u108 108),Z2620,Z2620⟩,Z3795⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4412 u56 56) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1051,Z5366,Z1051,Z1051⟩,⟨Z1965,(R Z5852 u127 127),Z1965,Z1965⟩,⟨(R u121 Z3046 121),(R Z7303 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4792,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1232 u120 120),(R Z5472 u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2196,(R (R Z6256 u28 28) u92 92),Z2196,Z2196⟩,⟨Z3384,(R (R Z7591 u28 28) u92 92),Z3384,Z3384⟩⟩,⟨⟨Z651,(R Z4937 u78 78),Z651,Z651⟩,⟨Z1555,(R (R Z5578 u56 56) u120 120),Z1555,Z1555⟩,⟨(R Z2448 u127 127),Z6532,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3611,Z7785,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5056 u78 78) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1739 100),(R (R Z5750 u56 56) u120 120),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u84 Z2696 84),(R (R (R Z6844 u28 28) u92 92) u108 108),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4060 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z903 84),Z5272,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u99 Z1802 99),(R (R Z5786 u56 56) u120 120),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2838,Z6986,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z315 7),Z4564,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1108,Z5397,Z1108,Z1108⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5988,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u126 Z3198 126),Z7371,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z518,Z4829,Z518,Z518⟩,⟨(R u74 Z1322 74),(R Z5498 u127 127),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R Z2264 u36 36),Z6332,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3454,Z7658,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z740 71),(R Z4971 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1591,(R Z5621 u117 117),Z1591,Z1591⟩,⟨(R Z2501 u108 108),Z6592,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4260,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z948 84),Z5301,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1873,(R (R Z5808 u56 56) u120 120),Z1873,Z1873⟩,⟨(R u121 Z2949 121),(R Z7184 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4683 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),Z5423,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2074 100),Z6056,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 Z3306 126),(R (R (R Z7449 u28 28) u92 92) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z553,(R Z4867 u127 127),Z553,Z553⟩,⟨(R Z1391 u92 92),Z5519,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2346,Z6404,Z2346,Z2346⟩,⟨Z3505,(R Z7727 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z774,(R Z5010 u78 78),Z774,Z774⟩,⟨Z1641,(R Z5643 u117 117),Z1641,Z1641⟩,⟨Z2564,(R Z6700 u108 108),Z2564,Z2564⟩,Z3741⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4356 u117 117),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5332,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1925,(R (R (R Z5832 u56 56) u117 117) u120 120),Z1925,Z1925⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7254 u28 28) u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4771,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1203 u20 20),(R Z5442 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2136,(R (R Z6196 u28 28) u92 92),Z2136,Z2136⟩,⟨Z3352,(R (R Z7528 u28 28) u92 92),Z3352,Z3352⟩⟩,⟨⟨Z615,(R Z4888 u127 127),Z615,Z615⟩,⟨Z1497,Z5559,Z1497,Z1497⟩,⟨Z2415,(R Z6480 u108 108),Z2415,Z2415⟩,⟨Z3572,(R (R Z7758 u28 28) u92 92),Z3572,Z3572⟩⟩,⟨⟨(R Z806 u78 78),(R Z5040 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u65 Z1694 65),Z5736,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u99 Z2645 99),Z6800,(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3830⟩⟩,⟨⟨⟨Z267,(R Z4420 u127 127),Z267,Z267⟩,⟨(R Z1072 u117 117),Z5371,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1975 u118 118),(R (R Z5860 u56 56) u120 120),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3059 121),(R (R Z7333 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u74 Z470 74),(R Z4798 u127 127),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R u57 Z1244 57),(R (R Z5478 u56 56) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2215 u35 35),Z6272,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3390,(R (R Z7595 u28 28) u92 92),Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R Z4942 u78 78),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1560,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1560,Z1560⟩,⟨(R Z2452 u127 127),(R (R Z6540 u28 28) u92 92),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3616,(R Z7792 u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5205 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1744,Z5755,Z1744,Z1744⟩,⟨(R u84 Z2707 84),(R Z6852 u108 108),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31926 ok31926)
