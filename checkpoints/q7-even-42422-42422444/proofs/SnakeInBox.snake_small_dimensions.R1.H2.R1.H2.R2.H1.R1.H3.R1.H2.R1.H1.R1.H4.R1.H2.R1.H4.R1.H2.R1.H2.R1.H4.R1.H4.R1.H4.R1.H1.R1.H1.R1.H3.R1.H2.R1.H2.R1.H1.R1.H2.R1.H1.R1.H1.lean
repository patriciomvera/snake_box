import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s35986 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260721) (lf 747680004065984534) (lf 57349)) (node (lf 35736342700049) (lf 1035945571099918422) (lf 35736342700049) (lf 35736342700049)) (node (lf 140200686117023) (lf 12080185396) (lf 140200686117023) (lf 140200686117023)) (node (lf 1585320401457250336) (lf 1103509463866605616) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 106507) (lf 3211615) (lf 101166210138144) (lf 106507)) (node (lf 11879637157) (lf 1035926877187244056) (lf 11879637157) (lf 11879637157)) (node (lf 44535120437257) (lf 139650191573046) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712016101) (lf 693629114103578632) (lf 16712016101) (lf 16712016101))) (node (node (lf 14026940553) (lf 116553869885451) (lf 101166210383910) (lf 14026940553)) (node (lf 11879702699) (lf 17046683672) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573325) (lf 126457528238156) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130791) (lf 8781695088973470040072) (lf 16712130791) (lf 16712130791))) (node (node (lf 1261025489527685140) (lf 1144013270459334708) (lf 936853181466984510) (lf 1261025489527685140)) (node (lf 105015777091735) (lf 1026906484061798428) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224275530) (lf 1103463281693196296) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178761) (lf 7674755338759085572108) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335429) (lf 3277119) (lf 747680006213517334) (lf 1335429)) (node (lf 12013838499) (lf 15033524320) (lf 12013838499) (lf 12013838499)) (node (lf 106115691389105) (lf 9371909858729212428340) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789635) (lf 134704133701702) (lf 15369789635) (lf 15369789635))) (node (node (lf 95118293049477) (lf 3506539) (lf 122058139484192) (lf 95118293049477)) (node (lf 12416589961) (lf 1035933474257109016) (lf 12416589961) (lf 12416589961)) (node (lf 927853687049044106) (lf 125357211287616) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69826438324303) (lf 6272631650169745866760) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14161207443) (lf 774704900767711243) (lf 828759099868315690) (lf 14161207443)) (node (lf 1369129474381430800) (lf 8412526031313100505116) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14430150867) (lf 14227947604) (lf 14430150867) (lf 14430150867)) (node (lf 17249018089) (lf 8781316788803793485836) (lf 17249018089) (lf 17249018089))) (node (node (lf 8043492070650799079562) (lf 12214951990) (lf 8560289163674697580624) (lf 8043492070650799079562)) (node (lf 136902151184567) (lf 819749695013699628) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853197) (lf 1103472078054785036) (lf 14832853197) (lf 14832853197)) (node (lf 3293455) (lf 8559982885914686996500) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483101701) (lf 3227975) (lf 82468070260758) (lf 2483101701)) (node (lf 12148056227) (lf 16644104312) (lf 12148056227) (lf 12148056227)) (node (lf 5570617411) (lf 139650057355316) (lf 5570617411) (lf 5570617411)) (node (lf 61029942616103) (lf 828739306377019400) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 647215) (lf 3506553) (lf 1044946171204288544) (lf 647215)) (node (lf 11745452195) (lf 963886874261880856) (lf 11745452195) (lf 11745452195)) (node (lf 121509793849485) (lf 1008923970718318664) (lf 121509793849485) (lf 121509793849485)) (node (lf 974899) (lf 828759097586614280) (lf 974899) (lf 974899))) (node (node (lf 117110136283283) (lf 10469212171) (lf 909823886718713904) (lf 117110136283283)) (node (lf 12148170899) (lf 8486367050803601473564) (lf 12148170899) (lf 12148170899)) (node (lf 186922681532436) (lf 1026940568922259546) (lf 186922681532436) (lf 186922681532436)) (node (lf 141304358953199) (lf 8559982881516640485388) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 103914386137229) (lf 112159246352456) (lf 103914386137229) (lf 103914386137229)) (node (lf 104466222563498) (lf 8412634126500250615852) (lf 104466222563498) (lf 104466222563498)) (node (lf 69825498701855) (lf 1103509461987557396) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244315) (lf 747678906701889556) (lf 3244315) (lf 3244315)))) (node (node (node (lf 73735) (lf 3375445) (lf 936833390257373210) (lf 73735)) (node (lf 30239724199971) (lf 10469212184) (lf 30239724199971) (lf 30239724199971)) (node (lf 56629748359235) (lf 8486466144289054965814) (lf 56629748359235) (lf 56629748359235)) (node (lf 1108016365787996386) (lf 8781316786604770230280) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 7600842271574581133446) (lf 117656804573195) (lf 1044936279626416164) (lf 7600842271574581133446)) (node (lf 846773498580123812) (lf 1144034160575987736) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7449731143) (lf 136347495776328) (lf 7449731143) (lf 7449731143)) (node (lf 2040053) (lf 74771488866312) (lf 2040053) (lf 2040053))) (node (node (lf 47832447000599) (lf 864790088797028363) (lf 111063023042630) (lf 47832447000599)) (node (lf 103915996881045) (lf 9150539909450900865052) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134423) (lf 9371981942711529554020) (lf 14430134423) (lf 14430134423)) (node (lf 17248821441) (lf 828759097855049740) (lf 17248821441) (lf 17248821441))) (node (node (lf 4228112407) (lf 963886874261880843) (lf 4228112407) (lf 4228112407)) (node (lf 35738356211759) (lf 11543593004) (lf 35738356211759) (lf 35738356211759)) (node (lf 140202699612375) (lf 134701180829732) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227941) (lf 81368558632980) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548869) (lf 3391797) (lf 82467935748118) (lf 548869)) (node (lf 87045020344130017658339344) (lf 1117010364392734806) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 17114325167) (lf 112162266251316) (lf 17114325167) (lf 17114325167)) (node (lf 123710025212113) (lf 134704134553680) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1155211) (lf 3375457) (lf 1044926379994693664) (lf 1155211)) (node (lf 12416589991) (lf 1144013269854748696) (lf 12416589991) (lf 12416589991)) (node (lf 12101532526851584983048) (lf 116561118134336) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 61030076604459) (lf 738665108095631368) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1543675923) (lf 119852807421963) (lf 999900283486847014) (lf 1543675923)) (node (lf 11745452199) (lf 7822194192156302082076) (lf 11745452199) (lf 11745452199)) (node (lf 114912791199888) (lf 139651667968076) (lf 114912791199888) (lf 114912791199888)) (node (lf 17114783959) (lf 6051198665889813790732) (lf 17114783959) (lf 17114783959))) (node (node (lf 10404098780955983101962) (lf 100060390408203) (lf 8781587032269226901566) (lf 10404098780955983101962)) (node (lf 105015642742935) (lf 126454307012636) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765570287405265141786) (lf 1103473177297993736) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293449) (lf 675621310113693716) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335431) (lf 3375425) (lf 792716002353086486) (lf 1335431)) (node (lf 15235080355) (lf 1035953267949748324) (lf 15235080355) (lf 15235080355)) (node (lf 141300197695665) (lf 123157382692916) (lf 141300197695665) (lf 141300197695665)) (node (lf 1035953273856082082) (lf 1103509465611436106) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 6346382602072256233604) (lf 3342703) (lf 936853181466918944) (lf 6346382602072256233604)) (node (lf 828759099600830600) (lf 112155286896664) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1679437) (lf 9371981922920320254016) (lf 1679437) (lf 1679437)) (node (lf 13503516619794991923246) (lf 738665110377365512) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1220629) (lf 85770967253020) (lf 909820588183830570) (lf 1220629)) (node (lf 12953460909) (lf 9150395794262824747036) (lf 12953460909) (lf 12953460909)) (node (lf 14698602707) (lf 9372062998708729348180) (lf 14698602707) (lf 14698602707)) (node (lf 2105589) (lf 828744804203675660) (lf 2105589) (lf 2105589))) (node (node (lf 15944730714125) (lf 954868683179196480) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622837) (lf 819749697295401004) (lf 16711622837) (lf 16711622837)) (node (lf 15101304989) (lf 134702523580428) (lf 15101304989) (lf 15101304989)) (node (lf 3162391) (lf 81368424120340) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630618117) (lf 3424585) (lf 1071939182068793366) (lf 4630618117)) (node (lf 12148121765) (lf 17046683659) (lf 12148121765) (lf 12148121765)) (node (lf 15235375299) (lf 105565330604086) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 666607513789169672) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1302673) (lf 3416479) (lf 1071984262045827104) (lf 1302673)) (node (lf 26941055131661) (lf 14227767320) (lf 26941055131661) (lf 26941055131661)) (node (lf 990906280989769868) (lf 1008926169741606984) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1666396739890462770) (lf 855785093397463048) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117110136283269) (lf 810742494416699403) (lf 8560226095687728234544) (lf 117110136283269)) (node (lf 1466531) (lf 954848888547246108) (lf 1466531) (lf 1466531)) (node (lf 1098999269653364884) (lf 136354072559706) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310257855) (lf 76970511826956) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 990895282651873428) (lf 119852807815179) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 104465551409306) (lf 8412670155297269645356) (lf 104465551409306) (lf 104465551409306)) (node (lf 105784551419033653416149022) (lf 1103503964563554326) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3375389) (lf 828759098391920660) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122439) (lf 3490133) (lf 101165405093914) (lf 1122439)) (node (lf 10847144907794593103878) (lf 864785690750451736) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98530627489893313900199942) (lf 8412697182392592056374) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365787996326) (lf 6124994647185017716744) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 3288473613) (lf 85770966892568) (lf 999889283538518052) (lf 3288473613)) (node (lf 846773498580074636) (lf 15033171992) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040730831) (lf 954875278302806092) (lf 16040730831) (lf 16040730831)) (node (lf 2023543) (lf 1071931485487398920) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546408279781031942) (lf 954862086109429812) (lf 130854232637510) (lf 84023517546408279781031942)) (node (lf 9002857885867424645268) (lf 963856089278496796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122609976631447) (lf 136354743648356) (lf 122609976631447) (lf 122609976631447)) (node (lf 3195139) (lf 101164465569804) (lf 3195139) (lf 3195139))) (node (node (lf 12819095707) (lf 1035944471588290644) (lf 12819095707) (lf 12819095707)) (node (lf 69823216672815) (lf 7084369478396991160372) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202699579599) (lf 134701315031078) (lf 140202699579599) (lf 140202699579599)) (node (lf 3227943) (lf 936830091722801172) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548875) (lf 3522869) (lf 1044917583901622294) (lf 548875)) (node (lf 1335331) (lf 14630838362) (lf 1335331) (lf 1335331)) (node (lf 9371810785588483047582) (lf 8486457135990288580660) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101305041) (lf 134702925643838) (lf 15101305041) (lf 15101305041))) (node (node (lf 1155085) (lf 3514795) (lf 96761721258016) (lf 1155085)) (node (lf 15637880999) (lf 1035927976698888216) (lf 15637880999) (lf 15637880999)) (node (lf 58829174300739) (lf 117660629778496) (lf 58829174300739) (lf 58829174300739)) (node (lf 876589) (lf 855758700152094728) (lf 876589) (lf 876589))) (node (node (lf 3422740499) (lf 125353654517784) (lf 936839987327434790) (lf 3422740499)) (node (lf 16040452263) (lf 774704904928591900) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 8412724220483030745172) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 828743704692031500) (lf 16577650871) (lf 16577650871))) (node (node (lf 10671595675) (lf 963870381587218443) (lf 999913472794427460) (lf 10671595675)) (node (lf 9076653869361651925158) (lf 139648446742556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 134699301765128) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244301) (lf 675621312663830548) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3522881) (lf 101165136658454) (lf 1597579)) (node (lf 1351717) (lf 15301959780) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151792) (lf 125356405981236) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6778560549) (lf 1103512766159634536) (lf 6778560549) (lf 6778560549))) (node (node (lf 253969) (lf 3473779) (lf 122052099473440) (lf 253969)) (node (lf 1044936280432230536) (lf 126450682888216) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 5167996941) (lf 139650862661696) (lf 5167996941) (lf 5167996941)) (node (lf 140203773452463) (lf 828753600028393480) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 29139004497941) (lf 954848888546885643) (lf 101166881488944) (lf 29139004497941)) (node (lf 864788446912544912) (lf 8264961085922410414108) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569875) (lf 125358687682646) (lf 14698569875) (lf 14698569875)) (node (lf 2007229) (lf 7674521151578461880332) (lf 2007229) (lf 2007229))) (node (node (lf 1279039888305635348) (lf 981890277923356683) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819341467) (lf 8412580083304722071596) (lf 12819341467) (lf 12819341467)) (node (lf 1826911) (lf 1103509461450686476) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 999880487445200916) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9463472261) (lf 3260747) (lf 1071939182068809750) (lf 9463472261)) (node (lf 15369412773) (lf 864776894657298456) (lf 15369412773) (lf 15369412773)) (node (lf 55530505183301) (lf 8412634131997808754742) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214755541699262988326) (lf 828743704423596040) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1433739) (lf 3441023) (lf 765702101304426532) (lf 1433739)) (node (lf 3288702989) (lf 1008923970718318616) (lf 3288702989) (lf 3288702989)) (node (lf 5436465227) (lf 1144037459110920264) (lf 5436465227) (lf 5436465227)) (node (lf 2007219) (lf 936849886690279432) (lf 2007219) (lf 2007219))) (node (node (lf 954862087049461892) (lf 963864887317676076) (lf 1044939579503476798) (lf 954862087049461892)) (node (lf 169328347856916) (lf 8486421093999130017820) (lf 169328347856916) (lf 169328347856916)) (node (lf 47834326425623) (lf 125359358771296) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153061708849987774) (lf 828752500785184780) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1302559) (lf 1105992) (lf 1302559) (lf 1302559)) (node (lf 1548445) (lf 119858310889516) (lf 1548445) (lf 1548445)) (node (lf 123710025195735) (lf 16442228768) (lf 123710025195735) (lf 123710025195735)) (node (lf 3490077) (lf 101165002424340) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40133852209157) (lf 3424599) (lf 936833390257684506) (lf 40133852209157)) (node (lf 11745419427) (lf 1008900880973791256) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821735768159698950) (lf 1026920777712959542) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273498697) (lf 675614715594063880) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5435957257) (lf 98965106622488) (lf 999889283538534436) (lf 5435957257)) (node (lf 4228259887) (lf 1117018059967332376) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 9371909871923351961676) (lf 1712209) (lf 1712209)) (node (lf 8121147447) (lf 1044909887320539144) (lf 8121147447) (lf 8121147447))) (node (node (lf 963857191810515078) (lf 981883680853491723) (lf 1044949475108126800) (lf 963857191810515078)) (node (lf 65424633159703) (lf 981870487788011548) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711950551) (lf 1144040757645885542) (lf 16711950551) (lf 16711950551)) (node (lf 3293443) (lf 1071957875780075532) (lf 3293443) (lf 3293443))) (node (node (lf 14966841503) (lf 1144030862645379156) (lf 14966841503) (lf 14966841503)) (node (lf 96114251527134608588390430) (lf 8412535051706494795828) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9371954918371161194654) (lf 1103478677137915946) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3162411) (lf 8560226080294565445652) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473719) (lf 828752501456273430) (lf 77978150488493595035746308)) (node (lf 3422871587) (lf 1144034160575987723) (lf 3422871587) (lf 3422871587)) (node (lf 175926223028256) (lf 9371900851529957670964) (lf 175926223028256) (lf 175926223028256)) (node (lf 6913040483) (lf 134704133701700) (lf 6913040483) (lf 6913040483))) (node (node (lf 112709673787525) (lf 3309929) (lf 12348588064) (lf 112709673787525)) (node (lf 15637815461) (lf 918839882200645656) (lf 15637815461) (lf 15637815461)) (node (lf 120410416455883) (lf 1008911876761583680) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 936823494652723208) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 196619) (lf 1044926379994955814) (lf 12013707411)) (node (lf 35737416622125) (lf 810733699665920028) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704933395) (lf 125358553464916) (lf 5704933395) (lf 5704933395)) (node (lf 25233924214) (lf 7453151215494289850380) (lf 25233924214) (lf 25233924214))) (node (node (lf 14698127515) (lf 1008906378532012043) (lf 1044949469739221062) (lf 14698127515)) (node (lf 9076653868811560468630) (lf 7822230229749414133804) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 990912328639266970) (lf 1103503963624030216) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162383) (lf 828747003763834900) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 1071957876451164182) (lf 7158066364012550996100)) (node (lf 55528894275589) (lf 1117019160485757030) (lf 55528894275589) (lf 55528894275589)) (node (lf 4765294659) (lf 9150620987438333214772) (lf 4765294659) (lf 4765294659)) (node (lf 134155788370084) (lf 630578716770140168) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 647179) (lf 3408249) (lf 114354578571296) (lf 647179)) (node (lf 90068884478223274941366282) (lf 981896874993221656) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5167947789) (lf 1117004865827602504) (lf 5167947789) (lf 5167947789)) (node (lf 139654017433774) (lf 6494019600652427411464) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 46732801187861) (lf 1008892084880637963) (lf 7674701315354766327856) (lf 46732801187861)) (node (lf 3557187603) (lf 100066027552796) (lf 3557187603) (lf 3557187603)) (node (lf 186922681647172) (lf 136353804124246) (lf 186922681647172) (lf 186922681647172)) (node (lf 69826438225983) (lf 693631312992616460) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 86322065875085) (lf 12886007872) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819259563) (lf 963864884029227052) (lf 12819259563) (lf 12819259563)) (node (lf 53332690001999) (lf 134702523645972) (lf 53332690001999) (lf 53332690001999)) (node (lf 3490073) (lf 6493992585651732906004) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074117765) (lf 3211601) (lf 8560289131788860375062) (lf 11074117765)) (node (lf 125905692565637) (lf 1008892084880637976) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681079912863791333380) (lf 116560447045686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777063) (lf 7453151213295266594824) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1695879) (lf 85770966892555) (lf 101166076166180) (lf 1695879)) (node (lf 95119232770189) (lf 1008926169741606936) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 1117018059967332424) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 855758700554993672) (lf 1859795) (lf 1859795))) (node (node (lf 30238247673875) (lf 1026915279751708683) (lf 114361557975108) (lf 30238247673875)) (node (lf 99517816152213) (lf 8412670146501176623132) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104422856248672278) (lf 1117015860944126048) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249067233) (lf 828755799320117260) (lf 17249067233) (lf 17249067233))) (node (node (lf 6375612447) (lf 981896874993221643) (lf 6375612447) (lf 6375612447)) (node (lf 12685058221) (lf 1026915280154820652) (lf 12685058221) (lf 12685058221)) (node (lf 140202833862871) (lf 1103475378200330276) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244321) (lf 1044936278552674324) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9740205138888510980100) (lf 3391835) (lf 101166075904032) (lf 9740205138888510980100)) (node (lf 15503581351) (lf 98960878764056) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874311) (lf 126456051843126) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282196222757368004680) (lf 8559964864919107715080) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 9731940489) (lf 9060286488) (lf 765703200816054310) (lf 9731940489)) (node (lf 7449468971) (lf 1144040757645852696) (lf 7449468971) (lf 7449468971)) (node (lf 101553310987325458780586000) (lf 123158993305676) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986798679) (lf 8191291192222633558024) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143619768341) (lf 12080701492) (lf 1071984267011932264) (lf 18143619768341)) (node (lf 11437512780695877238806) (lf 1008892085552283676) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16644833494) (lf 16643981418) (lf 16644833494) (lf 16644833494)) (node (lf 3449251) (lf 76970512121868) (lf 3449251) (lf 3449251))) (node (node (lf 35736342732825) (lf 1008923973335646294) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575583) (lf 105565196386356) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 134702523875376) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 693636810550755350) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 90117) (lf 3309873) (lf 792716001010778134) (lf 90117)) (node (lf 53328528744465) (lf 14362402902) (lf 53328528744465) (lf 53328528744465)) (node (lf 12819292335) (lf 1144013269854912564) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457250336) (lf 134702926594110) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 221195) (lf 3277151) (lf 91264028819488) (lf 221195)) (node (lf 12416508069) (lf 98963160465432) (lf 12416508069) (lf 12416508069)) (node (lf 57729259970569) (lf 12885491776) (lf 57729259970569) (lf 57729259970569)) (node (lf 136355080093924) (lf 7453178234893030866952) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 14027202705) (lf 117656804573208) (lf 101166210400294) (lf 14027202705)) (node (lf 11879702695) (lf 6641602571436743295004) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556881) (lf 13691076684) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130775) (lf 5534689831825006821388) (lf 16712130775) (lf 16712130775))) (node (node (lf 1261025489527685128) (lf 1144013269854748683) (lf 1044939574134489150) (lf 1261025489527685128)) (node (lf 101717107859607) (lf 125354795368476) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224275482) (lf 1103464381204840456) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211529) (lf 8191264172823892541452) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597573) (lf 3309887) (lf 7674593214670058078230) (lf 1597573)) (node (lf 15235063971) (lf 1117015861950873696) (lf 15235063971) (lf 15235063971)) (node (lf 141300197744825) (lf 8265123228703135580212) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369789603) (lf 134705073340486) (lf 15369789603) (lf 15369789603))) (node (node (lf 112710479093893) (lf 3162479) (lf 127555697704992) (lf 112710479093893)) (node (lf 15637881009) (lf 105560230330392) (lf 15637881009) (lf 15637881009)) (node (lf 981897982156300426) (lf 9150611986836148224064) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826438324271) (lf 6493992579054663139336) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12013756563) (lf 810733698323546123) (lf 792726997603581994) (lf 12013756563)) (node (lf 11879702701) (lf 8486313007608072929308) (lf 11879702701) (lf 11879702701)) (node (lf 14698586323) (lf 1144030862041235540) (lf 14698586323) (lf 14698586323)) (node (lf 17249018041) (lf 6051207673089068548108) (lf 17249018041) (lf 17249018041))) (node (node (lf 1286173) (lf 1116992772206690358) (lf 8781650092559614853200) (lf 1286173)) (node (lf 16711622839) (lf 7527091331768779194412) (lf 16711622839) (lf 16711622839)) (node (lf 14832853149) (lf 1103473177566429196) (lf 14832853149) (lf 14832853149)) (node (lf 3326223) (lf 792714901499150356) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630585349) (lf 3260743) (lf 936831191234412566) (lf 4630585349)) (node (lf 15369281699) (lf 16643981323) (lf 15369281699) (lf 15369281699)) (node (lf 6644359235) (lf 8043645207327418089526) (lf 6644359235) (lf 6644359235)) (node (lf 57731273252903) (lf 630578719320277000) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81605370723245044590002182) (lf 3539321) (lf 999913472794427424) (lf 81605370723245044590002182)) (node (lf 783720904639398026) (lf 1026937269984591896) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510062301325) (lf 1035945568885194824) (lf 121510062301325) (lf 121510062301325)) (node (lf 811091) (lf 792708305771692040) (lf 811091) (lf 811091))) (node (node (lf 99516339626117) (lf 1116978478555529244) (lf 936845484885590064) (lf 99516339626117)) (node (lf 1499315) (lf 864776897476165660) (lf 1499315) (lf 1499315)) (node (lf 14832804051) (lf 125358956118106) (lf 14832804051) (lf 14832804051)) (node (lf 141304358953183) (lf 747674506507845644) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 121506572181645) (lf 116557292929096) (lf 121506572181645) (lf 121506572181645)) (node (lf 104466222563482) (lf 918828889097732140) (lf 104466222563482) (lf 104466222563482)) (node (lf 69825364451415) (lf 134702523662358) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277083) (lf 8560036929110215540756) (lf 3277083) (lf 3277083)))) (node (node (node (lf 188423) (lf 3391829) (lf 1044919782924877850) (lf 188423)) (node (lf 56628540137507) (lf 1116978477548142616) (lf 56628540137507) (lf 56628540137507)) (node (lf 47834058006599) (lf 963870382929657910) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870068535266394278) (lf 5682272789415183171592) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1187857) (lf 123154362793995) (lf 7674701308757696561188) (lf 1187857)) (node (lf 792728653582860428) (lf 1026943867054456856) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449862223) (lf 16643981384) (lf 7449862223) (lf 7449862223)) (node (lf 2007269) (lf 936823494653018120) (lf 2007269) (lf 2007269))) (node (node (lf 84022336846697872777953286) (lf 98965106786356) (lf 114361557975110) (lf 84022336846697872777953286)) (node (lf 9002857885867424759972) (lf 9371900838335818137628) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16577716439) (lf 15301689444) (lf 16577716439) (lf 16577716439)) (node (lf 1157564758855778496) (lf 792710504929165324) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 6375596055) (lf 981901273039798283) (lf 6375596055) (lf 6375596055)) (node (lf 35738356211743) (lf 1116987273641803820) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610245099679) (lf 1103503965503078436) (lf 122610245099679) (lf 122610245099679)) (node (lf 3309861) (lf 936830091722784788) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286727) (lf 3424565) (lf 82468069965846) (lf 286727)) (node (lf 87046200935750735069642768) (lf 1144031962157006934) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 17114325151) (lf 9371864822732938641460) (lf 17114325151) (lf 17114325151)) (node (lf 15101321425) (lf 134705074077790) (lf 15101321425) (lf 15101321425))) (node (node (lf 1269899) (lf 3408225) (lf 855777391849848864) (lf 1269899)) (node (lf 11879637129) (lf 954863182198259736) (lf 11879637129) (lf 11879637129)) (node (lf 12101532530700077023240) (lf 9150539929242110165056) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 13355938164155175485482) (lf 747672307484590088) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1812111379) (lf 123154362794008) (lf 1044936279760633894) (lf 1812111379)) (node (lf 12819226795) (lf 8264916049926136627228) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322190992) (lf 8043744303011894837332) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17114783927) (lf 6124985642184786214924) (lf 17114783927) (lf 17114783927))) (node (node (lf 85232590831888008332066826) (lf 954863185621057590) (lf 114354578571332) (lf 85232590831888008332066826)) (node (lf 135802505322647) (lf 10469851164) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610379350171) (lf 1103478674856214536) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326217) (lf 6493929535256949604372) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597575) (lf 3408193) (lf 7674638250666331865110) (lf 1597575)) (node (lf 12013887651) (lf 15301640199) (lf 12013887651) (lf 12013887651)) (node (lf 869299194305118384) (lf 9371954894725486215220) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876069) (lf 1103509466014089296) (lf 1876069) (lf 1876069))) (node (node (lf 7526974222789667537028) (lf 3482023) (lf 1044939574134423584) (lf 7526974222789667537028)) (node (lf 1044936280432230564) (lf 116553870278680) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 44535388921925) (lf 12885770304) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503584176538449985582) (lf 7674584199774221926408) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 29138736029715) (lf 85766739034123) (lf 936842186350706730) (lf 29138736029715)) (node (lf 11879686289) (lf 9371756723147742019612) (lf 11879686289) (lf 11879686289)) (node (lf 14430134467) (lf 119861129461846) (lf 14430134467) (lf 14430134467)) (node (lf 2105565) (lf 675616914483101708) (lf 2105565) (lf 2105565))) (node (node (lf 18143888187405) (lf 954868679756480523) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711688377) (lf 100067101294636) (lf 16711688377) (lf 16711688377)) (node (lf 14832804045) (lf 134699570200588) (lf 14832804045) (lf 14832804045)) (node (lf 3211543) (lf 81368558338068) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483200005) (lf 3457353) (lf 936831191234428950) (lf 2483200005)) (node (lf 11611185285) (lf 774704900767711256) (lf 11611185285) (lf 11611185285)) (node (lf 124258908455107) (lf 100062672257078) (lf 124258908455107) (lf 124258908455107)) (node (lf 65427854647335) (lf 6051198663690790535176) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1433745) (lf 3359103) (lf 828753601907441700) (lf 1433745)) (node (lf 24741897609229) (lf 1117009263874179096) (lf 24741897609229) (lf 24741897609229)) (node (lf 120960038027404) (lf 14630469704) (lf 120960038027404) (lf 120960038027404)) (node (lf 2023669) (lf 101164197117960) (lf 2023669) (lf 2023669))) (node (node (lf 810733704834072708) (lf 819749693805658123) (lf 8781695110963702595632) (lf 810733704834072708)) (node (lf 1466515) (lf 85769021095964) (lf 1466515) (lf 1466515)) (node (lf 1761367) (lf 139652607492186) (lf 1761367) (lf 1761367)) (node (lf 140203773386943) (lf 909804095509102604) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 990895282651873420) (lf 123154362794056) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1581245) (lf 954857686116761644) (lf 1581245) (lf 1581245)) (node (lf 105785658228184424664121374) (lf 134702523695130) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3391773) (lf 792714902975676436) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1237127) (lf 3539285) (lf 909828290133966874) (lf 1237127)) (node (lf 10847144912192639614982) (lf 94562832187416) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217785703672605851654) (lf 119858981978166) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720846502) (lf 6493929528659879837704) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 5435957261) (lf 85763786211339) (lf 1044925280483311652) (lf 5435957261)) (node (lf 1433647) (lf 1144037459110920216) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 116561923440716) (lf 14966972619) (lf 14966972619)) (node (lf 8523817079) (lf 909801896486158344) (lf 8523817079) (lf 8523817079))) (node (node (lf 118209782145171) (lf 954862082686615563) (lf 936859785516154954) (lf 118209782145171)) (node (lf 1499191) (lf 117658213859356) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951382) (lf 139653278580836) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227907) (lf 909828289194442764) (lf 3227907) (lf 3227907))) (node (node (lf 14966579355) (lf 14227767303) (lf 14966579355) (lf 14966579355)) (node (lf 69823216672799) (lf 7527091336166825705524) (lf 69823216672799) (lf 69823216672799)) (node (lf 140202699579551) (lf 134701315047462) (lf 140202699579551) (lf 140202699579551)) (node (lf 3260711) (lf 1044916484390305812) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 286739) (lf 3359031) (lf 1071939182068498454) (lf 286739)) (node (lf 2617548835) (lf 14630469643) (lf 2617548835) (lf 2617548835)) (node (lf 1581121) (lf 954862084163272756) (lf 1581121) (lf 1581121)) (node (lf 17248821457) (lf 134702925660222) (lf 17248821457) (lf 17248821457))) (node (node (lf 80999653353768227677749252) (lf 3539297) (lf 936845484885409824) (lf 80999653353768227677749252)) (node (lf 15637733513) (lf 100062672109592) (lf 15637733513) (lf 15637733513)) (node (lf 99739700883462732043010058) (lf 119859653066816) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 827469) (lf 74771354353672) (lf 827469) (lf 827469))) (node (node (lf 5570224147) (lf 126452897726488) (lf 999890383050145830) (lf 5570224147)) (node (lf 16040583343) (lf 94568469331996) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 123159530176596) (lf 5839167571) (lf 5839167571)) (node (lf 2039929) (lf 7010429357724455305228) (lf 2039929) (lf 2039929))) (node (node (lf 120407194837147) (lf 981884783385329718) (lf 1044949469739221060) (lf 120407194837147)) (node (lf 9076653869361651925142) (lf 7084360466799689891884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999920078253867210) (lf 134699301781512) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260685) (lf 7674521155976508391444) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335443) (lf 3547567) (lf 936849887629803542) (lf 1335443)) (node (lf 29140078338083) (lf 1144039659006836836) (lf 29140078338083) (lf 29140078338083)) (node (lf 1153027620231119024) (lf 9150611980239078457396) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 128108474425509) (lf 5460866824533992112136) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 385041) (lf 3539315) (lf 127550328700960) (lf 385041)) (node (lf 1044936280432214152) (lf 589848) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 5436448837) (lf 1026932871938015304) (lf 5436448837) (lf 5436448837)) (node (lf 139654017630414) (lf 747672309497905160) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 46731190542357) (lf 963856087935844363) (lf 936849889374634032) (lf 46731190542357)) (node (lf 1466419) (lf 8412535038512355262492) (lf 1466419) (lf 1466419)) (node (lf 8043744303020015894674) (lf 126458199326806) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1810621) (lf 8559964867118130970636) (lf 1810621) (lf 1810621))) (node (node (lf 1279039888305635340) (lf 1008911878707740736) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12685041835) (lf 864785693569187884) (lf 12685041835) (lf 12685041835)) (node (lf 53332690034775) (lf 1103472078591655956) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326231) (lf 1044916484389994516) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10000343173) (lf 3342667) (lf 8560199059796312801302) (lf 10000343173)) (node (lf 15369281669) (lf 85766739034136) (lf 15369281669) (lf 15369281669)) (node (lf 55531042054213) (lf 918834386655871030) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777123) (lf 7010429355525432049672) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1695883) (lf 3506559) (lf 8560054952304818077732) (lf 1695883)) (node (lf 3020201997) (lf 117654858416152) (lf 3020201997) (lf 3020201997)) (node (lf 5436465223) (lf 1035953265466703944) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 999900281473581064) (lf 2023651) (lf 2023651))) (node (node (lf 7822230220957683957892) (lf 963864884028997643) (lf 1071961177267748926) (lf 7822230220957683957892)) (node (lf 1387137825643986964) (lf 918820093004709916) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 65427317907527) (lf 126458870415456) (lf 65427317907527) (lf 65427317907527)) (node (lf 1153061708313116862) (lf 8560027917512914272268) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 2214846491) (lf 1138760) (lf 2214846491) (lf 2214846491)) (node (lf 12953559221) (lf 8412724198492798189612) (lf 12953559221) (lf 12953559221)) (node (lf 123710025195727) (lf 16442245152) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522845) (lf 101165002440724) (lf 3522845) (lf 3522845)))) (node (node (node (lf 40133852274697) (lf 3490135) (lf 8191291202118238208026) (lf 40133852274697)) (node (lf 12282290339) (lf 94565113888792) (lf 12282290339) (lf 12282290339)) (node (lf 44535120453701) (lf 125356540198966) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500755017) (lf 7453160220494521352200) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3288604689) (lf 100064618266648) (lf 1044925280483328036) (lf 3288604689)) (node (lf 7449485359) (lf 1144039658134208536) (lf 7449485359) (lf 7449485359)) (node (lf 53331750412361) (lf 119860458373196) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800679) (lf 1071931485487415304) (lf 8523800679) (lf 8523800679))) (node (node (lf 963870385950048390) (lf 1008905281637974068) (lf 1071971072872398928) (lf 963870385950048390)) (node (lf 11437260579116744491030) (lf 119857237147676) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16711950549) (lf 136354877866086) (lf 16711950549) (lf 16711950549)) (node (lf 3318163) (lf 855760899712466956) (lf 3318163) (lf 3318163))) (node (node (lf 999903581552459926) (lf 1144030862041055243) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11732696719070564040734) (lf 8486322028001467220020) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 9371954918371161129118) (lf 134701583482922) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3195179) (lf 8560289130689348747284) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 7674584207470803320854) (lf 1106053)) (node (lf 6644097059) (lf 1035951068658057312) (lf 6644097059) (lf 6644097059)) (node (lf 175926222913568) (lf 8043744285419708792884) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181492323) (lf 134705073340484) (lf 7181492323) (lf 7181492323))) (node (node (lf 95118293082253) (lf 3391851) (lf 12348604448) (lf 95118293082253)) (node (lf 12416491657) (lf 954868679756480536) (lf 12416491657) (lf 12416491657)) (node (lf 120410282221763) (lf 123158187999296) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438324327) (lf 999873890375434248) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14161191059) (lf 136348502523928) (lf 8191291208715307974694) (lf 14161191059)) (node (lf 35737416605713) (lf 7822230220953321111580) (lf 35737416605713) (lf 35737416605713)) (node (lf 6107619411) (lf 9371972926716181774420) (lf 6107619411) (lf 6107619411)) (node (lf 25233924200) (lf 7674512144379207122956) (lf 25233924200) (lf 25233924200))) (node (node (lf 10671579283) (lf 1035927978913873974) (lf 1044957166320730182) (lf 10671579283)) (node (lf 12416639157) (lf 8412526040109193527340) (lf 12416639157) (lf 12416639157)) (node (lf 999919527894007962) (lf 1103509461182251016) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211535) (lf 693635711039127572) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1089541) (lf 3342661) (lf 855766397270605846) (lf 1089541)) (node (lf 10773348923200854310916) (lf 868359) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5033730115) (lf 9371981916323250487348) (lf 5033730115) (lf 5033730115)) (node (lf 134155989721252) (lf 6051162634893771505672) (lf 134155989721252) (lf 134155989721252))) (node (node (lf 385031) (lf 3424633) (lf 122052099489824) (lf 385031)) (node (lf 10994736874783047434250) (lf 1026932871938015256) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12248998395249496195084) (lf 14227767368) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1144045712428351662) (lf 828755799051681800) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 83418980732527781374738436) (lf 1035913685262712860) (lf 96761721421872) (lf 83418980732527781374738436)) (node (lf 3691405347) (lf 7822284264148849655836) (lf 3691405347) (lf 3691405347)) (node (lf 186922681647124) (lf 139652339056726) (lf 186922681647124) (lf 186922681647124)) (node (lf 1720444884563640414) (lf 693631313126834188) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 103914386186389) (lf 12885426187) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819259547) (lf 94565114118188) (lf 12819259547) (lf 12819259547)) (node (lf 69825498701911) (lf 134700107071508) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522841) (lf 828752501322055700) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074183301) (lf 3244369) (lf 101165404782618) (lf 11074183301)) (node (lf 125906229436549) (lf 1026906483658555416) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115941660810297348) (lf 9371900852629469298742) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805324288167) (lf 7674512142180183867400) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1433759) (lf 100064618266635) (lf 101166076182564) (lf 1433759)) (node (lf 97318390243469) (lf 1026940568519524376) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 126450951569480) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 855758700689211400) (lf 1859763) (lf 1859763))) (node (node (lf 47830433718291) (lf 11543830572) (lf 122058139484228) (lf 47830433718291)) (node (lf 103916265447589) (lf 8486457122796149047324) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104419007622332438) (lf 136354475212896) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17249067201) (lf 765688907164893196) (lf 17249067201) (lf 17249067201))) (node (node (lf 2080595991) (lf 1026932874287022156) (lf 2080595991) (lf 2080595991)) (node (lf 12685058205) (lf 125355869110316) (lf 12685058205) (lf 12685058205)) (node (lf 140202833862863) (lf 1103478676735262756) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277089) (lf 1071957876316946452) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9740205143287027277830) (lf 3440987) (lf 90164651393056) (lf 9740205143287027277830)) (node (lf 15503646887) (lf 963869282075574296) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453641) (lf 9371981917422762115126) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835916005) (lf 8781325793804024987656) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11879456909) (lf 4832034827) (lf 828759099599880230) (lf 11879456909)) (node (lf 4228243495) (lf 868376) (lf 4228243495) (lf 4228243495)) (node (lf 12396576851988690042896) (lf 9371954907919625748556) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986798647) (lf 8560226073697495678984) (lf 7986798647) (lf 7986798647))) (node (node (lf 13745439023113) (lf 12080021515) (lf 104458302816318) (lf 13745439023113)) (node (lf 11437512784544503480342) (lf 123155772080156) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16644833492) (lf 17046683754) (lf 16644833492) (lf 16644833492)) (node (lf 3514795) (lf 909804095509413900) (lf 3514795) (lf 3514795))) (node (node (lf 53328528777241) (lf 1008923970718318603) (lf 53328528777241) (lf 53328528777241)) (node (lf 17114341567) (lf 9371810779537410097204) (lf 17114341567) (lf 17114341567)) (node (lf 53332689952801) (lf 134701986119728) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178801) (lf 693636810684973078) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 155653) (lf 3326257) (lf 101165136347158) (lf 155653)) (node (lf 53330676293657) (lf 14362001419) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819292319) (lf 8412634130898297126964) (lf 12819292319) (lf 12819292319)) (node (lf 193520556703776) (lf 16443179076) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 352267) (lf 3318163) (lf 91264163037216) (lf 352267)) (node (lf 11208532105) (lf 12080021528) (lf 11208532105) (lf 11208532105)) (node (lf 57729796874249) (lf 112163071557696) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960523) (lf 7674539163777948139528) (lf 7449960523) (lf 7449960523))) (node (node (lf 936845489248239752) (lf 117653515730955) (lf 909828290939273254) (lf 936845489248239752)) (node (lf 12819243183) (lf 7084324429206577840156) (lf 12819243183) (lf 12819243183)) (node (lf 123159329751244) (lf 1117004865827848268) (lf 123159329751244) (lf 123159329751244)) (node (lf 16712130743) (lf 5682263784414951669772) (lf 16712130743) (lf 16712130743))) (node (node (lf 1261025489527668744) (lf 864791193073483830) (lf 8191291221909447508030) (lf 1261025489527668744)) (node (lf 135802102669463) (lf 9150611967044938924060) (lf 135802102669463) (lf 135802102669463)) (node (lf 1558297154224209946) (lf 134699301470216) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227913) (lf 8781559983183671934988) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1138823) (lf 3326271) (lf 6494019608349008805910) (lf 1138823)) (node (lf 11476983971) (lf 1117015860944044043) (lf 11476983971) (lf 11476983971)) (node (lf 141300197744817) (lf 119858847760436) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504007363) (lf 134705744511046) (lf 15504007363) (lf 15504007363))) (node (node (lf 112711552835717) (lf 3244399) (lf 130854232637472) (lf 112711552835717)) (node (lf 15637815433) (lf 12885426200) (lf 15637815433) (lf 15637815433)) (node (lf 981896882577490058) (lf 1035933474525855808) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 69826438291535) (lf 828752500516749320) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14161240211) (lf 819740897712504843) (lf 8560081977201117233194) (lf 14161240211)) (node (lf 106114751783085) (lf 810733701947621404) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916739) (lf 136353669906516) (lf 14295916739) (lf 14295916739)) (node (lf 16712016057) (lf 6272568601973985820684) (lf 16712016057) (lf 16712016057))) (node (node (lf 18143888236565) (lf 1144014369970962486) (lf 8781695128555888640080) (lf 18143888236565)) (node (lf 12953526453) (lf 8043600165833586163756) (lf 12953526453) (lf 12953526453)) (node (lf 15101305045) (lf 1103475376589717516) (lf 15101305045) (lf 15101305045)) (node (lf 3195157) (lf 101165002129428) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409392645) (lf 3293511) (lf 999881586957123606) (lf 1409392645)) (node (lf 125905692565667) (lf 16644137080) (lf 125905692565667) (lf 125905692565667)) (node (lf 97322144410151951708749891) (lf 8486367065097252634678) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 61029808365607) (lf 7674476113383164837896) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1187979) (lf 3187075) (lf 1044949469739221024) (lf 1187979)) (node (lf 1417261) (lf 1035944469373550616) (lf 1417261) (lf 1417261)) (node (lf 120960239378634) (lf 14362001480) (lf 120960239378634) (lf 120960239378634)) (node (lf 811059) (lf 792708305905909768) (lf 811059) (lf 811059))) (node (node (lf 117108525670533) (lf 1116978478823964700) (lf 1044931877553094704) (lf 117108525670533)) (node (lf 12282388643) (lf 105563585773596) (lf 12282388643) (lf 12282388643)) (node (lf 14295916693) (lf 126458467762266) (lf 14295916693) (lf 14295916693)) (node (lf 141304358756543) (lf 101164465258508) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 846763051944411276) (lf 117656804573256) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 104466222497946) (lf 112161729380396) (lf 104466222497946) (lf 104466222497946)) (node (lf 69825364418639) (lf 134700241289238) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293467) (lf 6494019607249497178132) (lf 3293467) (lf 3293467)))) (node (node (node (lf 319495) (lf 3424597) (lf 828753601236353050) (lf 319495)) (node (lf 56628540203047) (lf 1144000075715018776) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630151028807) (lf 117659958689846) (lf 56630151028807) (lf 56630151028807)) (node (lf 1071984270166999206) (lf 675614713043927048) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1140957193) (lf 126452897726475) (lf 90164651655204) (lf 1140957193)) (node (lf 846773498580123788) (lf 1035951066443415576) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14027448523) (lf 17046683720) (lf 14027448523) (lf 14027448523)) (node (lf 2007253) (lf 999873890375729160) (lf 2007253) (lf 2007253))) (node (node (lf 84023517438318590189256710) (lf 98960878764043) (lf 122058139484230) (lf 84023517438318590189256710)) (node (lf 9002857885867424759956) (lf 8265105201110486532124) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967038103) (lf 1117018059967381604) (lf 14967038103) (lf 14967038103)) (node (lf 3162371) (lf 8560081960708442816524) (lf 3162371) (lf 3162371))) (node (node (lf 6375858207) (lf 1008922873824018516) (lf 6375858207) (lf 6375858207)) (node (lf 69823350956087) (lf 136350985551916) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202699612367) (lf 1103509463061299236) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162407) (lf 999880487445495828) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155659) (lf 3473717) (lf 936831191234117654) (lf 155659)) (node (lf 87046201075363972919820304) (lf 1144031961552699403) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 140200551833775) (lf 7896161325630509187124) (lf 140200551833775) (lf 140200551833775)) (node (lf 17248821471) (lf 134705745166440) (lf 17248821471) (lf 17248821471))) (node (node (lf 1400971) (lf 3440993) (lf 93463186325536) (lf 1400971)) (node (lf 15637815463) (lf 981884780365135896) (lf 15637815463) (lf 15637815463)) (node (lf 1663051) (lf 8486466149786613104704) (lf 1663051) (lf 1663051)) (node (lf 876645) (lf 792708304429383688) (lf 876645) (lf 876645))) (node (node (lf 5570207763) (lf 123151744958475) (lf 1071957877524906022) (lf 5570207763)) (node (lf 16040452267) (lf 8412490002516081475612) (lf 16040452267) (lf 16040452267)) (node (lf 123159329751184) (lf 117661971955796) (lf 123159329751184) (lf 123159329751184)) (node (lf 16577781975) (lf 6272559594774731063308) (lf 16577781975) (lf 16577781975))) (node (node (lf 10404368998033136959498) (lf 954863182198259723) (lf 122052099489860) (lf 10404368998033136959498)) (node (lf 135801968320663) (lf 1144000075715657756) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245066907) (lf 134702523547656) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 828744804740546580) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204363) (lf 3440961) (lf 855785094336987158) (lf 1204363)) (node (lf 15235113123) (lf 15301927012) (lf 15235113123) (lf 15235113123)) (node (lf 9445602264933595545776) (lf 8486529193584326639668) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7047258149) (lf 1103509466953613406) (lf 7047258149) (lf 7047258149))) (node (node (lf 7527046280383705464964) (lf 3359091) (lf 4698177568) (lf 7527046280383705464964)) (node (lf 1044931881714614408) (lf 123151745351704) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 44535388921869) (lf 1144019866924957760) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503584176538181550126) (lf 8191093033839028895752) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 29139004465171) (lf 85771235688476) (lf 8191291210914331230250) (lf 29139004465171)) (node (lf 106114751766673) (lf 7822239228152575868956) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134419) (lf 123159664394326) (lf 14430134419) (lf 14430134419)) (node (lf 2105533) (lf 675616914617319436) (lf 2105533) (lf 2105533))) (node (node (lf 10477894764999764770828) (lf 963875882433953856) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1116998273120780468) (lf 864785691287486508) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14832803997) (lf 134699570216972) (lf 14832803997) (lf 14832803997)) (node (lf 3227927) (lf 909808493555613716) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630683653) (lf 3162443) (lf 999881586957139990) (lf 4630683653)) (node (lf 15369347237) (lf 810733698323546136) (lf 15369347237) (lf 15369347237)) (node (lf 46734143692867) (lf 12214403126) (lf 46734143692867) (lf 46734143692867)) (node (lf 108203214782563847118798918) (lf 6124985639985762959368) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1695889) (lf 3383707) (lf 747687702794911780) (lf 1695889)) (node (lf 26941055082509) (lf 1144030862041055256) (lf 26941055082509) (lf 26941055082509)) (node (lf 120960239378572) (lf 1144034160575987784) (lf 120960239378572) (lf 120960239378572)) (node (lf 2007267) (lf 101164197134344) (lf 2007267) (lf 2007267))) (node (node (lf 954848892909928580) (lf 954857688062918700) (lf 104465953226814) (lf 954848892909928580)) (node (lf 1482805) (lf 10469572636) (lf 1482805) (lf 1482805)) (node (lf 52232641470535) (lf 8486529217773582450784) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153061708850118878) (lf 936825693675978764) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 8117414155484147122316) (lf 125353386082376) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548469) (lf 116559775957036) (lf 1548469) (lf 1548469)) (node (lf 105785658228184424395685918) (lf 134700509741082) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3440925) (lf 8560081965106489327636) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1368199) (lf 3359063) (lf 84667093516314) (lf 1368199)) (node (lf 10847144912193109417990) (lf 918828887084204056) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217821732469624815622) (lf 8486511180285328752694) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 828744803935240200) (lf 1908841) (lf 1908841))) (node (node (lf 2214731785) (lf 94567060045848) (lf 909817289648947236) (lf 2214731785)) (node (lf 3288719403) (lf 125351439925272) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 8265105227498765598796) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 936823494653034504) (lf 8121147495) (lf 8121147495))) (node (node (lf 118209782210711) (lf 963869285364187188) (lf 1044946176573243466) (lf 118209782210711)) (node (lf 30239992635415) (lf 8265123215508996046876) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101255893) (lf 9372063007504822370404) (lf 15101255893) (lf 15101255893)) (node (lf 3252619) (lf 936849886958714892) (lf 3252619) (lf 3252619))) (node (node (lf 12819095703) (lf 14228185172) (lf 12819095703) (lf 12819095703)) (node (lf 11732417495893667069982) (lf 7822239241346715402292) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 9371954918371161194702) (lf 1103503965637296166) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3309863) (lf 8560199058696801173524) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548883) (lf 3408183) (lf 6272631657866327261206) (lf 548883)) (node (lf 2885984291) (lf 14630871130) (lf 2885984291) (lf 2885984291)) (node (lf 35738356162593) (lf 116560312827956) (lf 35738356162593) (lf 35738356162593)) (node (lf 1153045214564942032) (lf 1103509464806129726) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 81000833945388945089052676) (lf 3457383) (lf 1044931877552914464) (lf 81000833945388945089052676)) (node (lf 12416589989) (lf 12214255640) (lf 12416589989) (lf 12416589989)) (node (lf 99740291233317385788735498) (lf 8412724209487914467392) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 827437) (lf 74771488571400) (lf 827437) (lf 827437))) (node (node (lf 10134659219) (lf 196615) (lf 909818389160575014) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 6715425576528734748700) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 8486529211176512684116) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161192) (lf 666609715228344332) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10537361555) (lf 981884780365135883) (lf 1044957166320730180) (lf 10537361555)) (node (lf 9076626847213796245654) (lf 810742495758942252) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999920078253867162) (lf 1103492968507588616) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293453) (lf 8559964871516177481748) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3359043) (lf 999900282413105174) (lf 1597587)) (node (lf 29140078338053) (lf 15435874311) (lf 29140078338053) (lf 29140078338053)) (node (lf 1153027620096901296) (lf 9371972909123995729972) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 134155989721314) (lf 5534653800828964536328) (lf 134155989721314) (lf 134155989721314))) (node (node (lf 647185) (lf 3252619) (lf 130849266237472) (lf 647185)) (node (lf 1400875) (lf 139646433034264) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 112157300195400) (lf 44535388872717) (lf 44535388872717)) (node (lf 139654017630382) (lf 747672309632122888) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 46730922074117) (lf 981870486713761803) (lf 1044936280431722544) (lf 46730922074117)) (node (lf 3691421747) (lf 8486322014807327686684) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 9371981935014948159574) (lf 1744981) (lf 1744981)) (node (lf 140753864720572) (lf 6125012663782550487052) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 1279038238836817932) (lf 1008911876090232843) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685041819) (lf 105564659515436) (lf 12685041819) (lf 12685041819)) (node (lf 69825498701915) (lf 1103473178103300116) (lf 69825498701915) (lf 69825498701915)) (node (lf 3408153) (lf 1071938082556870676) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074084997) (lf 3457357) (lf 8191291199919214952470) (lf 11074084997)) (node (lf 99517413499013) (lf 954848888546885656) (lf 99517413499013) (lf 99517413499013)) (node (lf 55531042086981) (lf 112162400469046) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608643239) (lf 666607516205088776) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1302663) (lf 3539327) (lf 828759099465662500) (lf 1302663)) (node (lf 97318390292645) (lf 14362001432) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 125351439925320) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 1044936277747367944) (lf 2023635) (lf 2023635))) (node (node (lf 954862087519248516) (lf 1008900880973791243) (lf 12348604484) (lf 954862087519248516)) (node (lf 169328347742228) (lf 112160655638556) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232641372183) (lf 9371981940512506298464) (lf 52232641372183) (lf 52232641372183)) (node (lf 1148553160883421374) (lf 828753600296828940) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 2214846487) (lf 139647037456456) (lf 2214846487) (lf 2214846487)) (node (lf 12953559213) (lf 123156845821996) (lf 12953559213) (lf 12953559213)) (node (lf 140202833862875) (lf 134705073340448) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178785) (lf 936849887495585812) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9739988966106397196292) (lf 3539287) (lf 8560226083593100328986) (lf 9739988966106397196292)) (node (lf 15503515811) (lf 11543085080) (lf 15503515811) (lf 15503515811)) (node (lf 57729259987013) (lf 9371972910223507357750) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500738633) (lf 7674521149379438624776) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5436088337) (lf 105562176487448) (lf 8560226089090658467876) (lf 5436088337)) (node (lf 3154468903) (lf 126450951569432) (lf 3154468903) (lf 3154468903)) (node (lf 53331750395977) (lf 8412724216084984234060) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800663) (lf 7674755336560062316552) (lf 8523800663) (lf 8523800663))) (node (node (lf 963870386419851398) (lf 1035926879402246196) (lf 1044957171689521246) (lf 963870386419851398)) (node (lf 11437512784544503578662) (lf 8412724189696705167388) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15034138836) (lf 139653412798566) (lf 15034138836) (lf 15034138836)) (node (lf 3326211) (lf 7453340366678639755276) (lf 3326211) (lf 3326211))) (node (node (lf 53330676293663) (lf 981902375571374166) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575607) (lf 100067638165556) (lf 12953575607) (lf 12953575607)) (node (lf 9371954918370892693662) (lf 1103503965905731626) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3244331) (lf 8781695095570539806740) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3162431) (lf 828753600967917590) (lf 1138821)) (node (lf 11208532131) (lf 15033491552) (lf 11208532131) (lf 11208532131)) (node (lf 106115691421881) (lf 8265105214304626065460) (lf 106115691421881) (lf 106115691421881)) (node (lf 7181459523) (lf 134705744511044) (lf 7181459523) (lf 7181459523))) (node (node (lf 112710479126669) (lf 3441003) (lf 111063023042592) (lf 112710479126669)) (node (lf 15637880997) (lf 963875879145439256) (lf 15637880997) (lf 15637880997)) (node (lf 120410416439491) (lf 9371954901322555981888) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030076833871) (lf 1044909887320227848) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10403111059) (lf 139647037456408) (lf 8560226090190170095654) (lf 10403111059)) (node (lf 11215908654132681342992) (lf 7896017197248293535772) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839151171) (lf 126458065109076) (lf 5839151171) (lf 5839151171)) (node (lf 141303956300009) (lf 8191020978444014092300) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14698143899) (lf 12214919222) (lf 1071984262045827142) (lf 14698143899)) (node (lf 136901614297269) (lf 810742498040643628) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101305051) (lf 1103463281961631756) (lf 15101305051) (lf 15101305051)) (node (lf 3244303) (lf 693635711173345300) (lf 3244303) (lf 3244303)))) (node (node (node (lf 872488965) (lf 3162439) (lf 7674701301061115166742) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 868363) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5570601027) (lf 12080463924) (lf 5570601027) (lf 5570601027)) (node (lf 1892455) (lf 6272523563778688778248) (lf 1892455) (lf 1892455))) (node (node (lf 385055) (lf 3449251) (lf 127550328717344) (lf 385055)) (node (lf 11745468587) (lf 112157300195352) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301387) (lf 1144030862041055304) (lf 121510062301387) (lf 121510062301387)) (node (lf 1144045712428351662) (lf 765686708141637640) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 99516339626131) (lf 10469212167) (lf 936845484885573680) (lf 99516339626131)) (node (lf 12282405043) (lf 7896071240443822080028) (lf 12282405043) (lf 12282405043)) (node (lf 1531270608053633044) (lf 123159932829786) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1720444884563640382) (lf 7453178237092054122508) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 121506572230805) (lf 1116998269764829248) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819194011) (lf 11543314476) (lf 12819194011) (lf 12819194011)) (node (lf 53332690001951) (lf 134700107087892) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162395) (lf 8560027921910960783380) (lf 3162395) (lf 3162395)))) (node (node (node (lf 738671712145571973) (lf 3260753) (lf 84666959003674) (lf 738671712145571973)) (node (lf 8412526040113556504708) (lf 1035913683047514136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943860034904068) (lf 8043744286519220420662) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407143526567) (lf 8191020976244990836744) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695903) (lf 105562176487435) (lf 936849888569327652) (lf 1695903)) (node (lf 103915728511117) (lf 1035947767908483096) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731147) (lf 15435874376) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 7674701293364533772296) (lf 1728691) (lf 1728691))) (node (node (lf 30238650343447) (lf 11543085067) (lf 127555697705028) (lf 30238650343447)) (node (lf 103916265447573) (lf 954848890023739420) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104422856248573974) (lf 139653010145376) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249018081) (lf 7453250294686092181516) (lf 17249018081) (lf 17249018081))) (node (node (lf 4228112411) (lf 13691314252) (lf 4228112411) (lf 4228112411)) (node (lf 12684992669) (lf 9150611975841031946284) (lf 12684992669) (lf 12684992669)) (node (lf 140202833862815) (lf 134702523777060) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178789) (lf 855765297758978068) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79174032212100) (lf 3490139) (lf 936838887815544864) (lf 79174032212100)) (node (lf 127005875298467) (lf 1008905279020367896) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729259986953) (lf 12214681654) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257893) (lf 693629111553441800) (lf 15638257893) (lf 15638257893))) (node (node (lf 14026940557) (lf 112155286503435) (lf 792724798580326438) (lf 14026940557)) (node (lf 7449468967) (lf 139646433312792) (lf 7449468967) (lf 7449468967)) (node (lf 12396644407632502292496) (lf 1026932872340865100) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7986667575) (lf 8781587002582412951560) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143619768329) (lf 12080734260) (lf 1044939574134472766) (lf 18143619768329)) (node (lf 101717107957911) (lf 9371954881531346681884) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 139654620758136) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 936825693676290060) (lf 3547567) (lf 3547567))) (node (node (lf 53328528777233) (lf 1026938371845161046) (lf 53328528777233) (lf 53328528777233)) (node (lf 140200686117047) (lf 954862082686779444) (lf 140200686117047) (lf 140200686117047)) (node (lf 193520556818512) (lf 134701986136112) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211569) (lf 8191048005539336503318) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 286725) (lf 3375413) (lf 855766396733489174) (lf 286725)) (node (lf 53330676293649) (lf 14362435670) (lf 53330676293649) (lf 53330676293649)) (node (lf 17114325175) (lf 918833287144243252) (lf 17114325175) (lf 17114325175)) (node (lf 15101321437) (lf 16443179078) (lf 15101321437) (lf 15101321437))) (node (node (lf 614411) (lf 3342687) (lf 936839987327189024) (lf 614411)) (node (lf 15637733541) (lf 1116991671687872536) (lf 15637733541) (lf 15637733541)) (node (lf 12101532530700077023300) (lf 8412670166292385923136) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7449960491) (lf 8559982879317617229832) (lf 7449960491) (lf 7449960491))) (node (node (lf 1204243) (lf 119855827861528) (lf 936849888703545382) (lf 1204243)) (node (lf 16040468655) (lf 774704902646890524) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322190992) (lf 136353133035596) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17114783975) (lf 666609712812425228) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269787) (lf 100064618414134) (lf 8560226103384309628990) (lf 1269787)) (node (lf 105015642841239) (lf 1035913683316555804) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558295504352788506) (lf 1103472077786349576) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260681) (lf 8560226075896518934540) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204359) (lf 3350935) (lf 828759098526138390) (lf 1204359)) (node (lf 12013854883) (lf 1144037459110920203) (lf 12013854883) (lf 12013854883)) (node (lf 106115557171377) (lf 9371927873127721943092) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007331) (lf 1103503968053215306) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552966797) (lf 3285391) (lf 104458302767136) (lf 112711552966797)) (node (lf 15637880969) (lf 1144019866924613656) (lf 15637880969) (lf 15637880969)) (node (lf 981897982089117834) (lf 126456722931776) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826438291503) (lf 738665110243147784) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7748434236364146507923) (lf 864776894657298443) (lf 101166478835754) (lf 7748434236364146507923)) (node (lf 12953460911) (lf 98966515908636) (lf 12953460911) (lf 12953460911)) (node (lf 14295916691) (lf 139652204838996) (lf 14295916691) (lf 14295916691)) (node (lf 9445854497302812360888) (lf 6493929530858903093260) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 18143888236557) (lf 105562176553024) (lf 18143888236557) (lf 18143888236557)) (node (lf 136902151184565) (lf 8412535047308448284716) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101305037) (lf 1103478675124649996) (lf 15101305037) (lf 15101305037)) (node (lf 3227925) (lf 855765297221861396) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 1044917583901917206) (lf 2483134469)) (node (lf 125906229436579) (lf 17046757502) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161633475) (lf 864791191127326774) (lf 14161633475) (lf 14161633475)) (node (lf 56631493189671) (lf 5534689829625983565832) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1187975) (lf 3219847) (lf 1044957166320730144) (lf 1187975)) (node (lf 26941055131685) (lf 116555346771992) (lf 26941055131685) (lf 26941055131685)) (node (lf 114362968260748) (lf 1144031961552699464) (lf 114362968260748) (lf 114362968260748)) (node (lf 679987) (lf 7674638242969750470664) (lf 679987) (lf 679987))) (node (node (lf 117110136348821) (lf 1144000075715018763) (lf 8191291214212866113584) (lf 117110136348821)) (node (lf 12282388627) (lf 9371810766343270563868) (lf 12282388627) (lf 12282388627)) (node (lf 14832803989) (lf 14630600794) (lf 14832803989) (lf 14832803989)) (node (lf 140204310388927) (lf 76970377609228) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 990878240020267148) (lf 119855827861576) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 103366039781530) (lf 9150503889449974857772) (lf 103366039781530) (lf 103366039781530)) (node (lf 69825364418591) (lf 134700241305622) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326235) (lf 765693305211404308) (lf 3326235) (lf 3326235)))) (node (node (node (lf 581639) (lf 3473749) (lf 101165405077530) (lf 581639)) (node (lf 10846928735012479320070) (lf 810742494416699416) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630687899719) (lf 8265123229802647207990) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108013067185963174) (lf 6051207670890045292552) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 2214731789) (lf 1105931) (lf 936838887815807012) (lf 2214731789)) (node (lf 846771849111306380) (lf 123152416636952) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966989007) (lf 8412670172889455689804) (lf 14966989007) (lf 14966989007)) (node (lf 2007221) (lf 1044909887320522760) (lf 2007221) (lf 2007221))) (node (node (lf 84023517546408279848181766) (lf 918833285130780683) (lf 127555697705030) (lf 84023517546408279848181766)) (node (lf 9002857884217955877012) (lf 8486466129995403804700) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16577650839) (lf 1144039658134257764) (lf 16577650839) (lf 16577650839)) (node (lf 3187075) (lf 101164465553420) (lf 3187075) (lf 3187075))) (node (node (lf 10671579287) (lf 1026937272333533268) (lf 10671579287) (lf 10671579287)) (node (lf 69823350956079) (lf 139649520484396) (lf 69823350956079) (lf 69823350956079)) (node (lf 140202699612319) (lf 134702523793446) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211559) (lf 909808493555925012) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 286731) (lf 3506485) (lf 999881586956828694) (lf 286731)) (node (lf 87046201075363972919787536) (lf 1008926169741606923) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 140200551833759) (lf 8412670159695316156468) (lf 140200551833759) (lf 140200551833759)) (node (lf 141302345490641) (lf 134706147819630) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1663115) (lf 3490145) (lf 96761587040288) (lf 1663115)) (node (lf 12416508041) (lf 1026920777309929496) (lf 12416508041) (lf 12416508041)) (node (lf 58829979623499) (lf 963875880487796800) (lf 58829979623499) (lf 58829979623499)) (node (lf 876621) (lf 101164196823048) (lf 876621) (lf 876621))) (node (node (lf 1812127763) (lf 125353386082328) (lf 91264163282982) (lf 1812127763)) (node (lf 12819226791) (lf 8486276978811053899804) (lf 12819226791) (lf 12819226791)) (node (lf 123159329734800) (lf 119860995244116) (lf 123159329734800) (lf 123159329734800)) (node (lf 16577781943) (lf 6493920523659648335884) (lf 16577781943) (lf 16577781943))) (node (node (lf 87421711769747) (lf 963870384875814966) (lf 127550328717380) (lf 87421711769747)) (node (lf 7010591510958326464662) (lf 136349911810076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 1103486371437723656) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 675621312529612820) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335435) (lf 3506497) (lf 101165136642070) (lf 1335435)) (node (lf 8338730055520019054755) (lf 15301640203) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1153027620231151800) (lf 1026919678201331764) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 57731139018789) (lf 1103512765488545886) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 139271) (lf 3391859) (lf 114354578554912) (lf 139271)) (node (lf 1044936279761125512) (lf 125351037042712) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 42336231399437) (lf 136352327729216) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773452495) (lf 8560027915313891016712) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46732801122323) (lf 918820090991050763) (lf 101166881472560) (lf 46732801122323)) (node (lf 12953460881) (lf 8043600157037493141532) (lf 12953460881) (lf 12953460881)) (node (lf 14698569923) (lf 1026938369899003990) (lf 14698569923) (lf 14698569923)) (node (lf 2007261) (lf 7453160222693544607756) (lf 2007261) (lf 2007261))) (node (node (lf 10477894764999764770828) (lf 963875879145439243) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12819341483) (lf 8265006130714777223212) (lf 12819341483) (lf 12819341483)) (node (lf 14832738461) (lf 1103503963892465676) (lf 14832738461) (lf 14832738461)) (node (lf 3277079) (lf 936830091722489876) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630814725) (lf 3195211) (lf 1044917583901933590) (lf 4630814725)) (node (lf 12148056197) (lf 819740897712504856) (lf 12148056197) (lf 12148056197)) (node (lf 46734412161093) (lf 1144014369366540342) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118798886) (lf 6493920521460625080328) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1302667) (lf 3408255) (lf 828755800930730020) (lf 1302667)) (node (lf 3288703013) (lf 981902372551442456) (lf 3288703013) (lf 3288703013)) (node (lf 1695823) (lf 15033172040) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 909828288926007304) (lf 2007251) (lf 2007251))) (node (node (lf 954862087519248530) (lf 954857684640038923) (lf 104465953243198) (lf 954862087519248530)) (node (lf 169328347856932) (lf 8412634117704157593628) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232641470487) (lf 1026943867457142880) (lf 52232641470487) (lf 52232641470487)) (node (lf 1153061708850118846) (lf 1044912086343483404) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 990895282651824268) (lf 126452897726536) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1548461) (lf 117659287601196) (lf 1548461) (lf 1548461)) (node (lf 105785658223678075989245982) (lf 16443179040) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3473693) (lf 855785094202769428) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122313) (lf 3408215) (lf 909811792090808346) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 954857684640038936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768226848774) (lf 123157516910646) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755045) (lf 675614715459846152) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288473609) (lf 94560952975371) (lf 936838887815823396) (lf 3288473609)) (node (lf 3288719399) (lf 15301640216) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 117661435084876) (lf 16040845519) (lf 16040845519)) (node (lf 8121147479) (lf 999873890375745544) (lf 8121147479) (lf 8121147479))) (node (node (lf 819742003734659206) (lf 963869282075574283) (lf 999913478834339920) (lf 819742003734659206)) (node (lf 34638307581975) (lf 8486484144393913319452) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711868629) (lf 15435907174) (lf 16711868629) (lf 16711868629)) (node (lf 3260675) (lf 1044936278015803404) (lf 3260675) (lf 3260675))) (node (node (lf 14966579351) (lf 14227767307) (lf 14966579351) (lf 14966579351)) (node (lf 11732696719620923834398) (lf 8043600170231632674868) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 8265145767599913156766) (lf 1103509463195516966) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326247) (lf 8191291198819703324692) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548899) (lf 3424567) (lf 6493992586751244533782) (lf 548899)) (node (lf 2886000675) (lf 1144034161180262490) (lf 2886000675) (lf 2886000675)) (node (lf 175926223028272) (lf 9150539922645040398388) (lf 175926223028272) (lf 175926223028272)) (node (lf 1859683) (lf 16442245188) (lf 1859683) (lf 1859683))) (node (node (lf 81000834017446539126980612) (lf 3228009) (lf 104465953177632) (lf 81000834017446539126980612)) (node (lf 11879620745) (lf 105557948629016) (lf 11879620745) (lf 11879620745)) (node (lf 113813212455107) (lf 8486511185782886891584) (lf 113813212455107) (lf 113813212455107)) (node (lf 630829) (lf 909801896485847048) (lf 630829) (lf 630829))) (node (node (lf 10403094675) (lf 1105944) (lf 936839987327451174) (lf 10403094675)) (node (lf 1450033) (lf 7084360458003596869660) (lf 1450033) (lf 1450033)) (node (lf 5704933443) (lf 1026937270387376212) (lf 5704933443) (lf 5704933443)) (node (lf 206716307161192) (lf 666609715362562060) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 120407060603027) (lf 1008906381149601846) (lf 999913472794427462) (lf 120407060603027)) (node (lf 9076653869361651826838) (lf 7527082324569524437036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999920078253801626) (lf 1103496267042521096) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326221) (lf 693635708623208468) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597603) (lf 3457347) (lf 1044936278686892054) (lf 1597603)) (node (lf 55528894341157) (lf 15435874315) (lf 55528894341157) (lf 55528894341157)) (node (lf 1597507) (lf 126455917625396) (lf 1597507) (lf 1597507)) (node (lf 1099005867797004452) (lf 5682227753418909384712) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 385035) (lf 3375481) (lf 111055641034784) (lf 385035)) (node (lf 10994466657705893576714) (lf 954875276826345496) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436448781) (lf 13690830920) (lf 5436448781) (lf 5436448781)) (node (lf 131407076245678) (lf 7674593206973476683784) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 46732801155093) (lf 1008892087498440732) (lf 855780690921766960) (lf 46732801155093)) (node (lf 3557187619) (lf 819740901202378780) (lf 3557187619) (lf 3557187619)) (node (lf 46734814781461) (lf 14362165334) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089087) (lf 828747003226963980) (lf 2089087) (lf 2089087))) (node (node (lf 1279039888305586188) (lf 1035933476472012864) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12684976283) (lf 918828887084433452) (lf 12684976283) (lf 12684976283)) (node (lf 53332690034719) (lf 1103478675661520916) (lf 53332690034719) (lf 53332690034719)) (node (lf 3424537) (lf 6272631656766815633428) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000375941) (lf 3178833) (lf 8560226081394077073430) (lf 10000375941)) (node (lf 125906229502117) (lf 963856087935844376) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 8043735279319965663286) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726957799) (lf 666607516339306504) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1433735) (lf 9059893259) (lf 8560081973902582349860) (lf 1433735)) (node (lf 97318390292621) (lf 1144031961552699416) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 15301640264) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 1071957875511640072) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 1026915282100977708) (lf 111063023042628) (lf 1237015)) (node (lf 101716973740181) (lf 8043735265026314502172) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104422856248672326) (lf 15033253984) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249067257) (lf 747674508655378444) (lf 17249067257) (lf 17249067257))) (node (node (lf 4228128799) (lf 954875280248963148) (lf 4228128799) (lf 4228128799)) (node (lf 12953559197) (lf 8486529189186280128556) (lf 12953559197) (lf 12953559197)) (node (lf 123710025195679) (lf 134705744511008) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211553) (lf 999900282278887444) (lf 3211553) (lf 3211553)))) (node (node (node (lf 79791760533807327459983364) (lf 3359067) (lf 747687700647411744) (lf 79791760533807327459983364)) (node (lf 12282355879) (lf 819754091852234776) (lf 12282355879) (lf 12282355879)) (node (lf 40136939708425) (lf 1035927976967716918) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621353597059760200) (lf 8191029983444245594120) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 5436219409) (lf 105557411430411) (lf 828755801064947750) (lf 5436219409)) (node (lf 4228243499) (lf 15435874328) (lf 4228243499) (lf 4228243499)) (node (lf 53331750363153) (lf 1008918473831350348) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523800631) (lf 8560199052099731406856) (lf 8523800631) (lf 8523800631))) (node (node (lf 7896026205551422750854) (lf 12080021511) (lf 1071978769453793374) (lf 7896026205551422750854)) (node (lf 11437512784544503578646) (lf 8486511165991677591580) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16644751572) (lf 9372063008604333998182) (lf 16644751572) (lf 16644751572)) (node (lf 3350935) (lf 7674701295563557027852) (lf 3350935) (lf 3350935))) (node (node (lf 18143888220177) (lf 981902372551442443) (lf 18143888220177) (lf 18143888220177)) (node (lf 12953575599) (lf 8486367063997741006900) (lf 12953575599) (lf 12953575599)) (node (lf 9371950412022486253726) (lf 1103509463463952426) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3260715) (lf 693636808134836246) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1204357) (lf 3244351) (lf 747680006079299606) (lf 1204357)) (node (lf 11476967587) (lf 15033171979) (lf 11476967587) (lf 11476967587)) (node (lf 106115691421873) (lf 117659824472116) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504023779) (lf 134703730999366) (lf 15504023779) (lf 15504023779))) (node (node (lf 112711552868493) (lf 3457387) (lf 114361557975072) (lf 112711552868493)) (node (lf 15637717129) (lf 1026926274868150296) (lf 15637717129) (lf 15637717129)) (node (lf 8043708269824413548682) (lf 1026926275271098432) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076833839) (lf 1071931485487104008) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12013723795) (lf 139646432641035) (lf 8781695105466144456742) (lf 12013723795)) (node (lf 1369121227842879504) (lf 8264952078723155656732) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5839151123) (lf 9371981933915436531796) (lf 5839151123) (lf 5839151123)) (node (lf 141303956299961) (lf 8559955859918876213260) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14698111123) (lf 12214255627) (lf 8560226109981379395658) (lf 14698111123)) (node (lf 12953526455) (lf 98967589650476) (lf 12953526455) (lf 12953526455)) (node (lf 14832853205) (lf 134699569905676) (lf 14832853205) (lf 14832853205)) (node (lf 3260687) (lf 7674539170375017906196) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 8191210135125922136086) (lf 1409359877)) (node (lf 11611185315) (lf 1138794) (lf 11611185315) (lf 11611185315)) (node (lf 5033746499) (lf 136351522422836) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616135) (lf 6493884492663606050824) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 647199) (lf 3473785) (lf 130849266253856) (lf 647199)) (node (lf 11611234467) (lf 13690830872) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082829) (lf 981902372551442504) (lf 114912724082829) (lf 114912724082829)) (node (lf 974931) (lf 8781415865796572561416) (lf 974931) (lf 974931))) (node (node (lf 117108525670547) (lf 10470088732) (lf 999895880608284720) (lf 117108525670547)) (node (lf 1482931) (lf 8412580074508629049372) (lf 1482931) (lf 1482931)) (node (lf 1531270608053633044) (lf 8486529214475047567450) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1720444884563509310) (lf 7674539165976971395084) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 103914386186381) (lf 1144019866924613643) (lf 103914386186381) (lf 103914386186381)) (node (lf 12013887643) (lf 7822338316140471222316) (lf 12013887643) (lf 12013887643)) (node (lf 69825498701903) (lf 1103503964429336596) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195163) (lf 828753600833699860) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1105927) (lf 3342673) (lf 84667093221402) (lf 1105927)) (node (lf 1368103) (lf 85769020735512) (lf 1368103) (lf 1368103)) (node (lf 47833655337027) (lf 8265105215404137693238) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805726941351) (lf 8559955857719852957704) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695919) (lf 112159246352395) (lf 999900283352629284) (lf 1695919)) (node (lf 103915460010125) (lf 14630469656) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989319) (lf 868424) (lf 6375989319) (lf 6375989319)) (node (lf 1108019663920054450) (lf 8560145008904202862600) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 47830836387863) (lf 11543863340) (lf 130854232637508) (lf 47830836387863)) (node (lf 101716973625493) (lf 116558702215196) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967038163) (lf 126459138850916) (lf 14967038163) (lf 14967038163)) (node (lf 17249018049) (lf 8560054939110678544396) (lf 17249018049) (lf 17249018049))) (node (node (lf 6375596059) (lf 13690830859) (lf 6375596059) (lf 6375596059)) (node (lf 1564735) (lf 126455380754476) (lf 1564735) (lf 1564735)) (node (lf 122610245099727) (lf 134701180813348) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195173) (lf 7674701299961603538964) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1138699) (lf 3539291) (lf 765703198936973344) (lf 1138699)) (node (lf 8486322024707295297670) (lf 1026919677798285336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 136351656640566) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712016103) (lf 828747002958528520) (lf 16712016103) (lf 16712016103))) (node (node (lf 11879456905) (lf 116557292929048) (lf 855785095410728998) (lf 11879456905)) (node (lf 7449600047) (lf 16643981336) (lf 7449600047) (lf 7449600047)) (node (lf 12396644407632502259728) (lf 125358016593996) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17114800375) (lf 8560289124092278980616) (lf 17114800375) (lf 17114800375))) (node (node (lf 18143619751945) (lf 1116991672695062580) (lf 909831583300108350) (lf 18143619751945)) (node (lf 105015777091751) (lf 8486529180390187106332) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 1103458883646619656) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 1044912086343794700) (lf 3383707) (lf 3383707))) (node (node (lf 53330676293661) (lf 1026938372113596502) (lf 53330676293661) (lf 53330676293661)) (node (lf 140200686117039) (lf 1035926877187407924) (lf 140200686117039) (lf 140200686117039)) (node (lf 193520556818464) (lf 1103503966308384816) (lf 193520556818464) (lf 193520556818464)) (node (lf 3244337) (lf 8559982887014198624278) (lf 3244337) (lf 3244337)))))))
set_option maxRecDepth 524288 in
private def p35986 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4240bc8162a633022c0f59316a4b30b340749258a5c7014407c807c84d30194134479f81ba4b8a061c79f01854c5e081931589ce03825bfcb7f012d4c4e20a8208a6230214952530f907a1e02986c7bf107d125621f8494a4ff49fc061530b85ea496a420c10310814a0641f884f918e213a420c08d06020382251c08f09451e76061928102c91e6606187990f3a231445a8781108201dc0048468a60b030c3cc879d118a22d43c08841260a11a2253c08f094d4c26036830301c14c1e24084f8a60b002403c530386de4992980c03d012d4bfe3c287f4a5fb03bc26c92e8a5f31344030843f25f14bee03092f988f611aa97bc0ef09be190c97452f590ae13ea979c30d0d711e8e3d180c2a5e31ce41f952ef81861e64462878100f14bb6030817d02c912563448494a5d71e1442d52e988fa1db6030876ca5cf1e6406152e5a4ba09a296ad2d501854b8e06d86b8915f232445786c8a5bf018496f52e18f0a1ffa03dc06100f54b7e0208074a5bb05f407682ef24c94b6e31e86bca5b3018493b52d7882a0c82945c5fb09fd4996030928b110a1fb41338013000e4992945c0610f121ec4945527fa4fe09b296ac79f1043229c41052d38f5a1f02936c019018649b43b447f9910a1fe2968c0df0a194b3e03581ef0aca05c2966c1152561211e413884696ff2dfc061479b8f36030a937c0c324de0622965cb2508354b269548208a53b1e143c84c138a3616cc2c142b7810a0ada3fbc8a70fed2d7642f88270f2d0b6e04480fb05b64a72592c8bb10591dce3b9885e95072b1c5418c1302662c92563cac7026204dc5ae4ac7958e04e452f4771910a1dc2963c51524a51dee3bd8868a58b143c2ff52c38dd61c5a960c8cf10f3232443c48bb917a22ea3d0c7a101854afe439889111a5218e4648862a57b491c1a752bb8dea16ec39f52b9902220cc4618718a56f0c4c95ac4e90d71232e46688cb24914ace27480e08fcb03e43f252b180d607b41c0816e8fe323143f852af842e192413752ad818649fc92d52ab916a1fa2954c7d90f0b22d43c252a7834a082294fc065253d4a9603180c3250205a2951d2470e2d4a863f987fd063d4a7e01f80748f1f231c3c75257a4ae0c7a94ec05901514a460428065042e4a4415c87e72537231c3f9527fa4fe1fa294cc065252149ee0e981a7018602545bfc799118a1e32587c0e9059a0c7a3f2c08900a202a23bbcb0f164608dc5bf477381861ddc3d147678fca1fb43b387730f02211493d52978f3a030a3b6c0c30f321e743b3876d0f02210493dd27b00f14a5645a8840a5271fb44428844a523085c134528f887e1554238528d95ee2c0434d8afaa51701d40028162a513024c18e92878f1e1ff646387fca50b023c27280e0a5074a04061527da4fa030a3d6c8b50f594a063d6927f916a1e7293ec79f23ae058a401c773100549ee004846a8f5323143d4527980c60104076817d24ef01d492ac0c324aa1e0293ac8a70f85498693087e4a4e7076c0b15271918a1f923dfc8c70f7d20f6462883ca4df1efc936c8c70f3549ae3e188a710a149a63ea820aa4cf04540b747af8f5e229c3f5526582c601d4931c7a924c323143c047a5918e1e928e8c08f23a1497e3b987ec9137232444d525d8fda030c3b987a0a4b7085c1335259863a495e06187fb24ab23143cc51e5a36e1c528dcc25123c9206e37591b88efb1df440d4229844e08a436f52538a7621a438c877b8ef62302928c6eb24921dfe3bf88caa49f07ec2ff524d813a1332925c6ed0ce61c52924c6eb0e7d491e45c880991922022922c8b90e3121b6436877f8efe22dc38c52438a2614ea920c6f908ce155a91fc12906a148f63638350a4771bac38c5239844600e291bc1ff0bfd48d610285fea46717fc289888d2463219429d522f911e1dec916c82f083148ae37b873ea453081420c52279052204e4668812a44b17f4911c8631192222a405c1ff08311de640584190ef220b2910c8cb119a201a90fc33506a148762d08734a43705841bb52198f9a219645e886490ef21dc46687c8a42f1bfc3a747b98ef61ee290ac8612427233443b52118ef2205c1bb520f90c24836466886ca4170f0c1e283490585482690186dea40f1f34902c8bd1015480e01980350c5148062d7809d039547fe116830d058547f637e91fb82c215628fcc3d70e6947de18482c2a3eb16ac26251f38bfa143e45d88bd1119141628280cd0a1d18d63718634a3e31d5c39351ef8dee0f941ba51ed8a2614e28f5c221043e0f1a8f4c3c3078e023410f830b0585479e1fd83c286b30d6408c814aa3cb1b9c1d283d306c5478e08a814aa3c30c7c3f288c50ff5477e1e783c6903b231440e51dd8eb6476e1ea8734a3b3210c8ebc8a70f5d47561e6833f06c5474e06980d90071088e11082230dbd474627584a6a39f13bc0704533823614ca8e6c5a7099101f6034807ca397169c26651c989ce1432307c3070d75182630786090e69471e273850d019217ca2f8c6e704a218ea2f6c5f101ba17b28e2c069020201f28e1c25b048e00e28e0c5af07ba1cd28dfc5af0e6946f62d38734a377123c2c351b98e2e1cf48dbc8b7236b233446551b38dde1c628d8c125034146be3788718a35b14942938038a35746ac3488251187946ae1268251173d46a6112830904fd469e2d9851b0b01) (ReplayFast.packedGroup 6 0x18e29fac5b50bfd4fce19f83c68b13170c2c453f18a4615229f7c25706cd4fb62d080a7033207329f5c7110ad54fa63888392a7cf16ec2ff53e5866a0f941bb53e38db218d29f0c5b10b294f7e1ef83c2a7bb168c9ec53db911617f29ecc1990b294f5e2da8584a7ab020c04393ab24631454918887aa7a716849e253d1840a18129e5d3cb06a14f3e0a28548a79b188c3108038a7971b0438c53c98a46164a9e3c6d50b254f163718734a7870f3c39a53c1964a10629dfc14706cd4ef618986b6a77704e40da53b9843e0b0a9dbc32908594ebe9d787cca76b020c04081ff03654ece60993b190f64ebe45d8718a75b13b435b53ab8a2a161a9d4c7090ea94e9e0328845252a497c9d2d297001e09a29d1c08709ba22429d0c5a10b314e7e8e584a2a73b1e3c41f539b887e11f49ccc46b272f4c3c03c539580c6155445891d902d14e4e022806301ce4e4c45687a90f194e4e0d5809287db0bc420a83eca723010c077848300f14e3e17884150f42208c1f6538d8b52073a9c5c04308ee11ac9c4d30f00ed4e1e02880aaa70b0c1c9c1c4e90d6d4e0604585db0baa038401381a08bbf177c9bfc5290b254df62c691b0a6f718fc35453798ac2164a9bbc1e702dd4b2620a81d725914dd60f0836f02c54dce17a8217038e1e043f882baa6e314a42ce85d10b254dbe0758049096a025a3b8c77104d14db631486dea6d71b9c39a53698b5a1cd29b3c30506614d964238468a4df021417b926ea6c70dbc084930b0f5e058a9b0c1510b5a072a930c21325be4984133535f8da61c9a9aec33d06c508260d38208a6b701ac0f680e0884f109c39a53598e121d642ec8750a6af07bc0b75355860e0cc29a5c41107a24d2a9a9c0e5007a01d29a8c0df0a0d4d3e2d58734a69b10449a5c343078d0fe61fc80e0a6930c140f89316a39f07c48e75347887211a2990c1ed00d64c829a2c20b012a1e3c3eb534184d2005c235483789de4d021c5c38b070e1b7a222c445106d473e18991cea6871e9c3c852a9a552082a9a0c74b266d4cfe25a8094a67b05948eb876e85bf0b7c39a41c381fa070c26180aaa677108c39a51e185de19048f08268a67315540b45269912249a297ac89125e94cde18986baa66b00cc12e4241827a090401c533383da4cc62b28174a65f1d2c2fb47c383121f0c15d532d84460972995c0792653498498553278f0a01e298dc6e70dc20eb2983c7090e994c060f69266a5fb1d2c1898410a5f700cc08f836504b949ce3d49272a5ef1e1403a52ed83a6069401f92c8a5cf498c03a52e59062106296ec1df11214b5e03a926324e54abe3ac87090bb21d32949c813100d4a4644785fca51f0bbc944c0e9008e0b34944439782e21c441c8438f871e1b5c1cb528ba52611aa944c08125114966040925896ff02045bf527f80ca4b9293dc06524fd49e6073927a919b021c97e48c985de4bda3b3c0670ecd231e0ea9278918b03c498348bd89aa4a2a45ac2f125ad125604384949167019c95748b189b64a3a456c1d5263522ae0ea92ec9153075496e48a789a64bea451c0812601227e17a929080f3018403c407580c201d203bc06100ed0626041818884cf019413340978102025a15cc0850571062e041818a831b020c0c6446d80ce11b2235c06708d5024e040809288d3019c234447180ce11c2237c06708dd09ae032826a84df0194137426d80ca09b20b4c06302d10596031816482cf018c0b3416380c6058a249c0870925025604080948577021415d4871917a21c2424c8bd1091205e45e88168f6f22f43db47cb91921f2a3b5c8b50ed5225e45a88968fc322d43f047a7916a1e9a448c8c525cd1d964628764909b23144514833918a2132418c8331061204641988108fa720cc3e947bb90661eea447c891111d21f6448887c90e722444394869912221a23e8c8910fa111164558444913322ac44f48959156225242ac8ab10a9212e455884a906b233441a4775919a1dd2413c8271151221e413888690bf209c42f483b904e20ea442c88511311f8e44287e29107229c44147db914e1f6a3b4c8c70ed120e646388388fbf231c3ef46c991661b2241bc8b10d9120d645686c8888b20dc2224775906a111200cc77500311dbe3b780188ed71dac00c47698ed200623b2c76500314b26076806125914c9603081d301de05fc01f81a525914c2e032930aa4e7043c0319272a63f074c98f51ff811a47fa8fbc08d23ed47c637091f086b3016c1ac449f811e127a056c08901590d9e37383668943023c25044a5811e129213fc06d04fd0b0e04682c282df01ac0b7417580d605d20bbc06b02ed02ae04480aa81530224054417380d605ca0b8c06b02e118ee371863a8c6f1b8c31b46398dc618e22a4c6e50a910d96373836486d31b9c1b443638dce0d8a393c6e10e4d46c604591b08343022c0d051d58dce47528d4c06d23514c8e3ac8734a6430c4c95952c9a59201d2933c06b24cd4c7e041810b034a062294fc7630e69071e077929e838b071c39981c4a5ab0f6417047fd85e203cc20a831c8fe71ff43f9525ba5aa0fca3fbc7ad103d1f0e3fb87c290472214411443385f601940ee83ed0866496a3f4c72b0e6610b2219c7e9116a207a215c4330e5a10aa429c82710a54c763c687bd918a1ef23f6c08101d20b3402380928ee300643b887eca637)) (q (ReplayFast.packedGroup 6 0x27e2a93c069004e006c0a89519026e395c3218e5eaa2f542437f8725296226e24f2c06b00d2009c00d81512a3204dc723836f1ca526164cb8205130925a64b180c701b201a42868e9892c754241d186ff0e4a52c41d4806d00d254b44b1890b11ea23cca9788f092c7542439283a90dfe52c41d195172a5a25a4a9589cb130e549c4b149a990120d424b4c06d00d225a44f2898b135254be30183351116224c4048831069e106c1188317055954b6a9595090dfe1c94a5888f9939623e410289a6aa57009c00d95090752545c0a887252a5542ae1b790aaaa570364063806b0a1a245c4db952982fa05fc7c949b7a15e120c862499b9436244c4db8975133627a41029527866a04dc3018351240a2232a8bc0c70dfe542439294b1074603642b7850d2a2d26b64fc82051359545e03595172a4e272c47c89a7130e271410281612019545e036806b234244748cc9057218a05f4479951706de19a43a59186aa4f11f4241918aaa4b412c23e9056aa470f6c8df552187f60f2c218551f8b461cd2a8ec63b121d546e036806b080e0d0c1cc551991fe279410289a8aa2f244c47c84671205545612b9513a7ee0d8aa88c06d00d60cf41ca55098dfe47c406c80c70a1a01b4a849106aa1f01ac03490331da205f484f550d80da542e30f8666aa1301a4768916301b2035c8ac84770cfe273c32486b722e5541e8b7950581b2031c286550380da01ac1fe838ea41f144ca80920f23f9540609b9242a9ff1e1c421847b08d2002403b43ed83ae0fb2a7ec2ef274d53ee177927ea9f31d9c13454f78db21b7411754f5858653ce1a194e9879e0f0a98ec0eb03be06a42bf933f263a53a2a78c21329df0bf4134532789f24c9c42d54ed819a032c3a586bca9d710e477154e9821606a40c554e78e161d3aa72c2f301d24a5aa71c0a9015a53861e891bea9bf15fc0c652f183ca0bfc97854dd83b6043c0b454db80c6078c3d054d98a56535e22486dea9ab0bd413754d386060b5ca68c2250585533e39b874b1dba10541f753c18b4212642ef4a07a7821c6a4d0ca070de21bb49ac92af0bb2533c203875906262684205899d18f21abc07094d1298e3152a68c68f18f9533e2d38407299b31f4a65c68f18a95326681869717c1531e28186149a031a3c68054c58d1e2f12a61c68f19d553063478b54a82f13b422484a0940f1d6437686ef0de21ba46328a03140e34cca0b8d2b0baa1d443a6840d081e1abc0708d370b3a1bbc3488bcf0d1e33bc281809f0999505e37786f118ca101c37786e90dda34cc5038a030eb21d443a785dd0bb61ac40708d370d1e33bc2818d370afa1a445e7809f273e4732590c3cb282d29fe53f8b2114b604dc5ac4b21826204e45614a7f94fe2c840998c0ea97f01ac0b8802d01c152f62c1887790ee06caa5dc3cb0e6952e6383874ca96f1484a3ec7110dbd476e3b091da8d7f1afc360947ca96b16a430a54738e160ff4a3954b38a5215aaa58c3ab293d52be30991caa95b0d040a08366a95716d42c054a987ba029c17254a787ca1062a52ceb12947440423b9102a9431c04a4fc75f0e4d5276044808d04ae0b9aa4dc861241a1562a4cc1332485525e1668f58a92352442635495811e022c2d18596a92710fc936549181a60314286546b81a60314047808928d513262d784c89f333e947cc81a71e2152262ce9488a91f04dc95cd2b906a1523612682e2a9170cd40988350a913023c04585d50b2d521e3368636a90b145429d5483811e022c2cf9476a4371bf490d54818dfa05840998559241e14eaa3fc515026e51f629d947b86a251e6408886aa6c30224016801d01164d840e254778a461662a3ac089011a0b9aa39c75b0ea151c632986dea73713649cd4a3f811e022c29485e10b35257e51f869112bd51be19482e4946328c43468a3ea4234844468546d86ee1df4461546b8a1a1322a34c5b50b053cfe0d581a51e7d519e1ea940ca8cb1ccc21a5463a4c6058a169c80905a60d52116c22b045a1b7aa30c72d0e520d2436f822d078d517e04282ed0f4151769fc83dd01551d9603282130ec9516e324846ea8b3043c3ce54578942129ca2ac5a102a9514e17d81e5252d514607480f31c71513e379873c80ab015403e544d8cea33729ecc6730cde335a4edc8cb116d273629493d8938327344e0845313b5273622a844f1399512e25684ab1e2951269e091aea88f16a4370875d288b0f4439a5389a71211a2a21d2c10b0500664298018a883413c828864120410dee269847b272e11ba1b9c3730d820deaa1fc2c7056d50f62bf8492a877016c0a854398eba1cd2a1bc1db021e0622a1ac56f02a1507e023941ea8670a7477d5431811a0c2c070542f8212043c782479d80c61e7297fd2ff056d50b6164942b842e0adaa14c7590e99509e31294258e1e1b7aa11c0cd01961d2c35c47f385da0c743f982b685730bb410a82c705715086270863f08d5507e25682cd012e5076943831ea837079c08e8176a5070754941816686cb0cf41ed8364a8334814416541787ea0d0c1e054158b5e029c0e75413a36a1ceaa08c5ff281f223c469540d865210d2a05c24906c550263af8734a80f169439a54058dd64b1a0aac5290b29053e0aa801f029d500e1858410a80303f428553ff8d0218d29fec0a705d14fee340863aa7f303f405653f78db6) (ReplayFast.packedGroup 6 0x108c49f8766a0bf449c164913091e706ac4794f3b9e76417c0d48f489e7706ac0d28f3aa4db1b1c3608556a43b1ea40b151f1826a15e2478c6ef0e361cd445c88b706ba202490688f106a21b1c2ab493f927e1204211900180d6245c4f2d04102fa42b24eac06b201605ec7d549cf8a4226e62d58548930b1bac39d497980da01a475a82fd05f63bcc3a58eda927f108c0348e95084601a449f8ef112b711fc770493f8cda04d421180690af601ac7388d9309ea13c452089dd122e1c6c2d5817903f6081445c8e57127e26e4404814707ae25e4494895b06aa0b3c39a84291d8924a605384cc884704d42bd892908f213d44ee847308f6245c09a8985084615e24c2c06b00d239ba211c521026a290438d88c1111e493c49f85ab0dca1ee427880d7004a26140c2820513720f5c2a48735099a108c0dc80a72415272e34182a3053a18f47618ea7138f084ca7d49c5887e124a4e1c1db28b126de06b80d5083a104246dc05f06de0bec46d9282934f1b94a5d498582f217fa479c095268604ea09ac8f3026a1c944e880690ece24a603488f988f611cc7654767aa8a3b3209ac92911e601b403589170ece152c381856f138a26144db89cb11f2270c2ff888b1112218c8da89a701e2273c8f8952d0bc2271ca42817b026a404480590010c860dea4e7c9d52a2e48aa4d3c8f91396269c06a806d00d601a490e8e9d1d163a54732864306de54cc4e749b7804e006ca81926d2a5e05e44c38151075226b60348ecd08f23b524c3c069135926164c389852a0649b24d6ce5f08f2395a3b3c917135a1d9c4db8161130e27161d189e4936f26b44e24767936e26b449488f311f21d9a809c6fd0a26526c29e476781e2036406a806d00d6403c808900b200217d426986430ece4e648098268a733005c0039398a0270bf417d90130e96401a4dbc9ad125201ac03489b711f239924dbc9ad122e26dc0b089c4aa6754dc74849b7935a035406c80692a763a6c4db85f52a6647c2a9dc9ad125223e24d6c0d51252245c47980d92a7e26dc2fa91f12a0649b44d6952f02c20e8c4c2552f80d601a473c84791ce1540e035848508f6413c0be90bca4db01a474e84791d293f8637f91f093f30f444fc499d88b220e43c14929922e009c00d953b0e4a26741ce892902a227b2516ca2d08f612047f04a2d80d2395c2398e5493db01ac034952e925301aca9d872500da26741c783df2a061d7c47986e101b203542b785f513da272c4e289d52576234c447924f12520f5c9b449eda2ca01a423d8ed2933b54ec39288f3133a55144f6856f2a761c943af86e101b203540358987138a058481a85ef0b3e47e44e5806b125207ec802499d93da15bca9d8a03133a0584392806b00d239b24f6d53b24da1a0439289d100d227b451684531d9549b6479953b0e4a55144e8415982ba0564936554588f612048aa5543a73a0252a9dd53b2a831c141d0949eaa771d7ca9d83ab2a8154fe034953f23361214777554191e601a439389b722ca54fe23d84791dfd54f623d9164aa77261ca9d806b29620eac4db9034aa7705844e287032961544609b8540873b1c141ce9510a71710e49c55539a5c20c7aa9bd2fd0cd1541e1ef8398936f036406a8703136d487603482051d3526de37f85f491e7036406a806b00d223cc48b95070bea15bc4db921d2a3a54bea87952f1ca201ac034953582f239b2a97c06b2a1e54960348e8eaa3b009c00d814d07b60542a87d50f02fa05fc7c6550f9f4a05ec802521d91e6245c06a80d92a0e17d42b789b7018e543c286921c92eb09bc3d78168927725d4a91893aa43b1c9403580690756487474c95199cea05e472d550f804e006c1ae8150a43b01ac013801b2a4a40340bd95191f5d26de06c80d50be617d42b785630dc2543c39287232a3a0eac90e806d2a5e549486290b9215e421c4db86431386273ca8689c0aa4b01ac0be952511f154be0348e991df63bb4771847511f1547606c80c7243a141aa83c9172a3a541ca9a87230e4a15bc370952f2a56151c39a55358e4a15bc0348027003654bc7778eff1d3654ac1ae8ee5029611d41eb88f8aa5f54d41d5952eaa6b05f486390bb08fa27140b095338746261aa98c17d21415476a8e9506aa1f0364063850d2a1d547648b80690dc20364063802700361c94391952d1df254aca8e8506aa5b0eac013801b2a5e5464a96552f80d64164826900f08fa23e2a96c17b02fa3ec2a95c06b00d239dc74d81791cb9549e769903502f63f5aa8ec14d2a460542a8cc3a902a1504ea098888aa2f27541f289a6aa134a4439f5435879610ba948d29111a52796036806b0e0a266e1a1839492d30f949158963882e23d641888d491e71bfc3ab95090e4a0ea4a5883a312d2258c48588f511e623c40ff88e9133615bc2d689e50bf950561ee941493cb0cd406c80d500da01a44458893101220c41a8834f025208c41568317082e0f7c3a885ef07a227924cdc8f1066a009c00d815111fe17f44458809069e0f444cd890713f3168c4f2c1990391266e11888630a2a14e4318951c92c725a44b1950907461bfc39294b1075201b4034802700362614a8b820512e650d44fc81512a32549c4f28137133639743a5866893f30364063806b00d215bc4fc81610a1a39d2a1ac06d00d601a4013801b1cd205e40b08e4d286a))) (q (q (ReplayFast.packedGroup 6 0x147e05c80691d9a3bc4392864b1dde183430382331b26147c504856d1445147e08880b900d23b3477887250c963bbc74a80f5046601b475a806b1ce2036406a805f0a3e0dac1b8836d06de1c5476d88b9117e22dc431884b236a122492489430bee238448189790e961d2477984d7131622bc21e898f06be3aa4027821302b1263e1fd83ac931701b430b86450cd628024a1c56d0bb227c4a428a168a3f01a476680d901ae0354013801b0a3e3b6c4a185f70ada05441cd83a50821250e2ec87492a36263a28fc0691d9a0f7c28f85d9131e23c6385951a8a3f036406a806d00d6009c00d85f70ada158c0a883570732262c4d294051325044605c80691d9a3bc4392864b1dde3a5407a806b1ce207540368eb500be17542e888f10a3e282450586eb258622e445b91b50e7e1cec17d836f09ae4a9494b80130222044c95588af0c8a09ba28fc069017201ac738806d1d6a3b343258eef1d2a075407a8ef10e4a17542e882190afa056c0b0851f134627944de81f912860a8c14e8ec51d520bbc10982670fce06643df818d1d012796034839f1d99147e03480b900d639c40368eb51d9a192c7778e9503aa03d477887250baa174410c8ee10dde1c5445b91b5241a155c28e80691de201b475a8ecd0a3e0bbc1518ec48a3f01a40358e7102b63bbc32585d50466291c0348eef11e203d439d84d70a3d23c6034808701063bac2c78e808a3f01a40358e7103aa01b475a8ecd00be4a5c06192750a3e0d7c754804f04261daa28fc57d00d201ac73881d5004e006c0a581a303160664740421980be235c48d8903123a1bbc96188b7236a483439f873b0aae0bec1b784d70a3e49f205cc64b046602e4036806b04321204241847713ca1b942b685730b4a23c48cb9117209642e4076817d03aa246c48186ef0e2a22dc8da920d0aae146c48385d5123a54cc39f48f180d6182c3099165209a42ec0be891b11e2240a4f2c4770902279430586110c26388c51149e580d6009c00d949b209605440a690b906be068c076817d03aa279487742198c9608cc10c860b1fca55148ac4fe58466192c10c860d0c0e394e013801b1ca61b94730c7351cbb0d741e8814a9ca7009c00d951d26d605424d9c0ed00d6410c87381d513c9154684f847b2135110e856847b215d0866858918d01da26cc036806b08f611f48c886110c26394c2b685731206235c48d9195208a456c889846708c61bbc2a88715116e086422182ef1cb70a8c89f4e539c36288ea8e873493cb4aa496f49b380d626cc23d89e4936726cc821817d215d26ce305904502fa42c24cbd1590c16456a4c3c0f30c8d25ce1ae87348c9702e450e42359172202490f4233846601a472b806b1f223eac0be8916846708cc05c82352a0a11ec0358f93121605f47d74235846611dc23d8234888303640638508846b3f943058fe2846753f41198571026908cea7e80691cba02e42a580690abe158ca67806900da39340358e471ca2035402f88e31216288ca828e5b130e134c23c94332a1a545c48787a11cc2200c92f84410c96118438a88c10f7206141518e4f053a392c11982131366099c20a836b25fa394a119c8e300be104c1cf83a5063a265c4b98233046a0562220c8e30882286aa8bc06901ea3922a86c06b00d2391c0ea8e48888301a4728943300da39340358e471b02017c48784411cc20ccca3854fd80d239748f88069299f182c516ca2d1cb550ce034806d1c9a0bbc1518e4e8887075493f42198436086441a4441a52e4a5423880150886110495283711119243e32482fd252e4a54238801508861104952837106da223638a8835116d02e606c80c700d217e421194fd0172143472d484390864a548eb9297001a059205cc5f929fa108c06c80c700d202e42868eec8173108ca7e80b9111a036406380690a1a3aac77184752865236623a8ee2911b0364063806929fa108c2868ed0817353f421181350172180c44688bb0f6e0614a67866d08ea2364321891b122619d438c890f0dd25432a67d4fd026a108c05c8603111a1edc0c288bb0e36246a05cd4fd01b2031c28680b89c8b187c31b48d980da01a47594821804e006c0a8814d0dce548a05cc06908463be476881351dc610e402784751df6208405c82a31d8d02e603580691cea07540368eb7042603cc05c8646904301a4040808311ae391474281fb03722362323c2ef00be1e6c3d094fb0ed2497c32586470222044c133883502b222dc38a891a817301b40348eb705de01ac73a81d501b2035402f80b909c2119426c8efd04d23bd43f387eb0ed220840878e850b1e533c2f954fd884601b403594fd2a5e54dca8b84772a7603b4a8291112086084c0be92df11ae1e041519271227a0bbc463846504d154fe0419278aa770364063850d215d545e06c80c72a2e143485c55178cda04d406c80c700d61434825817d2a2e246aa9bd4fd2a5e108ca9b8477053a0364063850d21dd54de21180d9018e54dca7e829d2a5d54de28690e6909f213c3f3553385f64c0aa97c4232a5e54cc24180d9018e14348c5553381b2031c2869198aa5f108c06c80c708ee11f428691928cd320241aa46658cd21b4c33254fd884653f2a96d02f02fa4262a8bd1f30e35540e23b9166a9fb5414a4dd16328b311dc8ac5343a9fa4a0e0088470927f0704054442380d2) (ReplayFast.packedGroup 6 0x3bb425a84cd13b92376034806b1ce216c432589510c2a3bb43b084d501ea0a741518ea91d8a084c17788dd1db626941b5839b04ce282c3f381a30f7e06e4a1b8e8092a3184c39a464b9316192a4a6c06908fe3bb4309895a86b70d840a6835a8e9301b43868666829b009c00d86110b4a16a40a6882086b702e41b0835b06ba01a439a86130a3e241c2aa8748920f01ac0348e6f11cf11cc73a4749817216c450189e706c20d74214835b0e6a184c4108027003615b40a8835f0c721c8c26f81d9120e239c3a4490780d23b9c77182a30d0603d44838ec30c7a4d0a473c0b90b62279c1b0835d08520d6c39a86131042009c00d856d02a20d7c31c814d0ec21c8c26f81d901ae031c03488e712520cc44838ee329d63aac7638213009e261a483c47301ea272c773482180d228b21aec069004e006c37386e502a236021adc06b00d20d741ad89431c8d0d760348475120d0d6e034835d06b60a744a88e5e86bb15542d887330e5a185426f80c7003620844a682a328ba12fc4ab896d06ba0704505496d83b201a402f94331c9e3964079808724ad255e398872d018e006c16294e2904301a472f8ee71d5e18ec1ae951d131615b4410896d046e27f24a6c94d054601a44a18e4e92a30f44505494d80d21184476890792863952476c3cf104325444f3856d0c722534229895688c301a41e683d11416392c1668e3288530d840368069004e006c75a8eb11c9a3acc2398eb70c22184c72e806900da362439a436180da01ac21484610902120c1b091031f82408488b8deb22321c94a8288210c2642140be873500da262c14e864b054623b48668f57059a43f21b0c4610086120c21480b9120e25cc2fc86110c26264c0ec89f11fa6381c39a8a0114160d848ea4a0b804e006c0a54a0180d640c40768a0093e303b430986110bf201ac013801b13e238947f5904f0e6a0d740a58a01834623824f8c0ed0c2618442fc806b1ca636f47c88735079e23840d180c7003602a478b806b1f2205f450080ed11c24c0c0d38fdd07623e724c9c02700363eac84d8dd31cc125cea82890788c2120c2408429017216c403591631fd2412c8cc81e30e4a0a7415191431042241c2bd85790a8a279c2b586390e1a1a0a48ec36f1151241e17780ef00d6412c06b80d5217218540be88a90ec21d64981836b08224602470c17d11b74aa403a4821804e006c2a3814d0b5215ea29ec78100e91466166809688c310a480044418c3e18d2214c06b08ee1464a96853d0a3201cc23e847b08ee02e426f806d00d6110482191111fc6464c0f185550e4a1184470829d054610a2220c51908ee01ac2208f8f02fa3ea2220c53d0c2611042d385f90a3201c423e84770172236c2aa8a0b1041236e25484df00d6411c804806b00da407c483805f004e006c39a835d1316052c32582a303763cac8148ff901020bbc93c453d8a3211ec23b806b2a7605f4a8290428a33110423e847b08ee02e406c80c7123a14f4a4d850d0aaa137c28c453d817211dc23d847d088224742aa84df01b2031c28c850d1fc611dc23d847d01b2031c05c84df088224742aa85190a1a464c2d8890313ce236c51145199206078c2fc85710ada246c47f871b1172218c29e85190a2a05942e488870f65236e48389e700da01ac386856b0cce151439288db13e2246a48ec0d9018e01ac013801b205e37148218f8f0a1a169c309891d288a052a48ecdc512e5236e013801b02a215dc47f835713ce1c3429e85110dbd110623d847701720364063806b11b6110448185551239110623b847b01b2031c0358441123b1424821444180e6236c50b891d0e4a11ec23b80b909be01b40f1855511c20a741518441222210a6873913d042610a248ec47b01b2031c284949a91b711ec23b88db01b2031c2848fe291b702e42d8854b142e11f423d847709be01b4035844122b2410c888872503c611842bd85450ad61c4438490af00be03b40be88d71236236c4c9891c94471c9434189b3853a18e2230c47b08ee01ac8219159004e006c2fc856d029a05440d1835f215e05f44d9442988521184a7d4a1788fa11ec23b80d9018e14248c94773879a0d9a323c06b00d207640f18e6488530bbc077847d00be268c94b8071252a191c238801304c64a92213c429084d13f63b984fc941728742b68a029413084c1334a0180da3f0417782a31f9527c63bd871a93cf01ac36c86d30ad5279606a802707a206824edc86b10220d524ebce511fa611ec7ea49c18ef614e24dec1ff0c09269606b80d50ec21d6420849a381de0bbc448879d0f02001403a4993921e206a4c7ce210902385a4c5c02700360f641ee814a92f3085c93f493f85ea4a6246ec2ef03aa017c1b7841504ce237492e48f193b64b0a325c0c7003624fa119c6f102234a8c90f40b98c9608cc03480b90222182c30886131da601a46cc895a822302e4034811111e23be42398ee491e308cc32580b90222181c30688f108e601a47298eca92b7250c39a4907804e006c37389069287009c00d8e5c920f1b940a848f18c9618343038233017201a4013801b1b2e398476848d983320d0c1e147499382275c22889e68a3f11e446c4111817201a4776895b0a3e044405c80691d9a3bc43928eef00d639c406c80d50a9617dc52086ef0e2a22dc90685570a36241c0b088f11325)) (q (ReplayFast.packedGroup 6 0x108c48588e30f5a4dd445681651d920dac22f85551da6098406187db041e082c20981a3034a10449c08e7e84c3235c034806b1cda04240368eb100be0bbc1308ec10ed6012c14c8ea491c701a40358e6d03aa01b4758805f0fb24a5c10582fb05ea069476489431d752376034806b0c1239b40368eb104323b2c21c88e30f663a3c0ea95050bf2182c46e8ed291c701a43048219017201ac73681091d1e07540b2854b0aaa47c4034806b0c1239b410c89030aaa182c76946098c1203b410c84772131182605c803f0c1201d2470c1e311bf15540b246098f021ea410c847b08ee02e4035902f021218244cb90990aaa22aa304c21908ee11eca82915889230b34049444583c6058a1b8c3710902120c8cc4371a31612148c7436d8906385a10cc8e50432426c1b6909106e20a8c85e436d817201ac10c900b021201b4842909b025223944ea81c705de1e043f887a926ea429c1b684451e923cec1de942d2119111605c88e50432426c1b681a3025227540369085038e1e2440182ef01de031c00d80a9058a0c7a1b8c48321590db6035900b021204a44ea806d210a071c3c087830f4a1e3c077803f02760db485c90ad0906113c22690bd012a3d2414e907b0eca021c46f84bf216d0db6278848108850b6e1e881c884332394035860904320db416d81d52096120482042db91ca02e40bf80ed007e01b40358371222e412c8a1810905b6071a1b8c8e5017205fc076803f0846236a1b6c21911ca03b405c803f00d60db4211837112e640c21b8c36d084623942428219017203b401f897306e1108e2fc842286e301ac151904e86db086430488e5017201ac82581d5021205fc076803f00ea0b6e47087810f0617e43d487a5115604ec2a585350ae9086630488e5017205fc07680c700da01ac00d81a30356069410c911720963df483881d501520b141b682db05ae43bc89592df04260bd497f436d80d6412c0369117228625b40e393030f0246043f883bd285644aa10cc8e500d6120482088e5090201b488781d5017204240d188e50902121447481ab02fe03b401f805f04323da47bf82a31ec625b40e388a926061e043c1837106da3dcc3d483bd11563d6c042937312b6224428e84910c3a111210cc2190c12239405c88e32a8a121424082a3231d238e4c3896d018e006c05580d5004e06842d081d5090205fc076858f131e44ec8c68735115217ec26a930306d6243c8bd89a511c5261e063801b0156035401381a10b4213124b6c2ef05f60bd489b83bd2245243e0ea817f01da00fc02f927691d3069483642198c12239405c817f01da1cb4399890f0c2a23a44b681a5130e1204242821920d9261e7be88f320e125b6304890f0bf2239405c80ed007e01ac4b6904b12e70754470496d91ca02e40bf890f0c121ccc396861511d217e4076803f00d6121410c80750f0e1f6c10581d503a63fea10cc5b100da01ac4f288f30ba217547ab8f2d1ed23dfc0ea8725043123a647280b902fe06ac1e888e890db1bbc4368556921f182448788e5017205fc076803f00d601d43c087bd12da412c83881a5286d25b647280b902fe25b2487c8e5017205fc479890f1efa25b6211890a921f02e40d588f3121e0754472817f01da00fc03689370846445c1db83b12256460417a9302926f075407688e0921f02e4035904b1e5a108c48748f3818e006c0df88f2921f06ac1e889368c1301ac48781d503a6075c7fd903b0762243c0ea806b03b241346e386092a09243e06c80c70a1a239405c817f01da00fc4b6890e92a318444a8496da5ee1f62487c5f911ca02e40bf80ed00da01ac10581ab121e3d5c79d8f2d12da0ec41db8f7326c63d6a4b6c0d50346009c05c890f1e7606842ce81ab1b5a2542487c1a5034603540638027003602ac2d3890f12da0684063801b015612fc2d389730d9e182c2c94973818e006c05585a712a125b66e68950884717ec21149578356255a4adc085042e1da24abc0e701291e9e09d87a70f81244e026931c921f031c00d81a311e70f3c05448ed83564d12472c06900d639c405c8e95104305e448b464b808a039c47943618c6a053636c854881730364063814d0a1a02e21aec64305de03cc9d384710022005ca7d40b986c201a405c8ecd1d9611cc76840b986c2053405c806908c20d7477685fb14390d761b0882106ba1c9405c85b100d605342bc857b0a8a15ac38687090c9611842a586470cda01b403484df120e239423985fb1d663ba43248a1a91cb01b4034805f1d6e3bf43248a1b122628e44728203121d192e06c80d70d75118603484299d263a642398e9486bb01a41ad8ee11dda11fc778435b8a3e3b9c2398efa829b0d8405c806906b610a474a80691d2601a423a8e9d029a0a8c746414d80d201ac4ab8e650aaa392423a8e9d0c2605341ae85b10e6a0a74325846111d9255e23980691d31253604082ef01d21e8a214c35b06c254921adc4290bf20d8405c806903b20d6c6c68e511d9a3b2c26f847308723b4430888dd129a39043258950929b1e5c06c80c700d2017c04080e700921e8c17d82f50a123b2475d84a9012a069c4a1c3bd1cfd23760348ecd00d639b42aa84df01b2035c423888708e2173431e86490e6e1aec76b435b88520d8405c806906ba05341ad8ee11cae2534778894311ba25440348e431dc2) (q (ReplayFast.packedGroup 6 0x144c7444c878d1a321a64ac68d19293b8e90988889d8304cc9634ebb8d961cd273bc5131ced39663ad8e589d5f1b84a04450f8a1e1c6a74dc61b0d361a2a74bc21f0c713a4619482e89d17035c01c4e89827239da741c67d0c6d39f63468d689cef1bbc9294235846a46ba739c2590c7139b65c781391a4939a690283509ccf481490f4a59826e04e452c4e65849a18ea731c24d0c6d398612682e8953f07ec54f4e5d83fe06c2526c2051499392e7258b8a9cb7394c6554e598ea61d4438388fe9caf1bfc3a84e5583fe32ba729c68d1941393619582e89c971a345c14e498d1a3542723c68d1a31390e61b869b1881390691e853a9c7322ec3e64e3798621a3461e4e3581e24c9a120c24f048137ae0ee926e9b9b045497d4dc789da515a476c0e711d9371607894fe9b070204a724d8180ca514a1bdc0f106f535de0f1939499b313849bd46c989e21b2228cc0470a31147e23e851e99a7077ca6f4a478dca52da520c4e128b519be337944c947303ac99f4a2d8a2652022c4c51b0b11288e1e893ec943b05fc9764a1b81ea22f245ac0f31169125626c849491670be445948b180ce22c24e5c5a31395265e2cf8996884707ac211494383d6250a4abc04512ad24a62d78928942f0f949154a0b83e24bf24e6c5a31399280e08e9376914703944514a018796479a4c3c75b130d25ce19f897293fb0f64a4e49f583d64df20e1c057038527c63ab9216936f26dc4f280ac93db016412e49e9a7e2128a4f2c0210046277616180df0941275632488e4939706642cb49c18332165436e83c6936f032c06682c3006e12824d9c4ef061a03824d6d20706a1269636b83c08ef71dec8d949978332154a4c5c6811315264e1a1839093170eac7f0498787fa539a4b9c3cd07811e663cc800300224e2249dc891002211a2135d39904d5246e36d8666922f05f4a99490b81de2392483c6dd0729240e19f83cd07851ff616387fc91ff13b4479c30d0d6d23969cc94f891c713bc0f8874b0be5236e10b94d491af17840aa48ad8eb21d420a9c05b02a520863b88d630d26340a3b8c68f0d1a33fa3a4c6f90dde1bd46bb46c988f60dc235ac3c705aa47a2359ccd927b2334a323c21305f6099a2e6c0f9270d154e29185948a9b03ac26b8b7e8927189c01c44918dd6479439d446388220f2c1e34427844a47da211c4eb0b1e17ca1adc11d256109861ec9514843707b42084219843a09fa106c6b301be1ad20e3d2d3031902e632494ee8037006c1ad821901b2031c286842280bf16bc0e7401b86b6098410c80b908c6006c23b805f12a201ac6e2405f8c1601ac02f81c703a6075c0ec8ffd076240fa0e3c06b201e077c0f28ff70762401a02fc47700d6402423e84770c1601b4035805f01da05fc1069045203e411c79584df054623cc8148ff905de071c0419254841b05fc076803f0bf206ac46d401b88c6182c035806906b6086405c8d831cca39dc32389510036242c1068e348037137c0358069018e006ca2e88f31cde12a425f8e63087239cc08581a50afe124c935818a841b01ac034835b08c6360c10c826112a2182c73b864709be399430885f90172011407381ab092239e41e7806906b601ac0368e690432190c26f8d8304c2035c063820d1cce271c735842706610836034835b00d601b473482190c86137c130805f052a39ac1ae82ef29f6154c2a680c324f60cec10d86c90fb61df4106841506ed1246034806b00da39a402f82a31cd60bbc3cd878f09220a74733446386b6108c10c44618f221f8411d442380d6241c23b847b20850d6e10c835b08ee108c410844288470364063850d01720d6c0bd88d7043211f423b803f02120984036805f0c1611840ea84232226118c47144238bf202e41ad817b043211f423b810909be1554470890308461ecc2b888ff110e246c45685c888c301b402f90b1210642cc0f184df0aaa0a8c4d1908e86b702e40848261043204a40368069122e05e43a4835b0b9a1184309860b0c22361474988e51d16279c21c804d08ea3a344b982ef0e6a242c4d9877088c302e448b817908c11b3e36786cb0ad517363a485770dca16942a4852308c20364034802b0c26182c74d88e50aaa3a344fa873513ca39f42bf8e97093e12fc71c94510b990d6e3a4835b0af11d26034872512e611d4749435b82520364063835b0af614842a485ab0a0e11821adc0d9018e01a437087250e4615bc09a835b0b62141c4f387491275253628a85388b9b01a40368e8b05de020402f85f912a2182ca9581e309be15544a692a5110e0dac1b785cd1d221cdc4db493b80da01a44b9893b0c863a2a49dc9e9026e04cc49d497380d23a72304c6091181208641080b88eff1dfc39d48ed808a23b23b8c06900da3a2c02f86830c7a0a7474482130ee125b6305895b8afa17ba4a1c58f0341243e0ea80f30f39242e0418081010a01a44858e37076e38f2485c083010e031c034801b11e6517425f8e828ff30adc3fc945e91d31b8c8ed48e580d23a4c23a82a31d39238e07692e711c2396c8ca48dd85e62242231c1d501da04240e382ef0f021e143d492711156119c23193a4915b1c6c28a89c08c13223c3024261817204a44f68260884715b448142618c1201a446e8ed1135a086426980b900d639b4084806d1d62035c06a80c700be3a3c46b81d501ea) (ReplayFast.packedGroup 6 0x61c6bc8b8b246215bc3e98d3715f6224c9fdc5bb249d48c65c581b103f62bea6acc59f0a46356491894d527f54eb66b887e9132e167c9be94c91aae167c29185491af62e2c375814b29aa015c31d84cd15f619b427881fb0c121c5a3f4c7e9275a35c2a24c80910dd4eb69d68d79257b3fe495e53ad9aae351c2468d791af63fe42b785b51ade337c69b86f308ce146c8d38557272b21c443d53438eae4e5295ec7570dfe395c3a6840927591fa63f48d709de7358c33a8cde9cb30f2c72c875b289135c66b1869517c11fa69a18ef30946129406e8035088e11241e586390c6a08c4336829d053219f4a9d85ad0fd206841fd91e906664af496187170dda35c2779c5ab07963bcc2a4812929de538e2d585490db6188c2249505094e045c06e84e52a1a0682779c6e50b5652ec3ad83cb0db21b7429285210c6a129c33680df28ba0f041ef8ef2a687538c25184a501be03742768037006a111c22482c32a761cac39985ad0c724d0c0d0874d0dae47a2a77c63929de18d2a71c5ab29c6129c22384492a77152431c8635025253be118866d248f491c1aa54e38b5613942668497019a00ac372808f2a761524094805729de538c054813f0372518401c553b8b561394266802b011e1b6431c8059048646b2a9bc05701514d3619a86390c6a08c4336934caa5b05bc2b553db917220249ed952d0d2a54be5d4948b14e554b6638948b15d940860fd81b09cd339748108e690f992ece34a8bb29c7338e40d8552b82e20e62a92c3e5257533de09881f919ed548e38786270dbd547602b80fb0151546e21383c0aa2f16aca8ac0a3099954362d584cd03721522a82c3c707860c2c16154ff866a4ae2a7ec4f50bf953e61a18a469dd307fc77449ad866a04c44d681b49cd31b0473454ef8da61ba431c871904623df2a75c70d0dbd53961a184030781537e07989c698a31a3c62854d783fe529aa6ac59f0a464f7e02d8548a49349240c393dea99f1b841a187050dbd5176a2e82c2a96f10441e0549da3e64b0aa4dc3430791520639984cca49b16bc926545f826e14eaa2ec6231d2d2f0e047848d1172230c43c88312756105c0c38bc2a8b7234c39dc69b0de61cea922c335115e49125ecc27b17b1514e09b901ea8a3037c01b82c2951304cc544544d8d961b34330534383424d0c1e2544987f62692a22d47b0a8150e64428844a86716ec39d542d8e0a0e841c84d1788ce19cc68b4f63833a102c2ca86d50ea1345e38c88bf112a193261cc3350df620d2619cc330ce230e25e4cbc91ec61a5468b4f638d222f265e4868d179521ce447887310d21bd47b1542ba70e0b3c20b4f638a2616ec7b1540987a21684a02c1990b2a1b6436e91e90c714fb636d91e8a7b31c3c1ca53cfa79e1a349ec53cfa79e2e029f5c13714a54f6e588869517014c9e99391aea7b31a5458853cf8d222c329d8c42713254ebe04881b6a74b51eca804c2f830e06c25cec69117a52e6e5cd8b9d0d2a30ba53ec1ff03f229f29ccc3a30e4d2e6e346869117354e5637f874ca70f0cd41a749c18b460f444e04bc7888e535a5cbc68f0d222f1a4f2c3cb1d5d2776348868f172d26de4ee89e5136e0f440cc815103992f0e1ef920a97832f045e14cfd87960d0c1fa83c297b31c3c4c94bc397b21a543498bc297b32f6434b8cfc9a0b2f8c34b8d0497831a3c346869117812776019803513b9301e5ce8697180d411609c901e99cf1a3c3468ce6a03f1afc8224cf787ca407a67accf51a9e1a4c67b4cf58d1e1a3467a5381889218a29bec531033e16529bdc6d714014dde27284a0a6eb0244174523d880e1c2c3a8453fa47a14fa919c5bb24654dce3868660a6d70d0ca135363a6c630bc3498c06969f1a343478b4ea6c71a3c3468c04a69b4af496152e5a5ca23529a1c1a1269926964d28750a67f1f2c4155327866a4af298ec13927a94c0e223812523a6129a97fca3d0d1a28ba97ec7090dbd4bee272850c95c707fc0fc8ae29d230f5474852f79efa1c62976c13f00714b2e7c7881a9de735ec6a38ef31a6d491e923871aa55319d46005299894e139426652798296152254fca9f167d49be06e8410a4d707fc52f474189da1d04a6b84a6a4bb07e48f852558b564f3a929c3d51d5d48c62a49217822e052a90accdf0d1a335a73ece7d1af147de3ab8e56a3e30f94a2451e781ba05ba8f2c87927b5462e01a802302a146063468d42a27f1a346b54353866a0d4a866d1af18f900ae01590cca26f1b84a1c512ba5961c6288cc137258d444e37b83e50e79433606c84a6a16311242534755880e1d52853c7592971223630d86ed11191d563858754a11f1bac9d88f72a107488439e507183fa4bd2836c393209f079c08e81a0a08b1c6481fc8b91012218c720503b8d8e14ea814d2bd0e3540869d78e5ca03f1de490f500f8cfa18d272cc3fb1cb1402645d871aa00f14b408a856aa00307fc0db4ffd8d0239927fdd2311ee53fe633d84409fef1c947474e61865239827d8c13903fe3ec27f5c7010cc13f9634d8cdc9fbb1a6c6a94fcb8d3634727e0c139026e29927c8c447006a1b84381856b29b20d0c0b74f8f8d3630da7bec66911713dce28a94aa9ec714e42ab84730bf93cb629686de9e5714549d592150a713bf6296816b27d53bce2e188f094a304e409b8a509dd3106c59287169d13))))) (q (q (q (ReplayFast.packedGroup 6 0x54ae34091d2a9b31a04a64c3d1247d52ae18083c0a0530fec814546989d61282a28c44f23d947ce09b9484a3d309d433351e5843e5322629c5b10ea1301e102841a85831604160858690cf16d48f294aa90ab21544334ba397461a5c3478ba89747314c3488ba2979747cc38c4bbf977e1a5c3478bca977f33a43488bbe93bb277460351bb8a2a46ea80fd01f23d218daa12c6e30c3e5092847c48f211d4fb628a9468a53f188c3109450a45b17844e6520f9a421a445e651d3813a15ea866c5af0046028c94c49e7832a06440cc808b0c4618848e989e728a1407e36d86232a093dce27585f4804b022c012953a9d2f482c1e04e8b8b76483a613d54528a13086045802f2a0900ae063802a93031bac37886ed18f503660b8838e80570364015850d0989035631182430c71027606a809d0eae25fe7d88bc49197304c2d991e48ac713ac2769342813b16b406a8e8b013a2f12160c1872a55027606a8e9707a215e404e8f73058102764e7813f0e1214842d691f50996027428680dd0bd254b2160c639058246aa06ac2c10b5a0f4406a85232906265c0cc85490b621664866813f028a051c27585f50ade158c9f68bc52a0a126c9058981119625fa06ac0d5203e2f1260dcc1b184e16cc6104c1b8b7616d460d501f8b5a3ec480f922d23ea132c0a2809d0a1a1c8406c94d90c6903565e28d050b5a15e429085491f621d8c06a86350cda18e416081470cfa4a7a06ac5ad0a4215240a294d9004a035294fc299053a10ac1ef8c3d2596310206ac5ad0a4215240a2813f0c46188494f91d301aa279e2f989e6aa8b035c161553b87860f14046920aaa5716c49bd550d811602341e254e38a424bf2a28c3d1241600e40ca9504a4170d241a580388e87022c04481cc858316b416087431d17148ca418997033215242cc813f028a3a2c5e247438e862f12814c3c50786023436b920a8e87543416083d11f621d0c3ab874528a240a42bc54d98b5a188494f8089253140a62d6854927da0f4481481b92a5540a637184cb2532538ca6c86390c6a0ccc814550daa1a2f128f3c4a323ce15aa9bdd37b27fd546e1fd842eaa1b16b4a868549027e0b0474b83d11f621d5c2bc870927da546ca95d50506661b6c31c8635205308c433690291a09546e0c8952caa1b2f1416085211f621d5c2bc5299a532132aa77c0fd0a193a5e1e886e30686101c38589b707820644a7782c31d2e08b2a77c40706860f04a5080df061a1d542b285eea9930c0416154518a425142905c75b07f6482c1e29461861a1d3a745c19907a23ec424d87430e8a5184745920aa98b112c01c54a18686101c385951b0731514636e83c1078607aca2e80df0bdd50261e09405a3fe1b7a9ffc75b07f61d4274bc6dd0db2101c74b83c085834f8c16085230b5a06642cc899709d615241e89483219a17d42b193ed025215bc682950506664ffa465d5050db6126c31a80390cda035c961920b116e0f7c46553ff8dd64ae29f6c6e30692188c36f42c185824f8e6bd869117cd2f16a64868f0d222f123a0c4f519bd0b066ac82c11a0a1d0495ecd470d222f423a0c5ad0dc60f4439a922d028a257c2da87409a0b35e43488be4972f2e5c6824741826a4a7c9ff42c19ab21d042d683d10dc61c4c39a8763257a0b049d8d4c9269b1a3c67942c18b5a0b0426552ed8d222eaa508c70f04f6187c33e86628583028c0448a1105824a7c9a68c6aa57b16b41e885b50dd61c6445c88b7101221e48da873f07be3fe42c1818707861b7436d953a9ff314443638ff89ab335646ab496392c61cf294fc5ad0db2188c31092ed0a9148fe31a93ed0c750b0604485ad19fa2c840dc945d0a920b048d6522d8a921c849f1500f8c3e403a3a0c3d1011e1d0427584230be6433606d81f124151d061a687409f631b8ca704e69a2260f944b147418e82265c8668e69203e5312734d0cd17ce43343a089970b5a0f443718be5253e39a45d58fb1298943363488740a03f16b41e886e31ee61cd439086349ff716ec2484ff9a47e1522734cb211cd2128ca2884a49f634d347b9c6d929c539a667e8b2128ba032c06f84a7088e1434a864d598d222f525e1c70506860f441e083c3084e06440ca952a958f19fca5049b78686101c1e148d38686101c1e047418e8235c23f4c82b08351d063f4874111a64af46908b8b208a35e2469d4c91aae234c3a087e90b4234846bd89b71af23fe410689e517162b1c65581ff246634dc0aa8187029e39747d88fb50fa21ce491649b79a422b1c80f48d38e821fa42468d571af634845638ffb1a8d1d063f483d111a61d042d194048e8353241e886e30b5e1cd469092bd0dc635e46a389b7094e111c22486350c7219b4118902906660cd43a0875518f926de72c8cab17c2037c276875518fa433445c8bc310120b3c9c348d38fd2234c2d189c1281226da469c7e91ab253246ab83d10dc616bc39a8d2111a61d7c6bc48d39af61d8c7fc83d1091a351c6558d6f0b6a3dcc379887d11a61cfc50b83df18fa0d0c38283c3078206440ca842728ba0e6406f81711f22129a6acc7e91aae12346908d47211e35ea3f4cd710fd235646ab859f0a4639644cb8595030e4af45c58d790a9204a47348caa9ab335646b853ad96420fd49d8523182620d526accd7b0fd2148c2cf85490252265c2ca93ad1ab2) (ReplayFast.packedGroup 6 0x51f62d1947c82b3018c0ac52a185de4a8293ec06324f94e3e0eb938e9087018c421528b8c924a2c05c55d383aa566a9c4c481008601da6e2c7eb0f0e01d400382688fd305f46e2847b23ae22ac00a800527110b4616882d30fd10c96196832501c1571e3ac859d2b8d395e37f874d0626395aae8c05300f9502e1ec940aab9f1c1c358874eab9b0f6439a55cb82624ae2ae4c4990b25501e3ac9406880310041ff80e0ab8f175430a551b8796546aae2cd790d1e341aae1c08b0112072aae0c089011e132aadfc08b011e1662adec16b072956ee1c98283073156e626d857f138956deac18f2ca6971b5436b8126804b0f44045808d019e03449a58024ab6b187c387827b0ccd02b607c80acab67188431a556f8b4655ba735c17f02f239aaad8c623048609cc1a2822eab5f1efc3c155ad8cbe1b7aad5c3d7271955beab785990bbe07ac07055a98e1e199aa36c5ad28da00e20e6c11b0399569e0e781cb022e50eaad2c039032a54ea69ac52b08951536024854c813b1c4404e47498e9234d2924c5b52491568e1c286deaa6b17440aa550faa1e3a3ca9a8e50ab4314942a45497811602341e351218e5a073a867d121292e433aacfc1f10785567627385f4aad31b54333547d832e55a251cc52928f90e76064839c904f079c0b84825809228e2355c6ab104e2092acdc10902c956661ca83912b2f07b40b847798ef20d3a610c0c918414f967b98598831f063c0e451438dee4f924e1c555138544f624d84c4872f0e5c1c74ec79d8e44f423b91428aa315447475293a70e4a4c9f2419383261652a36c13f032a0b6a670c6eb28da48ea65ccce10d1e32e2acac70f2b061b7aac9c3030cc556461ca958f82421b7aac6c479090a3b32796c7111e59562e31b86db0c42188c1b3813d0071560e1a29582ab130df436f55878ace158436f55858196033435e5583868e00e2ac0c4e70a0d1dfe375877e934701944d1557f89ea18121b4c14706d155f6388852d068e1b7aabdc0a709912b3e5678ad90b862b42570cae115af16cc56b479980ce1e62abccce509ea3422abbc81711a155ce38295728233046408d86deaaeb04dc9195573868e0e42ab8c5af099555be2d18592aadb045c0e5556b8136072aab4c5310b2934d63768d34aacf302427a8c00a73f0f74053824d05cd26960c383bb0b0a16c44d243f987ee0fe28e6c52f0941125e8e6939f092e4742820c70d0cc539be8218e6f08f64102ab2cc4715460584647556384f61562ab0c6eb0dde34eaaafc6eb0de23202aaec1990b31556e06580c90821556615880550555555e3388d728ab31bd42ac51fb8b8647eaaaac9810e29554e1828410aaa30f9420b51fb8a3647eaa82c5d527b927362e889cca5cb0f94900d2e52225272e20184051395353e28d8d4e984303342fb49cb87a2308401581992a0a480401480e10932174c4e5554f87a2102c0c883c2aa9b511c015554b8b5244daa30c40928c20f02aa4c5030a02038267dc3e519f5479e06b91e6aa0f1c3436f84938c4a124a8f4c62723d1156690691b50a36170c2ac873f02ae541aaa3c5c32491551637a8161142e4afe95f8558a49322e445b8879236a49242c1552d840a54ae0b09004a9b30c4c1878664a9931a4464f4d6597ba1a446b24be18d2a1a345f054a190661e32a24c69517c71a345f147f985da1fe2922c0f705e6495a91fc6f12489353e37e8161247e160a5cecb9d1a9d510e1a894490ab14b0606188830b9133ee37a851b0b86510c39f4ced99da170c67d40a38eae395c96085ee80bf028c02f4fdd9fba3572a3fc335026e0d42a3dc18703915046a08873e958f0eac563402b805635c66b886910d1a2f6aa09d4130bfd51de2da85bb1a55516e50b9221270d2b3e2da85bb159d50661d5842ea76748a4a0c8350a72b20243da52c18eae27c42778e56a53f00840198150a47f4e542ac51fd89d617ba8e9c4ed178e129a8e1c5ad033251da80fc1c9039633a602b8150984f04dca2249e7819a17d2015c02b033253648e9402b80562f147d8875723a5142e37793b2874f04840b9439d81ba142a09ad395234d035e27584a2805700ac8e9409d8a561b7a015c681013a16bca35802a813b04d44ee83a7013a15d41e8833f177e407c0c881951842279c6138ce900520e7406b4ce9a38618da613c52b19d1035e1e8833f184200e461380d7082225ca674c6e30e06279c36f4bbf8286096c1b343a7826a02743af8fb113ba1d7c1d3897f8e4e1c0c2ba4569a44a253209ad1d3026a1d7c4bf4135813a04d42b485a30332235c2ba4a7387be47da536c51b0b6647f22b4d1d3026a027437185690eae3ec453993b1177e2e8c3478691066a51fc5364a73826a474c04e86e30ad21d5c7d88ba3066a2efc9d88ce90d2e2eec227894d10d620441a8813714e533a619a8abd026e51ec67485150a7604dc55e413587a254ac09a8199247d04d6a958441026a54ac6ac809d2992061ca2d402ba19a16bc015929e826b54ac6ac91d3026a0274a648187241e4f8c95e85b527da4b04a504135978a0f441a190cd18424f8c95e85b5026a4a7e94f8634a8070f1ca0183c2a8b7483c9f192bd0d224fb42da8bdf10fa516aa50cc7d142e32aa9d2c68129612f0e09b93a48ad31d5c1e88343080e5284469923d13e22f0c8ff856925f90c6618d83190185)) (q (ReplayFast.packedGroup 6 0x5a7478f847b05e6134c07b8f09008201e43c0878b109a217c66c868f0edd5a7617980f708f62754785969b85223c42a38d4711e0d58f62b28f1ca8e3074c5018f04a86f02e478b52d3854e3c4280bc649087213842384f99a9ba4b4ca1b46578cae51c2793ca670d2a29fa791d63d1f31086610c82b296b70f3c5ad4b9997320b2c1638f2697333c8c164901694df2a245664a6794ce29bc5848137160529be09881331731299e5378a4b0272299a0c9c5a30325059e0be8166ad3304dc602535f887250825aec4ab26bd13ee5ae84faad2f1e744218fc1802a11a25add1df03d20f02595ca5d16b604dc5914a899f822a2459550aba02242ac84452e5840a4b920c4c1012ba1043e087878d0f7a0622b4ac47b08e63b9ab49c52129d55a3e0a3968ead2309ec158568f87b616b43a1568d84a23a0ab45c08f011a022c1e283c90e661b742cc56898b565702b43c5a9264523d647a8a16ab871cac39695c2ad0b0224046872d05cd48ce10292329f730b2c1648fb8a61f00f49879644a9271b5c36d866086e319b423e8370a91b034c06794830ae615bc2f7505f89b2524a7cec343292d3cee046808b0686477a731c0d1018a0cc271ec0c501a2398c71e946f0661398e518808d011619b473186db23bd3a8e82f8f689c7f3cec7ce4e3d946252344af4e3b9c7a3a8c71d82c71c7d3a8e16482cb1d455236044808d2919246e36b891aad073c243178f14ad031c3cb40546f811202344af83d528dd4ede1ea93b6ad0309ecb3fc6670db60e429f9c08d01160f3c1e2530d8c16472275cc08d01160f349f948b191623a869868cd29c7b38f475082cd1d7159f62d5814cacf7027c1e782e902061332b3cc3cf2cee0afc74b46138c2644f2b3bc039033e54ea2e9c4990ba6164ab3ac2e701f602aab39c623048a18e2b37c9292ae21394b3790b12ce3093431c566f814e0f3cb33c19903954c1e2f09306825b0ce40968350a53b366cb338e2a95174a744514a7784be0aa2527ca77151604e4527566d8dc61b8413d8682acd719ac34156698dc21b942bb566788f63892331d3090cc54a8e37892a3270d58be9879600a71312fc07e962e96c3084c594c2ef04d12b86078938895831b44398949694f72d8409b8b2894af29ec52b813915812b3e5678ae115d559963878398a6d31b941ee9368acc7046401c56618eb60f541fe93b6acbf0afc8ef565d81de4b7aadbd5b700714e663829398acb71c242f58750ab3f07acacf565580c25952b2bc0ef2cad596619b8350acaf03cc07b8e98acab018c0338e70aca70f441e3835706960542944c41505e24a22014c037005e00a401083d11d2d4b8697092deabaf1b94aeb5651a6864d244f849858b6a261295fc6f5257e1cfab27c1ab008a039c049869712ad59262ce85a9034102b639982e480a30144056563f80b24fe2b1ed6492c7a58fa08dc11702361652b26c5ad0a91592e1cd935cac9306acb1f4f358356069479a56478c86586a4eac4e113a92676021843b095e2674b22c0e500f1590e10686b709de1d42b20c75b08021d4282ec81710e20ddc7d5c6c70ab523d647a94a69e8f0e7c2154f399e7206a40d28f469e733ce40d5905c9f3b3e7478b4f9b9f36069c7d44f9d9f56069c7ce563f9e8a069479b563d8352416a831cfb31e3e069c7d047e3835606a48314461808e0b3423085188f2b1f8c3ca563b808201da400c7db100158e6019814aac6f00f40495635821e0592b19c119029558c62be81a0a5c34b8418e562f89ca1422b16c03d00ed58ae3468cdeac53032406e85089f171d84a5d4e6b83de05d2727cf8b1cd6393ab13c7bf0fad1fce10a82c70fe5269e3b085a5134d20ee0bc8f108f2f20ec3cb4b7796ee29741028b40ac4b187c33d8636904f0474413562380a6478ab10c05302a1587e0ba81730192587600f807cac374e9c2358b4780222cf600b927e954f16ec54eca9d040a07fc52b4a9d953a07ec59e4a6594ca327455381fb168d29965328b7d03f22baa532c20503fe2992354c6910d51586627184d70bf93a0e30f8e82ac2f018c0328378ac2b4b8c15456138b3a17542ca5611822a05cab07c1ed02e9583609b89a8a3db167c46b477b8ef647b29afc4d109f50d8e1d482512c1a0d8c396935f0c6d583636d8636ac1704cc2a046258c4a199ab04c6d90b2a16642249468910317240c587bf1101500625f940094e716c45398418a5271bdc94956078c9219048b3490b85de242a908c6f7242248aa3b7c0f709f5013e21d804f0edd58160dc81a0a5df01849775315820201a40f89314ac07023418480e0ac03136421f8468abff042c0e9818aabfb04744a1533983c64ce2afdc1010c1656027c5c17f02fa3e2a2a9c59f0aa557e63ad95f787ae57d6372936898a70f7c62955f381de01e2962d2c5236557c637a9211257557be132864eaa6340d4a988ed2a2a7454c324914eabdb0664af5c3d107854a2e2708213251557a63898578abcf0f7c92855e5866a572aaf1c5130aad464e23b919293a3006c4e8524ba58a492aaf0c1790831577e2aa9108abbb05ec0bc8e9cabb71b6c3698394abb33ac43248eccabaf167c39a414d829a18e2aeac30d045a53d2730c3d51cc1574e0bc95d2aa371d6ca8d5571814e55c2aaec5a32ab92efe1ed8bbe8a3303a428c4e578eae395aa9ac59d2a69) (q (ReplayFast.packedGroup 6 0x13bc78e84e91e3602dc0608107006a007c013802d1b3a18f432c8f1f08f211ac41f87bf2416334c32e81251e091af601682eb004e02dc01a801f1b3a482c35e86b70cbb1974ad646bd806a00b4013801f241602dc1758107006607440908531024a14b478184a71e0a3c6435e863d1e2e1d1c458932f1e391d1ea74842707911af613f86bd080e53d4a4d40b781660bac0838035003e009c01681d11e160bf417d82ef05ea3c847898f0f1e1a210478d80b701c25aec7838e3324160ef41d78f050d6a3c24a1186b90d6e010478e87470bf6371c09085311e06129c0be8f1925be56bc6694dc78c7a03040598d9d0dbe195c78b8f1f08f64e6c71a8f190952505a05bcf0b05fa3c842768f191e2e10fc2778f1d004e210478d82f51e1a0bbc78782fb1e26030405d80b7020e00d400f802d24160ef41d78f0519a61f0494a86b51e12084c3b580411c660a94b5596a690830bf479081d109d221021adc5b103a20d6c1c092b11e0a05d4083854b1e2e11ec6e38f191d4258026e3d2b1006a07441c0817506b65b247878dc71e420bf41448f0aad930bcc6e38f208f5f0bf42aa86490f5d207e39b8f0703aa0dac07180c51e1e0744037817d020a3c441bf8f132d9210541f8881f0f0a0a0cb6656ed85ee3c32b75c1e100c653443c0800d11220bec17896d11e155b9e02096e585023c22ad1c3470242568ab71c643054e3c7ab4fc3072565210e4218468ad07497c46d54d181ea3c1a4d1c0431e2922d623993468fbf0a9c41d41d18fbe3c3c0e8969f1c651f7e06494d11e160bbc45a8f1f03a238cc06d807d00aa5a0c010803b1e12084c46f82690fce1f7c11d82c5058e0b0c78648df8c863c5a45ac1d10ff74b4c71941d19e2e1fec78981e91e0a020c78380ed03e23c740f68f03285e5b9446f8f1f29a23c2c0e884df0aaa23844d191d71e1e1e1c96f96e68ff75b8c7818f0701da079c782808303de3c74a688f0b05f6237c78f806503a23c4478b84df11221fec15188b51e1d5b8eb7196e982fa3c1ab71d4d11e160dbc17d88df1e3e3c1c076891d24c25b8ab73c2991e115b8e78482991e1d237e46f961b81da3c1a46fd6e329a23c2c0e88f170c8611f4b0d82fb1e265b9446f926300f55b960f68f0702fa3c0ab71c0b52dc65b5478e56e3a9a23c2c0e881ef03e23c0c7898917922e3c1aa68d4d11e0d5b5626f8f16a9a35b54a6881d102fa03b47818f1103da079c0f7829105060a247898f051e3a3c7c7848f0f05e2020c0208f1708fa137c97756d381e63c1aa68cf11051e5344b6987a91e2e237e0e881ed03d207c4781942f11be3c72b69c7812da65b52b70c2f306415b4eb698f1f051a0a1c787965d1e115b4eb6880ef2da601eaa68d4d11e0d5b7e1488f0aadbb192478b56db89c23c5ab6cc55508dd5b5e0be96d592ea38cab69c47d1e2d5b46b1d8f0ead9f5a6c78f54d1ac76036c78792e19c663c4c20a82f101da5a7478492e1058a0b1ca688f0cad9b4b7c784563b85123c4232fc2f91e420bb4787865f2c755b2e0f68176ad930bc417f8f0f1e42040c274930884d711f4321826a8cef3c5421c8676ad8b0a2c1498f0f0d523c7a4bac28f1e2109be1518f1080270784031836f12ea4a5c95292ab002609ba4bac00d001e25d2a6ec2eb06060c147858f13042e0dbc3d7c26f0f5e5372b57d6c3041d563e78183891e25197e0428f1700ce038c06680c90196031432f8e3302025aec78d8f071e1e134c17682c724ae0764b578f1c8cbf3c5c32c8f1f01c6010423e80790f021e2432f88031e1e50e617694388cbf040c78d96c51e0e040c78d80e3019a03243d4883d008218f40428d9d1e2e11ec1bd88a72d46152c00a87870fb65b2405e82f705f23c4c790865d0cbe563c781817d0aaa058c78e836b0e96282c2fa84130bf2083aac7c38902ee047cac756c980c2231c4488f0303a6075c7828f130712506ab63c1032d8a3c6ab1dc1031e365b1478b8f0701fe38cc0be81d5010a01840818f1b01c611ec3f485552c763c743c0878511225ad417c8f13106e3c82b62c4d31e2d10862108a0aad8705f4b60c16f1e0550fe176943ea62b07647834f2d861e36740198123262a1b7c796870d04fd4c56019830f0cba4c5413f56bf8d5a3c22b5ec47b25b609aab5dc06901fe0382b5cc47b0c163c6ab5bc1d705e22242b5ac08505ee4a5a420c2ef05ea3c3c4208f0cad6713a43a5860b0be95ac678883831e055abe0e881d503a63c0c7828565023a05c2b56c1ef02e15aae23c92d31e3d512e17784d300ce03dc27784ed1e3a3c640438f0703b217ec448885728965aa62398f14a897134ca2584f8ad4f11ac3218f1e909b137c4268f1cad4b405c324884524be53c2b51c0f100f15a86787969f85423c4227fc0f709fd51a63218268a8730b1c18f542187063c4233bc63f1e2a5a0c23a9421287219da98ac37f1e2125e60428978914b005c05c489f81ee0bf423d89d4912f0b1c44f484d89b2134c78c8f1b011e4c52402c08501063c343b7c3bd1e091ab614d8f108d530bcc07b86ad063e18fc269876f114a1aa23b7c2f301ee1ab418f863f08f2225c34a86768d5b18fc23c82f301ee134c3ff87fb100a4a54426885f284211bc356876f09fe10dc21f85bb09523c64a348f1c99b33c3c17980f708f627547858cd92d3b0a0c7884cd99e1e) (ReplayFast.packedGroup 6 0x139c2728f1d11623c623b6cf1709c20c84785864902423c0c0ed808300c602dc3d087a324be211c330876d1e1e229405c8e33002e001c238816124ed1db60908f0306423c2c7888f1709c2076c05b808300c61e8492f8649052a53c478446619e2e13840908f0303b602dc04183211e16192493d43899e2e04847818107004e00b40e880e329a2038478d84e709ca3c746bb8f1886433c5c0908f03020e009c016803303a20c841c480e329a25b4c78d8f0f06064c24b4f931704fe13947908f1d06d60a3478c8f1f0c7e35da1c4c18706420e240908f0303b6020c78b80b70cc23c847888291051e3c7c719863f25d1198604181211e06076c05b8063030e0c841c480c323ae041c019831104fe0dac6e343899e2e04847818027005a00cc0e884cf09c2137c2698f211e3a3c6c188931704fe03841a38101024e38cc298852d103e3082190c18702420c84b4d866086430c8478d818725360c3c99981211e06076c0418f1700c602dc0838027005a074432c84e91e3e0384783838902021e0471987a9112205f426f932f0e963c72190c27b2c763c3c0c3929b061e4ccc31e81211e06076c0418f1700c602dc269876d0f421e8c7908803108e196478f84792db20c8478e841314154cce09096d310a23c3c1468660a5374a6cb67533182423c0c0418063271e3c1a94dc1871e2e04847818027005a0744336866106224a6c26784d301c23c6c08181011e0e3c3c71992e182fa4b8294dc121030e19b4330831110a218f40908f0303b6020c78b80b71e220a3c9748e328cc34d2ca4986610db2049a750c30506163c3c78696d312f125d64ba8f0a99a704847818027005a07449a481031e264c241b78f0a95bb0ef478647f3816e46a4786808525dd1fae03c800704cd1376b1d8f0a85771f04955821703ef0dbc1334121824207dc790830d0626047408f83c883ef07dc3f3812109ba3c3c1818f0b06023c3410b943683ef0474782812109ba3c3c1808f0d06063c2c10b81f701be02dc083803525361efc15d818d0d12575226ecf1709ba3c2c3f58e3300c204747828121061e3c4cb6981f7010602dc27087a110061fcc20a8f068fe75b4cb7047eb82421374785830f06123c347898f07082a5b4c3f982851e111376b6984dd1e3a138c3f548a5ada619244e396be8fd707dc032811d1e0a020c05b9297252a1e8492f81d11e2e192405c927b002e0dac238854b02e91376b6d96d303ee04747828083016e074478b864924f60dac99841f7823a3c140e98f068243048478b418b8afa129a090c4dd1e321fac790802d004e07440fb80e101c6062c7898ea11e1604747828121016e00d432484e11e0e074c45294f489bb1fac790802d004e07440fb80e101c6062c7898ea11e16019408e8f05010602dc08384dd1e2e192478381d30186229493a8cd31e391fae3f581f70d712296041927b06d64cca3f5c02d004e07440fb80e101c6062c7898ea11e16019408e8f050106048405b8107006a1d2c78e81df29ea3c6426d80c324ea334a0fec63d0d6d07de0fe8ea1023a0484a6888511e36139c272859b03ee1af6b0d8e3283ef3c14a688f1b09ca3c642738f1d0afe3c8478381c501e63c3c0fb82a50cc907de7838f0b1e2e19245b781f715b907f60c58f1303fa3c441c0947083fb133c7508f0b00ca04747828083016e007c06187a1252e49d492f929503fa3c843f584e51e2e3c6c32488a5019a229c35e47eb823a3c1404180b7099e3a847858065018649d40fe8f21252e4a540668107003e3c646698f1d09ce3c5c78d864925f21af603e8e3283fb041c35e418b823a3c14083818b0fd649d40fe86bd89de13b435e41fd8fd649d40c58851023a3c141ef8ea11e16047c01995ad0c7a3c5c0fe81dd016e041c01a89792d4f063426c95d58afa56be2538f18ab5b1adc0c554f5894e12842d085948fd7047c0c5811d1e0a077404180b71d423c2c03288510186133c3f583df00661adc31e893f03f92146013802d03a2038ca6880e109d23c6a0c5c11d1e0a07741ef811f020e009c016803303a23c84a7a80e329a2038478d84e709ca3c5c78e8f190e7215fc0c58851092a07f6a118f0c8317534478d84e71e3a139478c857f016a49d4441818b0b9607f478354f5a9ea3c8259ecb3d08e153d67508f0b2dba047478281dd07be3a84785811f016e00cca118f0d2db625e2a11d4e905853a86a108ea08edb1384b628e3319b211ec146876d0c7e3c7a750cf171b3a048408f803304fe1974790863d023a3c1405b94f512ea38cca1184e1020e53440778f1b1e1e1394273828d1e323c7478f843f08fa3a84235542392ea508c71954f59b3a048408f803304fe19747908027005a074407094f51c665b140808f1aa9eb00b401381d101c2038c090811f006609fc08e8f05016e508aa4dc2871e11508e6ce865d1e42138431e808303a205d438686df0caa3c7c23e94710ed94cbe0e888e102ca3c742a585f50c1638d6b1d81049b8f058cb6b8f0687133c6c0808f071c6605f423e807a816f02dc1c48f2105e65b4235ecf1d19a63c621c6c38d02d10e2605b82eb020e00cc35e84e909de13b478d8f171e3a3c646e3827f06d65aa41c48f030aaa4ce41c6d1d92c010e2601980b705d6371c13f8d9d023a04841c683891e265754b764dc78d7a3c5c2768f19087e)))) (q (q (ReplayFast.packedGroup 6 0x25e456e47a38c86119c03d87a18ff63c7a136c6471e260d7478e826d0f423c842e784ef0e964b6c3df46479e2e048478183f11e16018c05b836f0f423c842e792970f0a4aac3df864308ce3c7c32387eb0f463c223dfc0b707e249ec78547a3853e38ca3d0c3f11e163c5c05b864924f619761ae8f1d05763c1401a80871e3213ac32e426d86ba3c7415d8f05006a037c13680870cc33c6432ec58f094d09b61f88f0b02423c0c03180b7252e4aac1368f21061a4c2c786426d9e2e02dc324826c87e30d7478e865d06123c341888f21010a02dc1818f0f2da604847818063061e3c4c0f087a310a6125444887d50f42208c94b87ad01be041c0e88f07082a0fc43ce88ab10760a3c71943f183c2152c2f785f70bf21cdc107816107e1125615d8f051e2e15f42c784951e3119761ae8f1d05763c14092812302423c0c05b8107004e00b401981d11b3a0e243df86611e4219742e784ef04fe03841b592a503c23c4c3a58f2d033e3082330c6610fbe38cc78b963b19b11efe33081211e061efc3fb8f210fbe5ba471947f782423c0c3df815f02c20d7478e838900c602dc08385cf0186475c6e347bf8cc20d7478e838905763c14092812302423c0c05b8107006636743df8e331e0e07543ef8f210cba173c13f836b24f91f7eb628f168f7f3c5c0908f030a9619841ae8f1d071202dc08380330fbe1efc3f9c1d51e0d1f7e78b847b06ba3c7415d8f05006a074404380031e3201dc275858f093e1e2c2f784a910be17e427c47bf80c649f43d192d906d6211c004827f0c7a229a330c35d1e3a0e2415d8f0502423c0c05b8027005a074478d84e71e0e03840ea81011c6605f4330854b0c1617bc2c78f19010e1ece4d192d88cc33c5c05b879908c711dc78a4389804e00b40e880e329a203842738f1a86bb0d7478583892da65b421c4c2bb1e0a19841c4836b00660d74785830f04fe0ef478680850c7a048478181e31e2e155403180b7020e1e743d188472db2118c41d8f0687130d747858661061e048478181e31e2e155415d8f05016e041c1c492a5010a2b721c4cf172da621441c48f0f0f7e3c82330c35d1e163c5c013802d03a219843d980e329a25b4c78d8f0f2d3e0c0c79083890f7f18fc1468f1e8f673c4c3df8f17020e0484781866126721ecc42387ad06ba3c2c0f1855505763c140918063016e00cc95296b500223c3423883090c7a173c13f8f2107264fa4385873914191efe3308f17020e048478193390f66211c1ae8f0b03c6155405b828908c63c3c23496d300224a92330c35d1e16048478181e31e2e155405b836b2c763c3c78896d3051e0a0c2318e331e12010403c878b0fe64bbc423863d2505118e148828f1e3e11f4719435d9e0e0d747878f170cc23c8432481211e0602dc78887bf01da118a3dfc1e30aaa0c82330c5cf0cc23c1a2e7c2bb1e0a00d42e7466186ba3c3c183885102423c0c0f18f170aaa02dc083879d02fa20ec231c2a11c650d760908f0303c63c5c2aa80b7020e5b4c2318e331e0e0d7478f86610fbe1e72330c0850cc23c323b6c6490641198615d8f051e2e04847818107077a3c4c1b7933907db1fdc1f64463ada6048478181e31e2e155415d8f05016e00d419086491e42118c2e7c0871e3213b40cf84a688c7048478180b703c63c5c2aa81072dd21e72190d3a7168e11c215dcf1702423c0c03180b70106076c1908f0b114a3c3c2e796d30c7a0aec78e855509be1e8c4238b3c85771db4789802d114a3c3c15d802703a25b4c40f86611e420c847858121030e3c5c7818035003e1d2c3df884d1c663c1c454836b25e6118a3dfc6611e421db4789874b005a229478782bb004e0744b69881f01c2048478181db0106061c03180b7020e00d400f879b0f7e482c0c681270afa14b4610476d914a3c3c1908f0b02423c0c1b7876c914b198479083211e16048478181db01063c5c05b8107004e00b40e8830710a2207c07096bb020638cc7838f1b02fa134c78889c324fa3c741b5836f08423c4a40fc6611e42048478181db01063c5c03180b7099e13b427784e90f463c6478e8f1b108e207a2e7c6611e42048478181db01063c5c03180b71e1e5b4c45287a3108e173c27684ef09d23c6478e8f1b103f10fc2aa96a908d1173e78b81211e0607443308f211e1e0aec40f83211e160dbc78988b11e3a1554016802701c25b4c0ed80b70106018c45287a3110e00d4ac287370b9e15f42bf95ae916300b401394ed01c122960908f0306423c2c40f836f1e263c3c15d86611e423c5c013802d03a2133c26f80e129da3c72231d20b08c5207e78782bb06423c2c78b81211e061db4789881f109a38cc4548f06903f3c3c3b68f132da6198479081211e06076c0418f17016e041c95285550f5f20dc78e476d85765b4c1908f0b26623c5c0908f03004e00b40e884cf09a6038478d81011c66247478342bbada6198479083211e16048478181db1e2e02dc083803501be0c4c1868f131e1a0dbc15d96a7266119861908f0b02423c0c0ed8f17016e1924270876d0f5e3c3cb69866106de3a8478947af8eda037c78b83211e1619240908f0303b6041c0e88301060a3c34789821729ba0dbc3d7854b1166198478e87e729a21efc78d896d03191db678b83211e1619240908f03020e009c01681d10eda038ca6880e11e36) (ReplayFast.packedGroup 6 0x3c6c0e380051e160bbc27f8e332da63c0c003863d043a3c840fe83b909be006a10ec1c7000a3c2c781806d1e360bbcb6984e10eda15549868f1c800f3c0c0e380051e160bbc27f8e332da6018410e8f210c9213843b68a3724fe49ec448800702c214f210ecf0300da3c6c0e380051e1613fc71981fd0c8611f451b890b1192006e00d8f1c80db071c0028f0b05de13fc71996d303a2227c24a847b09a63c84472863d00da3c34046830d01c201ac781821d05760184448929725de4c143c092ab000e01ec0b08266843b07841368f1280db001478584ff1c66071c17784d32da611ec472863d113e3c8424a801300da3c4c189821d04da3c0c9ad808b1e0a077c2e7426d83c61eba10ec0051e16085c04284d309fe38cc23d81c705de5b4c030801303a2224494b93050f024aac2a5807b04ce058410e406d800a3c2c10b808509a613fc719847b038e0bbcb698061002607440369297260a4aac2a5826706de08760b88f0280db134c27f8e3308f6071c0028f0b05de004c0e881e11e0601b413387ef24e21e04af9800902e2152c9b2406d83c23c0c1b59470800b00141848f0d038e5b4c27f8e332d363c7cb4e8f0928721ffc3c293911e29001603681d1000a3c6c9428f191e2e001478d806d03a2087478e84e72c0603847868e3d03fa3c843448e3d03fa3c8478f84e7038e13fc719850d2d7209b4a4d421d800a3c6c0e384ff1c66004c0e8821d08fa3c7c0fe8f21071a0bccb6984ff1c6601849d18781002607441438f0925be3c1c1c496c2843b136404380051e3601b40e396d309fe38cc10e8f1f03fa3c84179931525de0104a4d438d87e2078cb60421d838e13fc71981d11c7a03842748f210c7e0bcc98a88cc800b01b40e384ff1c660744b4d8f1f1c7a1214070865d1e2e1aa4790821d09de13b413f8f1d1e320dac1f896b10aaa0e34b008005108e1e2c1d7465d9e3e3c5c31e84ff1c6612140e386a91e4213bc2768f1d1e324be494a885b14363c1a0e3c1c71e1d0ebe23d96a2838f071c26e88df13a20eba323d6c31e0d0ebe26e83af1e4213fc71982fd0d7a3c5c27083b988fa23921d7ce3d09fe38cc0e880b1060e3c6c07094d1099e13b42778f171e323c7497c8087108a4a5492f939b00823c241408f0b1b0224fc7898f0d075e0ef41dc86b489ff5a8427f8f1b02024b4c78f8e3d1e0e01a40e88f170c8e197479084e901c20c4418683131e163c34789893f25561ffc3fe96be8cbb3c5c9698f1f0d5a19da323c10125a63c7c71e806903a2190c31f8f0b1e420c4495944ff92ea4b4c78f865d1e06191c78b82ef09a611e432184ff10b64a5495593408cbb0bbcb6992d31e3e3c1c0ea8f1709a611e4b2346479e0e004c2fd85cfa59e3c7224acf171e16512c790889f0d521e8210ecf2109de3c74108806729a2133c10e82251e123c3416393150ff10fc60f181e52b1d0e260be96b085734d5c78e426f81c601e2136c04105e65b4c4ea80791e161e0403687f103a20bcc15c89d51e1a580c78541fd9e3e071c7878f1104da0a44785829d020238cc78480cb1e0e13a413781fd1e2d0aee47f80871e3107f60fe82ba86bb05c40b785610ace562215dc21305de5b4c00981d104d249c43c092df02fa5b0c781838102e23c4c2a581d7064109be00996d51e3a006c9678f0284db3c4478f96df1e3e071c7878f11054e0a747198f0905de3c1cb6984e90a1a182c78e96d504da3c0c48e88c7100a3c4a136c4e900ca004c0e88d9d02de05c4136837d0ac23c3432b88f284db021400981d1259e05bc78e836b2daa076495641c784de3c7a090c54b02e102c6081969e80373c1c719817d016a02fc06080b100da006c7858f0f1e220484789842106d64992090c0b5017e01b405bd5331e1502c605b81d101620c1c98b40b7811e048200dc17d016a02fc00981d100da3c2c78b88a9123a136400d836b1e263c6403d8a0b0e961e1c20980b70fb650bc78296af0bf2071a058cf071c663c3c1368f0b057638cc05892e085773c1c719874b0c160aec211812085770744a1781c71e0909b60be80b5017e030400981d1115224741b58f131416104c136942f1e0a071c2fc96af106e1f6c31e8dc4838f1d2c05f84cf0bea238c2a5857d038e22aa136c74b002602dc090cf1909b23c5a05bc4232b56250a058c31106263c2c48e8f12802700d478b82bb1e0a004c26784df09b2198478e401385763c140908f03016e041c013802d03a20d7478e826d002602c479085cf09de03841c48f1b263204047838f0f1c6605f4487438980260d7478e80b11e42173c1c4826d07e23c2c78b81211e0602dc0838f0703aa1fa4190879d1c665b8c41d40b19e2e0fc4785864906ba3c74009838904da048478180b70fe60c82009c26d07e23c2c78b81211e0602dc05884951e4219240098f1306163c3449f87ef108e405c78a40b181be09b41f88f0b06ba3c7478b81211e06041c05894d12da63c6c7878cd3060e0c040b48f211e1a1ec43249682892b09b41f88f0b02423c0c05b810706260c347898f0d03c20dbc988426d87e23c2c1ae8f1d1e2e07442a5826d29a25b4c1c48f1b1e1e037c3058cd3060e0c042f78f211e1a192446d884f092909b60908f030fe619740908f0307e23c2c13681610c8e3c4c78b8063016e4a5c3c287a307e23c2c15d8f05016e)) (q (ReplayFast.packedGroup 6 0x1e5c04a47fb80c601840c147f98b5a1fde1e881ce8fe7159441347a388fe1e8a3f8c14529891fbe0ea820a8fd7159473547e9826204dc59d47df875e18a4901802102951efe38385db0d5f1abc3a647b38eb610ba3d8c0911732405416690248f5f024416490ce8f4712d43178cb286bf0d7ca1d478b8e021d740c492e300a619fc03e87270ae603341d4814f231658842d4811703961e2c1ee8bc48f4319fc9cc479996561e64099813915011e66562813118211e2e26685a1094e131a3b9c7070ea11dbe83b8f43059641fa3b6c4e5093d1ab623b86ac8d7b136ca1e46b38396015c0e446ada72e5802354c08720bd19de1d4940a8cdf4f3412b86388cc3045c0d0465f9e9e12bc85940ab80ae02aa32ec13103024e5490f46478d1e34222e7c5b5282516062ff8ee30b01001600285cf0cea19cc6af45cfaaae35a229ec2f905fe422a27fd6492645137622484a48287050c004449587ea33f408e839f072511c69c39221222511b639584cc88c707e4503442187ba07221f8c71b03021ee446043b987721bac6a543ef87b24fba1f6c3d90492592a1dcc9a11a790ebe01a802302950e361c68133026e2c9a1c6cb5f0262305200bc0171eca3d4c1638f5e87132e3c0988c3e86b716cc69d43419a7a51dc6a543098e6610ba17ac1eb23f90aee3b083d7085d0ae63af9541285a0a34216426d87b20d0409e93ee84d7168437395cc82430d0c0904255a476087628d954683fb0f6c9df412187a204820e8c0f324ad071e0b08ce082434f74aae959f1ee5041612a814906cd031e07e80a881830f44afa40bf8db61b4c1c840bd849a3a0a05bc14f2a1d01b608b960480370f5c2184017802e449416590d6802f0b3416490d280271cac890400f83d20712003c4bf27f2008c9bb40058d6619bc6714003801e3c2cb1d801306d6003c78580071e0613fc7198f0702fa000c060800501c63c3c1768f0d1e2e46a431e938b1e29004e0038f0309fe38cc783817d0006001407180131e1e041417982ed05e23c847868f131e2e07f423e807b077a1e049398f048027003c7858003000e3c0c00280131e1a197cb72401380263c4c0078f0b000e3c0c27f8e331e0e05f400280e3077a3c14b7392d6802700140818f1b001e3c2c0038f0309fe38cc783817d0006030405e80e32dce01d43c096eb2439003e788800305f63c4c17e8f21000a031c4208f1b05de3c3c0038f0309fe38cc783817d01c6003c78492df0f16217c1518f1f090a004c2108a1b1e39004e00182ef1e1e0a8c78f80071e0613fc7198f0702fa0014071800f1e124b7c3c0927101820dac1358f16801f000c17782951e1d000e0018f17000e3c0c27f84d309c2137c78d801b1e41000e0038f0309fe38ccb74800280130cfc3b940038012000a006c215287d000e0018805000a038c27f87b31c65002600387f31e05000e0038f03000a038c27f8e331e260784783817d016e5b4400480071e063c4c0f084ff1c66018400280e3000622443c08f1509fe38cc02180128007002478980071e06000c007800d1e12004c3c0927103ee5a747854013800a038c27f8e33002607443238074801b00247898f0709fe38cc0418f05010e3c640068003000e3c0c0f0800501c6004c0e8817d082a4b2496f81a30f021e1c4a1881d0f521f6c78e88ab2d5e16ec1f740099e26002478580171e2901ae0b1926325bd005e00b800d00060dac0038f0303c2001407184ff1c6601ac78781031e363c1c240817d28c601da035c017001a0dac0038f0303c213fc7198f0702fa0fb40b1401786d6005c00280e309fe38cc0308f1b02063c1c9c78f0e802f13fc00284f11c6900260038f031e26078400280e309fe245c7194007800a038c27f8e3300c2004c0e880070a9600240818f1b1e0e005c41e80bf00d65b0c1c48f111e160e047898f1703ae0bec23d893a80d702fc00b9271000a00240818f1b01c6033406584ff1c6601ac1b5806d1e16048417e82fb1e423c4c20396bd1e2d04860368f0b002e49c4035836b26163c340028009000e1c4405f8f0701c613fc719806124c2099c784800f052a22444c981d30edd02fe00296c7001101b6a10806b8012137478b8017107a00140048f0702063c6c003854b01c613fc719801308f6134c520960108de3c8478c863d11fe3c3417a879903b20ae200bc00909ba1e0400280091e0e040c78d80070a9613fc71985651e2e3c7426981d900da0bec788835b1e25002678b8f0f017e3c2c17780070a9604843c0883d24e200240e3806b04d2005c23641c789fe0414002400982421e0478780bf1e160bbc003854b09fe38cc23d8f1b00d615940048f1c82433c3c05f8f0b000e152cb1e82ef09be4c54036c00501c613fc7198061064201ac78d847b00d902fe00981d1284205ba036d30500060eba004c4df107a001407184ff1c6601842388011262a2242002c0051e2d001e00981d102e1001600981d1000a02fc003400580da3c6c27f8e33038e5b4c0028f0b05de01ac23188e4800f001c090800880d7192410e4009800e01ac13684d900123c62136c06d1e36071c0028f0b05de5b4c190876d043b190c0fe8f20801301b478d84ff1c660744942846300da3c6c0e380051e160bbc27f8e332da6275479081fd061a190c786893f0fde49c4423878108da0024af9400780da) (q (ReplayFast.packedGroup 6 0x49964e893cca4c72744b20525f93a2594274bc9d11d2d0c964e88324880327442004cbf93a232fa659c9d1196533264e88cc8a49f2744a3643f993a20fe2922c9d12a9148e64e89582a4172744905522f93a254ea913c9d1286109064e88240a39f27448e7522193a24c5a070c9d101c100e64e88038a35b27448d64aa9880e4d624edc9db2a0129e609c813314f1115622a8aa88727209c1c951cd8baa584c8e68596a43b4f1c89251fd830e235a8fdcbbd0d22337a8dbc3812c1d464eb1494b4a30308c474847b387fa1eca1e9c3a507a6503289fc0a705cd2eb665b869319ad2e5607d8330960f04a40044a6b975a29ac5ca81f9160d44f61a5833f02952ab60ff8aaca24b1754a1444ffa7fe1b2c1e5937b033e067427f51218aee1c240aa8a03296544469178604839b0afc2d780a7039a111c26541cd93a20f4465f8039077a07324e0c9d113824f7415f8f8880d703bc03550fd822a05c287cc4772221115e21c8456a1af10e4945425784ae0ba283bc76107ae10d21b3d07706cd434e0a381fd0dba5932864c6e5280d422e23b90b8a113058419a9442a0ff167c9f848d987a2236224fc57d093d41de36e8548a0bf1744a595059849207f2829c3351785411e1ee93fc9df7148c8d84e338bca154a364c6c91df6464c8cc46c98d9238cc7784201840244ac07781849de71facb0791f686c316ac1b04027806a009c1b282412c95308e2d784cc8353308c0d481a71f5d308e00181a51e992df65b68b650b862df260ecef31af1306e60d8c1d184540a68628f8727263fc2812c7290e6210d27a8c2c71ea140661e782e8908703dc80c4011ad2e00444214f3d8102021c79e501981ea424280bc3cf0781197e32f90c0a02b46b42a45011813a56da22dc83f1072116a7ffc6df1f1314c47c44fdd8b5210827c4c52f00713cce0fc8f889227411c82b8f331ffe3e5482c891320a53ee6a608b8a9ee7432485e864921113d9634093989ec7354469885bb1ad53d7e30585049eaf3f746ab44a189da12827a9c8b5273a4dba4d9c08d13653d3e04192dc9e8703bc03082f309c249da7a0c0ef2a724e42615c0c901ba143260ecc2b0b863072663c5b50b66331a796c6e5269d2ee68d791b7222501a603480532cc5178e2f181549743058458e4b95977229ac5d08b9510822c1a5f1d1792c0e442a5eecbe317b93c961c68a6102722a12790cfb900053c7e90594029e3b3d5c87e82c921f13c6e01f80ed02fe01d278cc1030a19229e4538d7c9e2f271494096009e2b1d6c1fd801a86cb0e6c1b24f13814e4a626b2d4491ac920164028418961f51e4a4245198a324a1c58749a9883644ac41586c1135112de30284b708c13c463a8888f180b16c491b4a9b8d1e30123f1c7e31e9e06947a047e98fd22a6a722d4c31a41305e445882b040a48a462985fe95972d145fc813115492a263478c0894df2a245378b6302623062543c2311c89049e0b5812694f702948e54801847e092c01c431d81e60c74400820e91771064415882d101222ec9e54a6394c629ec0998131182d298e5658a6302722a1a1c4c38915fd3c3e81b90190c5e40ba786cfb32bba404264cc7130af5325664a8c989e171ee44478185090a1812733ce670f993c2689f8d7a96f331cc3468c7c95cf2bbc3468afa85ef0bec17b90f683ef0bbc109885303ed135e0e984d692f325e464c8b7903f22b9a783cae9154a07fc5304e559ab639545c74f05970630c468c90451ad13c0e0c393e09dc7047cb6545578a36170c2ab4ea1a302351a327c6f30c9d12561a384949cef07c4b5941f785f607da0b3c1d502cd38d637a94329c6711e4b4a4dcd8dca5a4a6e3c6d92ad1271626c89c49b8b040c42f48b589a622d2082c3d90209367608193548ba716742e94d81873e59826bbc0e52c59338601e96448c4b1c343124cd989ca5002669c4ed25e533360d295fe804b00c401247498e261d22592c5a716491efe3ac87be934b167c9e443638d020d8a1dac3b5134933261ed958a997f0f44ad24cb38a5255ba610c3472b21135e26b924498231bbc68b4bb381d2507a5ccc6f523f52d1e00f8dcc804b00740124b3d8b4244f23a4c6eb0e912cee1e590288bcf179c7b14b2b868a548a592c761298d16462c8930295bb32fc66685bb1991086610c82b085eb163c17a4ac580b648e2540c1db2c6929061649636940307a4a184425883e109439a49d5861a4ee2049c0e9283a024a4e1c47526bd241e36a89068ecf1d9c8b149a3828a04fc249497992f207ec1028b4292f349ac551450f8a1e493a4bacb25247525b62dd9508927f205c1ba493b8b765494a079236922f0f7c90d458d8dba1b549ff858d14011ece1cf87b287e305841f8490f8b5e0f5c757490b8b6a5422479c7011c8a0a0ca8548e584fa08ba471c2bf078d09de13b827b0d6d237e2d3932291b71c2c4db8343080e41b2466c12928f5232637191bc918f169c9e148b3826639da24bc09f092d22c640f91a90781229e6b9869b1af12296852903902fa3b5a44fc5a10936132a42fc4e90a19214e95587ff161d0e5e1cb816e90a31a345d9464f8c361a6c327484f8bc6064a3d8c7b117323c92426c61f29d50aae12f83170555211e0fd884182c2197241dd081203a05f475848378552207e187827e903b169489b4805a44e0dd23cbc04908ae) (ReplayFast.packedGroup 6 0x35446b88353194246bc4608aef040a33fc6188249001204a47854cffa35e2304447957f19fe0b145158a2f07c64ab45c14bcba82a20821f1d1af118620c4460888f0de2202c0ff83e107c644ac30284f709e6495a1a9c675004e31cc378826b06a635ac96f8c310eb62bbcaf2936917050d4e33a8329004e31cc3788aef235e22e44608809111e0e9461895e517062f2c67f904704624a6c1a94bcb89ea53f45e585b1132e350a63ac6e525b5147e97182ac86e30dc428f8ee108fe3bb2627d58d1da211f48b147ff8de25794999426b84d602f43ff4c1d8dc6237a601c14f00051ffe3ff823104d6009c8d58851a64e4bb463e47ffa67609ae013871304d6485433a8c1d1a62346463991af1172218c6b8877118620924583924289df0f945dc885124a109ae27792150cea009c6b88d1918e61bc43ff82490dce32643ac833f001204a49638d430a521674135930725f91ffe63986f118622bbc8229119170648b46a14771866a1bc482292b9170604a4a0a877089df300c27787ff1ae20b140138713183a31cc5178a2b235e22dc8da83a519422ee450b88518d462142579c6751ad521468d788c310622ee427191f12aa207640e847ffa81a214457987ff189e009ca038c74989f009c33a8c4f280f1bc4a03540d8dd6009c277940c9807300c6b5540d986231cc68c8aef280f0cd4a475401850a0a6c1ca53fd822a5ab29f8c5a527df1d649e153eb87ba4f129f0c7130aed4f360668330a797016402d81cea79307bc1cc53c78072499404e53bf951230f29dcc2b306fe0ab2680cd011add4c1e9bf9417260d4e9e2ec8614a6ff17849bf4c358b5a19b41b0863b027e30d29d1c691173d47e62d491f8804f4e8c9d3867319be009c33686911cca2ef29d3c0270cda39945ef51f98ec247e29d1c0270cda56d29cdc27b2a154e56128964aa727483ca29939195f61a4453a448f981230f42478c24a71f094c1218038a71718843118bda97bf35bc3488bdea677187ca43441d883a4cea9bdcc35269d4c0e08a8117260530d633695b30dc638f431a86d90da630d29b7c13f2c994d969328634a6bf2ddc0fc81ff15c94d5e0ff957ea69f19b431d534b8d222a0a6aac5b31aa94d262dd9236a6831c2c20785dd0ea14ce60fc912a97af1a445eb53338d1e2aea998c18728a949562ce8734a49f14842b5523b8fbe58ca427c529109d07ce0b681f293cf03244f3506d8dca148c36f4f4180a615225bec13116f93c16201840501c138e61e782e697b705245ed4cbd8686264c1c9874697971bac2da8bca986b2b142a44c038cea3392579cc030cea30d2428ccbd0cea346a3ffcaf30cea2ad23d9c8510f650c7e3ff831e9b8f07c40704c2f8d1a34825a3c9a12ac1009e01384ef8cea48521b2d47309de261a120c34307ea41b467e40278e2600141b28241004e1c4c2b693311e09009e1b28241004e15b46188d1915de04dc5548d6b0dd64b1c4e68d4286cb2d1c25b8aef19420d945c181f91a6246cc461883108320f7c46087b90e1e0d0c13d8bd907320e6c0ab8c31026206025edc141007115661fa943486cb1c4c00285590e1e09ec1b24bb18eb2175491e455984f635ac698870f0cda46cc45b85591a86371c9ee88d90b62579a2accd6b068615621b2c34307a226dc203833d904e0e62127c40711b10906998824e804f1c3c1ed833d1c7a19b41b280270736592c13d824107220e543129596849f093c5a3c7130009093e618827b049e38f43368aef2bd21894a298d190dca1484595882124aa493a4bac13f00711eee09f89d08f6753245d8424f849e354225bc3f5073e2f62127d3311706093c6af86ed068630c425b839f19422bbc0ff813122561c6445d92f7059e22e41ef8bdb0f9630bca7444b7970630c425b83cb19fa1ecc0c38d6b15de04c40fd8e39247512de5c1824f1862357c3768ca103fe2bbc098912b0e3222ec97b88c105e20b3c3dc90991e820612127c4b718620e6c12744b784f60d0c4ba839f19422bbc0ff8131135222ec1ef966502ae06043da87bb0f96202444981b72cb212dc1aa497597b20f7c1fa8407194235ac4ba880a849f475412783ed079a0d0c71e866d0e1e09ec1ca8b47092656a2998c3ed1ae14cbe08a839498433084acc53198b761dfa1d2c33f074a502a660cadd0b6a170c660531787ba4c5605385af03954c460b095f0a6171d8400d5309808224da982c34303de07ac981c74707314be682783988cbb07e432e52e9a6d200aa43bc8770b0d4b861d5951aa5bf1d6c1e952ddac861d3a96dc52124f94b4e191832b01c14b262f480e0a2d745ac96484ad09563d9a964d157096a3daa8b5cf6d22d612bc8ac52b392be1002357c7090bd21aba719c3d70f6527a62d68199238638cc4f452ada64e1bc4118928522554aae90f929b8252505282cc33f20b1422637e9088a50f48e41ca5285862e411a941c27529ed44fe1ee913ea50303fc03e5015904e072272cca7927d516362c68e590b2527d64fa81a10696502227fc5d509fd21060fc884093a3274480a49b393a226ca7ffc9d11ffd3e264e88f88a02327448084ac593a22b12400c9d110013c7e4e88f1e934727444d14a0193a228023f8c9d10fe119be4e8866e89272744249527d93a2541a93dc9d1250902c64e880b0a4ef2744b3c527393a25652935c9d12ced)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a740a48a5f00d20d4c0e387151172202411781c70e2a1a3c16c8bdf0c362bb454242d98e2a22dc90688b91012522c0fc82d9186e307c233816107e204a42ad851113710b6645c880929163022117cc3d045e0b649938235046204a4b3e869706cd1a7638985790b4a01a41a981c70e2a22dc52f869d15a6186c5938aed9172202445b8ff918712b4e51b8b2316ce2974548d327025608d234ec71316961a742bc48b18c725a244584a5f82920f4c128895f92be2f1431c88b1a71659f234ed20d10262d0c52f8b8716d20584233855d0ab60bec2d886c307be0f946088b8d0d321d643a943d39ae2052638981490af108065a2820516f505260a483d300d20d4c0e3871511821ee445b920d15a62bb4458861b189a31245fa8b3918ca2a544cf84671a2e118c0fc95cb026249b434e92f10d3e0604100882329b522c638983ad049a2fcc5488b35188a04c40fc95cb030a26a4199806f062e0f3cb3988b105512bb62d281c70e2a22e440486e515da0cd457a8ff911192bd657b8ae317112bb6162897b17f225dc27793ef18812b4e61e8abd98fa2bec5718b8a86cf2af45718b5282930f4c38981490af104161ec94ad0cde18e436d8104829309342d283d9295a19bc0a4836687a701a41a981c70e2a22e440486e50e262c1c2bc85a515a631cc1e98b8115da522c61e4ad38e2601a43418b07075a48545bc868d038e30f411a8ad315ea119c8b34af5970e04c457a4ad396d204c45694b0796f21c4c2bc824907b21b942d28b070d1a2b9c9918cab171649747844b0787a6071c5c08aed193e34bc0fc8b0707e12f6e2d6966e833700b40cd4b758eb24e9a5b8c40526092706a4a89c0967f0f54ab545578dea155a520c0e514812a1e36c8a86956f1b5c55b4247ad1e091a59bc75926812c7e0418f3c96230e1c77148818a4a26e23f8c5450fe11aa6177885285730e8415c43b5877e0ed20eec0670d51043e0ee810e8dfb1bf482e41df83be2202479c67b11e51ab602186ac95c71bc4af247af862e1eba54fc0f32d6d2a1e22494f495075a2c935404f810e013a337c9fd0cdd296e9f992768ed3543474b406980d2403c5bc4069827a29340348769261529368078e368ed319f454393268257012c40983352c2e04aa034c06927c11ba653f868d1505196e4bc868d0c3b18745718a9f1929187659f8a5b040a2dd21a4ca4d163d0b660e393db0e3501a60348279a01e35c2117d52f162101a638985790dca16941e793230dca169405e80690d1a0f4a034c1c7027a1c4c38d88b7241a01a405e83ad187a08bc13c88210a4626e213ccb7102622b9a117c235188e2a4c59b81f91f4901a61e78069003a44f4a4b4069827a0ebc05e806906b2200408b91df05b209e441040698b4a1b949f78068828745748b3847322e101a605e8713242a04f437283ad038e01a41a4861d045e050a30ec1c70e3622e4404812906660d4471b42798b4a1b9413c41438a8a1b9436f865502850d2609e86d70cb608bc0a1c13d0e2616941e780bd0dca0eb40a182a90692254416b84cd10410d261e78ede84f352bc9e141cd987a08d46238a9326722cda034c3af22ba09e436b86db069201a40e64279839a08be029807d0296032408b8cb4839b540c76a414384f20c8c154413d8c3a092437387131d720cfc0048769045e051c0a1913f027a073493e857686f3027c726422f8c3a092411783a507da02f41bc46138046029494c437987b246aa117c61d0ed20924004833f1d720f6405e86e7295a052463a8c6109261b7c11786e90e0e2f6c12481c707b23cb438b83ed001216ac09483a5067e1b9c38987630c262b9c1bc83d31ace34bc10e8d4086f3071c3468e4b18fa0de46554b71971a297c59b8b6917322dc276fcb5b296d2efe8c18edf08ee45f21abc6dd06ae26e255bc6dd1dda584a228c45308a22ada3b8d2e305d11da65df861dad1a35c228ec3e508c50de623181f907ca0fc469d436987b60da217dc1611f56486a117c275045d09a66b18d190ee230c2095c12b1026058490d837904260bec13487e70ed2187428e8834a61735c441086f1253653fa869c3291789096e39682e0848f051c869964d04b6091a983c19928054b7e6b18d5f1ad64b6e34d8bb8a58f17543ac94b49c87390c61e52ad82c2450a941d60f085d49463ad922f9e5a20828d5cae71cb6392c0fc8b790de244640998e479c8e348288cc719225622e418b87cb275e0ba2117c2bf045d318663091ac9e2b33cc3478d469e1702f45e24e6583f6181267fd359277a4aba664ccef0d1e34da65ac3cf2805318615f9282977f02f44104bb783de07b43a8419b879e00d400f8e97245e0af40cd80e086a71bb41a94ba98db24dbc9324ba7976e2e9c3468ba8976f1a4434a8c708ce7332431b86db177d0d4e37786f118c1071e1a981c7242a09349a741c786a6071c33686750ce639946af4a2b827251121a9d1fb0ce62f7c0e3ccff017a071c90a4247848e46b2135c26b176e1a3c5dd426b8d221a5c65a41c799fe02f467f826b06a6169433a86e5004e358c0e383d3994231cc5158a2f058a13bc9f78d6a838f009c63989a10ec20ca457783d318620cd4af28b8326160f7c2b68d31038e3c546b54eed8baa3bb24d0c9a12abd3bb61dd88ac93eb07ac4fa4cff8cda11046b843538cda110433a802718e6) (ReplayFast.packedGroup 6 0x52146a58c1d19e50f8e1f18c1d1c890f6e1ec8069039a1bc41348251048e32645a28aa519123b0464985d12a6a280c31c86d329650f660e68269079309440824269848e01a413481c70de21c5445c880907b6071c378871511722024348868f07922e7a134c269038e1bc438a88b91012091c0e6824d079e0f643788647243e2c9c1a48a848c8f3c941c68ac887b3071c0e6824704d201a4126856d079e1bc438a88b910121a3c1e48b2704d62a2488c8129139d0f2690f8129139e2d540988abe84d3071c3788715117220241238bf91596487a123c069039a071c37887151172218c13483d9027a09b41e4824704a20f8c0158009139a04a4a428d4b25b635121e4c069039a0f6409e826d079200aa1f8d2650c71074650b8bb925b647c4aa886a10d46076451b8a3503a10f6603483d9038e1bc438a88b910121a741ed43e39a4e4b6c68e43db8d22483c9c8947f173d0f262d492af079233fa1ecc713075a09a40e386f10e2a230c41888b7236a22e440481cd049a02f41e78357062e0f641ed92ab2aa2191a1edce43222631021ecc713079e1b8cb43857b079e4d841174269839a09a41368368879313a45ba426d84a20f6c1f8826d0546544a136c26d07b6095c050866e84d309a41b4c691176909a61348c89154a501c5fc4269839a09340fed3692d0a08ba0e6cd711ca61a340fe813d25be07f4124813d039a14d403481c70e264854341857b255e33fc06684e90012574436441fd8d1a073429a8268839b07345e481cd07c607f41b4868d04920f643788ac316b207e4004812922310da60e68c8683fb0f8c12483d9039a04f43738c87235e230c418868d158634540fe8d112d0e4b6c68d41fd840a106c18b83c8839b0f8c6b886f100d2071c38a88c31062394c34681cd0ada04f4389868304920f6430e841b062e4b5417491a90a3d07361248369039a07f21f1c673179219cc03487b30d3a1a3490a8b9b038e1bc438a88b710260cd4b0b856d0d224f3c4ac83e317a51a762b6802a8ce7071c378871511722024339868d181e487c0948a7f282a339a339c069038e1bc438a88b9101219cc346869d1c6e148490f812913711a7654d87ff169d19ce0e386f10e2a22e4404868d10424aac61845eb8bd64b22277c18908ee3b521f8c9fd0ce50f4e53c8e59163101a603493e08793411c6734367860609fa1a9c133069307e488c42fba8460f2216cd21f02522f2a135ca7d0691052630d869f2bdd04ae15f94f680d304ac626812b00d209ac0a48b7925da186c2d6871307ba3194608869b19020f4c9e2426b825631f2034c12b00d231e2117c24d032716b431c814d031f0354310814512e904ae03481490326063c1178353038e1c54095826b0c3616b45768c0084d70d4c0e38715117220245dd8c3d0d2a4c9c90f8cd5046204a4b3e826a825704ac66d422f848e48520c7c1490b5a01a41a981c70e2a22dc0c782fb07e20b6430d871515da2fe20c7c367031e08bc30d8193029216b40348353038e1c5457693a286cf063c117814900d20d4c0e38715117e091c346861b112a0d4c0e387130d0634c42338c1125be2bbc3288699067e058412f94412a9e05d2117c18f032605240348353045e28dc0e38715116e34cc61b8a9115ed08be123868d17ad063e0c9814900d21c4c1b383ad187a4c9c11a8be1046204a45ef8d632cfa34dc2338579045e40c40c781751cd61cb48c94367848e35c20c9c1931906064c0a4806906a6071c38a8cdf116e204c45c880906a64854123812b0c362acc6628c0102c2487c8a18c3917b604a4672851b13d2332a095ca3717fe2ac40958cc285b328dc2778bf683271c4c0e3806906a61c540a482d905f60fc41d688b7241a2fe419a8367111a144464884670a362a9464981610aba16c40c9947d02e240c2277caa1152232321f8c2471ca50bee1a981c70e2a22dc90688130e262a8cab28c8f194a119c17d855b0aba0f7c36185b11a2e1a6439c8cad07a61d4a16cc713038e01a41a98715116e204c0a482d920b20f7416285ad0dca0fc454283352c2e24642bc84ef26462c021f8c3670e2601a40a482d920b20eb430d85ad06a6071c38a88bf112a1c4c1f8869d08ce3044328960717b61a0a34ec61b15da307a1f8c1c70e2a22dc9068cc908ce05842ad855d0a22146c2d8868f27ba33ca1b3c06915ee0d9c0348a37038e0d4c38a814905b241640958c3687a71d642bc412b9172202445b93870256487a1b3c0691a650d5e17082e92352585216cc14907ba01a41a981c70e2a22e4404871320b20eb461e921f025250546808d3708ce063c117c16115f5063e2d6903102e6063c0ba41cd86ae20820a4c22f189201a41a981c70e2a052452f8713075a08bc59c88b9039a1a3c4048bf518f2186c5d38ba30b563fe44578333066e2a543158353038e1c54461883111821ee445c88090f9607e4231813108360f7c1aa8185062e1184118806f035a0aa40c38746839b1c4c1d68353038e1c5446087b9117e225445c8809187a31dc5498c4718c6312c09895cb03f2119c1aa81cd030a1b143288231062e01bc53b422f8292297c0348353038e1c5445c88090d3a08bc34783d305b20d9c3488b9286cf4c9c11a8ae3046204a4b3e8a9885b31c4c2bc806906a6071c38a88b91012052452f822f05b21a4453542d98b4a)) (q (ReplayFast.packedGroup 6 0x4dd25e9c39b1ac92f2e01080a8977f395c35b4bbb818a01f21b1c82107360d8cae242478a5a091a5dccf391f36000a5d7d5292a310d5e13f881f06ad2ea6735875087370e941cd83ed00112e8e7278fa31d1a05ec80148e791ce2aca1cdcd7104a22e8c1cd91d4818f4a6402b80c70152131406690b096533c847db438f871e0f0a51fc2051651065e51f8196974f1ef40c64ba3874a00225cec1f903612ca60fc8b0a8cc30f1c5ba8660885310a4221c4430902422a1d4cba3173a094459483a9074a00246578d7d18fe0f9457f88a7222623544188d052b8a105c20c831703f2411c5c74ba3ad1a2e761d2800916520ea473e4b9b9406500c0f683c2971b1a545f34b87814a01725c0c3c108222dd61e081e9078d2da6386857696cf040c9b394ab06612d661f28d6c93d3412482884771cf525d64f489751cbd2d4e5df8b531db211f48bd4b53890611d476d4455955611545574b4f973a1a545ea4b4baa1e2b725a2c03529e92d0e39984cd099630ac080927a966b4bec2654b29a3aa094419f8b28955b3a3c5569098966742d485f84771d3d2ca6a058d709647037c9374b199a4e3f2c6904b078012571257ec67f1fd524fe37b873d127e23424b9c97305652bd6b3a82e086cf0acc1b382ae95db16749be4a8f951e29d233ac67515fd2b7655f869315dd2b4e2d391368ceb19d45774acb92a21a7a556c47721352a5e5568a96889728d42254ab181be4f32551c0ff05d12a8606d80c906612a6e501930107852a669af8aa095274f942ca484f9a0e1a4c6b4449d909e12746594a919daa428c0be9036951f1a545774a7d8b6633c21d2c3a5237209449fb4a7981de1ab253bc089011e524252fc20d14bd29ae28287fe94bf17448bc4a5188ee43ba51ad1e7006a12924fec57f1ded27a6786817f02fa3e523cac48108f644ea11ec047059a1fb43ca823c92eb577473c438f904e0e3a4b9c6590551239e4b98ae8893b127407048d791ae3ac2351ce6f0d46239c73845d18ba2337a4b9c4f5157d257e2d584ca92b316948ed464392b21904321916892b3440c31f910c91f345c48ae84b51edd235e881847b220d1ffe1b892148fd31d7c21a474386c635c2364c6c90e850b5616a91e48ecf3aa475584731d4d1d0e3a18eb68e8f330456e8cc719a11d0e75984731d691b26364848108f6443a364d0f9222d1b0e76184731d89083e076820e86e30dc436446a3890211dc825435b989e0d6a34fc76711f25164768467384261aa4594435b9daa45c423d916686830d6c1a0466f8a8e3aba2f8c59d239917467f28ce48a6f13d468343419a5a35742e1834086b751dc1ad83408a3b54f48b743a5874a35c21f7cff71d390f8e9329239148d0f6eb448ba887b359f4b4485ab2b424a6402c89d12ce602a406680fd094e47d21e4d427092649ca0cbd37f11ae126c0cb803886af0c443a74353acfa59cc12c89d08693521461242d98c2e14dc91f426da46e3c0c72e42698baa429a130c68d18a109260fd8bae83a3187c6e641cd943e4ed44a0413d83f20802034ca510fd10026004806918f9041605e824d06ad01a600492ed027a041400483cf039a09240348c490d1e2a5459c89a118aa07e44589119026631620e6c13d079e01a41268105001231245fa8a95167226840988348827b04f400492ec827b002408283cf039a04f4124806918920f2459c8a9518de31e462c82050dda07420e6c009039a02f45bc41cd838e04141e780090e3622e440481cd18922fd454a8b3918de31e409882050dda446212bc68321450736118824d0d1a2ccc5f89231151d041600492ed020a00241368b78820b00249768009020a2fd454a945318b104161e79361045e01a65bc800980d2071c37881cd0e2a22e44048257001204141308c3d027a0b6413492af19fe17643ac84e90c2a169c5e2426986a6071c37887151172218c69082690a2214ec57d813317150d4e290856d04d10b660e38afb171614746bd4269838e1bc438a88c310622304447897923e210641ef86e71aae2e2c6bd9237067e25cc2d892fd23fe4ea2082c00904ae073437883cf04d209240828d2115f60d4c5c5410580d215b41348249020a073412b800904d225e409e81c70de21c5446188310e2610641ef890312e6280c8d48683215509a600481cd038e1bc438a88b9101230f4130cafb29162e2a004c1cd00d20984134869d1ae209440158d21038e1bc438a88b910c60022134c261039a071c3788715117220240348c3d0d3a3484a3f8afa84c309a4124826100d207340e386f10e2a22e44318c991a42002600489cd025252146a3426984c20f3c12b81cd038e1bc438a88c3106222e44048713075a30f49c3823104d21b8c05e8357062e55442bd96871a4651fc57e4269838e1bc40e687151172202416c8c3c84c341642d683cf039a071c37887151172202461e92ab243e04a43a1822f1041095e0e68caa848f480c97e41d1826644620e6c6f100d2071c1238269027a1c5445c88b711861f2c8da883104ae073413086f10d22483c9c88bc51626074476081f902664f8c95e81b10b4247f2130c25706d107360e6826904a2257c12bc1c70de21c544618831039a09a41288069079e0f6c45c83d9058a22dc8da8863027a1a3c0e885f11932098431c82a30db6095c1f78057025219bc08b953507c6) (q (ReplayFast.packedGroup 6 0x17602e89d09cb31aa45044e53a612370a727d10921be45dc8b290d722b52a4e36a8a929c9b1caca32484f93b6213a721d10309be44224d3c2b90aee269c15c85789af70bbc92c4d6d8bda08342e8874722ed359e7a0807c9a8319ec3934627857e189a295c52b1a6a15ac27585f29a5f55c41a18bc6977f2efc9a141a9835241840d48f3f1f3d348e81490569a371b6473991ac9a2f16d491294849a2334449fa44959cc202943718711092a49941a18a39048134564948379166934469119484998f1c446634127868e049a684c7050eba1c9a683c75d1ec919f633e95b499cf126c6734d01851a264a1b4c369195533fe382867b273533e60fc8b6487270d0c1c983c299e31c142b7834518424f7c12e4ce78a5e2cf42d0959d0b25336e1068cda867f1c3c19f4cdb914e452a66ac3cf136d334690381b6966b2cd42824cc980063c841668fc4871715841c5438fa75a1c441c74cb384f60944659943b2c420aba663c3472b790ae61a183f507960ae2661c3af110117be5e384a486cb0d942f7947299830514b264cb58652359206cd57301b1308638286e115271b6436e8c208693209c1a48a92872b0a4c1ca4cb3868e04546474cad86860f3ca30840725b9329687290e708f61d9a4c9c70b1325327eac293549527167c54943098e560c2229bcd5b0a6e338a64acf0503352a4e2918a92991f09ec9ec4c8d80b60972643c70b080e32f219fc33f27b131de1a183c88a5b3e3c61e41278a5a049a631c0a513a100a615f80288e872cdc385874298c318ac72d4c558b4e56fc2e980e09327101c4c9434580660d14139959880f74bac03d4c518b5e5452627c0e726890f1e0ca83c69897311c00447bb844600e211fc23f04961eec4004c4784a231160e38c448bcb148c2f295c8988b2f4c4e68be10e3622e4a0a81290d1a029c61e91810cd130e63418370983b2ffc03e4c0f828a017a5ffc10124992fce9e5825c97a718ac4104abf940605bc1a595ea939b27340044abb9d822a124e6c1c704a21a344e68abb157e2f4c2d586e523ba18ac7844bd3987a18ac72590451a412afe55f89cd171a2aec3ad86e50b5652ea55fcabf0d2a2b0e5e6860916252afe34a8b9e939b1a341288c3d258622e440489cc957b2c9c6128c15185252149f681a527e92aee315825126c61a4c4ed8231264e3152557c05b266a052a543c27b0c5114fe09c83550c6214fa316c815101218b49c349db829a208222acabb1586113c557445188a211524e6cafb171625e6a458c7c91cb0cbc193946f01c11bee09b89da893b00c424e41498df60522313c62711c925b637294e292b313b454347f1827e1fc2466c25126591d262d5967a8aaf0d2c981433d88264d7a173c6f512d90486127812083fb0f5ca8f414d9e1602860a68bc503fa1c4c2bd80a1029a16a43ac93eb178904463ac874d270652d2050c14d0142109c0128192817f0d0c19e83c28143071c05082510e921c5c45c8863277e39146649501157e514455940a1829a27345e283d10b52071c38d88b910c621e40508d7b1a12352c4668d26814318e43108623084e071c38d88b910c6053401281110b52155c09480a1197e0f7c40d8b190ba22f4ca42844f19e5028631d83d101421acc17382e9077a0a8c05f455787a210840e78195014249920a6c14d0aae57a20a6cbc5029a2af437193f08aaf071c38d88c1111e2af42b6842704a22f149df8d010aae0f3c3768fb919f2321455f81ff026244620a6c14d084e071c55e86e312b234246808bc50e261d8c38d88b7236a25e42cf93c292f3340c34d8cf9130a33ca4acc14d084e071c38d88c1111e155e3478cdf1aae25e4abf414d829a34240a68abd0ada3404681861b0d3633246088cb6829b256455e8427038e1c6c45c88b7241a1f2c2b685a51a021a3c66f8cab1716332423385571a8e18e40a696090252061c5ce8afa96b70f3c2038a8311b52af612881c7134339149df86091f71063e36c818f2c99109e86989a0871f0d0c1e583f51642109c1c740bf8c7218ec14680be91cb0d1447249a182221d061fa8f468de305ac82f434983de154a088d4cd06922f1455e811085b31d046ab411183fa1bc412881c70e2e22e443193bf022209449df8e4513420b6431c4abd8692168c0cc96090c7119de3578676934339144a68f1492b31a3c6bd48cda3762334a42460982721afc81f871486931c4c304857b0c1200245e283d504a2071c3718b5b0c8e268438a88b91012218c1a4921f06a240ec62c434986923052304c009178a09440e389590c122fc4aaf8abd29961a3c19a8b552b962afa5f8c32907aa1d6c5f84609964e30246148c01150a1c6c27a81fb0c112fc61fd843092b31b8c4ac4a8b95164d4a18ec2f1082a0c725f3c73305d12f7e10984608173084c35480b897b70b347b44bd7a5f253a25e9c71b1172218c2a08e4496b71d8492a47958cae1ffa3a1c60b248a103445641a196b60682361c22326d9006621f8019138919de2f5926287ff1d6c1ff95ce87db1a4c67543d9a0fe0f621e6c5af1e250cfe08a959884a3094419f86770e850e6e76387950d8509461e68251272a0fb45e9425184a20e6c73e43a9973a0d8e90c949884a30ea41e6836304a230742bd425184a222c2277c467206107ce07085eb081e07ca0a1d16722ba13bc0a14bd5862e) (ReplayFast.packedGroup 6 0x22e444d86eb0e6e3e2c66786390c2e187c66e85d119be00ac3268985263244fc78b82b50d1509564798ce3046a2d344e98495242a28441ef83e5189a0d0c1e883c12bd6064412a814d23f60af4922892884ab08d45a683df07ca31341a195eb032a236466583d107821b8c4798ce313a6087c8fd825924ca404412a8cc4942348544798ce31036337c4798ce30d32104c7f28a110011125647984130e6e1d8c6678ce3258622e44048235169a48541288c01092a0d3c1aa86c7066604a41e889f92492332a24ac8f319c608d45a682311f62053211acb7711e6338c11a89db196e1a4c34b8cd7049a2ef211ac8f319c6125465d860911e6338c24a8027046a313224ac8f319c6071c0d1962b19ae12541ef85ab0dc623cc67191fb07b204a41198c4d0e3622e41a193c329d21f2c0c38ab3173a40846418761199d1256b158cd7034623cc67189d323f6071c5c383d9025208cc6268ab308c6320c1cf8495134d2e1e4798ce3038e182465d4b7da546313211accbb027223cc11a8ce291e748544798ab294731c046a048f396ee2e1c6728c21199e2df415c8c83040a23cc1ef9229105246d495d8cc51472187c66e85d1289d23ce6108ccf16fa0ae4641820506860d344798b8719ca31dc65d81371a22332caf68c9b829e3e9263bc7051eca1cb42b7839296fb30846678b8719ca313463b8b7d07ca320c3af856f198a211cafb8b4c96fb0cd45c38ce526222df263bcc4d170e33946108ccf11e632ec09b8e8b198a1c0c6298c830d02527a631c6f706ea55dc9154c53866a0f949d94c218eba15cc65d88f30ae233145c38ce518423d946264c21866a0584b0688152436450c1ef94351905306e102957491e70e8c4794a3986862e1c67286e129f228e465d8ccb026e3442479cb8719ca31344798c1b198a2acc1d585710ba2320c9728cce983723cc5c38ce5189a09446008ab302c20eac64191430efa23542e89112970f2ddc5c392e119052e1e60d8cbb170e313419a86ff0eae2acc5dd947f026e333c40385711026331490d851318a6422260dcb87189a1d5c55985730ade333c662884701822d325ddc137182e2d2e404886316952e1e595921496fb15bc6624b7784a2300229fc863101214fa5a5c3510d8e517a595c7571ec92b3e1d18bd8803b00745dd4aa784b2296a548c259048a00e2222c10908890cf632484e129f509f6033808709b24a5a06cc0d9039d08065bb833d03f6325a09ec20103f604f464d412b965609f409549d783da43f24cdcf9d18ed23867678ed30afe39fa28ec51d08ea120c74a47a38ec22322268c4d1095623123b8c7a9107a155426f8fc111c11d1e98385f68c1f2a74568451da15a11f4749434981964d42182c30513e10d1e7d78e9902f640321a2c683000a428a19fc4e309c2459216ec2ef1cb101ae6e2925e80bb01ac02e899281f74b8c06cd56d2c4101ae02e85790aea01ac33f80d912360cfa06cc7a10e5603ea035c05d0af23084382857500d60d1416e85750b5a4b8c2bc8d67039e071406483b101b10d1603585790e0a01741a2962300a60ebc9434345a5c615e43828347068a1cac3998727054a0a7c1744347868a15d42d58bc0868b15e42ba80fb98421522035c9a700ba15e4382857500d603ec16ec13f0686566207dc5ad184203ec1ee9015068d03ee2d68cf105522a8406c936701f61fda035c9a700ba15e461087050aea0d2403583af068a0b744008359265d0b762ba85470bda15e415782a90e420b742828e5f0d3e1d1c72795310c1e037487e42dd9e5a0b7494c43458e0a0d1464682a9154243f44cd434986920d1eaed94ce80d7269c02e8579184215d44dc851c80bb15e46b8806b242a3f84149805d0a0a1a7a035c5790e0a01ac393872d0ee209ec035857500ba14141a387a30a8a0d6c0908d6c8f4715e42ba87050e4e1cb43959015159e148c09043478af215d43828505134e1b844eb83af06b62acc55383490f460d1c40047a395220acc19580ab0f461874787817d1d4a18bc7654aa78bda39e43a3861d22ea456ca98862f022a200486f49d78a3a0d245a5406b8aea269c13d805d05260a3414389d700d609cc0a291ad024209ec02e8293154d01ae2ba83dd0a0a16b480a820d2a1e01ac47385d122e52b3e2f68e5f0682549a4ebc287051a0a4c13d857904e6275c0a783af154e148c31494ce868f148c1a34aa78a0a39ba4ebc5750a3a0d240358e7a8a3b14142f68e5f0a3a1d1c7698fd70aa305fc850405d8af21c14139805d0e4e1cb44eb85510ee30a2c142877093af15d42bc87050dc250540a2813f1a5e00e22a8c27b0af201742ba87050e4e1cb439586e11986275c2a28aa70aa20d1c400455184f60de42a88b34954f15e438287270e561b84266855180ae15424ebc27b0af215d466187050dc209cc4eb824b100246b41a349d784e615d44eb8b872359275e4dc857480bb09ec2bc87050dc209cc1468287208e01740a7901900ae46b42a8c347029501762ba8287052609cc2d58c6300b914762f6855113ae299428e8c1b159e2a9c5be451d8a3a3b4a3d1d0791e8a42643d1909e9cf7543c5594e7986824282035c50513ae0dac2a8950f11ce3b4489990dd206604240ea806a9ce313a49a14e6f8d3e35b272fc5ed0a0a239c567916e8d7713a435d4347868e4822050d67d0141)))) (q (q (ReplayFast.packedGroup 6 0x1e441cec785294a35da1a4c107095212bc1ce834924f644121cbc397220e0f4c1cb91072202115c29a8015020e5744758804315c21e0c41c962b08b9115e0838481086f574475843d3896644021cbc5050952420429a81891d624404a5280ed0086005403b87831072115c8814015802a4202137c0eb09f602520d3c30d0585005608380151d62069c80e81792ba23efa0d3c0151d62069c137910b072e441c88088270a960a7c152910325c6432c87d8f55059a3d4a1cbc26f2216069c04580151d62041c14f818925c60a948658fbf1eaa43ec04080e703564a243f690ff0f1a1fcc99091032212390c886806703b22372137c1a7104e152c50181e70116005475881070cda009c3f9826f22064404721910708ea4d1c42280552ab2221486580b10c5e190c33c426f904e152c3f991032202442423a88b5252a216c50d41a7802a3ac408381a704dd0e2e083826fac3a4b3c8848fbf020e44040269065034a379c02a92e300fa09448658f55038a008c07386ab220a09bc88582a521f64a243f690ff0f1a07b40b781710716440c721895900ce3d3c179910c84df432c96791011bce18bc137817102e6037454994f484df01342a591031c8610e423a934707a6116a0d3c0151d62041cae84015802a01bc137910902fe3efc41d811501da440c1cb9065086e11a425685350aa64404a528043087209440a583af00ae3d540d386ab0f2e12d488284a90eda441a256c251029d11a60f695ea886f01bc1378e43220605fc7df883b022a03b40b8854b220252940219397268d109e25489da872f01bc1378e43002a44240ec817f1f7e20ec08a80ed00c2041c04581e71406209c1cb854b086e3d540408427034607ec82783bd0afa3c1487b92c10b920be4441910d10ba4c84276910711ae441425684f8886f022c0dc806d1e0a4f040554427904e152c881803d084e4414a5191012c0212bcaa144278102209c2a581e700c2041ca519101268e20fc94a878f252e2094175927b220d00561a180151eaa01bc137817f1f7e20ecb08854b2206390ca52910108724c3c23440158db601bc137910903b205fc7df883b022a03b4030842703da079c83283432c2200541ac8639294a485200ace432206152c04190ff01b6015c04481a3002a08ac01c8437294a11a494a929705e243ec22cc2d70585005688190f71bd65ad400a9295294a11a2213c3431801108eb158458820f041c0ca426fa10231147584107820e441c0b2d10308e64402083c0fd02023d54758826f26a60404a528427221a420407e8f5502ca08240838fbe84131e0c3c7964e82cb07640eb81d5221243fc80e85651ced041e88187870fb61e043d4826f084e44340808eb100c2420407e8f55020643ec07180c91482136472191050c1608242a58565203a2a040b29065020e108c4a1874b03464c4c87f42098c1639dc17a90ff20ca10541044a418f0220f40408a9f21fe31dc2a58e7722121dc487e901c84df040475880fd1eaa00f484080c9107605fc7df90fd0a9615948818e43148209bc3c0883d18ef4d1c8804a4182025292213c1011d6203f47aa803d2102038c2139109294a290403b8c45907605fc2b293fd1f7d290688184e1084e442408190fb05e60404758806101fa3d54040908101c61e04520889103a64192213c10321f61a640808eb100c203f47aa90810192138c0ec8d83252a1e14a528eb1210235dc41d817f1f7e43f42a58427220529063c1878f0f02440408190fb05e60404758806101fa3d5401e80812102038c6228a9f112243fc0ea901d18ee12bc88295fd034629046264c77812e0b24626c3bd21ed31162709102984341943f9901c98034204758883b02fe499c7df4bfd9b821cd25eac3df0b622df25dec6e10eae5382567c3df159d10b61fa842c970f08348bc4b81849a05325bec02711e12da61189284969356cc9c7863a95571c045b44a9987a62aac5a4813117f9232612688c90c7504f609e8f068403080454c48c98d020f3c4648f2d0af50066033808700310fc69cf8b7d282a0f7498a811701161b8c1f88a912ae20efc5e343f1a82a0f7498a811701160fc41ee819926292df6369967096ef0afc01c4b4d83fe20c43e9841b17aa4002594c131291607ec6684ab381da49a2508ca7f1896298a4e9ce83041923ce2dd92911c691af61288c3c8d5710ec25786bd29420252138c4e71b8d089e1388227170118fe9d18c3c8c2f332459445d1804258e2285c50b054a0a2c14b864321c2442c94591788a173b5c31f86491daa0a34758449598fe3114639446f8afa17b2213d34708de457c324910083bf15fc0ef42b585fe138c97887390d550aae2c585ec84ab0f5c371875b237d093e11882aa846b07c49134195832a23cc0e38ce2832b0ad412a8ce5242a08d45a688f319c6274c213814d00120f444db824f032a0fc686683f0884f08d45a683d104aa339490a86e32d0e09546728235169a23cc1288c0119c608c49518c4d049e332c1e888d3043e26dc0ca8187068648544e98ccf0a16331412983c18dc64f1a15ac25519ca485437188f304a2300411a8b4d19c61d6c1eb91bf084e08c45be825519ca08d47198b4c84ab485412a8c83046a2d3437191f9056a08d45a6824d00550ad64798ce3029a08d45a685af09521b8c12a8c83258622dc8da88bf112a) (ReplayFast.packedGroup 6 0x25405583490aaa0e2a046c06f294a0652027c0b301563efc880804d0022441400a804f1d62440ca52845c809f058c80e80ab1f7e013c085906503ce03d2027c163203a059487d8297219602ec0599101012a0764008910501563efc00a8107011a43dc17b82f9042a43fc886804f264237143ed808b011217e479a820a811b058c80e816521f64404008910501563efc046819b221a440c9718f55054a12bc8858957273a270a0cdc011220a025426d80ab1f7e02c46e281e70bf241940d281de82cb041c17882ed05e643fc87b910d011a4c820b1c0bb05d600448829101087602ac7df804d012a076404380150212574c99e81631d6210dc7aa819b02ca43ea0cdc211052e432c10a845921ed05960089105020e0bc417682f321fe43dc886820f09d217e42864163a3ae1e1c1e940f58116041c17580e109d2443417f82f9189a43fa04ac09501ea035c25688d681eb4424083930c812b025488440d781563efc0d5826e812b00448829103087e1364880819b08d6070407a809501da03cc87d8dc50a15025607a84e70022441488184d9087e035c88081c102ca1f5c3d580ab1f7e019c0438015020e0bd43cd82eb073a40740848163012a0224070827103d643fc83283e1254d025608380d701ea139c00a80ab1f7e44040268011220a440c26c843f038205943c180771d62019c04382f50f360bac1ce901d0a0e12a47aa84cb0356116c2d7892d01290e760f794be81eb00448829103087e44040e0816510b2441c07a8b5c85eb074c0ea8c20838344040089105220613640558fbf002a17e4305910701ea12ac07584f91d6221643c789570959066e0089105220610fc26c883f252a216c0b285f90c16441c07a84ab09f1059641c80ab1f7e01340089105020e059488384e70a0e12a42114165907212ac21140d7a206004488280ab1f7e152c2b2960103824072008c0111eaa42040558fbf035609bc272839d08ad01ee9718eb08023440c840807b097e441c25491010022419404181d303360bd40b280d7011e041c17580e103e243fc17b82f121f60b5c5e582c285eb02ac008807b09820b6a0cdc47309a6019c07a92f48023059406b807b097e441c880847309a6420407a84c1011e00540838de703d60384175819b037e1cd430682f50a96159480e81d50021066e06b8107011e05940f580e105d6163c03d84bf220e440423984d3210203d400a95fd1286407400f81d5002202a42a5819b081217da0b2c07b097e441c880847309a6420407a84a901563efc00a910902ca07642fd820b09f2069442d9065252a0d2445a40d780f612fc883910108e6134c84080f5095202ac7df801509d61264884816503b217ec10584f90346069442b90650ee2413c80e407ba102440400a8457220e03d406b84eb00f5035e22b9107210244040558fbf0962035c2a58565220640742698473268e07068ec95d281af440c25880ab03823ac42e680510966181c210858f01ad12ce0e08eb100a2173425880ab05ea10842d184a28383115c8839101096242040558fbf002a2b843c087bd038217e417a931f20c9070600a8457220e440457087870fb6134c03384b1210203d404780ab1f7e041c0e080e105d612cc832858f094512ce04181d3034a2aca258d08108ae441c07a9101002a01ee88481d90bf6059410581a30b9a3ac4240807b1179059688187d502ca005488087d90f0a2b8475892952212420405588b506921dc41c5c38b203912b69718f5488d3042c0d287a7263d1176b17807681270b341798092821f13d40ca409580c602ac7df8045020e0254a9f810f05d6371c87f426fa20e44040558fbf008a440c26984b508e609ba22dc0ab1f7e13c400a901d03aa10dc22d84a912ae23b43c6883311962714881445ba03a10dc80e91032bf6577a21bc0ab1f7e574c3d5878f0962255a1cec0ab1f7e041c25f839d1eaa1e4c07381ab0fb610dc286445789ca041c2844437802a17e4305820b03b244221e9c0ab1e363efa1cec0ab1f7e12a425f89571ea90d262a58555104e4072107c107011a473c88480ab1f7e00542749081140203cc0ec9065034a15fc1059627199907060558fbf002a07bc0f5901d210241940d287ee81d72b8497584d081cb09440a540ab820e5744758910301ca441c26980ab2201039688083492102182c88481d9020e574475880ed1c86440c03385f9002a11dc02180770f021e1c3c2883d0ee21f6c9a3901d041e152c08a961102e2275c47d8b3721fe4a5c1f38ab4815703941a485f9002a02ac57092eb118903961a485f9002a041c0d180e51eaa06e4840906503a64404075910701ea082c3ec878515c210da075c0e51eaa07041a48de712a103961ce80eb01ca0f4c883439d8692041c22b901d2ba2068c2fc80151d6242041ce87ee88af0d240d185f9002a041c08a92cf22125744758908103b2082c1cec39d0fb10f4e0c48eb0872f18bc4ce407b81ea005403d40ab820e12a425a80ab1ea90d2684081072ba2529400a8349072e0e9454b8a52872f0d241cb814e869344041a4910708ae06521a4c10703123ac407683d320ca0d2422d8781106647242828cd92212441488184a92b71116e88081891d62010c00a94a500ed0d2688081891d62010c0d1801506910f4e88081891d62010c0d1801503720d267aa8349012a)) (q (ReplayFast.packedGroup 6 0x15bc02e44378e161784294937f247a0d0c203875511fe1ca439690172811108e0b0900a85db14741764421961e487a137c11f04dd0446b448110881301ec61f440380824b620cbc5a1032d0fe6098902087ef4c44363954487d70d541188b4c87d30534ae243e1804e1c6a1e9c23102523a0c05043c1849a23240a643a1804e4b0a1cec39f276d0e2e3048d1286fb0e84b3043538b5617941e78cd511a6067415e874901c10d263ab86ff195909a6380867b2a15079e7f08b8683770ca43a0415383ce027c24c8f0482371c947ea41118b560d4a027c7590baa013c3b981bb02221b942a983b12379044608884ff0baa1d6491e80088223054c088825104d2298c27f8111009e17543ac87730376584c08d825117620ec41d68db9237909a608885290aed06ee08884ff17622c1a0a9c9f90237094402782690d6217543ac87732912167408d81bb06fa26942cb81e902a64b1c922834882a7054c741437d8716013c0dd861f04a21c1c55b906d029d06ee2ce85d502360944027826906fa0e7455b814b029e014c372852303761e521cec37d0717044491692c70376148c2bb437d8b3a175412889a50b2e06640a741bb84a2013c13486b10baa1d643b994892c2607a4922950503750d260888251231615dc9bb93708223013c08894890b3a09a435895c7248a1efc2ea87590be21dcc1d8913682231d642ce85e6809f175402795c702222efa188c59d226d0bfe5c486711705013e5d8804f0baa167483f9120822317542ce84e509d24872027d5c70baa1d6417f8501009e1b54365961312a204441d887528223571c17f859d0baa14045df825129121d0c088818909fe4e1435b831122420eb416082a885ff0444ae382ff224a13a402742ffab8e17542ce86d50b2609440ddc3af26ed013e02786b7224904463ac859d02221b54b0981bb1d750be66cd82f79c4a11dc70e4111809e175408842f580d22c5a176d0bd216611dc74e42d185a206da09ac13514d90b06291859520fe535490b427d87f23c14004427184e23a540798ec484e303bc076909084df0df40b9426d95321e642338a5684b70d0c5eb42158de6258a108c64317c5083e371884c8417209c3f9937883cf0f3c9d086dd11c63e220efc3cf05d2096c0528b768383583c5d4419b84a22fd20b1ca6318050556099813117d9041e97195d10389035e97180d8812b0fc45c0407b987a01ec0598107038e035c71b871b117223044318879111e02549d180bb157a31043ad88c8812b02cc08381c70e3622e443c807b1852305406b8c250a2a3024247908f0582310203dc1070166071c38d88c1111e22e443c886300122fe461480d7151202ec5938abd18821c2c03d8094820f02cc60a80d7184a4e8c1e7810718821bac54480bb15762c9a083ce370dc6237c54440d79c6e03d406b814c81eb071c61e85a11c6e12a437180b3182a25dc4bd897d01d62c9c07a8f8b297630a403d8c41258622dc34891b5173e04ac5fa819b183e041c0ce85e2820f4f041e586e30b423e2c083816502c6055407083250b62027c91582e907be2a9a0cdd2c31182223c45b91b5257616ec7fd93e710e60fa41f5949d2c3241c20b2c3cb057a0fdc1e24107833e0f2c37185a11f16041c0b18a5b152210941de82e082c7168459e849b19ce227c2ef94ee82571b8c2d08f8b068633f459083f5033e067415f810714b60f04673410784b2029474840f59c6e30f42d086e30e2625f400493a3278601ec3b18c4101ea067420294f281eb0f3c1a180f5202e0afc15e9245167a29ec54140f58686071c61e85a10dc60f7c20188f1259649142d8861f284a2cf49be8e731f122a4409540eb8dc60fc401591f900120d0c4e588d881af09344ee40b3a77e38dc05d80d7187a071c2d586e52746476c05940d787b204a40e38b270b5630a45428cc303f61c6c28788b90b621f2c81081b7030e02442a9929881672fe42b68b47164e1c5c45c87cb187a00249d185ab12fa0d4c0948a85173a118c0c383df29e502ae2788b3c80f725dc4bd87370eb21d6c6148bf901660dac013871b1182230c447883100f62c9c0ff9237140e181420d81e505e2135407b925a80f702ac03d80bb987a38dc1f893a280f71d6460a875b17f230a4254897712f62c9c0ff80bb183e1bbc45991b30a261dec962912b117222dc46088c30b7216f4431920d111e20c429d89bd083203dc17880c325ea00248eb847306d601ea05dc7370e561d6c3ac8c2901762c9c5fc8529038e1c6c45c88c10f96223c323826c81772fe459381ff12ee25ec612800906d6009c38d8a071182230c4478831137a48dc20d84d501ee16dc178925a81671d6c00440ab8eae30fc05592a9186a30c2055c757187e1d64614875b17f22a14102871b1182223c30284f1187a24a49d1409583fe281c38d83df1e222302046c057022e06e40a5407b888a156a03bd5d91dad013e2ea9125062622b2026d32919c1005606583070cc500468409101009a035c7aa8095220e17ec0089105002a03ac03d404da202004488280ab1f7e01347aa84af12ae1e3c05d9102809b440c02692e32949013602780ab1f7e4404026809503b200448828015011a09f494a878500ee58040598eb08177013c0089105012a136c0ec808700ce1e6c046c0e701da01ec7aa404f811a3ac402791030167) (q (ReplayFast.packedGroup 6 0x44d4851915d11f245c403181d505e61532105c22304160652111c56d032e050c0dc85ad005a0f3c28281a129523cb41de84f88417022c0f9819706b507ce11786828343040c59a419780420eb40a181b906520f3c1728021075a050c0dc8e61065204fc501808b005a0ef4748823110020a0c14d829d0c4a00140a38129242a2d4c17681972aaa22e440480e4832f08344538cdb13d2447c48e8f0082871484b26412780fa03e40e7402f975e0d1a016c56f00420f3c01680090eb63cb44ed824d004200b400483cf24a100b62558bf10ada00841d68e55005e00841d6856d1caa00b409382511986022c2b68e552416050c08b89ce82871b9429092fd04a2052c63a92651f4a115c12b41278ada148401785ab014a13349ef8749166900b62b68e5500420eb48f6802d0ada143c017402d8ada395401083ad04a20f3c01681272416330c017402d806202240168f231289049e372852125fa47b42b68e5500420eb412881270286330c1a285ab0ada1c241ec9265022a4a64927809f23a217a428691f4828739541d6802e824f074473e402f8a0a14dc84f402d805e00b426940e586aa102201cc0392416597a04dc1a10071008607285ad0e220d0c1f1802101360a741e7825126c208fc14d86e5178e55c40a180e50dca16b4388834300420f3c1289361047e2f1cab8856d0a09026e04d812682870dc45d6409b87c6026c2b78682824f039401083e30a421b9438883430446026c52393812ae259342b7854b0286049c0138d731ad219c465c4143850a0e44203814309f5039604d802107c615bc1a187110a421b9452382230d864e0407282510fbe330c83f819700aa4b8c14f9401050a032c0668101209e45ac35b8f2304222d420cbc54b0d060014093d0a31daa459c8b6820b22b9039607286e50a421c441a183e30042026c2b7856d148e088c9c0829b0a960a5414e80050cb6430474e90b3217a29e484a40e581360e941f18343148e1f7c1e785210a921cac072409b8042092c13d83430dca1c442b783cf024e16ac796822d02d6331c1cc841d013615b40cb84d11df9065e3728711068605ac1cc85ab198e10742b680210a42045c01683cf1e5a509c111856f0ec616ac0108197081a4a6404f81f281370d0c3728711024e0f3c796822d04f605ac1cc85ab198e10742b7856d01360f3c4698762845b049c2d5834318ea15b4a35412787c62082072c39f065210b2010c0210ade273c4ed95c481371c440b58127077a0e62036c4070e9d0086036802100460f8c1e7805729f218a41748e39057a014c07294750e22493c5b892210ffe195415195da80db0f8c1a187110a421b94523806d013608a4543409b8686291c07287112bb60e642b6856f079e1b942a38735083a142a036c343148e03941e787110dca151c39a806d2bb60e6420e871106860e642b6856f0962493a036c6e5079e0d0c072871109da59549278bc70ada0f8c1b5854b058a09441d781a32ae22dc41a991c300da026c11691df29e656044d980831f32534c1bf9039200a409c26b903286a70f3c174828d14d508b62a594f306fe41ac73f906920ce416c105c0ed0d5903961a18a4709fe03942b6816b079e51d41f1856f0e221b94105935d2c46052c3ef8057045a1cac2d5859f0ab2276c2f78e5521323a3c83c90a31e8a42745568396845b015c71c83cf0ada15bc38886e50e6a1594116824111b61d8a116c553077a2f62105c343148e05ac1f187110a421b941c192b104b653cc80b859f041608b45e393810cca12841a98cd289ff03942b683cf07c605142b284ed09fe1554ab88a6a8aab0d0c38886e50aaa029c2f7455582d60f8c1e785210dca38e4a7c899b057e4e0227fc14513810396072814509fd147665287670902294227fc16b079e51d41f1856f0686148437283c90d0503961f1856f09fe0394427850f8b56184a072c16b01c913fe0b583430e220f3c29086e50b3e15942c98bc709fe052c52d838126b913fe37287110686167c2908593178e154c83683e3079e008402b86291c720ba41de82a317b10f8e1a183cf148e188427f824d28ea143c0b583e30c76147402b82a3203114761a18a47049a0f3ca3a850f02d6063c27f92b107061c4483f825a8a1f0d0c290820f049a143c05089cf0ade5712287c3430ada0f3c12684ff0ade1c442a393c50c760a441cf83990a17101c3b144ff8ade0f3c290824d28ea13fc00f856d1692142c9e2854900ae3a4480c8d010ec5142e2b7872b0b560f04ae244ff879e0934a3a8343148e18841f1816b27d213fc2d585ad0a8e2bd41de812689ff0d0c5238621079e0934a3a83e30ada05ac9f4856f278a0934a3a86210c46063c1fa8b5b0ec5050e002814289f700143418a5e89f310ac3b144eda5c62a8c03e44d380724d840a544d18bd21d8a260c02711e24f8a259c35b032912c63a28762858319d40ca41978bc20944a6a8197058112be3108d34895b0ff41cf9680895739f4ae283f11a090886508821f9b721cd20d0c221043e06848f5448f874e09bc36f446b81964b4222ec84720a6344a0aaca4f02aa2cb409b8b1488b714a48d844598ce20652063ccc3018d115e12881951ae619c46198af102622e12182c307060909261248a4b14d207fc5384249947e092458243ad84a20eb2222c44f032910fe1d182510877) (ReplayFast.packedGroup 6 0x20428a822f90ee08b60fc890c844702ac5098a430eba088c450887d0dc2020c04393ab13de16949e14223a5fe28f404380851d3602f451b4147828e07ce0148940828f04d40558a430106021c0408147143226fc0ff88770a2a146c4f9856f1419051e12880ab0106021c0a393b50f92484c0dad3d71425051e05581350106021c4b089b127ae21fc3e98146815702ac0da81f3036a290c014813504a2013c4918961044630a20daca43026a020c040822d045e08fc3ab81b5079e575c4d593bb0272399a0dac22d036a290c11f8223a76a07fc3e987d1112620bc0cfc41907be067a0dac23f045e08b404180810496203c3e882230369092e111921e847f08bc11680ab049608fc513424b81022ca448f422f815608bc524423f879e0c44521422f94861d5c37083cf278608bc4cf422d8156290c01489470eae0f3caeb822c845f26dc2c5923c845b04d401489270156251c027893914861d5c37f8931177623aa111c04f04a230a4098890c83fb09444b541f384a2260a0cfcc0523ed051e1fc88f6815702ac0a341538d1e277a055c1351376290c2d083cf226e02ac298852f03e502ae39b81fd0156290c2d083cf0dc24f0c09a807f01060204019801f006a0d2c0cf8a832b3e500c0a987231e6d02ae0fe85b1148616841e791370052250450f81cd03e607fc3e98893015618020fec5a1079e290c89b937d0b26126c0f9ca43005201fc0438085147a07343e7868d113228bc74d8a9103f900a65218135288e00a20decbbb121106e609b8c52805704dc6894029805200aa0d0ca490b7628120a1c4bf27f1028e4ae8691147900a605180290b5e03240a1402981464c5c05186e129c206e4040808500520ef43918f58805300a405185af0342032c0a141a1837208bc0518929177a06f42d786e129c2139493d8bff282a068482394a900b60efc1e690b10b222f1ca6787010e3a1c7c10c41bd810e020404284c91eba2c7c15e83bd256a3dd47c291c70445028e11781f3037202040de8003045e0f7404380851eba2c7c1de81911eea028c11f81cf1e9629241258f83045a0aaa125c08701021ce47c284e91f0217ec50f423f837202040438b1f010a3d741de8f75032208bc11f40a3810e020405191f71e9608b648c8087010205e4116423f8102021c0428f5d25e617cc7c282239f061ce452441bd847e06e458f81bd010e02041ee86e104461cd211fc22f03e7128c06e856309d6137425284471f22533c11781f3149108be0dc83dd0b46599a116c5651e5d088e3918f6a83fb589451b41f39376020c509899f19f628120dcc0a7028f277c3478a3c826b04d40a38a42835f020c040892111de254c1b193ba828f0e942b980830102051c4b5890103e624c415c89ad1319051e1d285710dc2051c0d791f9124506be2b883a5028e06bc0f988ea835f15c41d28147035e21ac408947f037207ce1eb954a83730ae449241af826e4f542b886e10ec2490c4fb81fd1265051e0a287cd240a21940a381391c81051e542949912dd05160418081277606d409fc133150904d60a381451486094404181af03e604d4480856f120a065428d85b3182621ec4389241027d04d60f9897b010e020c09a85850b62469c9eb8081044615d450695f928e606e449942238b6215bc38193ff13e504d63af808310f621fc43887d307f22b1c51b8135044615bc4f74135810e146c2d9813524820ae44c4422393c2030449941f3a7aa07cc542813312460f5c11189670b5e3aba111c08701063cac227896483e7021c04193ab10f621948f98918835f1d7c370808112e224240d789f70ade278c4e48137057226540f98b2913b2538449a41f3810e02040f941af92e224240d789e30ebe0ae44ca88472bee24d20d7d50110d6204415c947f1329051e0a28a25141e088c4fd8083057206bc4cc86ff27fe16c40a34223874a15bc1118c28835f289c15c8251133230a40d789fb0ade088e689890d041704dc9ea41af8106170c0a3cd4f12190516521814504a21d7c370814703fa23aa0a3c3cb0ebe2794aeb85a1150a27bc041808102724eec3e688650a82111447e414584a20ae43af86e1010602040a289e503fa16840a3820b03f604cc0d787cd240a2194b05853b0d8e0d444b2844f12cd082e0438081124624ac497813703e713d4227854110aa12ea0dccb291321051e0418081185226644d68938828b0f2c3af81452bae344a0a2c25105720f2c3af86e12bae02044b5898d165207f4498413f958e28da082c25112f503e6372857a807316ac929402d820a16b41e781c9020a4c5c09f856f0a4204146608145005a291401c402d8ade15b40a285370a0a0f3c2d681050a42330407c813f005a00840188147037208340f988a7234a4dec00241b980621c34249844a828f051c1d681658d3e06520a3cb3f02ca12720a2c56d0a0a051401881050b5a0f3c2908cc101f204fc2b7814718ea07cc0cbc3710329051e08285ad0042002459f8165028a127401880370a421b5c36d8a350fe105160a3813f0a42041466083cf26c200e20a1c0a7166a24a207cc07d01f2072a082c56f020a022c0a18145027e124c01680211b9a022c0a2813f09261c3450181990322482c2b6852a820b065c0a181b9028a0084501808b005a0f3c162820d03e6088c1059281020a00148bc90371ede))))) (q (q (q (ReplayFast.packedGroup 6 0x1bfc69e80eb19262eec60b8d0f1012522c90f938716e604a411893692cfa4ec2075c0ab1a86262c6a540b59a9602ac5958d428157352c0558d3d016a0e8c5548c86816b09440758c248157352c3ab8251184a03d437f80b5015503d607a869517a103d66498d4b04a230941be80eb98d60cd40ca80b51a1e114c6138ade816b18ac50a8573087e15bc6958adf18d6352c2b98251184a34f44238b730eae4da495e40ab9a1e2eec56f4087a08a343a03fcaa9079e1d643858407247a02fca7385db04ed01660a690cd07b618e2026c137169500de2b083a6806b00d416582cd1be100d66ec82c91bb500c686787af05964352011c7290e6210c498d400789be16c426784db004600c400386d5070a159c5018b4502e5001e26f85b1099e136c01182c5006200dc0038059006a021c1c18959091e561c08f92b106ba0f143cf872d2cb500d62d884cf09be136c0118031058a00dc0038059006a023c02686670d6e083406580db1cae498c03f835c809b137c2d884cf09b6008c1628031006e001c78e8059006a02d44ac8a0306d603ac0559123228a013489d40eb9efe3d6c7bc804309064caa055c5b1099e137c26d802312b2047422486d900620b1401b800700b2023c16682c921a22b147e3808d015500d601a941712b242c432984bd1406209c21b820c806b023c0758033003e00d408f8fff094d03ae958835d0f3e22b461540599b5a37cc1648dfc806f47fc18682c3006600dc11592b1094e23fc66980f5009e47dc836857a80630b14898803113aa001c5ed90da806344c416291271d460b1c07590da80474584011811d022a41bc7f38a1d216d008e8a08e1f058a4ac48bf802300620164413826f02e641bc85b836b07060e1488a932508663f9c894835f23fe43b436f82cd0a663dec0e1859680b3450470f82c50ac2159c082912905920b1c7bd90ed011201643dd41059c3e47fc1ae95870766254461540319c3e0b1401885610ace15b4082912923fe30ac1ae41059c3e0b1416482c71ef643b4044963f158a273a018d2b122fe387c413826f02e641bc85b836b07060e1488a932508663f9c89485452809008e70f80370062008c08291ad025609bc0b8817301b60f2435b412b8062008c01b91ad058a159c095912923fe34d2082c037058a04142b085670256069c894412b8046387c16282c721da12bc466410580464ac4413906f216e4c947f3890302a103d636a870d0e1e506ca7a8037006a0b0c06d817681d701640a1404d89060132055c2c523fe423485b90910592505c25f8f4881470e04b0792b12636047cac3408d84123c6a043c383140502160e38e7c81071b1c95f4081a95e1834046855280ff568c1d6402980521a3451e4029947a00a40e3807f2012227203fc153005201fc20980090102021451b870f0106021c5178a490c3e0e8445c8879068650940518a13275616244f781d11409028e014852901d641b4502894113de094474480f4810b021c0428e9b14910206014807f082600242038a2f014622e443c87cb04a201fc51e8691010225741e7868f2192277c1f881cc810300a403f84130012020c043808113de28f44bd869127564eec4ae8a1312820664a79407f80fe028e014871b038e00a204ec251081101fe4dd92ff04a222e443c88090f9601fc4bd899f014600a40418081270e487c1188129029a0fc4b3e8941277627ba03fc6e300fe020c0438343164233f41fa897b147a1a444ae82bf015608c412c8105128247e40cc8cbf0322287c5098621013a0d940d08584820b020c04093bb06aa27bc094811102a502ae1e5802900fe020c043814d0f46360450f8a49025606d2036c021134d00a609a89bb00da02ac0148251129100a605581f300da290c040834d005225540ff88ef02622ca44a583a3010602047a2905b011a3e92014c0ab00da290c01485730ae206bc4a740ab923209444bd81f303f202ac0418081026206b43e687d1240a20bc1aa8a1f059e301a055c919020a07cc5218083010207e40988695035a1f34902948b133e341c517406d805225040558a13026a0514521806d0ade020c0408147136a26bc2d9851b297a07ec47b4147828e0514521806d0ade020c0438081036627ec28d822e8367020c04393b503fe1f243e89213105e29cc2c2406d828a09440558029026a020c043808100da25c44b08923185207f428a81ff10ed01b60a28a43028e1d5c37f825101561b8401481350106021c04081b3029e06f44f18d13135624049da81ff165204c43e48f971f5a263490983b523a601b20ded31d141e06f44d841b3815600a41058934828b290c2b98a430106021c0a287cd0f92481490981b32756161c28d857113c106ce521814704a202ac014893512e2278c09c921f079e26541d188da828b09440558029010602040d98145126a25c49dd89e2836700a409a80830102249c4b093bb1355051612880290106020411181b3028a07e4480422384a2248c105c931041623aa0a3c0ab005204d404180870102051c50c8947137e08b44f98515044508b652181470052251c09a89bf015628640418087010215bc506851b044721dc0fc891e828f051c0558a430106021c0f98223141e08fc689822d0f92484c2c4856f13f508b60a3822303e604d44da8083010208b40d9423f941e04d44da8083010e) (ReplayFast.packedGroup 6 0x3bc0eb84df06410a260f481950443378423b8dde837b37a43398daa80f307a41808d9b1bca010470a8dd703ae005470082f101de38940b68079037a1e2427084d9100638c471487fd11fe37da0f4c221032a0a740f4428188fa0652110c2211c0908be241819484433634703821f88ee06520b6c06f02da0bda0f4c2f902db05b41b68d9282db11d423e8d9081f3065471584731c390056b34816d002902c61a28dc2802b02c400a832f05120a347068e3d05aa0c9c07c8d8d0502377402081e90c7a152c3668e0726e60dec95a8e08816303e416a86cd0d96065410f80d301ba0cb40588666843f005447280cf01f2005419783270e621ca41af85f904420a641518ddd1b1a087c2178dcf03464d6c729422185aa1b34365866681f3005419786e10542574410f80f925c656aa10fc72f0dc61cc439486e10dca1b9c0a7822083d31b2c3948676802b1b4439881e916ce00541a9819481630a8c192401583d20b547318aa1002a0cc407f80b102da065498d8e0d1c1212146c640158d9a1b2c06f801481632a8473186cd0d96040c0589593066107a60b682d50e5e1b8c39887290dc21b94373822f15820c640f481ed03e20c8c1d680f9052a373c6e18615058258a40bc9317043d0c8e117872905aa05b4560831903da07a4336829905460a9437086e701f2370c6ee8d8d1b9e372c2fc817d008203b49848aff150a4b5c0d2823286330c8c96986af082108be117816d263508be191832b05aa1ca411787730bd638f418c82991c1908be0b6822f1c0600241ad833d06b90d7e37080f886bb1b8c3708b5919450d6e37086e519160f94694433d832a114c702422f80121b8463f416d867a05b406d82d50e5e1b3436887290dc21b9413d8c8f2cca08bc15181f1208215ec95a8614867b0b5436686cb04f6065419e866706a70a8c1528324867b1cbc081832d01a65704284432d8d9a1b2c058866a85ab0b54180c6e10dc61a0a10fc14f043d0b5637186e105aa32d416a8301067a1b84106832c868b36340be8dce867b1b843718004865b229c718430195821b8c370830126b24abc0028e0d052a0a8420780b106590c0637086e505aa1b2c39486e71a4a10246ad8caf17762bfa16ac6e500fe1b8c37381c7041a38c419e82d5060237941a2834718960dac70686930d1a30f411b8289073e0a846f78d9b05fa28243f3878f114636c416b8b94868f358c34d8d6a868b1b8c6af868d1add0cf6372807f038e08347188b19038e37dc34386e7187a514c57d432da53a0652192cd8d1c1211ec70343198e6251d47314311a9ae4cfc72e430daace30a2183d2a307a608ca164c0210af1079697195d12719067e0cf92e100fe35e20cfcd210c5601fc73e8251187a18ac7258e5b1aae14fc0ff882b1116067a03fc25507c2230c41888c1111e0c1c164807f003601ec6448d13038e348468e8b5f13d61a4437681ff10163ba41788195249618140f284d501ee051203dc2c904a20c3403d945314c10c360e382510c1201ea183c71304a210240ca807f0036095416183e1118620c4460888f038e0b24183838b208a32240ff92371016106c30281e505e213dc27989eb1a421a440a24307838e2e2c34880bd15850b96128807a8597314412e42c984a2031c04a82c384a20aae389840915ce514c723407f80fe095214ac3ad1c1901fe03f8251052a4e4c05d89dc852b094412a802727c226849ac840d0bb22cdc3ac85a704de491430a426f8b4e570212cc7591191095600d8008820b04141b84031a19e00c47a88f60849727b464680028037006c3ad83c10495031e38993930811028674186390b56031c050424b80362f1412a82590eb60fec3a793ff0dc60f2c12589f51675096638586d30036094412b82310c71006e6b883fb04b21d6c194801a84b309441378c4704b21c4c00284951706094403d871b11722024a458aee84ef311c389807b092a2e0c5718aee84df09bc1fe8f4684df261c18383fd0e1609643ad92dc84b335c412c87bf07fe1c1c14a824b0eb60f5415594b90bba1994518826f01c210d414189db04ee125a155ca3107aa09643df87070eb609bc218874b08022c94410426f864a0cb413742599ae209443ad82ab188e0f5464c8f2d04b10aae25682958eb6546c151952084ef1efc1ff87070a064914137c5dd24c509664ed823126c64c9c12c4261838e276c11892a304b3098463842578e262144204424b84961c4c027857a8497013c389824b0bc215e2125c59f0b190916777904d02fa42ea11fc0cf01a617d2117c70b081e4f243a841b3a226285c27183e5066a20c4408877d082e10649c391ef01e607640d9422d866a487c84488070b62204c48b88ac845709ec41396648417082c68d422397221824693420b848a189a104c5a711d107f636686e32cd500a6014833c83e700a420141eb80523d0a0e8c02929bd073601492d8837b00a497741b580520c620d9c029138d05660148158835f00a427e41a780521d920d0c0290f39030e01480c2832300a4448415380521daa0a8c02924fd051e01492a4828b00a492b41438af200842bd41358b6a170c62f40ab8e6e02aa095c1e903d647da082c7250d3d03d6058925e81d74e9456d40b5816a03ac6358adf04a230942b885731a56414c68740eb816a31ac6a5825115be30940558d430eae)) (q (ReplayFast.packedGroup 6 0x1cc0db81b1012e076c5d3878c80c3018405581f916e502ae00d8c9280c303ac05a8573015609440a785711f4a1c940308d0b009a1ed40c283a318ba0cd4a2284831f65018600d8251016a15cc0a780eb01563e942fc81d700c201c403983a3039e1ed4415886f030205840ad815f1886315c597950117861afc289886110d61b1419b87d3173a06343e087c724ea054c443845f089a1dd4af184db0b96030c1f3841883af094405a8573029e03ac0558fa50e4a1d740c287b52732073e0558809243e218ca808c56839703cc0a240b59a7a2dcc0e581cf04a2309400d8c9303ae0f9405a41d783fe1064415880929162b7a0e5c1cb18d5073e00d81cb001235220e5c1cb1a92073c67f8ea0839f072c6a483a30036324c69e8b7303fe073c6a58d451a8e08340e8c69b2149073e0e58737016a35220e5c3e11172230444781cb00fe065495e8cd5030e1f2c00d8c931a7a2dcc6a38e5d26ae1a340948cf30222350a0e5cb730e26094495e801b0ec60f3c20490451a8e343c796934c8037006c95e4087800e231a00dc08700361d841fa839c803734f400d81d11a8d006e0e785f90396352400d834083a3021c0e58d4907c222dc8da801b1a961cec25b8d44839f021c388839f0481072e15c808681ef013444540ab826204dc5ab40878156021c6a489cd1a85021e0558d4901d631ac5b981c7060e021a075c251184902ae1288c25015615c46958adf01d6414c63540eb815615cc68740ab815615bc381825115be309407593a51a8503ae0ca8c6b1a1e0cd42298c26815734ac07b8d4b1de602ac37f80eb1a9602ac37f81cb274a31a20e5cd4b01561bfc0ca8161158e0eac9d284ef1a7d03de39b85ed0ebe09440e585bb01ee2fbc0e78a8481ef072c2dd87370bda15d43af80f715be04c459781cf82c20f2c1d59283206903de0ca80f7151a16ec90f880f111e53f455c85ab13c903de2dd86f5032a073c5978161243e201c906855d08ce03da0e7c5bb0dea07ec42393fb2822222c1ef87cb101240840db8351030e0b4c19994e91749072e3af825118522db46338ad9066a522c403881324360f7c1e59418837b1a346a340f98e22096a07bcac716dd008e07981d90289005607b82030c09001e00386e30dc2008c34182a705260a7c31e80148047008c003872f0dc61cc439486e10dca1b9c971944d000a389407c818917fa073c323407980f206120b1c101261902160f88a011e3d0056003801525c637746fc80110ce636a203cc04d0f69008e0118085000e005439787310dc21b94373829b25c6035c1748a6300f2058c6d98db7059a2f92011c0230b621b9403f86990dc606540de877f15e506f60de80230b621b9403f86990922001c39787310dca1b9c06b8a6e837b021400380150e5e1cc437286e725c60a6c06b842700f236dc0018db3051e36d40b6c2ef0a31008e011835e81df344c52c8c2880471b9403f8085000e005439787310e521b9c30a81012ba20a6c153828f25c6079417489db084e132c669802314ce36dc6dd8bfd1b6636d4001862f17bd02c6080885e810b001c00a8df90dc61b84042829f0d063774149863d002219cc9718da8810b3814706819508ea381a003c195010a364400380851b2e11cc6c94085800e021470c84771c410216003847b131d01e637286e7029d00d623d81948047005401a8da71b420b1c6d24007800e1b843718084800f008c0ca86e30dc2001c341816c800f06f407780790b62001c01181e9002a51340f99025055237746e78df91c1e59b4187804101da0764179833f043602c40e641bd81de4adc00340ef80f216c400381e9002a1b8c36587290dc21d3407793b90d0625cc1c081bc81df01e42d886cb0e521d34011819503d2005437186e103961a0c32c897301de37f423b8dfa81df2b0431e8195044203bc2d886cb0e521d3427486e500fe074407e92632635074600a873105d207441668da31b3e36b4177821303b2137c0a841d18dc61b845ee41cb82da065203cc007004607a437187310dc21b940e581d100f201fc0eb84e71ebe182c28683791ac907ce36586e1052207f20ebc1951c4611dc70d41d1800e07a400a86e30dc2032c06f831306160c3c28682ad0c161a0c6f18dff1bda38bc6fa863d0ce6225c6d786892712389a0e5c1e9002a1b84372836b277259b415483810af6182c6ff8dd51bda22a46e44079802a1b8c3708079039638b46f18dff1baa1a0c148863d1bda2d8493887812cba3c6c0be8dbf259a37220e5c6e10dca182c2bd4079802a409470581f10821008e6cd8d8506be182c6cc802303b21b8c3708d9b0d0618f40f48d87002a362c6c4867303a235fc26d93891b29001e00381e91b0e363c00a8d8b00f218f46c281d70396362433981d11afe133c07e93890a1a365430584db1b31072e6cd802385223632003c00700f207a400a82b3055a09ec00a8022800f001c0dec6e10dca15ec2bb860b0d9d001e0ca828900f218f400a872f0e621b943738007022a053c67481a30396280cb3681f308ee06f46fd41f3802a37f47098dd3251236b2003c6e10dca15ec30585f9032a0a2400a86cb051a11dc6fe8e131c0e09c46e98dbd1c460bc414881d7082a05fc18e81fd000e07ca146c6e10dca15dc2a5857b0c1601e431e80151c0a0a4470b8e111bf6374470d8de905e2) (q (ReplayFast.packedGroup 6 0x6a002c0b5000e34641e788211e5a008469880051aa2094461882c905721d5c6508d6b1ec6045c082801b0a4604845778b83026248dc445889310120faa082cd510a3604142c04117994235441028aee820b354437a848d0d0a23cc2e784f12af61872002c195004234c40828d5f08ce20841e78ad303e61a0c002820d068e4672082c0211a620f3c1a1870f10422b4c0f98d691ad60f8445b81052ac6006a082c3cf15a635a41f088c10f72056c6508f2d04a230c40ca8aef035a18344cb8b83026207e42218184800f02d400383cf04a206ec6448105017a045c69281c707c201fc45c8d2716321f2c722881b07e20f7c5af94f3030e2b243238b9c822f2b4ca614105800e06ec08280bd1a2632241288349041a2c64564820502220fc47224111829e191c7da41059a260f3c69283e1017a01fc45b8d2716321d8c72291b5130a4f4c00d4007849a041400382a30c75001e0828ffd022206540a183cf000d0446152863a820b0f3c17492e3020a1a041d182b2820b3cec1e782e925c60f8c0ca825106860b141f483f10222027c052814b022e04542bc81ad192a53a4b2a800707361a8cb2b8429099e0dfc0ea814505de1b2205acd631a4202d407ac2bf2b6102d61f18d37016a35bc37c836b01ea0fc40888ffd171604a40ca82511af2102495c8467038e1b143638c1110da06ec57d82b508c632aa07ac0b507c60f3c07a881d1ade34dc0ca84671a06141416c83a322c503d679d8d7904a210240a6823101ea04a40828b8b02622bea082cd1b2c9903d67be83e0816b3cec1a1820b284901b61e7862b0d1a01b415c8ad318c2355c07a8d21245e00843ab8d371e121bd42dd80b5171607fc5679410816b09441e78ad3016903d634683cf00da2b4c6ab82b918c218ac29a81051e1203d457d4105977a067a07ac2050e1e094461e804d026e306c3da888b0302344469b923502ae006c29480718b6215aa036c68d0c5639f40368d2115ce514c07a406d80420d0c0368cd5080e08aa036c62b15ce0944204868d004234dc73e83e1079e0d0c784821d003601b4094813114462e2a036c3cf0c5639f434680211a6e0d0c1f08f09043a006c29186ef04a2102491792f704620b84036807106f20af43b1840518a903d61288e3680130f8400440e1a2b6455c2bf9066801f03d40078bc48113452487a82cd1f0d003ea23800f032a03d404491ca812f1d7430a40898fca0412007c00f0ae60944a23814e801f1bfc30580971cae22b4070800f0112102c922400f838a003c045924481c3025c308822d0fed025e07a86ff0c1622b49a182570ae215cc02782510eba09047f091b701c209841378ba3071a09c49cc94b1012e09546868c5910822d7a12ac01b0a2a517c210825510d631940fc87d30df60b340db40979922312404b8c8884e34e64a588bf517f2307c59381611e6509be2b9825126960944542860b0eba09bc90f923d152909be02785730036203c434948515910986128857301ea15c4305875d247a098453a40e18dfe182c456934309d2395c00e810101c109865e68bcf173e414c5d5425789d2040c9598d9c8483182c9a184e90cfe2efa07ac0f504820a6c14f8fe0848f0f74ad34241848e1d7430881b081eb0904195824101ea184412b40e18816038207ac2610eba034c06e85db01ea1852130c19504c2007413785090209098618286ff01c2177420588ac84b70bfc0ca4257848e0a841528fe0848f04140ca4241848e2f9c1204255964e2dac8298b38848f065412086110b52169c2e6810484831d740d842338ae61ba2116c60b01fa39c42844007800e2b2a114c007247508860038a928407001c12341fd800e2f1a0f9c00711bd07a6003901083cb001c21241e1800e195a0edc0072381075e003957c8233001c08c41cf800e4daa0dec00729c106c600393c2835b001c4a8418f800e08a20c6c00705bd054e00387348293001c36f412fa1fa05c42938548825b093400440c7801209440968231049a095a004c12d029a002406386392d12063a063c12d029a00241f8801984a2031a004c255025a053400c8e831302071c38a88b7236a1c4c31c86d30db659f40048251081204bc2bc830718fa31e4640873b07962a6c2d8924e825f001c0a685ab1f15006612880190e2610245af8c5915c62b2200cc251025a071c0a684a91d0609544c08715117e225445c889b0e2610243048b8b16722e245c8893d066a4a8c119861b02921a6c327888d009604bc32682130a2e14540a980190fea1a4415b868a825b04b40044169800e4f7c466412d825a35c20afc00723f104b609683a504ed04b609687130af600b42bc412d8ec204b40438c4704c1056e3b08086825b311c1d28c3081d71c1439340bf840a504205ac7a10746570c21d401b837a006a055c33507ca1de204bc1370a2608b200dcd430036025c5e883f11e29025e16292bc80e309ec38780be80c3114c0ca401b95be065400d80611a91006e5b980eb026202d42fc83b9003602ac0fc92f7117644ac38c8ae32b9608c417888b9116e230419b8339084e1f2c90687b90ff606140c0846100e201cc0f081ad031a1f043e292750f5a054c41180c302d2117c1f985c524d9006e5b980eb0262006c4e683e1117223043e588090d2a19a43dc812d046208e4213809703f2324a04bc1850302) (ReplayFast.packedGroup 6 0xab677a857f1df100862b7802100d90016065862b014a14d40638005014233dc0044223811e088a155cfed1fe615fc7d0411b806e006a040c11b00da046c04041e5a2be087c8b441b7836e11520afc15f1fb1046e1d5811b0b5241dc0f282ba828f394410f8fd2823715cc1d58251028e1d84209814f02be3f647e882ab0236182c7eb94671f4a3f4c26f81d900ce087c72887e5054a0a7c14980031f923eec6bd8010855709bc7e9415f9fa208b47e9414782be09440a386468107020c908414782be051a153ceff13fa3a1a0a3c2510ae6051a151cf6d22660b3486e41ffa06605e484f412183fe048214cc6d90ccd0a562dd83e507ed0a46aad8b230a190a3601a9170851315dc3ae857715561c9a13ec4e712b50656244819484ef121c0ca427389160652138c465032909be239819484c311e40ca425789ee065212ac4f30329094e240819480e701cc0ca4243890a0652120c47f032908b623a81948457119c0ca42278afa17ca00dc595003508962cb801a8447166400d421d8b36006a105c5d7003506660cc801a8413168c00d41ff8b3e006a0f9c59d0035071e294801a817708940e3409381764efa023c0470125077e2d584cc83270f440c941c784e6089a0dbc62b08a106b6392909a833f0bb40ca418f831e0d5a0cec5e10035064e1a583c68013002457f4185801239520a6c0091ae5052e0048e6c828f00241c4412d8012229a082c0091a71032e0048cae818f00245c740b38012356a052c0091af902860048c7e8133002469240818012013c1048e7c80f700245cb406d8012341202bc0090eb2571400480871a09013e00495c4804f002473e401589560026004825100da031c1f088b91012053406a80150462094c0c2812906aa02ca00ac04f001205340ca806d0b560054063836b014a009c128967d0c76274c02b84cd020a1f94a9b80992a3a478c14886c907361a8c214851d0196038c16388a903aa084ca2e8ebf00523af202bc14d001201b401380a504a2028402b80811e5a59f42a285d30ada18e4369804f13a618ecb44814b018d015e013807b027a01b4004814d0c7659f4b448639025a499402b8015004e029412880a10e2615e49e085ab099a3c6428680cb28ba00c414886d3018e0d0c0a3839902ae014c71d80e30252013c4e9819507c223043dc88b910120dac599876f030214f4542926106a9051e004814d00da59f4b448639025a499402b8015004e029412880a10e2615e49e085ab099a3c6428680cb28ba00c427886d300f6013c06383e1118620c4460888f07be0e04a5985b116fa299420c8603193904b603680090c721b4c0a6967d004e029412880a1009e16ac063855726fa0f7c2d884c0809f01b40a68009201e16ac06380a5004e0944389812d0142013c21b8578825b01b4063870b080e053400480d52d1216ac1a1802704a2094cadd8185235a045493c4015818e01b400482510e260f8445c8809029a035400a823104a6061409480e4802b0024036814d201e16ac09683e1118620c4460888f0f7222e4404836b014a01ec01382510e2659f405085790252092431f8369272235642a5843706a217fc4d48419030200549f183390b7e17041788146829b02945e2412d87c222e440480a5004e094409689db13ba08c41aa8a7502622c4a096c0090b4a0f8445c880900da029401382510e265a24807856d07b204a42a280e5046218e431d80a10da6013c04085d3041a4f8c796812d24ca015c266814b8a06182c13e8553197a0edc0ce829105460c54922412d95da2f542ab406d814a009c03d806d025a12a406383e111721f2c40482e50f66052c5868a8f026207e41aa9659036e11844d4414b814a031c03d87b305ca0f8445c87cb00da009c5c180b5151d04b60528bc08103002483f8251010103e62d581b0814b0024063853500da001203fd47d0035009e0048027005b00b434e4027804e57a202cc3dd014e3452013c07f00b2009c6b840958a46006a02cc3dd035a24a2013c07f0012031c013825100b208c41218253030a04a492380b280ff208404a8bc480f7031c00cc39f03760e3a004c019058604b40dd82e500320b0c12680091172202404a807b02960d4436080a5116e46d40e38251029e04b405e807f0e26083458c82230e7a3f6c7fa83df052203e42bb414b80320b0c04a814384a2191a052c01905860f0403f8713012a1d8c0528251071a0064161809500f601fc05e824d07825a140a68b19041a1cb40e38251029e04b43898fdb1fea0a8c2bb81ad0e221bc459e81de814b0b0c00c81c7012a0b94564860914c1027e2d893310035016602c94830325026e83f801a80db2f4c03682e5069a18ac155406d8b562f841e78c4b00da07cc053814a80db0b9462583e111722f84036904704624a6c334406d8b562f841e78c4b1e760b941f088b900da08c43348129110241fc4dc92990a4e029404d406d97c20f3c7968c4b1e760654172834d0c561c4c17482e1014a027c15f81852ba20ebc0ef8c95028614040368c38829706c41a183cf1e761c4c0f980a5013e0b5c8ef8b75033e3bec26289b9029619820f9c95f099a13940d68f18833f0d0c4698b2129ca2dd49228762830b16acae089d082972cf452d849904f904862c9801a822f154c00d4105899a1f9434f40b583f204c4168400793f2)))) (q (q (ReplayFast.packedGroup 6 0xbbc339827109722dfa0ffd171045a45620acc165041e07fc7ea8053250244cc9718f6d2ba2038c819915900920adc149829f002243748b182130ce60bbc354843904e2056413342b7a2b245c41169162841f00640028251213e0ad47ea82b700421c0c2b8802b25c607ec1028f6d05ea004c3938293053e0a941078010856f001415b8251056a3f5441392e30aea587c0e28d070dd10ade0028019104e094415a909f0ae64b8c0e2813c856b0454b10802121fa0324ae840898112348a153c005033e19b439281ad07de087c84c42459a260184689824518510a5e14b82a718810ab62b98004854f0a7452680050eae1bfc54281f90042307c61b822b035a4e640cd81c10845094e002822b04a50a5e002857318520a5c14e9349111246d471a8a4d0a590a7600c8bf8852f008460f4253835a42f20a0c25318b2094460a829702821174564429784a605040408005001e094460c8c5b003232244208acc8307006412886f519122fb454283e502c207e404194a70b8a171c41688290f6e205c37e91b503060ddc1b9822b052d0206128825301010a5e889807306760bf40a84081803232240408c1484a70014129875d1a0e346434a8693179a021c67542538282152c2ba41419a1a00140a0825307463162129c0050ae2094401c42238ae200120a0c019000a32240a08ac919ee522c68688090e06349c3ab800f182e344a0a0c251182902065648cf718b101461d18004807300643238140803300141d580050072020402882510ebe053c4bf86810c8e00645af8b8300c23f4200cc0050ebe020401c897f0d020064111829d15de34646a88c7303f60a5c19a807904a628aa14ec039185e01843468afb0072094402886470a8221ac4088223003225e214bc22301ee3992146c25300f10a1e5dc8e3f045a1f8c8314225814a0892134d0db21b2087c75240778b6216d41048076848b00aca224231826e0184a2241e98d02001207fc2a701fe09840f440ff84623bba028c00507ae1d7c21a8329000a09143af83d7086a00e4134805101fe57449c682a512fd09a6122808104b314140b240b3816615447694245921e0012118ceeb0afe3a02111c223007202042ba4223800a094438193a51c6d083e86e928f226506162da81c682b7040459a4071800a1c0c038402b805630a2098c5c30b6a2d9207acaef08b22bda01cc3cb000a03d401c82a50e4a1fa201cc00501ea1c942b9802102621a040ad8505185616ac097950f000a2b7401c8a8e82b7001407a872502c901ae0358004826300844d38005074a056c3af80f50e4a519c3408aaf0cfe151c2e8857302620cbca8e8b3502c904c641b842a81eb00141d580f51c9a279207ac00529621b541d58fe1158e55040ad83a50ae6008419781852c3e0a5cae889b90c76026c282846f01ea057c0ff830d0262096c5bd91750bf6428a07ac46f0a0a239c07a916e830b0014a5886d507563f84aa085730042083cb078223013626e4a87846f0a0a239c0c24223800a083c20f866e841f001410794b10da61b5456383ab2a82056c1d283090a9218d42e88aaf06cd083e00283ab0ebe519a105d0eb21ea09bc8794185805e03d40c241bb8376090c12082611dc106ee0dd8ee704de3bc20f4c2ad1d0906ee1298035231d06168c891a1045e3be20adc0050ebe57da070d15f22e609bc8b440a5814a03820a6d1c902c9052e0a58ee51df209bc777414b8296094c01a918c8297464410f91968283094409e8c9a80f304dc03c40bf800a3f846ba8ca71a6616ec14a86f518f21c14075872d07260f7c05f412d84d20012090cae515f216ec69940f5809e2b5c575404f8b86013a052c8e1043e03d204cc005288e01b60de8504809f16d456840278cfe00161288004801308ac2e18244800b01b40048737081202640028026801300240108579004e01b40528259009d0446045822281673f5c87e95308133020400480210af1024604a812080af16c403f4009809e0024013401583e2089a004c06d0012015c04c400980da06ec0ad801504a2102473080910166002202bc0570af50416222894c81fb238401a80f5a2ca41a42bf916081cb14142548f190206037c19882c51515032e69985c31aa9031e063828104c23b42063c28d1da902860a38fd0813b07cc105801a8133009c04e8005800a0264050834d002a031c0a580cb01ca53cc0c380f5020a0ea400440f58196005406380f5079e3e741a180fd0c3e0834096800903f2044207ece7303d1039606580150296031c1ef80e5083207e400440e5814a0d344158829101246d4072835104621b0439e8e830259001600a8004814300540a580cb014a028405e83e50dee487c096908280f72e6c08f816e80ef066400d405b866a1bdc402402da29a087c8a740218ade009c2b78021139e013a010c07b00ee061402d968926ca045431a86d3249e05042b7802d0ada002401080fc80ef061401683590ade1484319829f12da0a74107814d041a04b414381e500ed01ee2b7807b049a061601682b50ade008415b88b10ada18e400486d3249e03f607e81df01221024059c0a101662ca406340fd804215bc2b68185239203f4730806c830b0eb40c29099213609bc10f82b903123a3a15cc3ad030a427a15bc56f009d0ad62b780150042280c98092671206036c2e893f705f5) (ReplayFast.packedGroup 6 0x3a4324902d05fe40e2022c2f3055a17e4022903080634b8c12891a9050a0a2c01882e314cd01169718f69008a455484d81790356075452a8445189d03a63cc826d045619240bc920103d900a60fb8251055a0bcc0a7800f1f9e057c7c682d71fa63e940ea830525c60a7c152829300063eec7e4801101d24cdc10980291fb50c1612882ad05e6053c05041f784a2003c15682f300d2053c0af8f8d014204fe9718003053e0a941498fbb1f9207dc008406994de05541f28069035a04fc0e94281a2ba45541408eca82870ab40a1402d805a3b22180c20503a502ee05d881e85ff0b5c99b40198032354a17dd16522d21ce48a74125a2a6004200cc01915ed048e092812302910bde5bd810f16a9001633682f7006a001214bc29703310be62d985c31ab90bd60ff802723d102fe0f48b488033006405f429180320a420d6c01905e9039600c80e4800b06b400242f787de0012007c00f000908ce119800481d703ac00242f3a88e0012178d54d0009080600c8200825704ac00240a38032028a0f3c1e70009092600c824885db2ef400240bb803202ea175cbbf00090ba600c860e85cf342400242e594720012170c019193d0b7e00c836885b700643d942d980322a8216bc01916450b5657e800480d3006403442d38032196a168c0190c390b264bf8004858f3d94002413d803204f2162c0191cb50b0e3d080048583523400242bf80322a7215ec0192ab50aeeaa580048573158c00242b78032500a151d34300090a267fe800484e347dc00242679fc2001211ec019141508d600c9354844f27c4002421d8eae001210dc75d0009085e3828004841f1c0c00241ff8e0200120fcc6ff000907c600c8c9683df00645a041ed803232420e9c0191911069600c8c848333006458b419380322c120c1c019194105de00c833082670064208411b80322a92085c01917ed041e00c8bfa820b006465540ff80323122079c725000903263938004818700645da40a9803232c204ec0191951025e3908004810b1c8c0024081800a01240ff87251fe101ee00c8ab0808f05045af402f83460202012c1411659005600280490746001401282510092005404e80471116218c14e83e50e4600bc1e881bd17d6041410481990391011e02380250bfa16d4003802e802b01ec00a802504a23f7c81e8a8502f242a203dc005005e00540128251008e012403d8085013a001c28a8a8514062afc0c18867019207bc24690c302fe1c9408380fe810b1fac8c2407b809216d4104811a805f006412881dd004a011c5428133162e2c541f28084802b0094128804700920f7c00a8381005e0b9c501801900921cdc1c0955b04360c4c18782eb164607b4913955300f602a42b28096815301240f6838102ee2c74588801f0352477c0544097800a071c10e8f9128ad01ee2fc87370b6a089c83990c31fde451c88d912d2346074c07981a5263e042c03282170f8649d435080c2805f006402480150e6e0e040f683d100f50056002804704a2009400a8193005e01241d183df17da025c0cc402f80322a141de8049005e07c410292e305360a841718b930c2e05e43d841f1830e1814445887927da06620c9c01907be009412880470326077200ac01904a200540ee83df004a011c0c9ca85010a2c5c099c1fb02663eba042c251008e17e41359110802b009412880470e6e2a140c9801504120b6a00ac5f90e6e16d400a808483270064002804907462c8a042cfef20aa05e48614025800a00640c9812904a2011c39b80492316053c1d181832ab62c8c104819907a20094359901f2ca6021403f4193800a01241d1801904a2053c02381290306082494f918b0e6e0f440128cbf03321aca0c1cd1717da027404bc6f71215011e1288c29000a511c0028019008e01241d18be9150a053c58a815503f23eba023c005003201241d18047013a2a141f282231922025c0f985a90b8628b458b4097800a00640248725150a011c1f283a3013a088c64881610306415c04b85b1145a403458b83d101ae39d4117817f2025025e04b8004830700143ae87eb0c29027600c8c8907ca2fb2023c0050ae2011c04e411b800a0e8c50187eb023502760028049029e060c54283a30e4a02748db802f05424b8c14d828f032607c47f881ff9fc608b47f441f1950a04cc5d0815483273e4c8158f312036408c82181330426018411e409d800a01240a78a8503060e8c7ef813302aa2c740b0903d0106280c0ba80370b860272023c00500922a141d187370346064c0f88e6b207a42a40be81791dba3f7c15092e305361e2cae891391eee438cac28047231107c600285a9012d064e00280490b520e8c3ae87370c2a00641e88b232ab616a40f8823503fe064c1dd901e83ff006459183d10e8d07760a08b1a830700140248a8507462fb460681610eba060c58d80830b5216c430a41598cca536435c40c785de0772024c005018e01248b1815922b2059411692e322e2308c0ff4143800a15c433f8288809301247ea80c7028507fe34081b6818f00140248fd502b200842b980c722c605949718f6d213e06ac3fc80e38032183c1158a5c818f001400c857300921c04013872722c6031c9718013027a427a024c25122c6019c0ff915902ca4b8c15a95d1053e0a947b68293213e40cc07190dd054644cc024801103aa)) (q (ReplayFast.packedGroup 6 0xa4128801b000a0ad4016802f041e088c06492e3002603a2017c0292c3e0012016c2a525c60a7c80c4005805200140178267043a07e45db80370fd607040b782a3023e07841014005803600a4128800504460ab450196112c1e3f74050806900590016017801b005200c40108175185601242598097000a4da416940318052280c3f5802f003609441e7803124ce04540a78c2b262e407c104814b021616d467a4031803615d41e7802914061fac01780e9039216bc104810b19ea14142da814a805f0a2400dc0290036086c111961f02e605d401980db05b235c4172827f03d20ac200dc0290036587c0ba8c2b02c9006e00d80290042280c0f4825105b62a3c5a78205054e0ad49718fa5038a3c9a00dd3910052006cb0f8175185612ca00dc02914061fac01b802105921cac00d8d5905be099c10290a10b6a4f8a014c02f03d21104017804f049a07a40148031096611ac01c40318062152c0148575009e00bc0f4826700aa4b8c0809585057a279c0ef80490216038417d40318062013a01cc103043100c6017824d05be00bc0f48441005209440188d33004200e457b8d1d18f230dc0dc8d52807300bc0f482671ae900c601781e904ce00c469d802f03d2099c014820f01aa0324085872b0e5a56cca3580bf003e00e4027805900d646a440f876880d7099c15882e104210166133807d050a5614108404f805e07a431d4039805e07a412684ed06cd00c6379804f04a200bc010802900722a5462c8bf518de0134018888b246900e60f483e500d6016401c406b84a230a40358a8480b307a413380d700623d5a027c02f03d209446328c1f00721a6c69b4039866a0f947348471049e24fa017c02f023609440178a85007200a40278a95066a1bdc05b83e515ee2ba4577891500621a5447a8c632a1225a40fa820704ca09540a2402f8052029c63780a700b200e4027802f040a00c42ff888b10c6094462c8bf518e60184a8840a780b2013c01c86f707ca029c035c2050062504202cc029009e03a40c1869501861a4c02c81a4809f00a42ba802f807200a4128802100d62a1401785ab009e025c54a8aef02361a5405c81b114e102e634a8ad5127616ec530896928b62da453a404f80d6046c54a802900d602dc07a80390e6e0944542802107ca035c8a885b10242013c16b9337022e08441d880ba80d7008401c8737005201ac05c8189013611bc06590a10b8604d40f683e50522425a065c02100d602e40c480390e6e00a404d846f25c6032c7948f8d206a06ac3fc81308197008401c8737005201ac05c8189013611bc05b817902be3f5c14980b1027e032c14881248173012405c80e122ce09048aa40e184c209bc8ae40b9809202dc03592e300721cdc14982a5053e00440599155205e42649718179225e3d9c7e890d901725744ac280e0816709bc7b4913121b612d40b6406b82ca008405b80390e6e00a4615846b05221aecace802d114a1ce40594039805200e4093806b01ee008407c8049013a34b456a8205054d03e6010821d1a5a34c4087869519de03e45e740f7824e08740fc8039005209442ba813b01d20bb4473830d01ee043c5dd8cea827715d4024850505da03a207bc251185231bc6a88335048a2ba204ec16301620a8a035c12704ce19b404e82530052152c2ba8143005e12a429a809d045640c40358fd30212192c7b492e31d9a00fc78d87830f4a04ec0d1813c80d700a42a585750286049c01785ab016e08740fc854514ee063c0aa816500d603dc154415584a207e402982ed0451050e093809d0456099c3368039005240c40b08253040a31ba093c09d007200a46ae8b01040a049c09cc22b2135049e6b58029021600e46ae8b01040a34ec0938b8d00b3008402c4127804209440a78a6f1f49042e6ae85052af2012202cc02904a216bc02c409d816e2bdc01c80b70052094404e8c7b1ac230ec19a810b1a6600841188d1e821754b46ae409d807202dc04e80291aa6008469982052a5631e204ec039016e00a468e821d03f2094404e8d4d177630b204ec25100c230dc10e81f9026e2eeca22833518d900e6014809d03da02a40108183043a094434a8693018600e40ed81a4813b027408d40f7836205a204ec0ff04a2152c05b802902c2027410e8575206208ac0f8810b108e4ba40f7409d82c20274115903081af0cd41f2945b12d2093c63140b7904200a407b80d7024e24a401380d701ee00a4093826708d64ad405b412783fe009c064872d0e56094409c846b02060bd4607825d056606240934139804e545c926807d027205dc11a83030cc9035e06b84f103fe009c064846d25c606ea09cc02704a20ac415982750595035e07b802903fe009c064872b04a20164014804908d603dc0ff802701921cb439582510206035c15882b304ea2fca081c10302ed03de0138029027a428c84d822d213103a61288021007102de0ff802701921caca358251282a01644d182d4814f00a47248d5680b3029c123805880e309440a7813d1f49011607b923480630614038402f8a0a239c024402982860ab412882f30052003c53782230bf200c402280b7150a09b4766803f213624dc09c802e816f094415682f3016d0116018802905e60ab41118251206202dc1364031855a0944179802902aa1e640078a6f03ee088c0188011008a) (q (ReplayFast.packedGroup 6 0xbaa027c035006e15141568011033e00c497482d2809743a4756821f21e1012601a80c080630d84282402388de067c01782f92336465410f8efe801711bc863865f00610006000801d0d3631f2000c0010d361af2000c00b0092192432080650096000435286a70de60f94011914300b2013c0f1882b105a20244249387243e08e43188277032a03c40bd81cc8093012c00083350d4a1a9c00591ef0c5a0122025c69500030004005c69b0209000634d863d0e6e00040058afb052a51fc7ab82ad1631000619a8807240a204c00091ee80172bec69b947f00422c62000c6f30d4e1a9400080650c8a002c8a186490c820f9419a882d11a2106420b8a1703b20c6c0da91d70d2e0b3c1a7880d100e212c41a854f022606844559229035e09ca005c3e5102a205c404882d2855000634d8105066a1a9c37983e50096018c000800b015e585c9498817047620b43f0831f082d012e02883e5066a1a9435386f3004647bc8a1864504c61904324805903c6013c415882d101222bc4248351270e0434025823b0fba1ea40c881a72b3601cc21e8194809f1064027841680a30cd434d86a50d4e1bcc028405991ea013c4b4405187ca2bec51d80232435013e0ea81ca80471df440b88d5105a1cfc20c8023082d012630c833507ca1bcc02d837518c6076440c8817112a20b4328841700ce072a021c335119e234446a8809102e20c41a895e1228500c60188cec800b028c0024041851e001201fc2a1000900f614d800480730a0c002403781e6001201ac085000900ce0a08b08806316d453e402da0a634b2014cbf5053a0f94620401d80a20012008c00501e6065a004c12b05da58c2002c01100420014008808b011e0b0400e80a501210016004800f043a001412882c700b90046004800f000a15d4008816508d6006401484070012099c11386590d6d00a6004899300090046004800f0aea0024133829f054a4b8c0148293002100a6004800f013a01240598009001e03a486c912f034600d200cc5e9002713a4151400980260014004821b058e00645e04027836e0184222969880330064013825100120ab40a786470141009e1288009000a0ab40a782e725c60a9414f82930022191c01940198012086c0de4013800a002410d82c704a2006411980090026009c1568251029e3f42013c251000a0ab40a7821b058e0b9c0308a7f028e4b8c152829f052600cc008401380120ab400980470033002410d8005058e076c41040138012086c00282ad058e2f22004c009000a09ec01380131236323a009c005001209ec00c82c30e5a009c00982af2d2200a41c38f9d039e1ad408e880100f60562014c005042e59fa00cc00504421584483401380120064014800504a20074016802725c600140758cb3002500be0f682e9057e33e2016c02100b9006600480e9003100a67418285025900660028251003a19f402e4009800a09440048021003200a4971829f01d61cac39680d901d100a600480e902ca00b4765802d0a0a3b341168ed5012e06f200cc02d00323b340148ed5045a3b2a014c019012e00c40de8258803300c4004802f0db600dc01c829300220a9404b8099003200a40244039800a085c12882b5072900de00492e30042001412880eb0e561cb401880fb002500be00492e300420014128802f198e588401b80eb002600c201bc00925c600140178011004209446639621054a00c400c9131225e09bc024850508d647145a1805e8033068c971803521b6436413780490032141201ac2ef25c6152c002836b14121f9c3c787ed1ed23d9c13796a5009202c47b84033800a0dac7e4800305ba3eea018c0e9001100be145829300124b8c010800504a203ac80c863703ae58840098f2700e100b60378009005a059401e8043008200fc037802104a20a040508269005e025c0f4929f03860634125402d80de002401082510062087c01a8049005a00cc0bf82810142025c036814e806701bc153402d80de0a9c00280090062087c01a80490a0a00dc03a87810f5200cc817816b0aca20cc23586bb185601bc14081e522b6025c0ec802d03d60394897403780de03b4153403380de152c002836b02ce0a9a018c0090a9600141b580310aca40c484d80ed02ce05f49734031806200240028efd00de05942828a77017d00c600480051dfa01bc01082510062426c8aa8505006e00bc6748033014100de1179167012e01bc0108251011a051c0de814e806745541179167012e0944046817f005e06dc261815307a2191a018c06f02c900be7b3821f1ed100b6254806f043e3d9c9c484c322ae08940a989c5037e58c2014d12f04de44c200cc0130379002600c8049001218ac002825100520174016808b011e007407e40198aea0024315800504a214142d5946b00b90026018802f006e00240548d75040a04e2004c02f001200cc11581e9003100ce01780310b7600cc2ba40378aea00c40178af7160208ac2dd8033a2ca11bc4f3809b2ba20532018c009041a3d5c0f481e722d208b48af402f9a5a34ec69981ed15aa081410681d11a6d006ea80830080130024488800504a20172004c00504a20024519805c8013006c0028251005200b402e80c5019e0344069801d13fe52fc004402d8aea0014128811701160172014c00504a208fc02e401b800a0944514805c800b) (ReplayFast.packedGroup 6 0x1b800300024e42001c00100062c041288a85000e001400e8a95017a093419a83e515ee4a3410a893f062e097c28f9018800f000408d400595ce0006128801d0016001400481370006349c0058009000a04dc0e9800d18b20cd402191130dee48ac00084e3000e450c956837502f2057468682fd0156088c109802b02a2095c888400780160014004813703a6010c8898001036621d43238129102e20b4914802b044634345cc8006801b002c0048005026e074c1f28c588013000c004801d00510026005800900060014094800d02c2191c62080830b86001a006c00d0446307a006cc29001a081414e400d800a00340058646801b30a40048003000a04a462086f7282216d40034009803a2fd2002c00904a20014006821b010e4efa004c251000a000c00e802900160074001800f000a0944614800d0522004449481dd0336310414e8009164e04f437b8d112822027c1884011801600141288c2900060c3400a8c19020e302c1028445215d003e00282510126002c614814f1f4e08140fd8198801b0944002863e8013002c1288c291882305460f9233053900160048005003a03fa004c0050012003410d8011001e001400e8c6500262de446494cc80272eac00982f31671004ea4c9219016900460058009000a344c00e800b05e60092004c0050022003c00480051836007463240118016007462c400f801600240078205000a0d3400e8c59008a34440268079038e1ed4445806f00ee0604302814f02ae090c4ba400f84460014006c01d18dd00260028003003a3202002c00505be0a2416240058016000c0028009001a314c68982231a1900360058003000a349a004c00b243e203c43487b9100e204c0b091430cba06045b1801b07a20aec6894005a43e203c4349485111e201c8da83352a02517ca228511000600141118061001a00246ae400d840a0a349e84009837233dc50b8a211aa22dec2d8807f16910016001800503e604440308d3b1a6233dc50b8b4900ae2daa002c02d037234ea001c00f043a000c28281bd0016003c2ba80030032143408080128007002c128800f000a15d400892e3001200340e28017003a010401e803f003e30a407780810006008403082411f863ef47e6844517bd00860e28bb9288a0cd4598401f80160944007800504e20f7c2ba801125c6002400681c5003e02040d481ad027a444200fc00b001e15d400892e30012001400681c504a204f43238fa904823eca00bc00b008d0036005825103f2401cb1040058012004401e92e3007e00140e28053203230745e24005801600140078575033a17a42d8800900224b8c12881f9029e0a1c00b800d003e131c0fe818a803f002c0a782f70102009c2b480ee802f004401e863a8013002c002800f0aea004401e92e3007e00740fc81871406002436c856b0c76002c0078575033a16c49718251001a14542c1887b10ca14ec29c802700c2308c53f400d80163464971800d1846011a006c00b07d9002609581f9029200342af845b04e21fdc1de80ad05e10016005800f0aea0044020803d25c600fc0fc86dd0db618dc3339019001a007c002819d0042089c47f8017024600245e24017801600f4971803f001e094410e81f9050e071412d801700662c0c525819317762c2a010c00b001e15d436e86db000a0044006803f25c600f400e8251008207e433390190c6e0eec11e8287038a096c105877705a63dca002c1f904e200142b5401f80224b8c263803f007a40645e2400d801609440fc81192c41002e005801f0a9200d4006900f0e6648ba00fc00d003e0f3c13c401f806a151c0a9400d855a007c0118021007e0032010c00b031204044dc8506801b012409e8023007a4b8c017800d20fa424c85c8f4d00820082006c023007a4b8c1308f4920f6424442182cd0082421495082ef042600345d991e1211a42dc47f90be805f00dc86290bd04de42ca010d08705de084c4299468803f0124011800b006e008429a80cd01ba015403e95d125c618ec00f803b1372026c0b89631050e141417b825b010241d482b90c502f211a2011c049006e004e09e819e801700d401b86d50a86151412882ad012a0084009846f0016012402780310046067c168802f08b206c417c820104920a6401c804b046e09ac14b404f8022002e00580dd006e013c36c803d0c6e0144410404f80160ab4615400ba5c6150c156815b006e1b5400580410531002e01b92e30a8a1fe402780511df60a1c36c803d0c6e096c00540518a86149404a818b0989002e01b85450ff23bec2a18021050e04bc04a82ad002611bc292849f05ee002c1558913233205e4071404f806e1b5497185450ff23bec2a18021025e1b6401e8637007e004c15686dd01be00740208133056e0a64a40828704b60bdc02c4013806a00dc36a85430a8a0ab404a86d9004200740e0804f25c600f4020803f0c6e199c02d87f900a23bec06682b9050e01f412d803b0026131417b9057218a44748cc8f8722923fc4044919f02120754073820104c6031a009c27d0025016e01b86d90daa007402780410cce00d401e8637007e4b8c01081c10a8a0ab436e80db2a9e04ac20582870786096c5a182f71856016682b911d01120dbc8c34051806e1b6436a80410cce0ab404a802112b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35986 : (runProg 6 (evenMask 217) (s35986,get4 s35986 0) p35986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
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
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h76 h80 h84 h93 h98 h99 h100 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35986 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3548,(R Z7189 u80 80),(R u1 Z3 1)⟩,⟨Z775,Z4602,Z775,Z775⟩,⟨Z1589,(R (R (R Z5360 u56 56) u100 100) u120 120),Z1589,Z1589⟩,⟨(R (R Z2478 u46 46) u64 64),Z6526,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3752,(R (R Z7413 u28 28) u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z997 84),(R Z4794 u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1831,(R (R Z5507 u56 56) u120 120),Z1831,Z1831⟩,⟨(R u84 Z2707 84),(R Z6772 u99 99),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4011 u76 76),(R (R Z7589 u28 28) u98 98),(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z4902 u56 56) u76 76) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2058,(R (R Z5744 u56 56) u120 120),Z2058,Z2058⟩,⟨(R u121 Z3046 121),Z6883,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4310,(R Z7777 u99 99),(R (R Z569 u28 28) u44 44)⟩,⟨Z1373,(R Z5043 u117 117),Z1373,Z1373⟩,⟨(R (R Z2316 u46 46) u61 61),Z5958,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3351,Z7022,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3610,(R Z7220 u99 99),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R (R Z4664 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1637,Z5389,Z1637,Z1637⟩,⟨(R u121 Z2541 121),(R Z6634 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z290,Z3808,(R (R Z7450 u28 28) u80 80),Z290⟩,⟨(R u84 Z1013 84),(R Z4833 u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1920 u117 117),(R (R Z5640 u56 56) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2839,Z6794,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z428 65),Z4055,(R Z7633 u28 28),(R u65 Z428 65)⟩,⟨(R (R Z1207 u20 20) u56 56),Z4946,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2112 121),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u108 Z3114 108),Z6900,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z647,(R (R Z4360 u56 56) u120 120),Z7846,Z647⟩,⟨Z1427,(R Z5210 u100 100),Z1427,Z1427⟩,⟨(R u126 Z2382 126),Z6046,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3388,Z7066,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,(R (R Z7265 u98 98) u99 99),(R u1 Z38 1)⟩,⟨(R u84 Z892 84),(R (R Z4722 u56 56) u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u1 Z1674 1),(R (R Z5416 u56 56) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2620,(R Z6721 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z316 7),Z3863,(R Z7477 u80 80),(R u7 Z316 7)⟩,⟨(R u93 Z1060 93),(R Z4859 u76 76),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1959,(R Z5673 u100 100),Z1959,Z1959⟩,⟨(R u57 Z2941 57),(R Z6829 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z476,(R (R Z4111 u56 56) u120 120),(R Z7712 u99 99),Z476⟩,⟨(R u121 Z1271 121),Z4986,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5824 u117 117),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3242,Z6930,Z3242,Z3242⟩⟩,⟨⟨Z695,(R Z4470 u100 100),Z695,Z695⟩,⟨(R (R u93 Z1495 93) u125 125),Z5262,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2411,Z6162,Z2411,Z2411⟩,⟨Z3445,(R Z7100 u99 99),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3707,(R Z7302 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨Z928,(R (R (R Z4748 u56 56) u76 76) u120 120),Z928,Z928⟩,⟨Z1768,Z5476,Z1768,Z1768⟩,⟨(R Z2660 u99 99),Z6747,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R u71 Z333 71),Z3939,(R Z7529 u28 28),(R u71 Z333 71)⟩,⟨(R Z1124 u118 118),(R Z4882 u76 76),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1996 7),(R (R Z5703 u100 100) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6856 u98 98) u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z503,Z4263,(R (R Z7748 u28 28) u99 99),Z503⟩,⟨Z1331,Z5019,Z1331,Z1331⟩,⟨(R u108 Z2219 108),Z5856,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u126 Z3306 126),(R Z6982 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4555,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1558,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1558,Z1558⟩,⟨Z2439,(R Z6374 u99 99),Z2439,Z2439⟩,⟨Z3491,(R (R Z7145 u98 98) u99 99),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3564,(R (R Z7194 u80 80) u98 98),(R u1 Z7 1)⟩,⟨Z779,Z4614,Z779,Z779⟩,⟨(R u93 Z1594 93),(R (R Z5370 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2482,(R Z6550 u28 28),Z2482,Z2482⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3758,(R Z7421 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1001 84),(R Z4798 u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1842 u44 44),(R (R Z5614 u56 56) u120 120),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2735,(R Z6779 u80 80),Z2735,Z2735⟩⟩,⟨⟨(R u1 Z389 1),(R Z4019 u76 76),(R Z7594 u28 28),(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),Z4927,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z5751 u56 56) u120 120),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u121 Z3056 121),Z6887,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4323 u100 100),Z7790,(R Z620 u29 29)⟩,⟨Z1384,(R (R Z5048 u56 56) u120 120),Z1384,Z1384⟩,⟨(R Z2321 u61 61),Z5978,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3357,(R Z7038 u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3614,(R Z7240 u98 98),(R u65 Z26 65)⟩,⟨(R u65 Z853 65),Z4676,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1650,(R (R Z5400 u56 56) u120 120),Z1650,Z1650⟩,⟨(R Z2556 u117 117),Z6666,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z294,Z3825,(R Z7456 u80 80),Z294⟩,⟨(R u84 Z1017 84),(R (R Z4838 u76 76) u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1924,Z5646,Z1924,Z1924⟩,⟨(R Z2848 u56 56),(R Z6799 u99 99),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z440,(R Z4074 u100 100),(R Z7667 u99 99),Z440⟩,⟨(R u84 Z1219 84),Z4950,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2121 121),Z5788,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3200 126),(R Z6907 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z657,Z4430,Z657,Z657⟩,⟨(R u84 Z1435 84),(R Z5218 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2390 126),(R Z6062 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3422,(R (R Z7074 u80 80) u98 98),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3654,(R Z7271 u98 98),(R u1 Z42 1)⟩,⟨(R u84 Z901 84),(R (R Z4727 u56 56) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1704 65),(R (R Z5440 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,(R Z6733 u80 80),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z320 71),Z3875,(R Z7488 u80 80),(R u71 Z320 71)⟩,⟨Z1079,(R (R (R Z4865 u56 56) u76 76) u120 120),Z1079,Z1079⟩,⟨(R Z1974 u118 118),(R Z5680 u100 100),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6839 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z486,Z4191,Z7725,Z486⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z4992 u100 100),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2187 u98 98),(R (R Z5835 u56 56) u120 120),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3256,(R (R Z6939 u80 80) u99 99),Z3256,Z3256⟩⟩,⟨⟨(R Z701 u80 80),(R Z4483 u100 100),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5271,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2423,Z6222,Z2423,Z2423⟩,⟨Z3451,(R Z7118 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3713,(R (R Z7355 u28 28) u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z940 u20 20),(R Z4771 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1787,Z5482,Z1787,Z1787⟩,⟨(R Z2664 u99 99),Z6751,(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u7 Z337 7),(R Z3974 u76 76),(R Z7543 u98 98),(R u7 Z337 7)⟩,⟨(R Z1128 u118 118),(R (R (R Z4886 u56 56) u76 76) u120 120),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2013 71),(R Z5713 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3018,(R Z6862 u98 98),Z3018,Z3018⟩⟩,⟨⟨Z519,Z4274,(R (R Z7753 u28 28) u99 99),Z519⟩,⟨Z1340,(R Z5025 u117 117),Z1340,Z1340⟩,⟨Z2228,(R (R Z5860 u56 56) u120 120),Z2228,Z2228⟩,⟨Z3319,(R (R Z6994 u28 28) u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z745 71),Z4570,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1571,Z5314,Z1571,Z1571⟩,⟨Z2444,(R Z6418 u98 98),Z2444,Z2444⟩,⟨Z3501,(R Z7153 u99 99),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3570,(R Z7200 u80 80),(R u1 Z14 1)⟩,⟨Z811,(R (R Z4638 u56 56) u120 120),Z811,Z811⟩,⟨Z1604,Z5377,Z1604,Z1604⟩,⟨(R u108 Z2491 108),(R Z6570 u98 98),(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨Z247,Z3763,(R (R Z7437 u80 80) u99 99),Z247⟩,⟨(R u84 Z1005 84),(R Z4808 u76 76),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1883,(R (R Z5622 u56 56) u120 120),Z1883,Z1883⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6784 u80 80),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4028 u76 76),(R Z7607 u98 98),(R u1 Z401 1)⟩,⟨(R u71 Z1174 71),(R Z4933 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,Z5768,Z2083,Z2083⟩,⟨(R u121 Z3060 121),(R Z6891 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u93 Z628 93),Z4335,(R Z7809 u98 98),(R u93 Z628 93)⟩,⟨Z1389,(R (R Z5055 u56 56) u120 120),Z1389,Z1389⟩,⟨Z2339,(R Z5998 u98 98),Z2339,Z2339⟩,⟨Z3375,(R Z7046 u99 99),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,(R (R Z7250 u28 28) u99 99),(R u65 Z30 65)⟩,⟨Z864,(R (R Z4684 u56 56) u120 120),Z864,Z864⟩,⟨(R Z1656 u80 80),(R (R Z5405 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u54 Z2579 54),Z6710,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u7 Z304 7),Z3839,(R (R Z7465 u80 80) u98 98),(R u7 Z304 7)⟩,⟨(R u84 Z1021 84),(R (R Z4844 u76 76) u100 100),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u54 Z1934 54),(R (R Z5651 u56 56) u120 120),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2869,(R Z6808 u28 28),Z2869,Z2869⟩⟩,⟨⟨Z452,Z4083,(R (R Z7690 u28 28) u99 99),Z452⟩,⟨(R Z1232 u120 120),Z4959,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2128 121),(R (R Z5804 u56 56) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3206 126),Z6912,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4439,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u93 Z1476 93),Z5241,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2401,Z6094,Z2401,Z2401⟩,⟨Z3428,(R Z7079 u80 80),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3666,(R Z7277 u99 99),(R u65 Z62 65)⟩,⟨(R u84 Z905 84),(R Z4738 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1724,Z5458,Z1724,Z1724⟩,⟨Z2637,(R Z6738 u28 28),Z2637,Z2637⟩⟩,⟨⟨(R u71 Z325 71),Z3883,(R Z7505 u99 99),(R u71 Z325 71)⟩,⟨(R u54 Z1092 54),(R Z4869 u76 76),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u7 Z1981 7),(R Z5692 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2953 121),(R Z6843 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z490 u76 76),Z4218,(R Z7739 u28 28),(R Z490 u76 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5007,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2204,(R (R Z5840 u56 56) u120 120),Z2204,Z2204⟩,⟨(R Z3260 u125 125),(R Z6949 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z705,(R (R (R Z4502 u56 56) u100 100) u120 120),Z705,Z705⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5289 u56 56) u120 120),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2428,(R (R Z6318 u80 80) u98 98),Z2428,Z2428⟩,⟨Z3456,(R (R Z7129 u28 28) u98 98),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z156,Z3719,(R Z7378 u99 99),Z156⟩,⟨(R u84 Z944 84),(R Z4777 u76 76),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1791,(R Z5495 u117 117),Z1791,Z1791⟩,⟨Z2669,(R Z6757 u99 99),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z341 7),(R Z3986 u76 76),(R Z7549 u99 99),(R u7 Z341 7)⟩,⟨(R u7 Z1137 7),(R Z4892 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,Z5724,Z2030,Z2030⟩,⟨(R u57 Z3022 57),(R Z6867 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z541 u76 76),Z4283,(R Z7761 u28 28),(R Z541 u76 76)⟩,⟨Z1361,(R Z5032 u117 117),Z1361,Z1361⟩,⟨(R u108 Z2274 108),(R Z5865 u117 117),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3325,(R Z7000 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z751 71),Z4586,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1578,Z5321,Z1578,Z1578⟩,⟨Z2450,Z6450,Z2450,Z2450⟩,⟨Z3517,Z7165,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3577,(R Z7205 u28 28),(R u1 Z18 1)⟩,⟨(R u1 Z825 1),Z4647,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5381,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R Z6610 u98 98),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z286,Z3799,(R (R (R Z7445 u28 28) u80 80) u98 98),Z286⟩,⟨(R u84 Z1009 84),(R Z4827 u76 76),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1899,(R Z5634 u117 117),Z1899,Z1899⟩,⟨Z2825,(R Z6788 u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4039 u56 56) u76 76) u120 120),(R Z7616 u99 99),(R u65 Z421 65)⟩,⟨Z1184,(R Z4940 u100 100),Z1184,Z1184⟩,⟨(R u57 Z2093 57),(R (R Z5776 u56 56) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6895,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u93 Z635 93),Z4343,(R Z7825 u99 99),(R u93 Z635 93)⟩,⟨Z1393,Z5198,Z1393,Z1393⟩,⟨(R Z2346 u125 125),Z6018,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3382,(R Z7058 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R Z7256 u28 28),(R u65 Z34 65)⟩,⟨Z884,Z4702,Z884,Z884⟩,⟨(R u1 Z1663 1),Z5410,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2611 u98 98) u118 118),(R Z6716 u80 80),(R (R Z2611 u98 98) u118 118),(R (R Z2611 u98 98) u118 118)⟩⟩,⟨⟨(R u7 Z310 7),Z3859,(R (R Z7469 u80 80) u99 99),(R u7 Z310 7)⟩,⟨Z1046,(R Z4851 u76 76),Z1046,Z1046⟩,⟨(R u54 Z1943 54),(R Z5661 u100 100),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R (R Z2875 u117 117) u120 120),Z6818,(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩⟩,⟨⟨Z459,Z4095,Z7700,Z459⟩,⟨(R u57 Z1245 57),(R (R Z4963 u56 56) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z5814 u56 56) u120 120),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3231,(R Z6924 u98 98),Z3231,Z3231⟩⟩,⟨⟨Z683,(R (R Z4458 u56 56) u120 120),Z683,Z683⟩,⟨(R u93 Z1484 93),(R Z5249 u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2406,(R Z6130 u28 28),Z2406,Z2406⟩,⟨Z3437,Z7084,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3690,Z7290,(R u65 Z67 65)⟩,⟨Z909,(R Z4744 u76 76),Z909,Z909⟩,⟨Z1735,(R (R Z5470 u56 56) u120 120),Z1735,Z1735⟩,⟨Z2646,Z6742,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z329 71),Z3899,(R (R Z7523 u28 28) u98 98),(R u71 Z329 71)⟩,⟨Z1108,(R Z4876 u76 76),Z1108,Z1108⟩,⟨(R u7 Z1990 7),(R Z5696 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),(R Z6848 u98 98),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z496,Z4231,(R (R Z7743 u28 28) u98 98),Z496⟩,⟨Z1322,Z5015,Z1322,Z1322⟩,⟨(R Z2212 u44 44),(R Z5848 u117 117),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3293 126),(R Z6972 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4523,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1544 126),(R Z5299 u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2433,Z6354,Z2433,Z2433⟩,⟨Z3471,(R Z7135 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3735,(R (R Z7401 u28 28) u80 80),(R Z164 u20 20)⟩,⟨(R u84 Z950 84),(R (R Z4787 u76 76) u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1824,(R (R Z5500 u56 56) u120 120),Z1824,Z1824⟩,⟨(R Z2690 u20 20),Z6762,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4002 u76 76) u100 100),(R Z7571 u99 99),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),(R Z4897 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2052,(R (R Z5735 u56 56) u120 120),Z2052,Z2052⟩,⟨(R u57 Z3032 57),Z6875,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z547,(R (R Z4302 u56 56) u120 120),(R Z7768 u28 28),Z547⟩,⟨(R Z1365 u28 28),(R Z5038 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3333,(R (R Z7009 u98 98) u99 99),Z3333,Z3333⟩⟩,⟨⟨Z770,Z4594,Z770,Z770⟩,⟨(R u93 Z1582 93),(R (R Z5349 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2454,(R Z6494 u28 28),Z2454,Z2454⟩,⟨Z3524,(R Z7180 u98 98),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3550,(R Z7191 u80 80),(R u1 Z4 1)⟩,⟨Z776,(R (R Z4610 u56 56) u120 120),Z776,Z776⟩,⟨(R u93 Z1590 93),(R Z5362 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6534 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3754,(R (R Z7415 u80 80) u98 98),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z998 84),(R (R Z4795 u76 76) u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1834,(R (R (R Z5595 u56 56) u100 100) u120 120),Z1834,Z1834⟩,⟨(R (R Z2713 u100 100) u120 120),Z6773,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4014 u76 76),(R (R Z7590 u28 28) u99 99),(R u71 Z370 71)⟩,⟨(R u71 Z1161 71),Z4921,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2071,(R (R (R Z5747 u56 56) u117 117) u120 120),Z2071,Z2071⟩,⟨(R u121 Z3047 121),Z6884,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4311,(R Z7780 u99 99),(R (R Z571 u28 28) u44 44)⟩,⟨Z1375,(R (R Z5044 u56 56) u120 120),Z1375,Z1375⟩,⟨(R (R Z2318 u46 46) u61 61),Z5962,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3352,Z7024,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3611,Z7222,(R u65 Z23 65)⟩,⟨(R u65 Z847 65),Z4666,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1639,Z5390,Z1639,Z1639⟩,⟨(R u121 Z2542 121),(R Z6642 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z291,Z3818,(R (R Z7451 u28 28) u80 80),Z291⟩,⟨(R u84 Z1014 84),(R (R Z4834 u76 76) u117 117),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1921 u117 117),Z5641,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2840,Z6795,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z430 65),Z4059,(R Z7636 u99 99),(R u65 Z430 65)⟩,⟨(R u84 Z1209 84),Z4947,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2115 121),(R Z5785 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u108 Z3116 108),Z6903,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z652,Z4362,Z7847,Z652⟩,⟨(R u84 Z1429 84),Z5211,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2384 126),Z6050,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3390,(R Z7071 u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3647,(R Z7267 u98 98),(R u1 Z39 1)⟩,⟨(R u84 Z894 84),(R (R Z4723 u56 56) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u1 Z1675 1),Z5435,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2623,(R Z6724 u99 99),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z317 7),Z3864,(R Z7480 u80 80),(R u7 Z317 7)⟩,⟨(R Z1072 u117 117),(R Z4862 u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1965,(R Z5675 u100 100),Z1965,Z1965⟩,⟨(R u57 Z2945 57),(R Z6831 u98 98),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z483,Z4114,(R Z7713 u99 99),Z483⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z4987 u117 117),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u108 Z2163 108),(R (R Z5825 u56 56) u120 120),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3243,(R Z6933 u80 80),Z3243,Z3243⟩⟩,⟨⟨Z696,(R Z4474 u100 100),Z696,Z696⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5264 u117 117),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2413,(R Z6194 u28 28),Z2413,Z2413⟩,⟨Z3446,Z7105,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3708,(R Z7305 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z932,(R Z4749 u76 76),Z932,Z932⟩,⟨Z1770,(R Z5477 u117 117),Z1770,Z1770⟩,⟨Z2661,Z6748,Z2661,Z2661⟩⟩,⟨⟨Z334,Z3947,Z7534,Z334⟩,⟨(R Z1125 u118 118),(R Z4883 u76 76),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1997 7),(R (R (R Z5705 u56 56) u100 100) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6858 u98 98),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z514,(R Z4266 u100 100),(R (R Z7749 u28 28) u99 99),Z514⟩,⟨Z1336,Z5020,Z1336,Z1336⟩,⟨(R u108 Z2221 108),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R Z3315 u120 120),(R Z6985 u99 99),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u7 Z723 7),Z4559,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1559,(R Z5308 u117 117),Z1559,Z1559⟩,⟨Z2440,Z6390,Z2440,Z2440⟩,⟨Z3495,(R Z7147 u98 98),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3566,(R (R Z7195 u80 80) u99 99),(R u1 Z10 1)⟩,⟨Z780,Z4618,Z780,Z780⟩,⟨(R u93 Z1595 93),Z5372,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u108 Z2485 108),(R Z6558 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3759,(R Z7425 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1002 84),(R Z4803 u76 76),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1843 u44 44),Z5615,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R Z2745 u61 61),(R Z6780 u80 80),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4022 u76 76),(R Z7595 u28 28),(R u1 Z392 1)⟩,⟨(R u71 Z1169 71),Z4930,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2080 u120 120),Z5753,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z3057 121),Z6888,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z621,Z4330,(R (R Z7798 u98 98) u99 99),Z621⟩,⟨Z1386,(R (R (R Z5051 u56 56) u117 117) u120 120),Z1386,Z1386⟩,⟨Z2325,Z5986,Z2325,Z2325⟩,⟨Z3359,Z7042,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3615,Z7243,(R u65 Z27 65)⟩,⟨(R u65 Z854 65),(R (R Z4681 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1653 u80 80),Z5402,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2560,Z6682,Z2560,Z2560⟩⟩,⟨⟨Z295,Z3830,(R Z7459 u80 80),Z295⟩,⟨(R u84 Z1018 84),(R (R Z4839 u76 76) u100 100),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1925,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1925,Z1925⟩,⟨(R Z2849 u56 56),Z6801,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z443,(R Z4075 u100 100),(R Z7668 u99 99),Z443⟩,⟨(R u84 Z1220 84),Z4951,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2123 121),(R (R Z5793 u56 56) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3202 126),(R Z6909 u98 98),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z663,Z4431,Z663,Z663⟩,⟨(R u84 Z1438 84),(R (R Z5219 u56 56) u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2391 126),(R Z6070 u98 98),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3424,(R (R Z7075 u80 80) u99 99),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3656,(R Z7273 u99 99),(R u1 Z43 1)⟩,⟨(R u84 Z902 84),(R Z4734 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1706 u98 98) u99 99),(R (R Z5450 u100 100) u117 117),(R (R Z1706 u98 98) u99 99),(R (R Z1706 u98 98) u99 99)⟩,⟨Z2633,Z6734,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z321 71),Z3880,(R Z7491 u28 28),(R u71 Z321 71)⟩,⟨Z1082,(R Z4866 u76 76),Z1082,Z1082⟩,⟨(R (R Z1975 u98 98) u118 118),(R (R (R Z5684 u56 56) u100 100) u120 120),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u121 Z2949 121),(R (R Z6840 u28 28) u98 98),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z487 u76 76),Z4195,Z7732,(R Z487 u76 76)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z4998 u100 100) u117 117),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2189,(R (R Z5836 u56 56) u120 120),Z2189,Z2189⟩,⟨Z3257,(R Z6940 u80 80),Z3257,Z3257⟩⟩,⟨⟨(R Z702 u80 80),(R Z4486 u100 100),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5273 u117 117),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2425,(R Z6254 u28 28),Z2425,Z2425⟩,⟨Z3452,(R Z7121 u99 99),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3715,(R Z7356 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z941 u20 20),(R (R Z4772 u76 76) u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1788,(R (R Z5485 u56 56) u120 120),Z1788,Z1788⟩,⟨(R Z2665 u99 99),Z6753,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u7 Z338 7),(R Z3975 u76 76),(R Z7544 u98 98),(R u7 Z338 7)⟩,⟨Z1129,(R Z4888 u76 76),Z1129,Z1129⟩,⟨(R u71 Z2018 71),(R (R Z5714 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3019 57),(R Z6863 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z535,Z4275,(R Z7754 u28 28),Z535⟩,⟨Z1341,(R (R Z5026 u56 56) u120 120),Z1341,Z1341⟩,⟨(R Z2241 u99 99),(R (R Z5861 u56 56) u120 120),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3321,(R Z6995 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4577 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1572,Z5316,Z1572,Z1572⟩,⟨Z2446,(R Z6422 u99 99),Z2446,Z2446⟩,⟨Z3503,(R Z7156 u99 99),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3572,(R Z7201 u80 80),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R (R Z4639 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1606,(R Z5378 u117 117),Z1606,Z1606⟩,⟨(R u108 Z2497 108),(R Z6574 u99 99),(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨Z268,Z3764,(R Z7439 u80 80),Z268⟩,⟨(R u84 Z1006 84),(R (R Z4809 u76 76) u117 117),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1893,(R (R Z5629 u56 56) u120 120),Z1893,Z1893⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R Z6785 u80 80) u98 98),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4030 u76 76),(R Z7609 u98 98),(R u1 Z402 1)⟩,⟨(R u71 Z1175 71),(R (R Z4934 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),(R (R Z5771 u56 56) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3071,Z6892,Z3071,Z3071⟩⟩,⟨⟨Z629,Z4338,(R Z7810 u98 98),Z629⟩,⟨Z1390,Z5195,Z1390,Z1390⟩,⟨(R Z2342 u125 125),(R Z6002 u99 99),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3376,Z7048,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R Z7252 u28 28),(R u65 Z31 65)⟩,⟨Z869,Z4692,Z869,Z869⟩,⟨(R Z1657 u80 80),Z5406,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2590,Z6713,Z2590,Z2590⟩⟩,⟨⟨(R u7 Z305 7),Z3841,(R (R Z7466 u80 80) u98 98),(R u7 Z305 7)⟩,⟨(R u84 Z1022 84),(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u54 Z1936 54),(R Z5657 u100 100),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R (R Z2872 u117 117) u120 120),(R Z6810 u98 98),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨Z453,Z4087,(R Z7692 u28 28),Z453⟩,⟨Z1235,Z4960,Z1235,Z1235⟩,⟨Z2131,(R (R Z5808 u56 56) u120 120),Z2131,Z2131⟩,⟨(R u126 Z3209 126),Z6915,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4442,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u93 Z1478 93),(R Z5243 u117 117),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨Z2402,Z6114,Z2402,Z2402⟩,⟨Z3430,(R Z7080 u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3670,Z7281,(R u65 Z63 65)⟩,⟨(R u84 Z906 84),(R (R Z4739 u76 76) u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1726,(R Z5460 u117 117),Z1726,Z1726⟩,⟨Z2640,Z6739,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z326 71),Z3885,Z7510,(R u71 Z326 71)⟩,⟨(R u54 Z1095 54),(R (R Z4872 u76 76) u117 117),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u7 Z1984 7),(R Z5693 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),(R Z6845 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z491,Z4219,(R Z7740 u28 28),Z491⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5008 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2206,(R (R Z5844 u56 56) u120 120),Z2206,Z2206⟩,⟨(R Z3261 u125 125),Z6957,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4504 u56 56) u100 100) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1539 126),Z5292,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2429,(R (R Z6322 u80 80) u99 99),Z2429,Z2429⟩,⟨Z3458,(R (R Z7130 u28 28) u99 99),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z159,Z3722,Z7389,Z159⟩,⟨(R u84 Z945 84),(R (R Z4780 u76 76) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1819,(R (R Z5496 u56 56) u120 120),Z1819,Z1819⟩,⟨Z2674,Z6758,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z342 7),(R Z3990 u76 76),(R Z7550 u99 99),(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),(R Z4893 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2035,(R (R Z5729 u56 56) u120 120),Z2035,Z2035⟩,⟨(R u57 Z3029 57),(R Z6868 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z543 u76 76),Z4286,(R Z7762 u28 28),(R Z543 u76 76)⟩,⟨(R Z1362 u28 28),(R (R Z5033 u56 56) u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 Z2280 108),(R (R Z5866 u56 56) u120 120),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3326,(R Z7002 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R Z754 u80 80),Z4587,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1579 u29 29),Z5322,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2451,(R Z6466 u99 99),Z2451,Z2451⟩,⟨Z3519,Z7170,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,Z7210,(R u65 Z19 65)⟩,⟨(R u1 Z827 1),Z4654,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5382,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),(R Z6618 u98 98),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z287,Z3803,(R (R (R Z7446 u28 28) u80 80) u99 99),Z287⟩,⟨(R u84 Z1010 84),(R Z4828 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1902,(R (R Z5635 u56 56) u120 120),Z1902,Z1902⟩,⟨Z2836,(R Z6790 u80 80),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z422 65),(R Z4042 u76 76),Z7624,(R u65 Z422 65)⟩,⟨Z1196,Z4942,Z1196,Z1196⟩,⟨(R u57 Z2095 57),Z5778,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6896,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u93 Z637 93),Z4350,(R Z7830 u99 99),(R u93 Z637 93)⟩,⟨(R u84 Z1422 84),Z5202,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2347 u125 125),Z6022,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3384,(R Z7060 u98 98),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z35,Z3641,(R Z7258 u99 99),Z35⟩,⟨(R Z887 u20 20),(R (R (R Z4709 u56 56) u117 117) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1666 1),Z5411,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2612 u98 98) u118 118),Z6717,(R (R Z2612 u98 98) u118 118),(R (R Z2612 u98 98) u118 118)⟩⟩,⟨⟨(R u7 Z312 7),Z3860,(R (R Z7471 u80 80) u99 99),(R u7 Z312 7)⟩,⟨(R Z1049 u29 29),(R Z4853 u76 76),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z1946 u46 46),(R (R (R Z5669 u56 56) u100 100) u120 120),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2876 u120 120),(R Z6819 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z462,Z4102,(R (R Z7705 u98 98) u99 99),Z462⟩,⟨(R u57 Z1250 57),Z4981,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5815 u56 56) u120 120),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6925 u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z684,(R (R Z4459 u56 56) u120 120),Z684,Z684⟩,⟨(R u93 Z1485 93),(R (R Z5254 u100 100) u117 117),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2407,(R Z6138 u98 98),Z2407,Z2407⟩,⟨Z3439,(R Z7085 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3691,(R (R Z7297 u28 28) u80 80),(R u65 Z69 65)⟩,⟨Z910,(R Z4745 u76 76),Z910,Z910⟩,⟨Z1736,Z5472,Z1736,Z1736⟩,⟨Z2648,Z6743,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z330 71),Z3915,(R (R Z7524 u28 28) u99 99),(R u71 Z330 71)⟩,⟨Z1114,(R Z4877 u76 76),Z1114,Z1114⟩,⟨(R u7 Z1992 7),(R (R Z5698 u100 100) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),(R Z6849 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z497,(R (R Z4242 u56 56) u120 120),(R (R Z7745 u28 28) u98 98),Z497⟩,⟨Z1325,Z5016,Z1325,Z1325⟩,⟨(R Z2213 u44 44),(R (R Z5850 u56 56) u120 120),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3294 126),(R Z6975 u99 99),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4530,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1545 126),(R (R Z5300 u56 56) u120 120),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2435,Z6358,Z2435,Z2435⟩,⟨Z3472,(R Z7136 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3737,(R (R Z7404 u80 80) u99 99),(R Z166 u20 20)⟩,⟨(R u84 Z952 84),(R Z4790 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1825,Z5502,Z1825,Z1825⟩,⟨Z2694,Z6763,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4003 u76 76) u100 100),(R Z7578 u28 28),(R u71 Z363 71)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2053 u56 56),Z5737,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3033 57),Z6876,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z548,(R (R Z4303 u56 56) u120 120),(R (R Z7769 u98 98) u99 99),Z548⟩,⟨(R Z1366 u28 28),(R (R Z5039 u56 56) u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R (R (R Z5870 u56 56) u117 117) u120 120),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3337,(R Z7016 u99 99),Z3337,Z3337⟩⟩,⟨⟨Z771,Z4595,Z771,Z771⟩,⟨(R u93 Z1583 93),Z5351,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2463,(R Z6502 u98 98),Z2463,Z2463⟩,⟨Z3545,(R Z7181 u99 99),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3551,(R (R Z7192 u28 28) u80 80),(R u1 Z5 1)⟩,⟨Z777,(R (R Z4611 u56 56) u120 120),Z777,Z777⟩,⟨(R u93 Z1591 93),Z5367,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z6538 u28 28) u98 98),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3756,(R (R Z7416 u80 80) u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z999 84),(R (R (R Z4796 u56 56) u76 76) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1837,(R (R Z5605 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u54 Z2722 54),Z6774,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4015 u76 76),(R Z7591 u28 28),(R Z386 u80 80)⟩,⟨(R u71 Z1163 71),Z4924,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5748 u117 117),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u121 Z3048 121),Z6885,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4318,Z7788,(R (R Z572 u28 28) u44 44)⟩,⟨Z1377,Z5045,Z1377,Z1377⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5970 u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3353,Z7026,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3612,Z7227,(R u65 Z24 65)⟩,⟨(R u65 Z849 65),Z4667,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1641,(R (R Z5394 u56 56) u120 120),Z1641,Z1641⟩,⟨(R u121 Z2547 121),(R Z6646 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z292,Z3821,(R (R Z7452 u28 28) u80 80),Z292⟩,⟨(R u84 Z1015 84),(R (R (R Z4835 u56 56) u76 76) u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1922 u117 117),(R Z5643 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2842,(R Z6796 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z431 65),Z4063,Z7641,(R u65 Z431 65)⟩,⟨Z1210,(R Z4948 u117 117),Z1210,Z1210⟩,⟨(R u121 Z2117 121),(R (R Z5786 u56 56) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u108 Z3117 108),Z6905,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z653,Z4366,Z7848,Z653⟩,⟨(R u84 Z1431 84),Z5214,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2386 126),Z6054,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3413,(R (R Z7072 u28 28) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,(R Z7269 u98 98),(R u1 Z40 1)⟩,⟨Z897,(R (R Z4724 u56 56) u120 120),Z897,Z897⟩,⟨Z1680,Z5438,Z1680,Z1680⟩,⟨Z2626,Z6726,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z318 71),Z3866,(R Z7481 u80 80),(R u71 Z318 71)⟩,⟨Z1076,(R Z4863 u76 76),Z1076,Z1076⟩,⟨(R (R Z1971 u98 98) u118 118),(R (R (R Z5677 u56 56) u100 100) u120 120),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R u57 Z2946 57),(R Z6832 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z484,Z4116,(R Z7716 u99 99),Z484⟩,⟨(R u121 Z1276 121),(R (R Z4988 u56 56) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2166 108),(R (R Z5829 u56 56) u120 120),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3247,(R (R Z6936 u28 28) u80 80),Z3247,Z3247⟩⟩,⟨⟨(R Z699 u80 80),(R Z4478 u100 100),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5265 u56 56) u120 120),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2418,(R Z6202 u98 98),Z2418,Z2418⟩,⟨Z3447,Z7107,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3710,(R Z7322 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,(R Z4750 u76 76),Z935,Z935⟩,⟨Z1771,(R (R Z5478 u56 56) u120 120),Z1771,Z1771⟩,⟨(R Z2662 u99 99),(R Z6749 u80 80),(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u7 Z335 7),Z3955,(R (R Z7539 u98 98) u99 99),(R u7 Z335 7)⟩,⟨(R Z1126 u118 118),(R Z4884 u76 76),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2007 71),(R (R (R Z5706 u56 56) u100 100) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6860 u98 98),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z515,(R Z4267 u100 100),(R (R Z7751 u28 28) u99 99),Z515⟩,⟨Z1337,Z5022,Z1337,Z1337⟩,⟨(R u108 Z2222 108),(R Z5858 u117 117),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3317,Z6990,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z725 7),Z4562,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1560,(R (R Z5310 u56 56) u120 120),Z1560,Z1560⟩,⟨Z2441,Z6394,Z2441,Z2441⟩,⟨Z3498,(R Z7149 u98 98),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3568,(R Z7197 u80 80),(R u1 Z12 1)⟩,⟨Z782,Z4619,Z782,Z782⟩,⟨Z1597,Z5373,Z1597,Z1597⟩,⟨(R u108 Z2486 108),(R Z6562 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3760,(R (R Z7427 u80 80) u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1003 84),(R Z4805 u76 76),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1871,Z5620,Z1871,Z1871⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6782 u80 80),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4023 u76 76),(R Z7596 u28 28),(R u1 Z396 1)⟩,⟨(R u71 Z1171 71),Z4931,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z5758 u56 56) u120 120),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u121 Z3058 121),Z6889,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z625 u29 29),Z4331,(R (R Z7800 u98 98) u99 99),(R Z625 u29 29)⟩,⟨Z1387,(R Z5053 u117 117),Z1387,Z1387⟩,⟨Z2334,(R Z5990 u28 28),Z2334,Z2334⟩,⟨Z3372,(R Z7043 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3616,(R Z7248 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z856 65),(R (R Z4682 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1654,Z5403,Z1654,Z1654⟩,⟨(R u54 Z2573 54),Z6702,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨Z296,Z3833,(R (R (R Z7461 u80 80) u98 98) u99 99),Z296⟩,⟨(R u84 Z1019 84),(R (R Z4842 u76 76) u100 100),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1928,(R Z5649 u117 117),Z1928,Z1928⟩,⟨(R Z2850 u56 56),Z6803,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z446,(R Z4076 u100 100),Z7679,Z446⟩,⟨Z1222,Z4956,Z1222,Z1222⟩,⟨(R u121 Z2125 121),(R (R Z5799 u56 56) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3203 126),(R Z6910 u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z673 u30 30),Z4434,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1443 u76 76),(R Z5235 u100 100),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u126 Z2393 126),(R Z6074 u99 99),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3425,(R Z7076 u80 80),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,(R Z7275 u99 99),(R u1 Z44 1)⟩,⟨(R u84 Z903 84),(R Z4735 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1714,(R (R (R Z5451 u56 56) u100 100) u120 120),Z1714,Z1714⟩,⟨Z2634,Z6735,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z322 71),Z3881,(R Z7494 u99 99),(R u71 Z322 71)⟩,⟨Z1088,(R Z4867 u76 76),Z1088,Z1088⟩,⟨(R (R Z1976 u98 98) u118 118),(R Z5686 u100 100),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R u121 Z2951 121),(R (R Z6841 u28 28) u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4214,(R (R Z7733 u28 28) u98 98),(R Z488 u76 76)⟩,⟨Z1288,(R (R (R Z4999 u56 56) u100 100) u120 120),Z1288,Z1288⟩,⟨Z2200,Z5838,Z2200,Z2200⟩,⟨(R Z3258 u125 125),(R Z6941 u80 80),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z703,(R Z4490 u100 100),Z703,Z703⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5274 u56 56) u120 120),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2426,(R Z6266 u99 99),Z2426,Z2426⟩,⟨Z3454,Z7126,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3716,(R (R Z7370 u98 98) u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z942 u20 20),(R Z4773 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1789,Z5489,Z1789,Z1789⟩,⟨Z2666,(R Z6754 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z339 7),(R Z3982 u76 76),(R Z7546 u99 99),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),(R (R Z4890 u76 76) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),Z5718,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),(R Z6864 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z538,Z4278,(R Z7757 u28 28),Z538⟩,⟨Z1355,Z5029,Z1355,Z1355⟩,⟨(R u108 Z2269 108),Z5862,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3322,(R Z6996 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4578 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1574 u29 29),Z5317,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2448,Z6438,Z2448,Z2448⟩,⟨Z3505,Z7161,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3574,Z7203,(R u1 Z16 1)⟩,⟨(R u1 Z817 1),(R (R Z4640 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1614,(R (R Z5379 u56 56) u120 120),Z1614,Z1614⟩,⟨(R Z2504 u80 80),Z6594,(R Z2504 u80 80),(R Z2504 u80 80)⟩⟩,⟨⟨Z269,Z3789,(R Z7442 u80 80),Z269⟩,⟨(R u84 Z1007 84),(R (R (R Z4810 u56 56) u76 76) u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1897,Z5632,Z1897,Z1897⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z6786 u80 80) u99 99),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4037 u56 56) u76 76) u120 120),(R Z7612 u99 99),(R u65 Z415 65)⟩,⟨Z1177,Z4937,Z1177,Z1177⟩,⟨(R u57 Z2089 57),Z5774,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6893 u98 98),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u93 Z631 93),Z4339,(R Z7815 u98 98),(R u93 Z631 93)⟩,⟨Z1391,(R Z5196 u100 100),Z1391,Z1391⟩,⟨(R Z2344 u125 125),Z6006,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3378,Z7051,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3621,(R Z7254 u28 28),(R u65 Z32 65)⟩,⟨Z881,(R (R Z4697 u56 56) u120 120),Z881,Z881⟩,⟨(R Z1658 u80 80),Z5407,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2607 u98 98) u118 118),Z6714,(R (R Z2607 u98 98) u118 118),(R (R Z2607 u98 98) u118 118)⟩⟩,⟨⟨(R u7 Z306 7),Z3854,(R (R Z7467 u80 80) u98 98),(R u7 Z306 7)⟩,⟨Z1023,(R (R Z4848 u76 76) u100 100),Z1023,Z1023⟩,⟨Z1937,(R (R Z5659 u100 100) u117 117),Z1937,Z1937⟩,⟨(R (R Z2873 u117 117) u120 120),(R Z6811 u99 99),(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩⟩,⟨⟨Z455,Z4091,(R Z7695 u28 28),Z455⟩,⟨(R u57 Z1239 57),Z4961,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,Z5810,Z2136,Z2136⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z6919,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4443,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u93 Z1479 93),(R (R Z5244 u56 56) u120 120),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2404,Z6118,Z2404,Z2404⟩,⟨Z3433,(R Z7081 u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3675,Z7284,(R u65 Z64 65)⟩,⟨Z907,(R Z4741 u76 76),Z907,Z907⟩,⟨Z1729,(R (R Z5461 u56 56) u120 120),Z1729,Z1729⟩,⟨Z2643,(R Z6740 u98 98),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z327 71),Z3886,(R Z7512 u28 28),(R u71 Z327 71)⟩,⟨Z1103,(R (R (R Z4873 u56 56) u76 76) u120 120),Z1103,Z1103⟩,⟨(R u7 Z1986 7),(R (R Z5694 u100 100) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),(R Z6846 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z492 u76 76),Z4227,(R (R (R Z7741 u28 28) u98 98) u99 99),(R Z492 u76 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5009 u56 56) u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2207,Z5846,Z2207,Z2207⟩,⟨(R Z3263 u125 125),(R Z6961 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4510 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1541 126),(R (R Z5295 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2430,(R Z6338 u80 80),Z2430,Z2430⟩,⟨Z3469,(R Z7132 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3724,Z7390,(R Z162 u20 20)⟩,⟨(R u84 Z947 84),(R (R (R Z4781 u56 56) u76 76) u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1821,Z5498,Z1821,Z1821⟩,⟨Z2680,Z6759,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z343 7),(R Z3998 u76 76),Z7559,(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),(R (R Z4894 u76 76) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2041,Z5732,Z2041,Z2041⟩,⟨(R u57 Z3030 57),Z6869,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z544 u76 76),Z4294,(R Z7766 u28 28),(R Z544 u76 76)⟩,⟨(R Z1363 u28 28),Z5036,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R (R Z5867 u56 56) u120 120),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3327,Z7003,Z3327,Z3327⟩⟩,⟨⟨Z768,Z4590,Z768,Z768⟩,⟨(R u93 Z1580 93),(R (R Z5324 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2452,Z6482,Z2452,Z2452⟩,⟨Z3521,Z7172,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3606,(R Z7217 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R (R Z4662 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1633,Z5383,Z1633,Z1633⟩,⟨(R u57 Z2524 57),(R Z6622 u98 98),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z288,Z3805,(R (R Z7447 u28 28) u80 80),Z288⟩,⟨(R u84 Z1011 84),(R Z4829 u76 76),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1908,Z5637,Z1908,Z1908⟩,⟨Z2837,(R Z6791 u80 80),Z2837,Z2837⟩⟩,⟨⟨(R u65 Z424 65),(R Z4046 u76 76),Z7625,(R u65 Z424 65)⟩,⟨(R Z1203 u20 20),Z4943,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2097 57),(R (R Z5780 u56 56) u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3102,Z6898,Z3102,Z3102⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4358 u56 56) u120 120),(R Z7832 u99 99),(R u93 Z641 93)⟩,⟨Z1424,(R Z5204 u117 117),Z1424,Z1424⟩,⟨(R u126 Z2377 126),Z6030,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3385,(R Z7061 u99 99),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,Z7260,(R u1 Z36 1)⟩,⟨Z889,(R (R (R Z4711 u56 56) u117 117) u120 120),Z889,Z889⟩,⟨(R u1 Z1668 1),(R (R (R Z5412 u56 56) u117 117) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2613,Z6719,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z314 7),Z3861,(R (R Z7472 u80 80) u99 99),(R u7 Z314 7)⟩,⟨(R u93 Z1051 93),(R (R Z4855 u76 76) u117 117),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1952,(R Z5671 u100 100),Z1952,Z1952⟩,⟨(R Z2877 u117 117),(R Z6822 u99 99),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z472,(R (R Z4109 u56 56) u120 120),(R Z7707 u98 98),Z472⟩,⟨(R u121 Z1265 121),Z4982,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z5820 u56 56) u120 120),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6926,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z685,Z4462,Z685,Z685⟩,⟨(R u93 Z1487 93),(R (R (R Z5255 u56 56) u100 100) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2408,(R Z6142 u99 99),Z2408,Z2408⟩,⟨Z3441,Z7093,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3692,(R (R Z7299 u80 80) u98 98),(R Z87 u98 98)⟩,⟨Z915,(R Z4746 u76 76),Z915,Z915⟩,⟨Z1738,Z5473,Z1738,Z1738⟩,⟨Z2652,Z6745,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z331 71),Z3923,(R Z7526 u28 28),(R u71 Z331 71)⟩,⟨Z1116,(R Z4878 u76 76),Z1116,Z1116⟩,⟨(R u7 Z1993 7),(R (R (R Z5699 u56 56) u100 100) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),Z6851,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z499,(R (R Z4243 u56 56) u120 120),(R (R Z7746 u28 28) u98 98),Z499⟩,⟨Z1326,(R Z5017 u117 117),Z1326,Z1326⟩,⟨(R Z2214 u44 44),(R (R Z5851 u56 56) u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u126 Z3302 126),Z6976,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4542 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1546 126),Z5301,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2437,(R Z6362 u28 28),Z2437,Z2437⟩,⟨Z3488,(R Z7138 u99 99),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3739,(R Z7406 u80 80),(R (R Z189 u76 76) u100 100)⟩,⟨Z958,(R Z4792 u76 76),Z958,Z958⟩,⟨Z1828,(R (R (R Z5503 u56 56) u117 117) u120 120),Z1828,Z1828⟩,⟨(R u84 Z2696 84),(R Z6764 u80 80),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4007 u76 76),(R Z7581 u99 99),(R u71 Z364 71)⟩,⟨(R u7 Z1148 7),(R (R Z4900 u76 76) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2054 u56 56),(R Z5739 u117 117),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3034 57),Z6877,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z551,(R (R Z4304 u56 56) u120 120),(R Z7774 u98 98),Z551⟩,⟨Z1370,Z5041,Z1370,Z1370⟩,⟨Z2295,(R (R Z5872 u56 56) u120 120),Z2295,Z2295⟩,⟨Z3339,(R Z7017 u99 99),Z3339,Z3339⟩⟩,⟨⟨Z773,Z4598,Z773,Z773⟩,⟨Z1586,(R Z5353 u100 100),Z1586,Z1586⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6506 u99 99),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3546,Z7185,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3563,(R Z7193 u80 80),(R u1 Z6 1)⟩,⟨Z778,(R (R Z4612 u56 56) u120 120),Z778,Z778⟩,⟨(R u93 Z1592 93),(R Z5369 u117 117),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u108 Z2481 108),(R (R Z6542 u28 28) u99 99),(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3757,(R Z7418 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1000 84),(R Z4797 u76 76),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1839 u44 44),Z5611,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u54 Z2723 54),Z6777,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z387,(R Z4018 u76 76),(R Z7592 u28 28),Z387⟩,⟨(R u71 Z1165 71),(R Z4925 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2078 u100 100),(R (R Z5750 u56 56) u120 120),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z3055 121),(R Z6886 u80 80),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z599,(R Z4322 u100 100),Z7789,Z599⟩,⟨Z1379,(R Z5047 u117 117),Z1379,Z1379⟩,⟨(R (R Z2320 u46 46) u61 61),Z5974,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3355,Z7029,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3613,(R Z7238 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),Z4671,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1643,Z5396,Z1643,Z1643⟩,⟨(R u121 Z2548 121),Z6662,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z293,Z3823,(R (R Z7454 u80 80) u99 99),Z293⟩,⟨(R u84 Z1016 84),(R Z4837 u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1923 u117 117),(R (R Z5644 u56 56) u120 120),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2843,(R Z6798 u98 98),Z2843,Z2843⟩⟩,⟨⟨Z436,Z4071,(R (R Z7645 u28 28) u99 99),Z436⟩,⟨(R u84 Z1213 84),(R (R Z4949 u56 56) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2119 121),(R (R Z5787 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3119,Z6906,Z3119,Z3119⟩⟩,⟨⟨Z654,(R Z4422 u100 100),Z654,Z654⟩,⟨Z1433,Z5216,Z1433,Z1433⟩,⟨(R u126 Z2388 126),Z6058,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3415,(R Z7073 u80 80),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,(R Z7270 u98 98),(R u1 Z41 1)⟩,⟨Z899,(R (R Z4726 u56 56) u120 120),Z899,Z899⟩,⟨(R u65 Z1703 65),(R Z5439 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2629,Z6731,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z319 71),Z3868,(R Z7486 u80 80),(R u71 Z319 71)⟩,⟨Z1077,(R (R Z4864 u76 76) u117 117),Z1077,Z1077⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z5679 u100 100),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u57 Z2947 57),Z6834,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z485,Z4119,Z7724,Z485⟩,⟨(R u121 Z1277 121),Z4990,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2175 108),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3255,(R (R Z6938 u80 80) u98 98),Z3255,Z3255⟩⟩,⟨⟨(R Z700 u80 80),(R Z4482 u100 100),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5266,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2420,(R Z6206 u99 99),Z2420,Z2420⟩,⟨Z3449,(R Z7111 u99 99),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3712,(R (R Z7354 u28 28) u98 98),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z938 u20 20),(R Z4768 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1773,Z5481,Z1773,Z1773⟩,⟨(R Z2663 u99 99),Z6750,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z3963 u56 56) u120 120),(R Z7541 u98 98),(R u7 Z336 7)⟩,⟨(R Z1127 u118 118),(R (R Z4885 u76 76) u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2012 71),Z5711,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6861 u98 98),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z518,Z4271,(R (R Z7752 u28 28) u99 99),Z518⟩,⟨Z1339,Z5024,Z1339,Z1339⟩,⟨(R u108 Z2225 108),(R Z5859 u117 117),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3318,(R (R Z6993 u28 28) u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z742 71),Z4566,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1562,(R (R Z5311 u56 56) u120 120),Z1562,Z1562⟩,⟨Z2443,(R Z6410 u28 28),Z2443,Z2443⟩,⟨Z3500,(R Z7152 u99 99),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3569,(R Z7199 u80 80),(R u1 Z13 1)⟩,⟨Z783,Z4623,Z783,Z783⟩,⟨Z1598,Z5376,Z1598,Z1598⟩,⟨Z2488,(R Z6566 u28 28),Z2488,Z2488⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3762,(R (R Z7436 u80 80) u98 98),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1004 84),(R Z4807 u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1879,(R Z5621 u117 117),Z1879,Z1879⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R Z6783 u28 28) u80 80),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4026 u76 76),(R (R Z7605 u98 98) u99 99),(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),Z4932,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2082 u100 100) u120 120),(R (R Z5765 u56 56) u120 120),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u121 Z3059 121),Z6890,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z626,Z4334,(R (R Z7801 u98 98) u99 99),Z626⟩,⟨Z1388,(R (R Z5054 u56 56) u120 120),Z1388,Z1388⟩,⟨Z2336,Z5994,Z2336,Z2336⟩,⟨Z3373,(R Z7045 u98 98),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3618,(R (R Z7249 u28 28) u98 98),(R u65 Z29 65)⟩,⟨Z859,(R (R Z4683 u56 56) u120 120),Z859,Z859⟩,⟨(R Z1655 u80 80),(R Z5404 u117 117),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2576,Z6706,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z303 7),Z3835,(R (R Z7463 u80 80) u98 98),(R u7 Z303 7)⟩,⟨(R u84 Z1020 84),(R (R Z4843 u76 76) u100 100),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1931,(R (R Z5650 u56 56) u120 120),Z1931,Z1931⟩,⟨Z2868,Z6804,Z2868,Z2868⟩⟩,⟨⟨Z450,Z4079,(R (R Z7689 u28 28) u98 98),Z450⟩,⟨(R u84 Z1225 84),Z4958,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2126 121),(R Z5803 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3205 126),Z6911,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z674 u46 46),Z4435,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u93 Z1475 93),Z5240,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u126 Z2394 126),Z6090,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3427,(R Z7077 u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3663,(R Z7276 u99 99),(R u1 Z45 1)⟩,⟨(R u84 Z904 84),(R Z4736 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1723,(R Z5453 u100 100),Z1723,Z1723⟩,⟨Z2635,Z6737,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z324 71),Z3882,(R Z7502 u28 28),(R u71 Z324 71)⟩,⟨(R u54 Z1089 54),(R Z4868 u76 76),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1977,(R (R (R Z5690 u56 56) u100 100) u120 120),Z1977,Z1977⟩,⟨(R u121 Z2952 121),(R Z6842 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z489 u76 76),Z4215,(R (R Z7734 u28 28) u99 99),(R Z489 u76 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5006,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2202,(R Z5839 u117 117),Z2202,Z2202⟩,⟨(R Z3259 u125 125),(R Z6944 u80 80),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R Z704 u80 80),(R Z4494 u100 100),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5282 u56 56) u120 120),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2427,(R (R Z6310 u28 28) u80 80),Z2427,Z2427⟩,⟨Z3455,(R Z7128 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z141,Z3718,(R Z7377 u99 99),Z141⟩,⟨Z943,(R Z4774 u76 76),Z943,Z943⟩,⟨Z1790,(R (R Z5491 u56 56) u120 120),Z1790,Z1790⟩,⟨Z2668,(R Z6756 u98 98),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z340 7),(R Z3983 u76 76),(R Z7547 u99 99),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),(R (R Z5722 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3021 57),(R Z6866 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4279,(R Z7760 u28 28),(R Z540 u76 76)⟩,⟨Z1358,Z5031,Z1358,Z1358⟩,⟨(R u108 Z2271 108),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3323,(R Z6999 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4579 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1577 u29 29),Z5319,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2449,Z6442,Z2449,Z2449⟩,⟨Z3506,Z7164,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3575,Z7204,(R u1 Z17 1)⟩,⟨(R u1 Z823 1),Z4646,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5380,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2507,(R (R Z6602 u98 98) u99 99),Z2507,Z2507⟩⟩,⟨⟨Z270,Z3795,(R (R Z7444 u28 28) u80 80),Z270⟩,⟨(R u84 Z1008 84),(R (R Z4826 u76 76) u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1898,Z5633,Z1898,Z1898⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6787 u80 80),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4038 u56 56) u76 76) u120 120),(R Z7613 u99 99),(R u65 Z418 65)⟩,⟨Z1182,Z4939,Z1182,Z1182⟩,⟨(R u57 Z2091 57),(R Z5775 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6894 u99 99),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z632,Z4342,(R Z7824 u99 99),Z632⟩,⟨Z1392,Z5197,Z1392,Z1392⟩,⟨(R Z2345 u125 125),Z6010,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3380,(R Z7053 u80 80),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3627,(R Z7255 u28 28),(R u65 Z33 65)⟩,⟨Z882,(R (R Z4699 u56 56) u120 120),Z882,Z882⟩,⟨Z1659,(R (R Z5409 u56 56) u120 120),Z1659,Z1659⟩,⟨(R Z2610 u98 98),Z6715,(R Z2610 u98 98),(R Z2610 u98 98)⟩⟩,⟨⟨(R u7 Z309 7),Z3858,(R (R Z7468 u80 80) u99 99),(R u7 Z309 7)⟩,⟨(R Z1044 u29 29),(R Z4849 u76 76),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u54 Z1940 54),(R (R (R Z5660 u56 56) u100 100) u120 120),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6813,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z456,Z4094,(R Z7698 u99 99),Z456⟩,⟨(R u57 Z1244 57),(R Z4962 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2145,(R (R (R Z5811 u56 56) u117 117) u120 120),Z2145,Z2145⟩,⟨Z3211,(R Z6922 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4450,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u93 Z1481 93),(R Z5247 u100 100),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2405,Z6126,Z2405,Z2405⟩,⟨Z3434,Z7083,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3689,Z7285,(R u65 Z66 65)⟩,⟨Z908,(R Z4742 u76 76),Z908,Z908⟩,⟨Z1734,Z5465,Z1734,Z1734⟩,⟨Z2644,(R Z6741 u99 99),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z328 71),(R Z3895 u76 76),Z7520,(R u71 Z328 71)⟩,⟨Z1105,(R Z4875 u76 76),Z1105,Z1105⟩,⟨(R u7 Z1987 7),(R (R (R Z5695 u56 56) u100 100) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),(R Z6847 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z493,Z4230,(R (R Z7742 u28 28) u98 98),Z493⟩,⟨Z1317,Z5013,Z1317,Z1317⟩,⟨(R Z2210 u44 44),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3291 126),(R Z6964 u99 99),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4514,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1542 126),Z5298,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2431,(R Z6342 u80 80),Z2431,Z2431⟩,⟨Z3470,(R Z7134 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z163,Z3733,(R Z7398 u80 80),Z163⟩,⟨(R u84 Z948 84),(R Z4784 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1822,(R Z5499 u117 117),Z1822,Z1822⟩,⟨(R (R Z2689 u20 20) u56 56),Z6761,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z344 7),(R Z3999 u76 76),(R Z7568 u28 28),(R u7 Z344 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2048,(R Z5734 u117 117),Z2048,Z2048⟩,⟨(R u57 Z3031 57),Z6872,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z545,(R (R Z4301 u56 56) u120 120),(R Z7767 u28 28),Z545⟩,⟨(R Z1364 u28 28),Z5037,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z5868,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3328,Z7004,Z3328,Z3328⟩⟩,⟨⟨Z769,Z4591,Z769,Z769⟩,⟨(R u93 Z1581 93),Z5347,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2453,Z6486,Z2453,Z2453⟩,⟨Z3522,(R Z7173 u80 80),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3609,(R Z7219 u98 98),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R (R Z4663 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1634,(R (R Z5387 u56 56) u120 120),Z1634,Z1634⟩,⟨(R u121 Z2535 121),(R Z6630 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z289,Z3806,(R (R Z7448 u28 28) u80 80),Z289⟩,⟨(R u84 Z1012 84),(R Z4832 u76 76),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1919,(R Z5639 u117 117),Z1919,Z1919⟩,⟨Z2838,(R Z6792 u80 80),Z2838,Z2838⟩⟩,⟨⟨(R u65 Z427 65),(R Z4047 u76 76),Z7632,(R u65 Z427 65)⟩,⟨(R (R Z1205 u20 20) u56 56),Z4945,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u57 Z2099 57),Z5782,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3104,Z6899,Z3104,Z3104⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4359 u56 56) u120 120),Z7835,(R u93 Z644 93)⟩,⟨(R u84 Z1425 84),(R (R Z5205 u56 56) u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2380 126),(R Z6042 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3386,Z7063,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,Z7262,(R u1 Z37 1)⟩,⟨(R u84 Z891 84),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u1 Z1672 1),(R (R Z5415 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2619,Z6720,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z315 7),Z3862,(R (R Z7473 u80 80) u99 99),(R u7 Z315 7)⟩,⟨(R u93 Z1054 93),(R (R (R Z4856 u56 56) u76 76) u120 120),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1954,(R Z5672 u100 100),Z1954,Z1954⟩,⟨(R u57 Z2940 57),Z6828,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z473,(R (R Z4110 u56 56) u120 120),(R Z7709 u98 98),Z473⟩,⟨(R u121 (R u93 Z1268 93) 121),Z4985,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5823,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6927,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z686,Z4467,Z686,Z686⟩,⟨(R u93 Z1490 93),Z5258,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2409,Z6158,Z2409,Z2409⟩,⟨Z3443,(R Z7097 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z88,Z3696,(R (R Z7300 u80 80) u99 99),Z88⟩,⟨Z917,(R (R Z4747 u76 76) u117 117),Z917,Z917⟩,⟨Z1767,Z5474,Z1767,Z1767⟩,⟨Z2657,Z6746,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z332 71),Z3931,(R Z7528 u28 28),(R u71 Z332 71)⟩,⟨Z1119,(R (R (R Z4880 u56 56) u76 76) u120 120),Z1119,Z1119⟩,⟨(R u7 Z1995 7),(R (R (R (R Z5702 u56 56) u100 100) u117 117) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6854,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z500,(R (R Z4244 u56 56) u120 120),(R (R Z7747 u28 28) u98 98),Z500⟩,⟨Z1328,(R (R Z5018 u56 56) u120 120),Z1328,Z1328⟩,⟨(R u108 Z2216 108),(R (R Z5854 u56 56) u120 120),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u126 Z3303 126),Z6980,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4543 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1553,(R (R Z5304 u56 56) u120 120),Z1553,Z1553⟩,⟨Z2438,(R Z6370 u98 98),Z2438,Z2438⟩,⟨Z3489,Z7140,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z194,Z3741,(R Z7411 u80 80),Z194⟩,⟨Z969,(R Z4793 u76 76),Z969,Z969⟩,⟨Z1830,(R (R Z5506 u56 56) u120 120),Z1830,Z1830⟩,⟨(R u84 Z2701 84),(R Z6769 u28 28),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4010 u76 76),(R Z7588 u28 28),(R u71 Z366 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2055 u56 56),(R (R Z5740 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3045 121),Z6881,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z557,Z4306,(R Z7776 u99 99),Z557⟩,⟨Z1372,Z5042,Z1372,Z1372⟩,⟨Z2310,Z5954,Z2310,Z2310⟩,⟨Z3341,(R Z7020 u99 99),Z3341,Z3341⟩⟩,⟨⟨Z774,Z4600,Z774,Z774⟩,⟨Z1588,(R Z5358 u100 100),Z1588,Z1588⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6522,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3547,Z7186,Z3547,Z3547⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35986 ok35986)
