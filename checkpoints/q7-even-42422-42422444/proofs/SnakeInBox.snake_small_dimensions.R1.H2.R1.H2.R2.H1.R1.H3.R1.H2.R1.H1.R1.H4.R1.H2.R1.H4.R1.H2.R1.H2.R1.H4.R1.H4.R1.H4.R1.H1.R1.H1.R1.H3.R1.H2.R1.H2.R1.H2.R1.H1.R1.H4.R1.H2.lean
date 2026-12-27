import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s34354 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309935) (lf 7305766428382346068006) (lf 90117)) (node (lf 15369347237) (lf 1144016568389681176) (lf 15369347237) (lf 15369347237)) (node (lf 6644359235) (lf 9371810780636921724982) (lf 6644359235) (lf 6644359235)) (node (lf 8121032777) (lf 1103509466953613406) (lf 8121032777) (lf 8121032777))) (node (node (lf 1138699) (lf 102258473926667) (lf 1138699) (lf 1138699)) (node (lf 103915460059277) (lf 100061195714588) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793849541) (lf 1008911876090298432) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523800679) (lf 7674701293364533772296) (lf 8523800679) (lf 8523800679))) (node (node (lf 1543675923) (lf 100064618414134) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 1144013272942362676) (lf 101716973740197) (lf 101716973740197)) (node (lf 1827027) (lf 125358956036180) (lf 1827027) (lf 1827027)) (node (lf 3514795) (lf 6124994653782087483412) (lf 3514795) (lf 3514795))) (node (node (lf 8043618172539877081226) (lf 1144034160575987723) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855787295844221082) (lf 8486322028001467220020) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1843297) (lf 1103509461987557396) (lf 1843297) (lf 1843297)) (node (lf 3506485) (lf 7231871356900223533078) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1204359) (lf 3416479) (lf 7305766433879904206896) (lf 1204359)) (node (lf 11745419427) (lf 15302492184) (lf 11745419427) (lf 11745419427)) (node (lf 125907840311491) (lf 1116992771199762486) (lf 125907840311491) (lf 125907840311491)) (node (lf 1957999) (lf 7010429355525432049672) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835717) (lf 136348502523932) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468971) (lf 981890277923356700) (lf 7449468971) (lf 7449468971)) (node (lf 7449747535) (lf 1026940574693539904) (lf 7449747535) (lf 7449747535)) (node (lf 25233924214) (lf 6124985642184786214924) (lf 25233924214) (lf 25233924214))) (node (node (lf 7748434236364146507923) (lf 125356808953914) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 125356809224250) (lf 34638307581975) (lf 34638307581975)) (node (lf 2040033) (lf 9371954915616207143002) (lf 2040033) (lf 2040033)) (node (lf 3211535) (lf 828752501322055700) (lf 3211535) (lf 3211535))) (node (node (lf 10671579287) (lf 100059182235672) (lf 10671579287) (lf 10671579287)) (node (lf 69823216705591) (lf 9150449850652492824628) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789635) (lf 1103489671851704356) (lf 15369789635) (lf 15369789635)) (node (lf 3522881) (lf 8191210135125922136086) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630618117) (lf 9328361496) (lf 1044943977549987910) (lf 4630618117)) (node (lf 12416589989) (lf 1117015860944044056) (lf 12416589989) (lf 12416589989)) (node (lf 13893165251) (lf 8265006138411358617658) (lf 13893165251) (lf 13893165251)) (node (lf 7449944145) (lf 7674521149379438624776) (lf 7449944145) (lf 7449944145))) (node (node (lf 1302673) (lf 123156845821963) (lf 1302673) (lf 1302673)) (node (lf 1369129474381430800) (lf 136353133035548) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 16040845519) (lf 15301509192) (lf 16040845519) (lf 16040845519)) (node (lf 69826438225983) (lf 7305586270103599759372) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10000416900) (lf 1035933474257109003) (lf 10000416900) (lf 10000416900)) (node (lf 7010591510958326464662) (lf 13691617364) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 990912328639266970) (lf 1103463281693196296) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293467) (lf 909828289731313684) (lf 3293467) (lf 3293467))) (node (node (lf 6510092317) (lf 11543314456) (lf 6510092317) (lf 6510092317)) (node (lf 140200551866551) (lf 1035926877187506228) (lf 140200551866551) (lf 140200551866551)) (node (lf 61029942616103) (lf 1103489672657010736) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195211) (lf 7305658335394219212826) (lf 3195211) (lf 3195211)))) (node (node (node (lf 73735) (lf 119856096296984) (lf 8781695118660283990078) (lf 73735)) (node (lf 1400875) (lf 819754091852234780) (lf 1400875) (lf 1400875)) (node (lf 12101532530700077006856) (lf 125356808503354) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 2007251) (lf 8560036922513145774088) (lf 2007251) (lf 2007251))) (node (node (lf 3288473613) (lf 98965375320116) (lf 3288473613) (lf 3288473613)) (node (lf 12282405043) (lf 126459138850844) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 1144050653250650184) (lf 1728595) (lf 1728595)) (node (lf 17249067201) (lf 7305676342096147333132) (lf 17249067201) (lf 17249067201))) (node (node (lf 1677910025) (lf 126457528238091) (lf 1677910025) (lf 1677910025)) (node (lf 1531963) (lf 1144034163663290458) (lf 1531963) (lf 1531963)) (node (lf 15101321435) (lf 1103472078054785036) (lf 15101321435) (lf 15101321435)) (node (lf 3227943) (lf 8191264177221939052564) (lf 3227943) (lf 3227943))) (node (node (lf 15235063971) (lf 125356405587992) (lf 15235063971) (lf 15235063971)) (node (lf 106115691389105) (lf 9371981916323250487348) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143526567) (lf 1103509464806129726) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490139) (lf 891813892295540772) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 155659) (lf 3391859) (lf 7674737338654227218470) (lf 155659)) (node (lf 99517413499013) (lf 1008911876090232856) (lf 99517413499013) (lf 99517413499013)) (node (lf 15235326147) (lf 125356539969590) (lf 15235326147) (lf 15235326147)) (node (lf 16712016103) (lf 5682227753418909384712) (lf 16712016103) (lf 16712016103))) (node (node (lf 614411) (lf 13690437643) (lf 614411) (lf 614411)) (node (lf 846773498580123812) (lf 1035927976698888220) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 114912724033677) (lf 1144019866924679232) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130791) (lf 7674728314962298044424) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812127763) (lf 981884780365135883) (lf 1812127763) (lf 1812127763)) (node (lf 99517816152213) (lf 112162401255478) (lf 99517816152213) (lf 99517816152213)) (node (lf 2023647) (lf 125359358738516) (lf 2023647) (lf 2023647)) (node (lf 3211529) (lf 7305586274501646270484) (lf 3211529) (lf 3211529))) (node (node (lf 1279038238836817932) (lf 1035951066443415563) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685107381) (lf 837768491569725492) (lf 12685107381) (lf 12685107381)) (node (lf 123710025212113) (lf 134702523662358) (lf 123710025212113) (lf 123710025212113)) (node (lf 3424567) (lf 8560036930209727168534) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597579) (lf 3441023) (lf 882809992917844030) (lf 1597579)) (node (lf 15503646887) (lf 123151745450008) (lf 15503646887) (lf 15503646887)) (node (lf 1026932878448541828) (lf 9150566945342316298294) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 69826438291535) (lf 7674512142180183867400) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 918828891447050372) (lf 100067101294603) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879702699) (lf 1116998268757737500) (lf 11879702699) (lf 11879702699)) (node (lf 6375989319) (lf 1026943873228472384) (lf 6375989319) (lf 6375989319)) (node (lf 17249018089) (lf 7010429357724455305228) (lf 17249018089) (lf 17249018089))) (node (node (lf 46731190509587) (lf 105562176553024) (lf 46731190509587) (lf 46731190509587)) (node (lf 11437512784544503578646) (lf 112163072344128) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224275530) (lf 9371981937213971415130) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326223) (lf 828753600833699860) (lf 3326223) (lf 3326223))) (node (node (lf 14966579351) (lf 13690437656) (lf 14966579351) (lf 14966579351)) (node (lf 96111964126363120197550110) (lf 125356405751860) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007331) (lf 1103509463061299236) (lf 15504007331) (lf 15504007331)) (node (lf 3227973) (lf 8191237156723686408214) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9463472261) (lf 98965375057944) (lf 1044957171689521246) (lf 9463472261)) (node (lf 15637880997) (lf 139653278580760) (lf 15637880997) (lf 15637880997)) (node (lf 44535120453701) (lf 9371810782835944980538) (lf 44535120453701) (lf 44535120453701)) (node (lf 860209) (lf 6493947543058389352456) (lf 860209) (lf 860209))) (node (node (lf 1433739) (lf 136350985551883) (lf 1433739) (lf 1433739)) (node (lf 11879686289) (lf 126450682986524) (lf 11879686289) (lf 11879686289)) (node (lf 6510223433) (lf 1008926169741606984) (lf 6510223433) (lf 6510223433)) (node (lf 141304358953199) (lf 8559964867118130970636) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1237015) (lf 9060384840) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 126457528811622) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305037) (lf 1103478674856214536) (lf 15101305037) (lf 15101305037)) (node (lf 3440925) (lf 1071957876316946452) (lf 3440925) (lf 3440925))) (node (node (lf 10625756948515482959888) (lf 123156845821976) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 140200551833759) (lf 1026940573888233524) (lf 140200551833759) (lf 140200551833759)) (node (lf 65427854647335) (lf 1103509463866605616) (lf 65427854647335) (lf 65427854647335)) (node (lf 3178833) (lf 891813891624452122) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122439) (lf 15301926936) (lf 8560226106682844512324) (lf 1122439)) (node (lf 10994520702000933650442) (lf 112162266054684) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12175256455500754599946) (lf 1026940574290886714) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023603) (lf 7305703361494888349704) (lf 2023603) (lf 2023603))) (node (node (lf 5435957257) (lf 1008905281637974068) (lf 5435957257) (lf 5435957257)) (node (lf 12550856883) (lf 1144050653250650140) (lf 12550856883) (lf 12550856883)) (node (lf 6107586627) (lf 136353133035604) (lf 6107586627) (lf 6107586627)) (node (lf 1157564758855778496) (lf 891813890684928012) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 50031738740763) (lf 123154631229524) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414164371814563866) (lf 136354744074360) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 17114603743) (lf 1103503963892465676) (lf 17114603743) (lf 17114603743)) (node (lf 3162411) (lf 8781587009179482718228) (lf 3162411) (lf 3162411))) (node (node (lf 12013887651) (lf 837769590141796376) (lf 12013887651) (lf 12013887651)) (node (lf 869299194305118384) (lf 837769591886659638) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 131407143297191) (lf 1103509465208782916) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277151) (lf 828755801064947750) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548883) (lf 3408249) (lf 1044936280029069354) (lf 548883)) (node (lf 1368103) (lf 1144019866924613656) (lf 1368103) (lf 1368103)) (node (lf 14161633475) (lf 112162400534582) (lf 14161633475) (lf 14161633475)) (node (lf 16040878251) (lf 7305541231908302716936) (lf 16040878251) (lf 16040878251))) (node (node (lf 1663115) (lf 9328820252) (lf 1663115) (lf 1663115)) (node (lf 846773498580074636) (lf 102260219002908) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 936861435992506508) (lf 1117004870659801152) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2089207) (lf 8191246156226359771144) (lf 2089207) (lf 2089207))) (node (node (lf 10403094675) (lf 1116992771199516683) (lf 10403094675) (lf 10403094675)) (node (lf 103915996881045) (lf 1035927981396901942) (lf 103915996881045) (lf 103915996881045)) (node (lf 2023575) (lf 126459138850900) (lf 2023575) (lf 2023575)) (node (lf 3326217) (lf 6051225691885624573972) (lf 3326217) (lf 3326217))) (node (node (lf 516127) (lf 126459139154022) (lf 516127) (lf 516127)) (node (lf 12685058221) (lf 9150422829054728552500) (lf 12685058221) (lf 12685058221)) (node (lf 15101305041) (lf 1103503964563554326) (lf 15101305041) (lf 15101305041)) (node (lf 3440955) (lf 855785094336987158) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7158066364012550996100) (lf 105562176487435) (lf 891820490707484740) (lf 7158066364012550996100)) (node (lf 11208532105) (lf 139646433132568) (lf 11208532105) (lf 11208532105)) (node (lf 1630279) (lf 1117018064128245814) (lf 1630279) (lf 1630279)) (node (lf 16040911023) (lf 5682272789415183171592) (lf 16040911023) (lf 16040911023))) (node (node (lf 385035) (lf 105564659515403) (lf 385035) (lf 385035)) (node (lf 11745452199) (lf 123151745351708) (lf 11745452199) (lf 11745452199)) (node (lf 14027448519) (lf 1117018064799334464) (lf 14027448519) (lf 14027448519)) (node (lf 2105589) (lf 7674512144379207122956) (lf 2105589) (lf 2105589))) (node (node (lf 29138736029701) (lf 105562176651328) (lf 29138736029701) (lf 29138736029701)) (node (lf 101717107957911) (lf 1035933478955040832) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765570287405265141786) (lf 1144039664711090272) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227927) (lf 8560036929110215540756) (lf 3227927) (lf 3227927))) (node (node (lf 4362330141) (lf 15301050392) (lf 4362330141) (lf 4362330141)) (node (lf 140200686117051) (lf 112162266316852) (lf 140200686117051) (lf 140200686117051)) (node (lf 125909316706469) (lf 1103489671985922086) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227975) (lf 8191246163922941165590) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000375941) (lf 9060286488) (lf 8560172060188781084734) (lf 10000375941)) (node (lf 15637815433) (lf 11543314460) (lf 15637815433) (lf 15637815433)) (node (lf 44535120453641) (lf 1035930175722291258) (lf 44535120453641) (lf 44535120453641)) (node (lf 974931) (lf 8559982879317617229832) (lf 974931) (lf 974931))) (node (node (lf 1695879) (lf 837768496066019380) (lf 1695879) (lf 1695879)) (node (lf 1466419) (lf 125358956036124) (lf 1466419) (lf 1466419)) (node (lf 123709085573325) (lf 1144034160575987784) (lf 123709085573325) (lf 123709085573325)) (node (lf 140204310388927) (lf 828747003226963980) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10256524826167014998022) (lf 15301410827) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953526455) (lf 123156845822036) (lf 12953526455) (lf 12953526455)) (node (lf 69825498701915) (lf 1103490769484300296) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211553) (lf 7305793440084505690132) (lf 3211553) (lf 3211553))) (node (node (lf 2885984291) (lf 819754091852234776) (lf 2885984291) (lf 2885984291)) (node (lf 9371810785588751483038) (lf 1026943872423166004) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 128108608643271) (lf 134703463465030) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391829) (lf 8560172040397571784730) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122313) (lf 136347495104523) (lf 1122313) (lf 1122313)) (node (lf 12550774955) (lf 125356405587996) (lf 12550774955) (lf 12550774955)) (node (lf 13758980291) (lf 9150593969139103825978) (lf 13758980291) (lf 13758980291)) (node (lf 1108019663920054450) (lf 891813890416492552) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 9731940489) (lf 1035926877187244043) (lf 9731940489) (lf 9731940489)) (node (lf 12550824083) (lf 98967589814324) (lf 12550824083) (lf 12550824083)) (node (lf 14698569923) (lf 125359359623264) (lf 14698569923) (lf 14698569923)) (node (lf 3252619) (lf 7305766414088694906892) (lf 3252619) (lf 3252619))) (node (node (lf 85232590957989897410068490) (lf 139646433132555) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105016045559963) (lf 1144050656337707128) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967070927) (lf 1103472078591655956) (lf 14967070927) (lf 14967070927)) (node (lf 3178801) (lf 7231817313704694988822) (lf 3178801) (lf 3178801))) (node (node (lf 1315079680977813508) (lf 1008906378532012056) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1153027620231119024) (lf 864791188845625398) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8781695141208057757862) (lf 1103503967784779846) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408225) (lf 882806693175001126) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 7674737340853250474026) (lf 1138821)) (node (lf 10847144907794593103878) (lf 123151745351704) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 46734143692867) (lf 981884780365381686) (lf 46734143692867) (lf 46734143692867)) (node (lf 15973761194) (lf 6051198663690790535176) (lf 15973761194) (lf 15973761194))) (node (node (lf 1206973497100812292) (lf 15301050379) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 4228259887) (lf 1116994970222805020) (lf 4228259887) (lf 4228259887)) (node (lf 1695823) (lf 1035933474257272896) (lf 1695823) (lf 1695823)) (node (lf 2023607) (lf 8560289124092278980616) (lf 2023607) (lf 2023607))) (node (node (lf 12013723795) (lf 102260219002891) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 102266124697658) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14966907031) (lf 1144050653250650196) (lf 14966907031) (lf 14966907031)) (node (lf 3260685) (lf 7305604288900155785236) (lf 3260685) (lf 3260685))) (node (node (lf 6375596059) (lf 1117019160754192486) (lf 6375596059) (lf 6375596059)) (node (lf 35738356244527) (lf 8043645206227906461748) (lf 35738356244527) (lf 35738356244527)) (node (lf 6913024067) (lf 1103509462390210586) (lf 6913024067) (lf 6913024067)) (node (lf 3350935) (lf 999900282413105174) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 139647037456395) (lf 1044942878038360132) (lf 2483101701)) (node (lf 15637815463) (lf 1117012562409111576) (lf 15637815463) (lf 15637815463)) (node (lf 98531217785703672605851654) (lf 9372062982216054931510) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140203773452463) (lf 828744803935240200) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 647215) (lf 11543412743) (lf 647215) (lf 647215)) (node (lf 16040452263) (lf 139646433034268) (lf 16040452263) (lf 16040452263)) (node (lf 14966972619) (lf 15302492232) (lf 14966972619) (lf 14966972619)) (node (lf 2007229) (lf 6124994649384040972300) (lf 2007229) (lf 2007229))) (node (node (lf 46732801187861) (lf 1008911878707740736) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642841239) (lf 15302230088) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410684874907) (lf 1144040764491153510) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162395) (lf 8560081965106489327636) (lf 3162395) (lf 3162395))) (node (node (lf 4362313753) (lf 98967589650456) (lf 4362313753) (lf 4362313753)) (node (lf 140200686117039) (lf 1117004869854494772) (lf 140200686117039) (lf 140200686117039)) (node (lf 1099004218327990436) (lf 1103509463195516966) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3408201) (lf 8560226081394077073430) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13221666949) (lf 5637341195) (lf 8560181067388035842110) (lf 13221666949)) (node (lf 1044931881714614408) (lf 15302230044) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57729259970569) (lf 125358017298490) (lf 57729259970569) (lf 57729259970569)) (node (lf 679987) (lf 828753600028393480) (lf 679987) (lf 679987))) (node (node (lf 7600842271574581133446) (lf 98965375221812) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3557187603) (lf 125359358738460) (lf 3557187603) (lf 3557187603)) (node (lf 114912791199888) (lf 1144037459110920264) (lf 114912791199888) (lf 114912791199888)) (node (lf 1153061708849987774) (lf 8559982881516640485388) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 12282224791) (lf 139647305891912) (lf 12282224791) (lf 12282224791)) (node (lf 136902151184565) (lf 139649520484436) (lf 136902151184565) (lf 136902151184565)) (node (lf 12913153249393756454942) (lf 1103509461182251016) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227941) (lf 7674737328758622568468) (lf 3227941) (lf 3227941))) (node (node (lf 6644129827) (lf 112162266054680) (lf 6644129827) (lf 6644129827)) (node (lf 4362592305) (lf 1035953270701211700) (lf 4362592305) (lf 4362592305)) (node (lf 131407277777063) (lf 134705745166440) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539285) (lf 828753601907441700) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9740205138888510980100) (lf 11543863324) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390292645) (lf 837769590141796380) (lf 97318390292645) (lf 97318390292645)) (node (lf 8043708269824413548682) (lf 9372062984415078187066) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023543) (lf 1044936277747367944) (lf 2023543) (lf 2023543))) (node (node (lf 14026940553) (lf 1144013270727770164) (lf 14026940553) (lf 14026940553)) (node (lf 169328347856916) (lf 1008905284121002036) (lf 169328347856916) (lf 169328347856916)) (node (lf 186922681647124) (lf 139653279219838) (lf 186922681647124) (lf 186922681647124)) (node (lf 3326211) (lf 7674737324360576057356) (lf 3326211) (lf 3326211))) (node (node (lf 837756402512576650) (lf 1035947767908483083) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911276699) (lf 819754093865517108) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202699612319) (lf 1103489670777962516) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309873) (lf 7305649325995941199894) (lf 3309873) (lf 3309873))) (node (node (lf 15369281699) (lf 102260219002904) (lf 15369281699) (lf 15369281699)) (node (lf 5033730115) (lf 8265006136212335362102) (lf 5033730115) (lf 5033730115)) (node (lf 1908841) (lf 1103509465611436106) (lf 1908841) (lf 1908841)) (node (lf 3457383) (lf 999900283486847014) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 8560145025396877279270) (lf 155653)) (node (lf 12148056197) (lf 105557948629016) (lf 12148056197) (lf 12148056197)) (node (lf 13356277955) (lf 112162400436278) (lf 13356277955) (lf 13356277955)) (node (lf 1621361843598311496) (lf 1103512766159634536) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 106507) (lf 102263909990428) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 981884780365135900) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 125357211058240) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800631) (lf 8560145008904202862600) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812111379) (lf 100064886849590) (lf 1812111379) (lf 1812111379)) (node (lf 101716973740181) (lf 837769597792239670) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728711) (lf 1035947767908483156) (lf 1728711) (lf 1728711)) (node (lf 3547567) (lf 6493929535256949604372) (lf 3547567) (lf 3547567))) (node (node (lf 1946378261) (lf 1144034161448697946) (lf 1946378261) (lf 1946378261)) (node (lf 855787295844155546) (lf 9150404814656219037748) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6510338129) (lf 1103472078725873686) (lf 6510338129) (lf 6510338129)) (node (lf 3522869) (lf 7305658333195195957270) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597575) (lf 3359103) (lf 8560145030894435418160) (lf 1597575)) (node (lf 12282290339) (lf 136353133035544) (lf 12282290339) (lf 12282290339)) (node (lf 125907840311429) (lf 1144014369366638646) (lf 125907840311429) (lf 125907840311429)) (node (lf 8523735143) (lf 7231790284410349322248) (lf 8523735143) (lf 8523735143))) (node (node (lf 774698310208405636) (lf 136347495137291) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228243495) (lf 1008911876090232860) (lf 4228243495) (lf 4228243495)) (node (lf 5302214727) (lf 8486484164185122619456) (lf 5302214727) (lf 5302214727)) (node (lf 25233924200) (lf 6272559594774731063308) (lf 25233924200) (lf 25233924200))) (node (node (lf 1220629) (lf 1035930175722176523) (lf 1220629) (lf 1220629)) (node (lf 65425170161687) (lf 1116994973712973882) (lf 65425170161687) (lf 65425170161687)) (node (lf 2031840) (lf 1117018066544164954) (lf 2031840) (lf 2031840)) (node (lf 3244303) (lf 7305649324896429572116) (lf 3244303) (lf 3244303))) (node (node (lf 12819095707) (lf 102258473926680) (lf 12819095707) (lf 12819095707)) (node (lf 69823216705583) (lf 9371810779537410097204) (lf 69823216705583) (lf 69823216705583)) (node (lf 15369789603) (lf 1103490771363348516) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 8560145016600784257046) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 11543863320) (lf 1071965575314260038) (lf 2483200005)) (node (lf 11879620745) (lf 1144037459110920216) (lf 11879620745) (lf 11879620745)) (node (lf 15503777987) (lf 1026926280639512634) (lf 15503777987) (lf 15503777987)) (node (lf 7449944113) (lf 8191029983444245594120) (lf 7449944113) (lf 7449944113))) (node (node (lf 1433745) (lf 15302230151) (lf 1433745) (lf 1433745)) (node (lf 11879702701) (lf 119852807913500) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 126450682986568) (lf 1712209) (lf 1712209)) (node (lf 1720444884563640414) (lf 7453160222693544607756) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12080816274) (lf 1116998268757737479) (lf 12080816274) (lf 12080816274)) (node (lf 9076653869361651925158) (lf 119860459044954) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999919527894007962) (lf 1103464381204840456) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326235) (lf 936849887495585812) (lf 3326235) (lf 3326235))) (node (node (lf 4362280977) (lf 13691617304) (lf 4362280977) (lf 4362280977)) (node (lf 140200551866543) (lf 1116991671688134708) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731273252903) (lf 1103490772168654896) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244363) (lf 7305676349792728727578) (lf 3244363) (lf 3244363)))) (node (node (node (lf 188423) (lf 123151744958471) (lf 7674737355146901635140) (lf 188423)) (node (lf 32438747488291) (lf 837768490630152220) (lf 32438747488291) (lf 32438747488291)) (node (lf 1663051) (lf 1116994970223018042) (lf 1663051) (lf 1663051)) (node (lf 2007219) (lf 828755799051681800) (lf 2007219) (lf 2007219))) (node (node (lf 5435957261) (lf 981883680853491723) (lf 5435957261) (lf 5435957261)) (node (lf 12550840499) (lf 136354743648284) (lf 12550840499) (lf 12550840499)) (node (lf 6107603027) (lf 119860458373204) (lf 6107603027) (lf 6107603027)) (node (lf 17249018081) (lf 7305703363693911605260) (lf 17249018081) (lf 17249018081))) (node (node (lf 1677893641) (lf 136353133035531) (lf 1677893641) (lf 1677893641)) (node (lf 34638576050203) (lf 125359359361120) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195727) (lf 134702523580428) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260711) (lf 8560199058696801173524) (lf 3260711) (lf 3260711))) (node (node (lf 11476983971) (lf 1035926877187244056) (lf 11476983971) (lf 11476983971)) (node (lf 141300197744817) (lf 9372062981116543303732) (lf 141300197744817) (lf 141300197744817)) (node (lf 127008828350631) (lf 1103490773510832196) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539291) (lf 8560145024297365651492) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 286731) (lf 3424627) (lf 8560181054193896308774) (lf 286731)) (node (lf 125906229502117) (lf 125357210992664) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624729795) (lf 1035927976699035702) (lf 13624729795) (lf 13624729795)) (node (lf 16712016101) (lf 6272523563778688778248) (lf 16712016101) (lf 16712016101))) (node (node (lf 1155211) (lf 5637373959) (lf 1155211) (lf 1155211)) (node (lf 792728653582860428) (lf 1144014369366392860) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510062301325) (lf 112163071623232) (lf 121510062301325) (lf 121510062301325)) (node (lf 2040055) (lf 8191237149027105013768) (lf 2040055) (lf 2040055))) (node (node (lf 3422740499) (lf 1008906381149601846) (lf 3422740499) (lf 3422740499)) (node (lf 103916265447589) (lf 100067101540406) (lf 103916265447589) (lf 103916265447589)) (node (lf 1826967) (lf 1035951066443415636) (lf 1826967) (lf 1826967)) (node (lf 3227913) (lf 7674521155976508391444) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 1117015861950873696) (lf 1302559) (lf 1302559)) (node (lf 12685107373) (lf 837768492375031860) (lf 12685107373) (lf 12685107373)) (node (lf 15101321425) (lf 1103489670912180246) (lf 15101321425) (lf 15101321425)) (node (lf 3522871) (lf 7231916392896497319958) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335443) (lf 3506559) (lf 891817192172601406) (lf 1335443)) (node (lf 8486322024707295297670) (lf 15301509144) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125357547602052) (lf 9371927874227233570870) (lf 125357547602052) (lf 125357547602052)) (node (lf 13503584176538181550126) (lf 8191020976244990836744) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 253969) (lf 100067101990966) (lf 253969) (lf 253969)) (node (lf 11879702695) (lf 1144019866924613660) (lf 11879702695) (lf 11879702695)) (node (lf 7449731143) (lf 8486511185782886891584) (lf 7449731143) (lf 7449731143)) (node (lf 17249018041) (lf 7231790286609372577804) (lf 17249018041) (lf 17249018041))) (node (node (lf 46732801122323) (lf 105557948629003) (lf 46732801122323) (lf 46732801122323)) (node (lf 11437512780695877238806) (lf 105564659679296) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558297154224275482) (lf 9372063002007264231514) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195157) (lf 7305658332095684329492) (lf 3195157) (lf 3195157))) (node (node (lf 14966841503) (lf 5637373976) (lf 14966841503) (lf 14966841503)) (node (lf 106115691405495) (lf 1035926877187407924) (lf 106115691405495) (lf 106115691405495)) (node (lf 1859779) (lf 1103512761596231716) (lf 1859779) (lf 1859779)) (node (lf 3293509) (lf 8560172038198548529174) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000343173) (lf 100064618266648) (lf 1071984267011932264) (lf 10000343173)) (node (lf 15637717129) (lf 1117019159478976536) (lf 15637717129) (lf 15637717129)) (node (lf 57729259987013) (lf 102260219117626) (lf 57729259987013) (lf 57729259987013)) (node (lf 663601) (lf 828747002958528520) (lf 663601) (lf 663601))) (node (node (lf 1695883) (lf 136350985707640) (lf 1695883) (lf 1695883)) (node (lf 106114751766673) (lf 136347495596060) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750363153) (lf 125358956036168) (lf 53331750363153) (lf 53331750363153)) (node (lf 141304358887615) (lf 6051225687487578062860) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 30238247673875) (lf 123154362794056) (lf 30238247673875) (lf 30238247673875)) (node (lf 9076653868811560468630) (lf 136353133461624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160135155916) (lf 134702523547656) (lf 123160135155916) (lf 123160135155916)) (node (lf 3490077) (lf 7305766418486741418004) (lf 3490077) (lf 3490077))) (node (node (lf 10625756967207314849808) (lf 15302230040) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 7084410014100092207262) (lf 8486484157588052852788) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 108203214782563847118798918) (lf 1103512762401538096) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211601) (lf 1044936278955327514) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1237127) (lf 126452897726488) (lf 8560199086184591867974) (lf 1237127)) (node (lf 11745468587) (lf 98961684070428) (lf 11745468587) (lf 11745468587)) (node (lf 120410416455883) (lf 9150566947541339553850) (lf 120410416455883) (lf 120410416455883)) (node (lf 1859795) (lf 8560081958509419560968) (lf 1859795) (lf 1859795))) (node (node (lf 401425) (lf 1008905281906409524) (lf 401425) (lf 401425)) (node (lf 12282388643) (lf 819754099771097140) (lf 12282388643) (lf 12282388643)) (node (lf 1794259) (lf 139651667968084) (lf 1794259) (lf 1794259)) (node (lf 3162371) (lf 909828289194442764) (lf 3162371) (lf 3162371))) (node (node (lf 50031738707987) (lf 15301509131) (lf 50031738707987) (lf 50031738707987)) (node (lf 1414162721943142426) (lf 139653278957694) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101321375) (lf 1103509461450686476) (lf 15101321375) (lf 15101321375)) (node (lf 3195179) (lf 8560289130689348747284) (lf 3195179) (lf 3195179))) (node (node (lf 15235113123) (lf 864791188308672536) (lf 15235113123) (lf 15235113123)) (node (lf 9445602264933595545776) (lf 8043618185729653817398) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 135805189808295) (lf 1103512763743715396) (lf 135805189808295) (lf 135805189808295)) (node (lf 3318163) (lf 828759099599880230) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548899) (lf 3424633) (lf 7231979454286396899370) (lf 548899)) (node (lf 56628540137507) (lf 13690798104) (lf 56628540137507) (lf 56628540137507)) (node (lf 15235375299) (lf 125358017265718) (lf 15235375299) (lf 15235375299)) (node (lf 16040681643) (lf 8559919828922833928200) (lf 16040681643) (lf 16040681643))) (node (node (lf 1155085) (lf 119852807454731) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 981886979388424220) (lf 1433647) (lf 1433647)) (node (lf 990906280989769868) (lf 981890277923520576) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17114783927) (lf 8560181037701221892104) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013707411) (lf 1144014369366392843) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 1116992774689718326) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967005383) (lf 136354743648340) (lf 14967005383) (lf 14967005383)) (node (lf 3178765) (lf 828747003763834900) (lf 3178765) (lf 3178765))) (node (node (lf 778271) (lf 136354743804024) (lf 778271) (lf 778271)) (node (lf 864795044787683500) (lf 9371783757939645825076) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 17248821457) (lf 1103509462121775126) (lf 17248821457) (lf 17248821457)) (node (lf 3506491) (lf 882806692101259286) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 123154362793995) (lf 909834889216999492) (lf 1089541)) (node (lf 15637733541) (lf 1008926169741606936) (lf 15637733541) (lf 15637733541)) (node (lf 56629748359235) (lf 1144039661892517942) (lf 56629748359235) (lf 56629748359235)) (node (lf 17114718415) (lf 6051207670890045292552) (lf 17114718415) (lf 17114718415))) (node (node (lf 385031) (lf 11543830600) (lf 385031) (lf 385031)) (node (lf 12819226795) (lf 15301410844) (lf 12819226795) (lf 12819226795)) (node (lf 14966989007) (lf 1144039662563606592) (lf 14966989007) (lf 14966989007)) (node (lf 2105565) (lf 8191020978444014092300) (lf 2105565) (lf 2105565))) (node (node (lf 46732801155093) (lf 105558753935371) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091751) (lf 1116998272247857216) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610379350171) (lf 9150621011627589025888) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277079) (lf 828759098391920660) (lf 3277079) (lf 3277079))) (node (node (lf 4362330137) (lf 126450682527768) (lf 4362330137) (lf 4362330137)) (node (lf 106115691372719) (lf 981896881033134132) (lf 106115691372719) (lf 106115691372719)) (node (lf 128108474179749) (lf 1103490771497566246) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260743) (lf 8560181045397803286550) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074117765) (lf 13691314200) (lf 8781532989073698357310) (lf 11074117765)) (node (lf 15637880969) (lf 13691617308) (lf 15637880969) (lf 15637880969)) (node (lf 57729259986953) (lf 1116994970222919738) (lf 57729259986953) (lf 57729259986953)) (node (lf 974899) (lf 828752500516749320) (lf 974899) (lf 974899))) (node (node (lf 1433759) (lf 864790093561856052) (lf 1433759) (lf 1433759)) (node (lf 3691421747) (lf 1035947767908483100) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556881) (lf 125359358738504) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203773386943) (lf 7010456379322219577356) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10256632915856673923078) (lf 15301959752) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 136902151184567) (lf 15302230100) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690034719) (lf 1103492968507588616) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244321) (lf 7674728321559367811092) (lf 3244321) (lf 3244321))) (node (node (lf 2886000675) (lf 837768490630152216) (lf 2886000675) (lf 2886000675)) (node (lf 9371810785588483047582) (lf 8486511179185817124916) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 128108608643239) (lf 134703731900490) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424597) (lf 7453376403172240179226) (lf 3424597) (lf 3424597)))) (node (node (node (lf 40133852209157) (lf 136348770959384) (lf 40133852209157) (lf 40133852209157)) (node (lf 12550791339) (lf 1035926877187244060) (lf 12550791339) (lf 12550791339)) (node (lf 14698520779) (lf 1117018064396681274) (lf 14698520779) (lf 14698520779)) (node (lf 2040053) (lf 909828288926007304) (lf 2040053) (lf 2040053))) (node (node (lf 11879456909) (lf 1116991671687872523) (lf 11879456909) (lf 11879456909)) (node (lf 6863008549520194945170) (lf 112162267037748) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698569875) (lf 1117015866581385312) (lf 14698569875) (lf 14698569875)) (node (lf 3260675) (lf 8560145011103226118156) (lf 3260675) (lf 3260675))) (node (node (lf 102815008776339) (lf 1008926169741606923) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916399648923) (lf 6863008549512073887796) (lf 103916399648923) (lf 103916399648923)) (node (lf 17114587355) (lf 1103473178103300116) (lf 17114587355) (lf 17114587355)) (node (lf 3211569) (lf 7305604289999667413014) (lf 3211569) (lf 3211569))) (node (node (lf 160531180961796) (lf 125356539822104) (lf 160531180961796) (lf 160531180961796)) (node (lf 1153027620096901296) (lf 918839889314185270) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 9076843046387410583718) (lf 1103509465343000646) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440993) (lf 891813892429758502) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 8560181056392919564330) (lf 1204357)) (node (lf 10847144912192639614982) (lf 15301410840) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1459205866317692932) (lf 1008906378532257846) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15973564586) (lf 6124985639985762959368) (lf 15973564586) (lf 15973564586))) (node (node (lf 95117487743109) (lf 15301959708) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449485359) (lf 1144016568389681180) (lf 7449485359) (lf 7449485359)) (node (lf 5436465227) (lf 1116998268757901376) (lf 5436465227) (lf 5436465227)) (node (lf 2039929) (lf 5534689831825006821388) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 102263910203450) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 102266124795962) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16577716375) (lf 1026943874973302874) (lf 16577716375) (lf 16577716375)) (node (lf 3293453) (lf 7674539170375017906196) (lf 3293453) (lf 3293453))) (node (node (lf 4228112407) (lf 1144040757645852683) (lf 4228112407) (lf 4228112407)) (node (lf 69823350956091) (lf 8265006135112823734324) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913024035) (lf 1103473179177041956) (lf 6913024035) (lf 6913024035)) (node (lf 3375425) (lf 1044936278686892054) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 1879244807) (lf 909835988728627270) (lf 4630585349)) (node (lf 12416508041) (lf 1144034160575987736) (lf 12416508041) (lf 12416508041)) (node (lf 12027736542807803314182) (lf 864793387868880954) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1144045712428351662) (lf 7231799291609604079624) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 81605370723245044590002182) (lf 11543412747) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 13690896412) (lf 16040583343) (lf 16040583343)) (node (lf 16040714443) (lf 136353133035592) (lf 16040714443) (lf 16040714443)) (node (lf 1810621) (lf 6493929530858903093260) (lf 1810621) (lf 1810621))) (node (node (lf 46732801122309) (lf 1008911876090232843) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015642742935) (lf 126455380754504) (lf 105015642742935) (lf 105015642742935)) (node (lf 999920078253867210) (lf 1144050660095803512) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195163) (lf 855785094202769428) (lf 3195163) (lf 3195163))) (node (node (lf 6509797401) (lf 100067101294616) (lf 6509797401) (lf 6509797401)) (node (lf 140200686117023) (lf 981883680853753908) (lf 140200686117023) (lf 140200686117023)) (node (lf 1099005867796758692) (lf 1103512761730449446) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3457353) (lf 8560289131788860375062) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221798021) (lf 9328820248) (lf 8560226103384309628990) (lf 13221798021)) (node (lf 1044936279761125512) (lf 126455380754460) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729796874249) (lf 1117004870257147962) (lf 57729796874249) (lf 57729796874249)) (node (lf 1666396739890462770) (lf 7231871349203642138632) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187857) (lf 112162266054667) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 1035951066443415580) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229322190992) (lf 126459138850888) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1153061708313116862) (lf 828752500785184780) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 819742003734659206) (lf 13690896395) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16711622837) (lf 125358956707930) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424664121374) (lf 1103512759717183496) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309861) (lf 8191246162823429537812) (lf 3309861) (lf 3309861))) (node (node (lf 11208532131) (lf 98961684070424) (lf 11208532131) (lf 11208532131)) (node (lf 175926223028272) (lf 1117018063994028084) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805324288199) (lf 134706147819630) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359067) (lf 7305658340891777351716) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740205143287027277830) (lf 98965106622492) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 97318390292621) (lf 864791188308672540) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 112163071524928) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523817079) (lf 1071957875511640072) (lf 8523817079) (lf 8523817079))) (node (node (lf 14027202705) (lf 837769590141796363) (lf 14027202705) (lf 14027202705)) (node (lf 1387137825643986964) (lf 125356406571060) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531270608053633044) (lf 1117019165116268646) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3350935) (lf 8560181039900245147660) (lf 3350935) (lf 3350935))) (node (node (lf 981871590588432522) (lf 1117012562409111563) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105015911211163) (lf 8043600170231632674868) (lf 105015911211163) (lf 105015911211163)) (node (lf 17114587343) (lf 1103490770289606676) (lf 17114587343) (lf 17114587343)) (node (lf 3375413) (lf 7674584207470803320854) (lf 3375413) (lf 3375413))) (node (node (lf 125905692565667) (lf 1008908577555300376) (lf 125905692565667) (lf 125905692565667)) (node (lf 6644342851) (lf 1026926280371077174) (lf 6644342851) (lf 6644342851)) (node (lf 8121032807) (lf 1103512764146368586) (lf 8121032807) (lf 8121032807)) (node (lf 3309929) (lf 1044936279760633894) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 7305793449980110340134) (lf 286725)) (node (lf 15369412773) (lf 105558753935384) (lf 15369412773) (lf 15369412773)) (node (lf 13624713411) (lf 100061195862070) (lf 13624713411) (lf 13624713411)) (node (lf 136904835916005) (lf 5460866824533992112136) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 221195) (lf 105557411463179) (lf 221195) (lf 221195)) (node (lf 103915728511117) (lf 1008906378532012060) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793849485) (lf 1035933474257174592) (lf 121509793849485) (lf 121509793849485)) (node (lf 7986798647) (lf 8781505937789120135176) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422724115) (lf 100064618512438) (lf 3422724115) (lf 3422724115)) (node (lf 103915996995749) (lf 864791195556511798) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728663) (lf 1117012562409111636) (lf 1728663) (lf 1728663)) (node (lf 3383707) (lf 828744804740546580) (lf 3383707) (lf 3383707))) (node (node (lf 1946378253) (lf 125359359058016) (lf 1946378253) (lf 1946378253)) (node (lf 846779546229620890) (lf 9371765743541136310324) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 193520556818512) (lf 1103473178237517846) (lf 193520556818512) (lf 193520556818512)) (node (lf 3359031) (lf 7674593214670058078230) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204363) (lf 3383707) (lf 7305793455477668479024) (lf 1204363)) (node (lf 12282355879) (lf 139651667968024) (lf 12282355879) (lf 12282355879)) (node (lf 125358017388738) (lf 8265123229802647207990) (lf 125358017388738) (lf 125358017388738)) (node (lf 7449927759) (lf 7305577260705321746440) (lf 7449927759) (lf 7449927759))) (node (node (lf 918813498284261508) (lf 98967589650443) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449468967) (lf 125357210992668) (lf 7449468967) (lf 7449468967)) (node (lf 6375989323) (lf 9150566950839874437184) (lf 6375989323) (lf 6375989323)) (node (lf 16712130793) (lf 6493920523659648335884) (lf 16712130793) (lf 16712130793))) (node (node (lf 29138736029715) (lf 1116994970222805003) (lf 29138736029715) (lf 29138736029715)) (node (lf 65424633159703) (lf 1144016571477246010) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 1144039664308437082) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 7674584206371291693076) (lf 3260687) (lf 3260687))) (node (node (lf 14966579355) (lf 105557411463192) (lf 14966579355) (lf 14966579355)) (node (lf 69823216672815) (lf 112162266218548) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892579) (lf 1103496268921569316) (lf 1892579) (lf 1892579)) (node (lf 3178821) (lf 7305793441184017317910) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630683653) (lf 98959536357383) (lf 999913478834339920) (lf 4630683653)) (node (lf 15637815461) (lf 126459138850840) (lf 15637815461) (lf 15637815461)) (node (lf 15503843527) (lf 8486367067296275890234) (lf 15503843527) (lf 15503843527)) (node (lf 7449747505) (lf 8559964864919107715080) (lf 7449747505) (lf 7449747505))) (node (node (lf 1695889) (lf 15302230027) (lf 1695889) (lf 1695889)) (node (lf 12953460911) (lf 123151745450012) (lf 12953460911) (lf 12953460911)) (node (lf 53331750412361) (lf 136347495596104) (lf 53331750412361) (lf 53331750412361)) (node (lf 1720444884563640382) (lf 7674521151578461880332) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 98966046916740) (lf 1116998268757737483) (lf 98966046916740) (lf 98966046916740)) (node (lf 9076653869361651925142) (lf 123158993928288) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305051) (lf 1103472077786349576) (lf 15101305051) (lf 15101305051)) (node (lf 3375389) (lf 999900282278887444) (lf 3375389) (lf 3375389))) (node (node (lf 6510092313) (lf 11543412760) (lf 6510092313) (lf 6510092313)) (node (lf 140200551866527) (lf 1144013269855010868) (lf 140200551866527) (lf 140200551866527)) (node (lf 56631493189671) (lf 1103496269726875696) (lf 56631493189671) (lf 56631493189671)) (node (lf 3260747) (lf 7305703371390492999706) (lf 3260747) (lf 3260747)))) (node (node (node (lf 319495) (lf 123154362794008) (lf 8191246189211708604484) (lf 319495)) (node (lf 10994520702000933650442) (lf 864790088797028380) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1486230763019452426) (lf 1144016568389894202) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2023651) (lf 7305676339897124077576) (lf 2023651) (lf 2023651))) (node (node (lf 139273) (lf 981883684142137396) (lf 139273) (lf 139273)) (node (lf 12148170915) (lf 139653278580764) (lf 12148170915) (lf 12148170915)) (node (lf 5704933443) (lf 123158993305684) (lf 5704933443) (lf 5704933443)) (node (lf 17249018049) (lf 855785093665898508) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269787) (lf 119856096297044) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629418) (lf 1117015864433901664) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 140202833862875) (lf 1103490769752735756) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309863) (lf 8191291198819703324692) (lf 3309863) (lf 3309863))) (node (node (lf 12013854883) (lf 1116991671687872536) (lf 12013854883) (lf 12013854883)) (node (lf 106115557171377) (lf 7084387493895012302902) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805726941383) (lf 1103496271069052996) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162463) (lf 7674737337554715590692) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 548875) (lf 3252619) (lf 8560226090190170095654) (lf 548875)) (node (lf 125905692565637) (lf 1035933474257109016) (lf 125905692565637) (lf 125905692565637)) (node (lf 14161600707) (lf 1116992771199664182) (lf 14161600707) (lf 14161600707)) (node (lf 136355080093924) (lf 6493884492663606050824) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1269899) (lf 9060384796) (lf 1269899) (lf 1269899)) (node (lf 846773498580123788) (lf 864793387331960860) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 121509793800333) (lf 1008918479602712640) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712130743) (lf 8560172030501967134728) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570224147) (lf 1008906378532012043) (lf 5570224147) (lf 5570224147)) (node (lf 103916265447573) (lf 981884785868357686) (lf 103916265447573) (lf 103916265447573)) (node (lf 2023623) (lf 1117015860944044116) (lf 2023623) (lf 2023623)) (node (lf 3260681) (lf 8191029990041315360788) (lf 3260681) (lf 3260681))) (node (node (lf 253979) (lf 1144037459983581280) (lf 253979) (lf 253979)) (node (lf 12953559221) (lf 8043618184630142189620) (lf 12953559221) (lf 12953559221)) (node (lf 17248821471) (lf 1103490770423824406) (lf 17248821471) (lf 17248821471)) (node (lf 3359035) (lf 7305703369191469744150) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3539327) (lf 1044939579503476798) (lf 1597587)) (node (lf 11879637157) (lf 126450682986520) (lf 11879637157) (lf 11879637157)) (node (lf 1026932878448541828) (lf 1026943872557383734) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 17114718439) (lf 8559955857719852957704) (lf 17114718439) (lf 17114718439))) (node (node (lf 385041) (lf 102266124582923) (lf 385041) (lf 385041)) (node (lf 12819243183) (lf 5637734428) (lf 12819243183) (lf 12819243183)) (node (lf 7449862223) (lf 9150593972437638709312) (lf 7449862223) (lf 7449862223)) (node (lf 16712016057) (lf 7305577262904345001996) (lf 16712016057) (lf 16712016057))) (node (node (lf 29139004497941) (lf 105562444988480) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015777091763) (lf 981890283426496576) (lf 105015777091763) (lf 105015777091763)) (node (lf 1558297154224209946) (lf 1035953273654001760) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162391) (lf 7674593213570546450452) (lf 3162391) (lf 3162391))) (node (node (lf 999903581552459926) (lf 119852807454744) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115691405487) (lf 1116991671688036404) (lf 106115691405487) (lf 106115691405487)) (node (lf 1859747) (lf 1103478676869480486) (lf 1859747) (lf 1859747)) (node (lf 3162439) (lf 7453376400973216923670) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074084997) (lf 105557411430407) (lf 7305793463174249873470) (lf 11074084997)) (node (lf 12416589961) (lf 1144050653250650136) (lf 12416589961) (lf 12416589961)) (node (lf 40136939708425) (lf 1008908577555415098) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047094321) (lf 7305604282303086018568) (lf 7047094321) (lf 7047094321))) (node (node (lf 1302663) (lf 819754091852234763) (lf 1302663) (lf 1302663)) (node (lf 12953460881) (lf 139646433132572) (lf 12953460881) (lf 12953460881)) (node (lf 5436416017) (lf 1035947767908483144) (lf 5436416017) (lf 5436416017)) (node (lf 141304358756543) (lf 6125012663782550487052) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 30238650343447) (lf 15301410823) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115288719541) (lf 139651668344958) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826911) (lf 1103486371437723656) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 7674701299961603538964) (lf 3522845) (lf 3522845))) (node (node (lf 1335331) (lf 136350985551896) (lf 1335331) (lf 1335331)) (node (lf 9371810785588751548590) (lf 9150566944242804670516) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 108203214782563847118798886) (lf 134702926594110) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244369) (lf 8560145018799807512602) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1368199) (lf 126450682494987) (lf 8560226107782356140102) (lf 1368199)) (node (lf 102815948431523) (lf 981883680853491740) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893214411) (lf 9371927876426256826426) (lf 13893214411) (lf 13893214411)) (node (lf 1859763) (lf 855785093397463048) (lf 1859763) (lf 1859763))) (node (node (lf 663569) (lf 125356405587979) (lf 663569) (lf 663569)) (node (lf 12282388627) (lf 837768498280611892) (lf 12282388627) (lf 12282388627)) (node (lf 1728707) (lf 1035947774753685594) (lf 1728707) (lf 1728707)) (node (lf 3187075) (lf 1044936278015803404) (lf 3187075) (lf 3187075))) (node (node (lf 85231410240267290920763402) (lf 126450682986507) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11584834533905444192282) (lf 1117019162968784998) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 140202833862863) (lf 1103512759985618956) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244331) (lf 8781695095570539806740) (lf 3244331) (lf 3244331))) (node (node (lf 8338730055520019054755) (lf 112162400288792) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1153027620231151800) (lf 1026922981836144694) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9076870068535266394310) (lf 1103492972668338246) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342687) (lf 7305703377987562766374) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 8560145027595900534826) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 5637734424) (lf 56628540203047) (lf 56628540203047)) (node (lf 8338874188302428700867) (lf 1117004869988712502) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15235375275) (lf 5534689829625983565832) (lf 15235375275) (lf 15235375275))) (node (node (lf 9887580933094851559428) (lf 123154362794012) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3288719403) (lf 1008908577555300380) (lf 3288719403) (lf 3288719403)) (node (lf 990904631520952460) (lf 1008911876090396736) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023655) (lf 8560199052099731406856) (lf 2023655) (lf 2023655))) (node (node (lf 14161191059) (lf 864793387331960843) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 1144014372453990454) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14161600663) (lf 139653278580820) (lf 14161600663) (lf 14161600663)) (node (lf 3195149) (lf 7010456383720266088468) (lf 3195149) (lf 3195149))) (node (node (lf 2080595991) (lf 139653278580747) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 864790089333997620) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 134702523695130) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522875) (lf 891813891356016662) (lf 3522875) (lf 3522875)))) (node (node (node (lf 872488965) (lf 126452897726475) (lf 936856486981271620) (lf 872488965)) (node (lf 12416589991) (lf 125358956036120) (lf 12416589991) (lf 12416589991)) (node (lf 56630151028807) (lf 9150620988537844842550) (lf 56630151028807) (lf 56630151028807)) (node (lf 17114718383) (lf 6124994647185017716744) (lf 17114718383) (lf 17114718383))) (node (node (lf 385055) (lf 13691617415) (lf 385055) (lf 385055)) (node (lf 16040452267) (lf 126450682888220) (lf 16040452267) (lf 16040452267)) (node (lf 16040730831) (lf 9150620994035402981440) (lf 16040730831) (lf 16040730831)) (node (lf 2105533) (lf 8559955859918876213260) (lf 2105533) (lf 2105533))) (node (node (lf 29139004465157) (lf 105562445086784) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015777091735) (lf 1144019870012129344) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245066907) (lf 9372063005305799114848) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293463) (lf 7305703368091958116372) (lf 3293463) (lf 3293463))) (node (node (lf 6510092319) (lf 136347495137304) (lf 6510092319) (lf 6510092319)) (node (lf 106115691372703) (lf 1008918478797406260) (lf 106115691372703) (lf 106115691372703)) (node (lf 1099005867797004484) (lf 1103496269055787046) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3293511) (lf 7674755344256643710998) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221601413) (lf 13690404875) (lf 7453376422963449479230) (lf 13221601413)) (node (lf 828759099600830600) (lf 11543412764) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729796874309) (lf 1144016568389795898) (lf 57729796874309) (lf 57729796874309)) (node (lf 811091) (lf 7305649318299359805448) (lf 811091) (lf 811091))) (node (node (lf 1695903) (lf 864790088797028363) (lf 1695903) (lf 1695903)) (node (lf 3959857203) (lf 1117012562409111580) (lf 3959857203) (lf 3959857203)) (node (lf 123159329751244) (lf 1035951066443415624) (lf 123159329751244) (lf 123159329751244)) (node (lf 1153061708850118878) (lf 7231817308207136849932) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 10256632915856606773254) (lf 136348502523976) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711622839) (lf 126455380754516) (lf 16711622839) (lf 16711622839)) (node (lf 69825364451407) (lf 1103496267042521096) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277089) (lf 8191237155624174780436) (lf 3277089) (lf 3277089))) (node (node (lf 3422871587) (lf 864790088797028376) (lf 3422871587) (lf 3422871587)) (node (lf 9371806279240076607646) (lf 9150593965840568942644) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 135805726957799) (lf 134704134553680) (lf 135805726957799) (lf 135805726957799)) (node (lf 3473749) (lf 7674737332057157451802) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9739988966106397196292) (lf 139647037456408) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12550758563) (lf 1116991671687872540) (lf 12550758563) (lf 12550758563)) (node (lf 14698537163) (lf 1144039662160953402) (lf 14698537163) (lf 14698537163)) (node (lf 2007269) (lf 936849886690279432) (lf 2007269) (lf 2007269))) (node (node (lf 14026940557) (lf 1116991672963498036) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 98967589912628) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 1144037464345657440) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293443) (lf 7674728317161321299980) (lf 3293443) (lf 3293443))) (node (node (lf 120407194820755) (lf 1008926172627337306) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916399583387) (lf 7084369478396991160372) (lf 103916399583387) (lf 103916399583387)) (node (lf 14967070879) (lf 1103478675661520916) (lf 14967070879) (lf 14967070879)) (node (lf 3244337) (lf 7674539171474529533974) (lf 3244337) (lf 3244337))) (node (node (lf 11611185315) (lf 1144014369366392856) (lf 11611185315) (lf 11611185315)) (node (lf 1597507) (lf 864791189650931766) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266164902) (lf 1103512763877933126) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490145) (lf 909828290939273254) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 891813893100847152) (lf 1335429)) (node (lf 10847144912193109417990) (lf 136347495497752) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 11953868501719538221060) (lf 125356540067894) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15168258218) (lf 6493920521460625080328) (lf 15168258218) (lf 15168258218))) (node (node (lf 112709673787525) (lf 126450682527755) (lf 112709673787525) (lf 112709673787525)) (node (lf 3154468903) (lf 105557948629020) (lf 3154468903) (lf 3154468903)) (node (lf 5436465223) (lf 1144019866924777536) (lf 5436465223) (lf 5436465223)) (node (lf 206716307161192) (lf 5682263784414951669772) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12013756563) (lf 981886979388424203) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 981886984891613242) (lf 1499191) (lf 1499191)) (node (lf 16577519767) (lf 8486511200076538052698) (lf 16577519767) (lf 16577519767)) (node (lf 3326221) (lf 8191048004439824875540) (lf 3326221) (lf 3326221))) (node (node (lf 6375596055) (lf 11542954008) (lf 6375596055) (lf 6375596055)) (node (lf 69823350956087) (lf 1026926280236859444) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504023779) (lf 1103478676735262756) (lf 15504023779) (lf 15504023779)) (node (lf 3408193) (lf 7305766419586253045782) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 9059926040) (lf 936857586492899398) (lf 1409392645)) (node (lf 15637880999) (lf 125359358738456) (lf 15637880999) (lf 15637880999)) (node (lf 12027736546106405347334) (lf 864793388674187322) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 909417) (lf 7305586267904576503816) (lf 909417) (lf 909417))) (node (node (lf 1187979) (lf 11543863380) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 123158993305628) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 139651667968072) (lf 14966972615) (lf 14966972615)) (node (lf 140753864720572) (lf 828744804203675660) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 83418980840614172431630340) (lf 125357210992651) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802505322663) (lf 136350985551944) (lf 135802505322663) (lf 135802505322663)) (node (lf 999920078253867162) (lf 9372063008604333998182) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244315) (lf 882806691967041556) (lf 3244315) (lf 3244315))) (node (node (lf 4362313745) (lf 102266124582936) (lf 4362313745) (lf 4362313745)) (node (lf 105015911309487) (lf 1008905279020630068) (lf 105015911309487) (lf 105015911309487)) (node (lf 1892455) (lf 1103503965905731626) (lf 1892455) (lf 1892455)) (node (lf 3490121) (lf 7305649328194964455450) (lf 3490121) (lf 3490121)))) (node (node (node (lf 7231862348606289805445) (lf 119855827861528) (lf 8781587032269226901566) (lf 7231862348606289805445)) (node (lf 1044936280432230536) (lf 136350985551900) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12101532530700077023300) (lf 981886979388637242) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 2023669) (lf 7305658325498614562824) (lf 2023669) (lf 2023669))) (node (node (lf 1140957193) (lf 98965106884660) (lf 1140957193) (lf 1140957193)) (node (lf 3959840803) (lf 1117015860944044060) (lf 3959840803) (lf 3959840803)) (node (lf 123159329751184) (lf 136354743648328) (lf 123159329751184) (lf 123159329751184)) (node (lf 17249067257) (lf 828753600296828940) (lf 17249067257) (lf 17249067257))) (node (node (lf 1677910037) (lf 119860458373131) (lf 1677910037) (lf 1677910037)) (node (lf 16711688377) (lf 1035947772606201946) (lf 16711688377) (lf 16711688377)) (node (lf 12913288357932668928030) (lf 1103463281961631756) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3162407) (lf 8560181044298291658772) (lf 3162407) (lf 3162407))) (node (node (lf 11476967587) (lf 981883680853491736) (lf 11476967587) (lf 11476967587)) (node (lf 106115691421881) (lf 1144039661758300212) (lf 106115691421881) (lf 106115691421881)) (node (lf 128108608413863) (lf 1103489673596534846) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391835) (lf 855785095276511268) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9731907717) (lf 98959536390155) (lf 9731907717) (lf 9731907717)) (node (lf 103915460059301) (lf 100060390408220) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510062301387) (lf 105558754000960) (lf 121510062301387) (lf 121510062301387)) (node (lf 8121147495) (lf 7231979435594699227144) (lf 8121147495) (lf 8121147495))) (node (node (lf 936845489248239752) (lf 864791193073483830) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 169328347742228) (lf 1035926881885274164) (lf 169328347742228) (lf 169328347742228)) (node (lf 1531270608053633044) (lf 1144050658485190776) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3449251) (lf 8560226075896518934540) (lf 3449251) (lf 3449251))) (node (node (lf 981886983952621706) (lf 1117012563684425818) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 102816351084699) (lf 8264961099116549947444) (lf 102816351084699) (lf 102816351084699)) (node (lf 17114587295) (lf 1103496267847827476) (lf 17114587295) (lf 17114587295)) (node (lf 3391797) (lf 8191093041535610290198) (lf 3391797) (lf 3391797))) (node (node (lf 12148121765) (lf 125356808290328) (lf 12148121765) (lf 12148121765)) (node (lf 5033746499) (lf 8486367065097252634678) (lf 5033746499) (lf 5033746499)) (node (lf 7047274569) (lf 1103509466014089296) (lf 7047274569) (lf 7047274569)) (node (lf 3260783) (lf 1071957877524906022) (lf 3260783) (lf 3260783)))))) (node (node (node (node (node (lf 548869) (lf 3359091) (lf 7453376409769309945894) (lf 548869)) (node (lf 15369281669) (lf 981890277923356696) (lf 15369281669) (lf 15369281669)) (node (lf 14161584323) (lf 981884780365283382) (lf 14161584323) (lf 14161584323)) (node (lf 15638257893) (lf 5534653800828964536328) (lf 15638257893) (lf 15638257893))) (node (node (lf 352267) (lf 9060286492) (lf 352267) (lf 352267)) (node (lf 103915460010125) (lf 125356539822108) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301381) (lf 1116998268757803072) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114800375) (lf 7305793433487435923464) (lf 17114800375) (lf 17114800375))) (node (node (lf 5570207763) (lf 100061195714571) (lf 5570207763) (lf 5570207763)) (node (lf 103915996995733) (lf 100067101442102) (lf 103915996995733) (lf 103915996995733)) (node (lf 1827015) (lf 1144034160575987796) (lf 1827015) (lf 1827015)) (node (lf 3178761) (lf 7231799298206673846292) (lf 3178761) (lf 3178761))) (node (node (lf 1946329101) (lf 1035951068658057312) (lf 1946329101) (lf 1946329101)) (node (lf 12953559227) (lf 7084387492795500675124) (lf 12953559227) (lf 12953559227)) (node (lf 15101321437) (lf 1103478675795738646) (lf 15101321437) (lf 15101321437)) (node (lf 3408183) (lf 8191102048734865047574) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335435) (lf 3408255) (lf 7674737344151785357360) (lf 1335435)) (node (lf 15503581351) (lf 119852807913496) (lf 15503581351) (lf 15503581351)) (node (lf 112163408068740) (lf 1026940574022451254) (lf 112163408068740) (lf 112163408068740)) (node (lf 7449927727) (lf 7453151213295266594824) (lf 7449927727) (lf 7449927727))) (node (node (lf 918828891648401546) (lf 98967590363188) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449600047) (lf 1035933474257109020) (lf 7449600047) (lf 7449600047)) (node (lf 7449731147) (lf 9371927879724791709760) (lf 7449731147) (lf 7449731147)) (node (lf 16712130745) (lf 828743704692031500) (lf 16712130745) (lf 16712130745))) (node (node (lf 29139004465171) (lf 1144016568389681163) (lf 29139004465171) (lf 29139004465171)) (node (lf 11437512784544503578662) (lf 105564659580992) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909840411) (lf 9150621008329054142554) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 8191093040436098662420) (lf 3293455) (lf 3293455))) (node (node (lf 12819095703) (lf 4832067608) (lf 12819095703) (lf 12819095703)) (node (lf 69823216672799) (lf 981883680853655604) (lf 69823216672799) (lf 69823216672799)) (node (lf 15504007363) (lf 1103503965503078436) (lf 15504007363) (lf 15504007363)) (node (lf 3195205) (lf 7674728322658879438870) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630814725) (lf 98965106622488) (lf 1044949475108126800) (lf 4630814725)) (node (lf 12416491657) (lf 136354743648280) (lf 12416491657) (lf 12416491657)) (node (lf 1035941177349128326) (lf 9150449853951027707962) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 860241) (lf 8781325793804024987656) (lf 860241) (lf 860241))) (node (node (lf 1302667) (lf 126455380754443) (lf 1302667) (lf 1302667)) (node (lf 12953460909) (lf 15301509148) (lf 12953460909) (lf 12953460909)) (node (lf 5436465225) (lf 139646433132616) (lf 5436465225) (lf 5436465225)) (node (lf 1720444884563509310) (lf 8191029985643268849676) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12080816260) (lf 1144019866924613643) (lf 12080816260) (lf 12080816260)) (node (lf 9076626847213796245654) (lf 15302492332) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853197) (lf 1103473177297993736) (lf 14832853197) (lf 14832853197)) (node (lf 3391773) (lf 1044936278552674324) (lf 3391773) (lf 3391773))) (node (node (lf 10625612833327407104016) (lf 119858310889496) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 140200551833775) (lf 8265123228703135580212) (lf 140200551833775) (lf 140200551833775)) (node (lf 61029808136231) (lf 1103503966308384816) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342667) (lf 882806692369694746) (lf 3342667) (lf 3342667)))) (node (node (node (lf 581639) (lf 123151744958475) (lf 8560181070686570725444) (lf 581639)) (node (lf 1342097980609806346) (lf 98960878764060) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1486237360290619402) (lf 8265123232001670463546) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 2023635) (lf 828759097586614280) (lf 2023635) (lf 2023635))) (node (node (lf 3288473609) (lf 1008905279020367879) (lf 3288473609) (lf 3288473609)) (node (lf 12148170899) (lf 1117019159478976540) (lf 12148170899) (lf 12148170899)) (node (lf 5704933395) (lf 15302492244) (lf 5704933395) (lf 5704933395)) (node (lf 17248821441) (lf 882806691430170636) (lf 17248821441) (lf 17248821441))) (node (node (lf 50031738724379) (lf 123154362794068) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814629402) (lf 1144037462198173792) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025195679) (lf 1103496267310956556) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326247) (lf 8560226080294565445652) (lf 3326247) (lf 3326247))) (node (node (lf 15235080355) (lf 1144013269854748696) (lf 15235080355) (lf 15235080355)) (node (lf 141300197695665) (lf 837769591081353270) (lf 141300197695665) (lf 141300197695665)) (node (lf 135805726941351) (lf 1103503967650562116) (lf 135805726941351) (lf 135805726941351)) (node (lf 3211615) (lf 8560181053094384680996) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 286739) (lf 3375481) (lf 7305703380186586021930) (lf 286739)) (node (lf 8412526040113556504708) (lf 1116998268757737496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15235342531) (lf 1144014369366540342) (lf 15235342531) (lf 15235342531)) (node (lf 16040878283) (lf 828739306377019400) (lf 16040878283) (lf 16040878283))) (node (node (lf 1400971) (lf 5637373963) (lf 1400971) (lf 1400971)) (node (lf 846771849111306380) (lf 102259413696540) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990906280989769924) (lf 125358017347648) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 17114783975) (lf 7674737322161552801800) (lf 17114783975) (lf 17114783975))) (node (node (lf 10134659219) (lf 125356539822091) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 1008906383632629814) (lf 101716973625493) (lf 101716973625493)) (node (lf 1630359) (lf 1144037459110920276) (lf 1630359) (lf 1630359)) (node (lf 3293449) (lf 8559964871516177481748) (lf 3293449) (lf 3293449))) (node (node (lf 253975) (lf 126459138850827) (lf 253975) (lf 253975)) (node (lf 12953559213) (lf 8264979113515059462196) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490641) (lf 1103496267982045206) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391803) (lf 7674638250666331865110) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597603) (lf 9059893259) (lf 1071961177267748926) (lf 1597603)) (node (lf 12416508069) (lf 136347495596056) (lf 12416508069) (lf 12416508069)) (node (lf 125358017388676) (lf 1035953270835429430) (lf 125358017388676) (lf 125358017388676)) (node (lf 16040911055) (lf 8781316786604770230280) (lf 16040911055) (lf 16040911055))) (node (node (lf 647185) (lf 102266125246522) (lf 647185) (lf 647185)) (node (lf 16040468655) (lf 119852807815196) (lf 16040468655) (lf 16040468655)) (node (lf 14027448523) (lf 9371954901322555981888) (lf 14027448523) (lf 14027448523)) (node (lf 9445854497302812360888) (lf 7453151215494289850380) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 46731190542357) (lf 112163071459339) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957927) (lf 125357211877440) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558295504352788506) (lf 1117018066946818144) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211543) (lf 8191102047635353419796) (lf 3211543) (lf 3211543))) (node (node (lf 2080612377) (lf 123151744991256) (lf 2080612377) (lf 2080612377)) (node (lf 106115691405471) (lf 1144013269854912564) (lf 106115691405471) (lf 106115691405471)) (node (lf 128108474425541) (lf 134702523793446) (lf 128108474425541) (lf 128108474425541)) (node (lf 3211591) (lf 7674737329858134196246) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221568645) (lf 105562176487448) (lf 7674728344649111994430) (lf 13221568645)) (node (lf 15637881009) (lf 98967589650460) (lf 15637881009) (lf 15637881009)) (node (lf 57729796874311) (lf 125356808405050) (lf 57729796874311) (lf 57729796874311)) (node (lf 1657385142991847472) (lf 7453178234893030866952) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1433735) (lf 837768490630152203) (lf 1433735) (lf 1433735)) (node (lf 864788446912544912) (lf 1008926169741606940) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12396644407632502259728) (lf 1117012562409111624) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140204310388959) (lf 6272586616372495335436) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 84022336846697872777953286) (lf 15301926984) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416639157) (lf 119858310889556) (lf 12416639157) (lf 12416639157)) (node (lf 53332690034767) (lf 1103489669972656136) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178785) (lf 8560145015501272629268) (lf 3178785) (lf 3178785))) (node (node (lf 2617548835) (lf 139649520484376) (lf 2617548835) (lf 2617548835)) (node (lf 9371810785588751548574) (lf 9371927873127721943092) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 131407277777123) (lf 134703329247300) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375445) (lf 7305793443383040573466) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1630343) (lf 136348502523928) (lf 1630343) (lf 1630343)) (node (lf 11611234467) (lf 1008905279020367900) (lf 11611234467) (lf 11611234467)) (node (lf 120410282221763) (lf 1026943872825819194) (lf 120410282221763) (lf 120410282221763)) (node (lf 1728691) (lf 882806691161735176) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 125356406300724) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 864790096044884020) (lf 12550824099) (lf 12550824099)) (node (lf 1728659) (lf 1117012568046501978) (lf 1728659) (lf 1728659)) (node (lf 3195139) (lf 1071957875780075532) (lf 3195139) (lf 3195139))) (node (node (lf 85232590831888008332066826) (lf 136347495596043) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105016045559979) (lf 1144040760733057126) (lf 105016045559979) (lf 105016045559979)) (node (lf 140202833862815) (lf 1103464382010146836) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309867) (lf 828747003898052630) (lf 3309867) (lf 3309867))) (node (node (lf 1351717) (lf 100061195714584) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151792) (lf 9150422830154240180278) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 9076870068535266394278) (lf 1103496271203270726) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375457) (lf 855785095410728998) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1106053) (lf 3473785) (lf 7453376411968333201450) (lf 1106053)) (node (lf 10846928735012479320070) (lf 119852807815192) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1613893) (lf 1144026467752984630) (lf 1613893) (lf 1613893)) (node (lf 15973761226) (lf 5682263782215928414216) (lf 15973761226) (lf 15973761226))) (node (node (lf 9887580933094851559428) (lf 123151744991243) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3288719399) (lf 125356808290332) (lf 3288719399) (lf 3288719399)) (node (lf 990906280989720716) (lf 125357211156544) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16577781943) (lf 8560226073697495678984) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403111059) (lf 112162668757003) (lf 10403111059) (lf 10403111059)) (node (lf 9002839869819446395028) (lf 864793394579767354) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16577716423) (lf 1117019159478976596) (lf 16577716423) (lf 16577716423)) (node (lf 3244301) (lf 7231817312605183361044) (lf 3244301) (lf 3244301))) (node (node (lf 4228112411) (lf 1117019159478976523) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244535) (lf 864790090139303988) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859683) (lf 1103490770692259866) (lf 1859683) (lf 1859683)) (node (lf 3309887) (lf 936849887629803542) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1409359877) (lf 136348502523915) (lf 999906881764573252) (lf 1409359877)) (node (lf 11879637129) (lf 1035947767908483096) (lf 11879637129) (lf 11879637129)) (node (lf 12027628456416746422278) (lf 9371981917422762115126) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 140203773452495) (lf 6493929528659879837704) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 647199) (lf 13691617419) (lf 647199) (lf 647199)) (node (lf 12819226791) (lf 136347495497756) (lf 12819226791) (lf 12819226791)) (node (lf 13893198023) (lf 9372062987713613070400) (lf 13893198023) (lf 13893198023)) (node (lf 2007261) (lf 8781316788803793485836) (lf 2007261) (lf 2007261))) (node (node (lf 46731190509573) (lf 981890277923356683) (lf 46731190509573) (lf 46731190509573)) (node (lf 101717107859607) (lf 11543412808) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245001371) (lf 1117019166726881382) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326231) (lf 7674638249566820237332) (lf 3326231) (lf 3326231))) (node (node (lf 1946361873) (lf 139646432673816) (lf 1946361873) (lf 1946361873)) (node (lf 140200686117047) (lf 125358017249332) (lf 140200686117047) (lf 140200686117047)) (node (lf 1099005867797004452) (lf 1103503965637296166) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3342663) (lf 8191291199919214952470) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074183301) (lf 9060384792) (lf 7674737351848366751806) (lf 11074183301)) (node (lf 1044936280432230564) (lf 119858310889500) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 44535120437257) (lf 112162668970042) (lf 44535120437257) (lf 44535120437257)) (node (lf 811059) (lf 8560027915313891016712) (lf 811059) (lf 811059))) (node (node (lf 1695919) (lf 98965106786356) (lf 1695919) (lf 1695919)) (node (lf 3557187619) (lf 1144034160575987740) (lf 3557187619) (lf 3557187619)) (node (lf 1008921229322190992) (lf 1117015860944044104) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1153061708850118846) (lf 7305604284502109274124) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 12282159251) (lf 136348770959432) (lf 12282159251) (lf 12282159251)) (node (lf 12953526453) (lf 136350985551956) (lf 12953526453) (lf 12953526453)) (node (lf 69825364451359) (lf 1103503963624030216) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195173) (lf 7453376399873705295892) (lf 3195173) (lf 3195173))) (node (node (lf 6644097059) (lf 98960878764056) (lf 6644097059) (lf 6644097059)) (node (lf 1581121) (lf 9371954894725486215220) (lf 1581121) (lf 1581121)) (node (lf 131407277777095) (lf 134705074077790) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490133) (lf 8560181047596826542106) (lf 3490133) (lf 3490133)))) (node (node (node (lf 79791760533807327459983364) (lf 11542953995) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6862972516324592599178) (lf 1144013269854748700) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698504387) (lf 9150620990736868098106) (lf 14698504387) (lf 14698504387)) (node (lf 2007221) (lf 999900281473581064) (lf 2007221) (lf 2007221))) (node (node (lf 11879456905) (lf 1144013269854748683) (lf 11879456905) (lf 11879456905)) (node (lf 169328347856932) (lf 981883686356729908) (lf 169328347856932) (lf 169328347856932)) (node (lf 186922681647172) (lf 136354744336504) (lf 186922681647172) (lf 186922681647172)) (node (lf 3318163) (lf 8560172032700990390284) (lf 3318163) (lf 3318163))) (node (node (lf 120409073868947) (lf 125358956036107) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911276715) (lf 819754093060210740) (lf 105015911276715) (lf 105015911276715)) (node (lf 140202699612367) (lf 134702523645972) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260721) (lf 8191048005539336503318) (lf 3260721) (lf 3260721))) (node (node (lf 12148056227) (lf 864793387331960856) (lf 12148056227) (lf 12148056227)) (node (lf 4765294659) (lf 8043645207327418089526) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 1103496271471706186) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3514795) (lf 936849888703545382) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1044936280431722544) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 123158993305624) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1459212463387459588) (lf 1035927976699134006) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 130857051963562) (lf 828743704423596040) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 112711552868493) (lf 136347495137287) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243499) (lf 105558753935388) (lf 4228243499) (lf 4228243499)) (node (lf 6376005711) (lf 8265123235300205346880) (lf 6376005711) (lf 6376005711)) (node (lf 206716307161192) (lf 6051198665889813790732) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14161240211) (lf 125356808290315) (lf 14161240211) (lf 14161240211)) (node (lf 30239992635415) (lf 1008908582655885370) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568218308758) (lf 9150593986731289870426) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3162383) (lf 8559982885914686996500) (lf 3162383) (lf 3162383))) (node (node (lf 6375858207) (lf 98959536390168) (lf 6375858207) (lf 6375858207)) (node (lf 34638576148527) (lf 8486367063997741006900) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876195) (lf 134702523777060) (lf 1876195) (lf 1876195)) (node (lf 3440961) (lf 7674701301061115166742) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 1879244811) (lf 999907981276201030) (lf 2483134469)) (node (lf 15637733513) (lf 1035951066443415576) (lf 15637733513) (lf 15637733513)) (node (lf 12027736546106338197510) (lf 8043645209526441345082) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 909361) (lf 7453160220494521352200) (lf 909361) (lf 909361))) (node (node (lf 1187975) (lf 119858311290970) (lf 1187975) (lf 1187975)) (node (lf 4362477615) (lf 15302492188) (lf 4362477615) (lf 4362477615)) (node (lf 16040714439) (lf 119852807913544) (lf 16040714439) (lf 16040714439)) (node (lf 2089087) (lf 7231799293808627335180) (lf 2089087) (lf 2089087))) (node (node (lf 98966046916740) (lf 1035933476472012864) (lf 98966046916740) (lf 98966046916740)) (node (lf 135802505322647) (lf 139649520484424) (lf 135802505322647) (lf 135802505322647)) (node (lf 999920078253801626) (lf 1103458883646619656) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3277083) (lf 891813891221798932) (lf 3277083) (lf 3277083))) (node (node (lf 6509797393) (lf 105564659515416) (lf 6509797393) (lf 6509797393)) (node (lf 105015911309471) (lf 125356405850164) (lf 105015911309471) (lf 105015911309471)) (node (lf 61029942616135) (lf 134702523875376) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162443) (lf 828753601236353050) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1105927) (lf 119852807421963) (lf 8560289153779092930622) (lf 1105927)) (node (lf 1044936280432214152) (lf 139649520484380) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 12101532530700077023240) (lf 1008908577555513402) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 2007267) (lf 7674593206973476683784) (lf 2007267) (lf 2007267))) (node (node (lf 139277) (lf 98961684070411) (lf 139277) (lf 139277)) (node (lf 3959840787) (lf 1144037459110920220) (lf 3959840787) (lf 3959840787)) (node (lf 123159329734800) (lf 139653278580808) (lf 123159329734800) (lf 123159329734800)) (node (lf 17249067233) (lf 7305658327697637818380) (lf 17249067233) (lf 17249067233))) (node (node (lf 13745439023113) (lf 15302492171) (lf 13745439023113) (lf 13745439023113)) (node (lf 1116998273120780468) (lf 1117012565899018330) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12913288357382577569822) (lf 1103464381473275916) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211559) (lf 7674755343157132083220) (lf 3211559) (lf 3211559))) (node (node (lf 12013838499) (lf 1008905279020367896) (lf 12013838499) (lf 12013838499)) (node (lf 106115691421873) (lf 9150620987438333214772) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407143526599) (lf 1103490773108179006) (lf 131407143526599) (lf 131407143526599)) (node (lf 3440987) (lf 882806693040783396) (lf 3440987) (lf 3440987)))) (node (node (node (lf 79174032212100) (lf 98965375057948) (lf 79174032212100) (lf 79174032212100)) (node (lf 95119232770189) (lf 112162400288796) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 981890277923422272) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147447) (lf 7305766411889671651336) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 864791188308672523) (lf 1204243) (lf 1204243)) (node (lf 103916265447603) (lf 1116991675178090548) (lf 103916265447603) (lf 103916265447603)) (node (lf 186922681532436) (lf 1008926169741606996) (lf 186922681532436) (lf 186922681532436)) (node (lf 3482023) (lf 6051207677487115059220) (lf 3482023) (lf 3482023))) (node (node (lf 981886983751221386) (lf 1144034161180262490) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 855787295844221098) (lf 1026920782678638644) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 9371954918371161129118) (lf 1103503964429336596) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3424565) (lf 828753600967917590) (lf 3424565) (lf 3424565))) (node (node (lf 11611185285) (lf 1116994970222805016) (lf 11611185285) (lf 11611185285)) (node (lf 5570617411) (lf 9150449851752004452406) (lf 5570617411) (lf 5570617411)) (node (lf 66527500755017) (lf 1103512764549021776) (lf 66527500755017) (lf 66527500755017)) (node (lf 3285391) (lf 7231979452087373643814) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p34354 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ce204ac08301c200fc04a4765802a45ec3b251dd820205740a75163811a06948ea4269a2c609a2392c04f21190866032821881771c9405d51db80ca0c8489851d981f6475e25880d8a3ab03ec8e9c4b301b147463ae8098a39f29e41ce8a8ca39b0b1406c51cb810e45628e4c7ad0e0d1bde03080890dee46a28e3c73b0f5d45fe8bf81caa38b0ff42345131a26202ea889c29d2225470e07d9132a3831ebc3e0c81f0f8144ce04782a901b11c7e03080bb0e3e20743838079000a466a3d8c0bb22660542391c0bb0e3e1c8c40e880d0e0e1ec403b8007086d46e605d871f0e46207440687070f6246e421b51bf86760f528dec06d055603628ddc457099d46d60cb8085236946e60038078a36f0c8488e51b5821246ce1909158a36300d404c51afa2b61db28d6c0e70946467a8d4c49b00c20ff48d451ab80c246a62288438a34f039c25485c3233d1ca639480baa34b02ec38f881d0e0e01e28d1c06102c205428d0d15b0f99467e22986f180c21bc28cec71f0175466e88a821890132084404865aa32f01848cb519981ca01ee030807aa32f00e403a519582c2039414b911ca3270184895513b80c200ec22c8076a23b018489d87eb0eca085c0078005223944ee030870f0e6a44ea898d13104394646398873ca247005405d91230ddd1dbe3f5876ea31f069c1a1518d81ae13723a0c197010a1d023d4c80d0f51462e08791668f6f1e643db4741875205b43cb87eb0e811d763ae80ba8e431c8405d41c7a2ba071a8c4d15b0e2d461e084814ea30b0ab41e84265810e09928c1c39b07b54606413878f90421e3a8bfc7310ea545f633d85510f15452e04580f30506452a8bdc7eb0de9440627191008e031c043eb51798cf61a7a85cc8270fbb20843ee4813902a204a393c72701751f4641087d08f370b5417c47698ed242e4160478d87b61e6c3c65177a1ea0bda8bac2d505ed45ce0d183d4a2e31e0c3d1881b20e945be3c187a310361a828b6c2db07420d9a8b5c4b501b145a6260857e8df703c437d516780d6069c19a815aa2af0b548ab516584ce458e05d91230ed5458640e8768a2bf02ec89891128ec320343b0515d8ea6456e406870aa29b01948a6515980c602ec8998154a2af0bdc8aad0dd06cd454e412878ca2a303541ea514fa1ea1a7a8a6c03700e91c5640f8714a297014c051513f810e01940e9913f04ce1d7c8a4c81f0ed544c68988760a28f019489f512f8176025c3aec71f103a1c4a37dc08b0092028a37bc7b701761bec39446ed8eba1d9437686f70e0e1ed489751458e4602ea378c0bb0e3e1c8c37686f10e0e1ec4897d12f00f1450e40687b0a2831d943f587b4a27f074c10c513d87fa10fa89dc0750006053a89cc09505821c543b9c81f0ee544de04884af01b144d689980ba8e63203439851338e6244c640687228ef31bdc3bc512f800e10e2886c08b22191cb640e872ca25b018c01c80e502c244ae03a910f8176443c383473f8ffe1cfa88cd1190eb944a60ca814ea24f20743ae473b903e1cea3d6c81d0f59449605d873b2247207c39047c58e7e1ffc3e2474f8e9e07220bec08d02f944861ea82ad07e5447e087815a8e671ccc3ff8762a23b053c03a911b8e5a446640e87068e57207c39551178dee1d9288ac76501761bdc3934181811a0602889c1d3042d060608b8180a2230b0405d8771221f207438f510d80a2028a885c0c11007030c1ea46ff8dfe200a884d07b0d3941fe0468180879f19ec83f43cd879e034c1e647f381aa0f423c5c4c90c021fca381c7030f15441e17c90dda1ba1e32882c1e503ce19c2881c4c90b09440627c90ff8fae1a84380c70110311c1638290e4904719ec87b87058e0a208a87ec3670cb214aa87dc67d0bfe1a7287cc7d705aa1c043c082f8a1ef19ec36350cfa19e1e3287ac8110efb20843be50f18cee43c237ec8130dfa1e7c1ed47058e0a203c35050f3857a0f6a878c2e1062943be32c82f8a1db19ec35050eb83c200c23cdc7050f3543a63e984f8a1cf138c29550e58d061b1a3c2c8250f09438e2c290e18fa220843f850df90464376412877aa1b70b4c17c50d98a8e1af2405c80b0cb51f4e40a87d2a1af1a1c36b50d5823e047433850d38fc21fdc3c950d18f9e1f6e41287daa19f209440750cd8dfa1e2419450cb8e921dfe40a877ea1930acc13b50c78a8e11cc24747f38d3a137e2c28813102a1fca26ac4d5018a137a2dac6750b69431636e86aea1871a0c1ce8326a183006c016842684fb077413e8276a17f14642898120a17b19dc1ab838d062542ee087813ea17320743b850b787160e1285ac6e121670e3c35e50b180de1a5422350af8f6642b63ff8732a1570e241718312a153032c068803083c3077c0f08670a14f1ab429150a589820362851c54909254286034807e8fcb20743f2509f821e050284ec549092d426e599838b188d426625984dca12f133c3d6881d0f91163e157863a8b13163c2c486bca12b12cc26e80c10afd422e04884052115424e258909180de100c223508f80d212c4223508d80d203e403f508b88f612bc23c508983c609da843c5490d7942162aa8531094e1b0a841c5e920dd420633d85f30bee17e4310907f8d3e41f6362907b901e41e64128822a0ef047c0bd50758cfe1a82839c65305ed41c616d839706c941be0f182b10455) (ReplayFast.packedGroup 6 0x214043838b072223c295dc38b0d794ade4099074913b21b44c4889d256a25e495b8960a57304e40c452b790da26242b288c7131e19d423986bd0a7e14ec1c5927f0cce068c36c52b5810a022495a489d810a02242a292b690db21b444e52b792f24ad6952896c90db06ec43652b384e21862958c59f0b6d248e138837e91e3248c47892af85aa0daa956c2c707d54aae0e0889ca553204c35052a785b60e841b652a589c614ba8b9c2b306f645ca951c0650f6a450c88b914500160862950c5470a814a7e02a80a4a53b1c543d7529b87fa114c94cc439252f472403c529580c620348578154a52700f403180df2522202c3968712a523061c04b43a985320f641d4528f8b4a185a946c29907b21c9c1f883a8a517472403b52898a8a15240bd801b01494a1e02480a4a50b00840bd51d98ae213ac29d51578342045c0bc45358a6a41da3fbc11d05c605e2395c1a102b513960cd8321029d04f68ec829d03a601840438037229a040438387090dd6449c8b0872b2226451c1328685063e0c842cc915706ce04f43c884e50fed4a0e27585450ac214ea940c0e30082026293fc17902fa047c29d4415897e105293ec4b3242d47962d691e4a4f7177c2f28670a4f3451c1b19277a4e21d7a93ac2ad059d1036207840d0ce149ce3db843684d3021c14f836304d149c68a48264a4df012c8505119a2320862936c3210202444c399814ea4d7102421352698962111a933c73102a149962718528a4c7073c8cb9119042d498633286aea4bf0b84189525d893e1efa886c0f32219496e03581a701b149661f286bca4af1a4436f85690db1495603b9189012d494e0d4815aa4a30abc167474f8e5a1d3a927c59f0b690a1614282cea49b037401a8074a4971b8436b5249875e0362923c2ad03564752852c1ab21491db60e882670eda07ca922c1c90eaa1bca921c0f7214149060a0814702260c4a91fc63b247b169430e523b87ee10da91cc05b084d47a60d3806b23d148de0e480970e2a1d4291ac4090855071e01a8185038d48be260922e86730cfc19c8670a14b0aec85252338b3e1872918d1a1099d45768ae81c8a45f1b4c90c522d85aa0d92915c07524531c1c3968804a44f0bdc3be879d07b5489603a87070e5a0542911c2870d79488607a848b0149487e2018426a43b19cc35e521b8f7e1d3a90cc2bb0c75485e2c584dca42b05448c8816ea407480c1e552138c3a167c2d6820ea4230d841e5520f83c2083a906d15b00f1482e25f9090a41316cc12e51d981ce0a548ec52078cee19cc1af5205809a4282901c2bb0da9480634886d4a3ff069c88f51fd897e03628fdc6d305760f4a8fcc04303e547de2d9842aa2531cb489451f586c20f5c1e551f3800a47c68ad8074a3df06340c18037038d47b62d991dd880610aa8ecc1d10072099c8d780748ed3021c0e88768a3a3446c03a44098812101c33851c583321efa8ddc075223644a28dac2bb0d960f4a8d8c6df0d2215a436a476d8eb21db28d6c7f50b0946ae070803f2271469e3b190ad02a946760b09128869303d40514341868219a41a4519ba28210e28cac10902a91da614a8768a273020c89c513f8106474289ec065233544c60329130a25b02248d64825852e469a37bc4a30ded1bb603386ec9043063c896481f81d246ea40ec0892389205615191b4901b129489e480b831e4772403c06f23b120160c791a29003063c8ca47ff893a46aa3fdc08323611fe614e913e80f3018403c407580c201d203bc06100ed05b6042816c842f019410b409981060262133c08704cd05be042816e82e302140b8443b80ce10ea21cc067087111960448464886f019c21b443f80ce10fa21ec0670879086e032821a843f019410f421d80ca08720aac06302a90546031815082a7018c0a9414f80c6053a233c08908cd025e041809688d3022423447f7902a202a3c4c8150f111d1e41087468eb320343ac47bf903a4672375c81d0dd51e8e40e87be8f431e8c3d047958f461e523c1c7a30f051d363d1874c8feb1fdc3fa47e18fee1f823ebc7f70fad1ef63fb87bc8e971fdc3a547ed900a1fe23ddc8050f75196e412865a8f331e643f647eb8fd620023f4c7eb0ff51d6e3f5875a8f4f1ffc3f447558ffe1d52377c81f0ddd1d5e40f87a68df3207c3ab465b900e196a00ac6f900291bd637a80148de71bcc00a46ef8dde0052375c6eb0029071e0728061038d444e0329112a25304240319128a3cf06348f350c9811e4322862c673218909f6047827c88f3024423c40a9811602a22dbc6750b6d0c5e33b8316863319dc18c508380da420a115c06d045509de0478276a113023c844444780de111a0adc06b02b5029604580a48147022c05140a78116029a2ddc6750b7516e633a85b8862b19dc18a431b8cee0c6a189c67706251abe33986aea0ef023483b417b811a05ea0bcc08d02f105fe046817ea15719dc855506f80da41ba8f5c6df0d7947a615d916a8ed31da413341c7838e01d288fc06b223d479e0428103030605b28f2c5ab00611ba637486bc8e171c2c406877505814536073914c8ee70a6407583d905811dae3b9876aa3c701248505187832e0194190918680ff012403480f100fd4786010802d088d477e1c58382a2f715fc3cbc4eb0a810fc63f5879687d30fc435a83e88f8f1e643e34739903a)) (q (ReplayFast.packedGroup 6 0x17d249fc06d00d601a401080171c6a05740a28e1a91a71a1c9c986ad269e40341ad806d00d2008400b88d3273a24fc0a2893112ce4e7e03780690042005c0a28931026638942e18e2ca73b4e4c1ad86870d5a4d3c469835511fa4034037806d00d2008400b85f5028a24c40998e2b1c361b4c485c06b00d2008400b8145126204cc70a83211c4123f648581c511f94e6e0f782bd04b1403680693930d0e1ab49a79399929621440e28928a01b008400b939306b6051434386ad269e0d549cc898701a202fc26e806f00da01ac072939710ca20bc427884b036a17f4806906d1f723d9c10a843502021ec29ccc0d1017e01ac9c784dd10d24e5e0b081631e15261e4c3886b038a24fa9cacfaf08a63ee24b3c1331c35237644688dc9263215c4b381c5126125b6105896d06254e4e34390c501a202fc30584dd10d24e4603580691f2e058473a538f80de01b49c6c59d0be54e2e305842aa08b41149c4c0d1017e13729c3c70d0f66114421b800700ed4e1630986150bd90ea60c883a8a707446c0a95381852e44f2376c6ed04314dfe335866f03d94df60e7937b854a0862906c4cf241a1f329bcc7a90f8542a68548446a6ef12fc22353758b4a187a8dfc2b7237d4dce2419371880a11e29b7c6930dad4db62938170a32b06548ca536b80c606743934413882619c29b4c29d043d4d9e0cd8154a3b3151c23591d8a42b0654084818302ba48529b2c62d23614d8e2698594a5cf0e1c9735361a6c24d8c4d88133158d4d8e096813914554d864f08a71025e2efa46ec83d10ae04e4423488d91ba21ec099888c91bb04bc09688dca6bf0e1c35e535d8d1e1b529adc67d0d394d6634c8670a6af1b9c85953458ca2194c9a2533b8d260edc99d535589d614ec217851ea69f0d744ba499b8b3e48cc4cd8616a67b11cc24a49798b6e16d402d8978a6731544294533580aa02a291ec091011e48f2999ce591fe211347f951198d1225d637286ae915f22bc2cb48bf8116023c105828e915f022c04782c703fa0a2a43cc1fd0635210e88c80788b2f22bc42185210b2e232a421c5971086232a430c38d0625210e43c8843004a006445f8141266a059c4ba81bb10c14cbe9978490a43b1b9490e41c7831a071a997c0cb017a1372993c6090455248606580bd0122022c99948bf8dca210c06480c7265e4ce435d83d507d922f6048808f2466022c014801926a922ae048808f2465165e45588bd05b619fc2cb48b79e26061475345978122023c3508811116e22fc40485970c3922fe048808d09c2138c95088be914f20443be879a90870d7499e8921264e22ac1ab88a710860b6c9a78878a6ab10ac24a5353a2de0be2490c08b011e22bc163892104020a2a9a8c2d3025a0be29a7c12d22e345c417c534d830a3a7a9a5c3a1079d4d26408877d22e9238627184f890b74d2447088490272216a470c12f025a23829a4c84110fe04cc448534789c604cc9a2c4f926870be49a0c7830fb14cfe045808f051d4cf6465808b011e4cf4465838f0116023c120828ca67b0b1c145533b8dc21b622e7c5cf0ce143361c890cca64f0e3c045808f264d4a6e251929aa673024404684eb0ae6150a993c2c7051943360fe828e9da74c9c76943298cfe0ca2414d0cd10514cde33f82db06514cd6045808d1da2061c789432986521a84381881aa5a319dc968533389ba124a998c5510a554cbe048808d0f2d4cb601280c702b54cae38084f8a6530e3c9704f158d760fca769cf15030e3b4a993c183030a3aa2992d11b029d07a60f481eb0ce14c8e25183fd087e47068e08468a64301940e786eaa63f129c1fe85c7087d4c762e3843ca63704243d85319811212943df53178546067c8a2531583460dec0bc53138d021b12988c2a904f24c3e0ee8276a61b04240ca9158a6174bec06c808d07094a2e9458436a61312fc36a5307893a114494bd29708794c16283840f0daa177c22353038a4e11a2980c5e904554bfe37186bc82db0654084816ca5fb47c438b52fb811e0acc06c52f98202042474e47b180c61ec28d7d1af04c94bde0e98264a5eb016c01852f38b4e4bc634b8670a5df0b2c1c7809f05191dae14a82c10ed60992976c29503a2099a975c4ab0b7e10e2217c4b7085d44d60c7913502a54ba60d1837b05660f2a973c3ab05d20dfa382c3a10e094b9615683d4a5c713042c752e1858e0fca4cbc1fd0625262633d9100913b13ac29e4147822205e20a1c1470036050a436c89d132e21b42908988a5bf105c27b52b585660f4a4cdc2b504f9136e07a84da885f102c2234425884a007c217498f80aa120c4bcc405084d25b633685b892c311cc941494185c60e1244ec98f113a266c4a08811101e1f443ee907912c24ad44bc896d0b3e4b5423984e12466185c15a863b096a13dc20b90c6a5bb0e6c1b452d58a8e19ec2cf84730a764b5430b52db8c421b0a96cc6990a3d4b5e34c8344a5ab18842a686c2a5a70b4c1ce8328a5a30e3435e52cf85c20c5a966c7910efe1e6a965c271216d4b262a6853ca58f1f4c3c852c58b3e185a961c54708e614ea960c5a300614afe2a8852ca557021404492a521d3138c87487de92832274876899a91e3168c2d08030918f194c350489d913a1b7c4c486e12556250244ec961113a1f8c3ca886d13121524463898f11e24af633a86bc91e3) (q (ReplayFast.packedGroup 6 0x1b4795805f1eae4f9c8a2876127e218342de82490432073c79153f18b6620847914f578a4a01bc0348e2508b63d749f4806b1e12067424f80e900be3d5c39493ef8f3215629f6c1cf042d3d5e05f806f002e020c0448ead1eae4fae24180a4a7d301b40378f2b052e093c79a53e781a201bc04180891d5a4dcc7ab47018e021a8a9f2c06f00d64f8e33586650a3d4f86311839d26254f7e18f9389127e164403780691e5e164c35e806b1c4a3c240b0885300d201bc712806b1e1206742a680cd08f612247ab8ead011212942008f1924fe01a40378e2501ca01ac784806d1e56033c05f805f06c20e1c1c58371059e3d2c79a8321251910060b08400a7bb1f643c182fca7b724fc9ed8023002e109c23d831f01a202fc7a084dd235a4a0c942885d1e27149c78953dba7b624fc7a153dba7ba01a422893daa7bb01bc49f8f3ea7b724fc70f53d98cde19a428f53d78e0213da200c0e508014f5606780cd0dce1b7c1e953d381ce0a5c9e8c7bf0f621c1c0018074a79f37bc22b8de2a79b008400b8391027d4f2e0e9913ca6fb17049be5147853a451a97ed2fd0ff5445614b818f00be0c841ec8217106244529dac549084d4e9e7269399871605e28b7c297039e45ba90bc0bf002e028a8b7d13f013210d438b876104313d8601f913e9eb719fc7aad14f21b53cbe01180170cea10aa793c9870d793c7601080170cee0512786c021002e04fa18fc93f063d3a264b386bc9c5745bc3cd4e21861a1af24c5c59f0b710ffe408877d21b50c7e1ff831f00de01a4712806b1e123a2432d43ff863e01bc0348e2507fe3d6422d845700d201bc712806b1e123d6c0b08f5d1e7e1ab443788570ad221d48bc893990221f4427f43ff80de0c7c7ad858b27110c7e06880bf063e114422983ff1ece485c7b543ff863e3a241ff938908a201ac785865b82c221921ffc31f089a11441ff458781a202fc26c4401830a4ed21ffc06d00d6017c011801707fe3d947978f0d1eaa109c8fb816108f63c9c0729197105e4a0c7b08039039e1c2494283fd1e3a042437743ff80d615842c58f0b1ea647dc79292851e3603949cb8109064b48a48cb431f863e14843f7431f80d238ac744806900da386c0358e151a82387c18f85690ac2161c2c5858d1c52063c07693a7093a075c94286bd1c2e0214084881522b2388418e9398863f01a40368e1b00d6385470f80cd00be20cc4c593891c524e9c24e844f03ae0c94076831f0e4e38bc3bc9117049e38741248e1907fe073c49c821707b20c748fd8e2087ff0f5c160432580d601a40c78e1483af01a40368e1b052e093c70e41d583ae075432d431f8b8e0a948a29143087e004420083ff22b20c9418f869d0cb6203a9d4c4dd1c513a262c093a88f7b112c74445c98b3a16da086c6a308c21ef440c410b852e017c390872727021bbc88b85c90b8a042c08682170cb6052c407869d10dd4f2615191b6a78f13747b345f58efa0bf22f8c5f50cca17c29e2c2491e494f0e1278f36a78300d489553bf82c23e4a9dec459089a41029ddd03d2773113481a51f78046005c8fb53b7801a10fa9dac03527674bf404b4ed7830e060c76b53b18e5a053a9d7c67b0d854eb62398616a26b0c841519134a757073c9c053a98fde148a9d1c19526354a160669284a73f19bc28f5399819e03341ee83d2914f229c351538b930a38140c28e16930b061c0c18e088fdf1fbc4c286ad273201bc0348023002e4e7c738938b27394e7e0348023002e1144224939ea7434e747385399930a182c4a74985930a1fbc9d093990042005c9d193a502ba4e9c0a2835b00de01a4738844f1cf14e9e03780691c5a113c712490ba18a242a94cc013000a4a629d2c06f00d601a4722844f1c794e8e037806b08b611440b08fb2a7434e843f750c58d0e43129d0d22710a14e7e9c58e6ea72301bc9c8845108ae3d429c8c06f00d238942248e22a35b01ac03491ac930b4e4430589850fde182c264894e829705340a59122a73b114422b9030a7371c1c3d68436a72b1a341a98974a7271a2c35753918d164d3a913c4c910c9234e16992268fdf01ac03487ef11a624fc8d6c9311c3e01ac034904582ba38e249fc021002e0502498c16102c63c12469c8d30fde0344498893f017e261c26e9044a34f469c10f50458d5a01ac034835d208a4036720815d1c51261e010801712cd24fe06880cd0afe19cc49f86ad0d56261c1ae90d90046005c213900d208b01bc0358161272a4e62806c06f00d23a5c7478e8908964e624c3c0d1017e436426b4967861a04fa498c931208924fe06880bf09ba4e42498c7ef0042005c356893f028224c249fc35d02c201bc0358fbb1f62114c9cc493180d601a4721815d1c55213e1ad81448fdf213c469886510ea1a042c287ef20f2188c361484f909e21ac302886891d324c4363484f91a623a4485884f0d1625d2427c84b10ca234c43a884f073a4394498d1ad1055242e06780cd00da01ac1a0868d068e25d417483d091d3234c43a86a711d123f61ed87a1105923a6036806906b64d3c1aa8847109e212c169839d0d061b1c413882d0efa1e8417b939b07b5234e34393930d5a4d3c4698865109e070441e48d3a01a4e4c1aa86870d5a4d3c1ad806f00da01a4010801711fa234c0e288e9127e0514498939f121604cc4c38e2b0da6) (ReplayFast.packedGroup 6 0x1ac71e818f020205740a890ad00da397405f805f002e028c2628e6504f613242638e6910660a5c05d44c581da01a4037806b1c7a063c080815d02a21cc43a9872f229201b472e80cd0042021c14e81d30f6209942628361039205e40c18e4c8e3b061c38e4751817e005c13f80a28ddf021c0e986ee8e3b037c04b44018046005c9da431f80d201bc0358e3d031e04040368e5d019e033402f831f03921d4c3a887310e76202c272831d1cfe0f741e5836106e2479c726431f80de01a40c38e11019a02fc03780690042005c0c193a70145052e0c3923680e7034405f814b09ba01ca109c5c3052e03ac951843f001a004c9c04073842601cc49f414b880216041098073063e01bc03481930296352c70f8e711cde12a422483f71cea16440eb871d1c1e385c70c471d8e3a01a402f80210106037c020872905460a747368e63012e061445ad3151c95075e034806f1ce212a406880cf0f6e1e6421f855d0b7a171c35f863b1cf5052e200821300e60c7c037806903ae230c0a58e871c4a385474989871c3638641248497049e0a4445a4e1b80d201bc0358e3d0a9a385c70c85951d1e1b9c24f80ed0492093c72a8e69039e445473f93d5069e3c3270cc5930d79385e9e692169c2b01a403784551d1e164c793414b80e6084c0a588c38042005c2c881411185259e03580691c76112472047bd889e1ef20a5c31f00e6084c0eb840102961af42c9893f927e230e03493911c51075e0348021002e19dc0a28d40829701ac03481d70296261c70a41d780d2112c461414b80d2052c18582491e1a38b20a5c54d0d761ad42ca84a90326160405f801712ce052c12780a508fe261c0348e191c3a389c075808903ad259e034893f1c59052e0a5824f00d2261c70e414b80d203ac14b814b1187261c711414b819a01a402f802107ee230c1c583911e1a05e470c8e051c2e073c0238083261a052c98d48c3a7ca16e44614401842601cc037806d00d2008400b8e5d1cb2386c72d84491cbe16442c9896700d201b46a386bc842701bc0368213080224fc7954401880200ec22c8213063e0334037806b1e023c0c2c085910b2603940c98e891e7e3e546e886bd1e1a0c448558391028e485c4278fc9030a3ba2744c5930b2201bc01080171e0e37cc7448f5c9e0f03942c985910b02033c066806f00d624fc6bd8f0927d21af40b08f071e46093c79a8801236e3d2c18e83cb07123c72791cd7b07ce0f7479a8eff1e953c7603780bf002e028c756806b1e1205849f480e50726213c8db81851e960dc478c4f0780de01ac784816127d235ec07280cf019a4d5c1c5824f1e6a20048db831d07963d2a781d3891e03100422b821300de24fc7ac4eff86422002427c1610cb7457403a44e78e0e01d2200c21300e60c7c037840120c6116c32d806f20c6127c0358fa502c2139a41ac64507b20f3a32dc06f20c601ac7d285830cb510060378073042640c47a8806b1f4a008400b8161080213ec427886e89f717e42ff886b10d213362ce85b4880301cc109806f00d63e940b084c32062419c22e86ad0f7621bc40b86a28427084c226807300d624fc0b08f06842710042298451089a0c7c03980d1017e01bc41a82132776137425484e684270c7c039844d08a2114c20088350952034405f84e709ba3d4c039844d08a2114c06880bf063e12a4200883509ce1374834854d27ca133410944e7833a1604290886f10ae1a8c40887d109f6139c2718e2182a21c062ac87990e6d133678e93e500de01b434a85f30d5a1334380886e906b034405f806b0042005c7c98fa71e0e13742a48593027e362c71044cd8042005c0a2885706064f9434a84fb09c219c2200c451089a01cc49f80d1017e13647a942138d5a183412485b880e7008c00b8073084d042e14b85c7106a44f2039c93f063e3c8c25493db1e5e1534066806d00be13340858549042601cc77f84531ece3cc423d84890b263d8c75a86bd011203740b08401226a3c7c7a7837124fd3bfe254806d00d2017c7148e1b1c5a11ec2e18e27101a0ff43d78e2f8f821192039c31f1e464f6c266810b0b0212a403480731c5238bc2448e0501be075c8fb8e1880e74f6c356831f1e461334109819d095201b41278eff1e0212242418f2d1e6e3d7c04483fd00e53c06036805f1d623a84752847b1d5e02240b093d29dff084c06e803502c24bf2109c06900d63854785845309123c3c74d81930426093c781421380d601a470a80dd006a114c787806d1e02017c8b782491dfd042e266831f1e4612a49ed806d00d63d5c22990a70d5a4e247858f2d033a496475884831ebe0ff41278f37011201ce14b80e708a6017c9e9914500e6450c085843f001e084c8ac5259a7124ea49e143e787ce49629d4c0dd006a01b4796805f22de4f12853c0d1017e4f1a7abc06901a202fc9d444cd863e3c8c25493db00d211442278e2d1eae13342c090a6899b01a471785b31c3213340eb4e2f8106022470284831c4d075e034806d1c36073c0eb806b1c2a067402f87290f32157489e86bf01a2033c03485bd0c4618ec7174f579e4611449ed844f00d238b40eb86ad063e01ac70a819d00da386c25484cd0c1a16f412492a31c3210fc0e7800d22793c8e9ed831f00de4f7c49f8f590b0601bc0348e2508b63d749f486ad00d63c240ce849f01d2)))) (q (q (ReplayFast.packedGroup 6 0x1a40108e1b1c12382c1ba81789c37021404480bf00d2005c46180a508fe393a70cc67526ad383e14d87be82db01cc080816c930b1a8c45ac4e327ad213e2939214907b063c0728037109d1d4603489851079075e0398123235a1d4403481d71cea04f424e807300d638e4080882f031e03b4264926700d201ac71c818f00da396402f80210ea645140e482a3053a060c73688b51cc5075e034806b0ea238e40368e59027a383c73783f71c321cdc0c793890b02162c0eb8e769c3301a43a8807300d6384471c4e0f80e601a43a884c71c1e00f40358e390202063c38e92670e2d1d4607287509c2f1d6c0f94e158046005c24684268ea301cc01b875100e9202e1fe84648ea31d44405807300d61c1c396813d08a23e5c708c18f127f04040a8480b80e601ac79787090e2a00dc06880bf127e135c244880b0e3a3af249fc70d0eaa01cc03585810b2616442c586bd10163e640c981c9030e060c75e88c31edd20ce0ce8150901701cc08092288ea31c1c396813d089a01cc0358f9302022012263c0bf002e1224052431f863e115c22c906c863f418c22d9066850f09042db428588b2378a09ec073050a00dc037806d00d6058c18f813d050e131c0c78f831f5e3e3422b845b229a3e947d987090df201ac037806d1f0647dc7bc81cf03e5131e142807302c601bc036806b098e40247d79027020248a48a644c7850a01cc0b180e5006e132432d4287827a0a140728073006e01bc03582870992131c70a8f94898f0a1c264828508b604f403980e5006e3854037806b049e3eca143c31f050a01cc035806f1f5e04040b1816d81ca00dc915413d863e0a14039816301ca033405f806f00da01ac0108017030e060c09e90091f5e3be47ea818f014605e41b0816d229609ec7f29019232e073c14e91ae82db0084066817906c201ac0378faf00da4024813893f229a46dc383905722c24c5497b9018827b01cc0c3828502c6039403780bf00da01ac02f801708ae116c143813d1f2a3e0c7608fa51f660294241824f1f5a3e3449f808909364534383870f0f7e1de40d882c0827b00840668073050a115c22d828702f2061c0b6806f017e01b400b813d1fe63b7c802900b014a028c12784831fda401c044849b098e1d441bd8fdb20020a6441044c7849e0924144413d831e01cc010828508ae116c1438183030e058c072806f098e3ba477d824f1dc624fc8db8ef1262a04f477044c7819a00840bd816d063e0a140398123017e005c05280a3098e452c13d880b06362372405c45b08ae01bc4198e110906093c4058fe72036022470c4e1188b6115c037824f20cd20ce037849f0936202c241853720c9202e037824f20d5131e263893f017e005c05280cd004205ec2a3818f08ae058c072806f090614dc9e7902520ca1af44008583093e46dc18e880b209a4f5441944c7927e0334010818f02f2058c072806f1c22131c4054e11810e022480b837b236e415249fc06f00420a5c151829d20424c54807480b831e058c072803700be44aa143c18302c6039403780bf00da01ac02f80171dae3f047e48f731f9e3f5c052818f09063f4c127808909363f14140d14d052e443a0b6c31f050a01cc03780bf00da01ac00b86b50d7605b42ca880b1c22060c70b8457127e3b5c7e08fcf014a028c2418281050e3f4c7e18fbd0112126c7b98e19853a208270bc06f1df2230c7ea4e15831e213a708c28500e6058c0b6831f0d761ad42ca858101ca00dc037806b127e01d438687550392063c0c68f72927f1584942480b850a01cc0b18187107905b618f893f050a01cc0b180e5006e033c066806f00da01ac02f80750e0e1cb439c8e1120123ebc7ea880b030605b48f79187063a0d841eb83cb20ad3846142807302c6489a49fc28500e6058c03788c3127e489c77c493f80e6061c461893f031e0a140b180e5006e0334037806d0042261c264900902f20dd41b8901920ae0a748db4d978e2a025a4c3c18f01ca213a49fc07300de01ac7d78ec10b1313242c448c3819a02fc01080172732028a2c4c18711290c7e06880cf019a02fc037806b063e063c0c6819103263e547b98f9d1f62162494283dd06e20f442b284dc8b130c7c0c7806b00de064c7d88d8d0b124e2218fc0d1017e0c7c26e44c5a312453218fc28500e6058c0728037098a0c7a377c5911c3113168f88752863f1604142807302c60394066806f00da01ac01081c9030e0c7c76f8ed71d8205e4262837106ea3bc49368ee0898b0334010806f00e60a1418f8ed702f615140c3806f1aca386218fc183019a02fc0108017014a1524244847f063e13140bd80bf002e029423f85490dde19842c5853a8ddf02fc00b80a50a923862262c06f1b2e386218fc0bf002e028c0c1816301ca00dc066806f00da01ac02f802105020a1c1c581791fa63ef47e18fcf1f823dcc1fc919702021bbc384428580de01a403980cf017e354473884c511863a3c2c8831f01be03ac7088e691c320f9c142431f8b221604034806f00d638f40ae8d51063e3862461c58100d201bc0358e3d031e04040ae81510e621d4c39b87991aa2033405f802101da072418f818703063844726817b2512149435e858d1d22127c2ac44c580d201bc0358e3d00e6063c080815d02a21cc43a993891d1e03b426481c9030e3844076806900de) (ReplayFast.packedGroup 6 0x1bb24b6c085010e4aba4b3c4c1056a0362461d0cb05f122d6334837e912b181428385ec90eb182c43a488d85d20d0a43ac35d218921ae1d886d690d30edc9b7486587120dfa391c72300020034945485d8d22492a42bc7bf10a7003421b421ba532086a41cc66d0be520de0c7883582c24f22418c0e70dd920be33783468fef446c03b47c581ea029a376d2990dd91d4626081ab0da615fa366c1d326d11b1e2b9889c8d571b7c36c465b8bfa180469b45c588a20c7a2d4cba9198204e4559458999ba17ec66d4587839e0a8c10b44fb81e24a1a27ac04b213d131e0d28146898b16a401844018cf6442436143e787f211a21bac3d507a60e1c1c243718bae4dda140c4b90a6e15fa0ebc11722cd05b61c8896c827b16ac2388616820f069c1e9410583b608aa068c2710511033e8c8817080e709ec02fc0550145008e02790a0802f171c9bd4015820a033c035801503ae04f4039806d020e00dc228845302c6005c9c48f851f723b14127871d098a3e3a00bc01700463854245816c8047034405f84dd089a0a040b180e508a6114403580d1019a01b402f816d1f0a3ee4241824f0d7a3ed47c7808909460ff414b914d0e0e1e8c3df84690322064c2928f9f1f6e1b342bf401782c603942298451006e01ac06880bf00da008c00b84d702da3e147dc84290b663dec0e791970e12042e37c81f2820f01a400a806b019e075c9c48e41274a093c3258e36820b033c00a813d01a202fc0828417089a13744b3410583ae033c0358069002a04f403980d1017e041471d81071c82135c263847b1c0e38fc01e84a307fa1c7438987a308c9041e034801500d601cc26481071c0e230c71881831129041e2c48072820b01ac091803708a2114c9c48fb904923dec9cb80e5232e1c1c3848715020e449c035806d1f0a073c14b821908664a4476288c31eea02140819320819f00540eb813d00e60414085844d019e1bbc140c06b1e5e362a067c4530b16033c066806d00d60a0405a80ab02c606340c881931f763ddc7d08f8704920dc41ee83cb1efa0c74931428188a611342c5806d00d6017c072816306ea161c1408fa91f023eac75f84a9049e230c7c58f71052e4534042910e850301ac036805f098e11ec7648eb91d8e3b0c12784a901120a0475d437582c6039401b8581030e196a085c1050b1601ac0348015027a01cc6a18e4303261bbc1f383750216381a1f3c4a900d601a405f8017098e02944618e3b08fe38c41fb8e3f0206060c29384690f8a05ba085c06b00d200540828d43027a075c377858b1c86064c25485910b0201cc01e80df030e042c72283e70722223491b43e780d20054035806d1c6a04f42e184a91a86075c06780bf080238cc9d58e3707ce0b3a200c069002a01ac0368e35027a12a40eb8241042638da085c06900d601b471a805f049e38dc14b912e820b01ac00a8069020a39040eb813d02da3cbc20093a50d5a01cc1278e3700da38d422782491c66073c08586bd09ea0e4446e44f5802a041403580691c82075c9d28073049e38dc0368e35049238cc0e7804301de485c703809903ab1c5c3ac81f2821703bc24e806900d601b471a86e70dbe16347218193021616f49c08837106220d441c410b80d201ac0368e3501a2033c31d810b1c8d041609e801500d6075c039812308a2114c7dc86ad272e039400a813d08a601ac2288fb903ae21bc0828107849e3e3a082c82f002a01ac09e845100da3e142298fb900e600dc0eb805f052e45343838249224e3dec0e79263043219fc21985c50d3a1bac4088107020a20220b6c06b12ce11342288fa6802b1aac039815d00290436330865d0a3d005600a81d7021a148c3f7816d0a9a4f920b6c6ad0b6a21a2086c10d0a4221ba086c01509f601cc080813d10ae1a8c40887d1021a112424e86a70b0201a442e85611d160674710410d802a13ec35188170f76203c0398857105e040409e806d00d2017c23083f7008a13d4434867502da21d433d81d51cbe1bbc2c5810c83ab41e40ea86f3215a20cc27286c682db214c43486750a92005436f85690d7a04369f288650b7100560eb8073082e00540b685f90d5a0574437810d0d570394039803702ba063c08092248d4f138c27b416d8fee160429187f70b0201cc0ae8f2f03ae01bc0358023002e1a9c35587ef0a9a4f9428f842b0b6e13ac94288650d7a38540b6875090cb075c039830b11b91fde039815d10ca1484039815d10ca063c20b8101027a008c00b886f0856215c0a887370f3221ac3fb86a1095222d42ac486b8cf219f49c7886a8fef01cc0ae886f10ae20bc0c78015082e040409e806f00da1a844088817101e1f443dd90790fee21d436386c30c4212ac15385f10f6221ac07285bf08c11fde037806b0d2215a428f84e109ed0056039815d10a601cc0ae84c901da063c09e844f08a2075c034814b0fee384c2418e950c9639ac00a80430482395a00ac13d07fa01a4228844f00da3984039815d105e127408081d700be39ac12080151cad052e01e814a8fef075c039815d105e1324076818f027a12742288101024603340348e1d0b6605443d887310ea607240e58183057e093c46e8e491c1a1fdc46183189c3b008c00b842a802b073c00a8e1b8f8e1192143c24f050d382e29b817a9c13063c07587b086eb02140418087019a)) (q (ReplayFast.packedGroup 6 0xaa413b5401872a0f3a9ffc05b0b6938e60208e38a7fb0b8c18a53fb880a00c2208c41108f11d0614f83630e814b4e34192d2a7f331e41cb8c38a7ab1a5c9ee8670a7774eec9ea53f7855617ba9fac39b17cd4fce1a3811b0ce14fc606180c107a14fa6227845b1ce14f9e34c8f08a7cb0b941738030a7bb0bac9ee4331866219c29efc5110a0a19c29eec2ed006141f633d907ca7a701949e953db857208aa9ebc65109ed4f5662383a117fd4f36099867d22014f1e34c84ef05da19c2730c39b1cc20da29e2cc2b20e231b2500c39714011c8e0338722a78730f41d08bf4a7770e741cd8beea76b308c6329071193932b6652855119594ea608981150ce14e9e9a4917884d3074c13453a587363b129ccc56b02b2147a9c8c6d10ce149261d69248a71f093c2f953898d2a17ba9c3c0c301820f4a9bdc25d240a095a9b6cc370d394da637392d0a6b70ab41e95343a63a0c4a99ec39d07b54cc61198346a64f0d641f6532189a6134406c474182061d02262c6950ce2169c262531d83ee080c018531b888a17da979c4ed25e542e62a892252172439298bc7a30e254c4e2bd86d4a61b080c18c5307a68213f2954d2a90ef54c16169813305f144e61ae9138a6030954993825ea5ff00740158144a3fb01bc8fe52fd80a2051297bc2d3268d41f683e86a09e4f138c18c85b902463c9a44ac59d11294bc615a885ca5831a3c36b52b589da19c2954c7db0a554a6620b86a6a52b0e1495a8380a523182c9a75289872a3b12943c2a906fd4a16261854d0b0949b609988e0a4cf1bac3d2841aa4b314ac925c54d0db14646348919089bf137c3505237803a00bc213522b809e0962913c6750b3a4bc2912c4e32661488621085b8983f19fc33e8c1e927330dc49c869ca43b1a0c362521785a619fc193520d9a3e138c68651fb802a21428fbc2ef06fd30de33d867f0cfa30da8f8c5a303f216e28f7c4c917492f868bc8be0a37f0e041c1808f05dd46de046808f07050bbe17782f1006146be1d883eca35b125407a84dca3231b841d886d8a30f19ec9a951818cea0bbc2d18670a2ef18043515171848a16e28b7c6970452167430385eea2bb0b4417b48fd91fa1b12797c59d1e5d1ba633a86e8a29b182435751398c124462832c60b2189402e36e900a8db70e1c36d86e120c944d67d682fca25f056c28f51158cda0dfa461c2d3025a230c0c4442980b210a2887c5a303f216da884c6950ce143d607593aa8dfb1bf434f50f387a60dfa469c39d11a543be35d817b0709437609984f8a1af04cc2fa50cb80b610aa7f6c2291fd9429e0998f4aa1131a2c338506b825e279a833c65d0cbe17b2832c3b11169418e9a184fea0ab1a341a98342970319f45c050278b7616dc21192c0a04b0e54879502185d2406e34b83468a7314e433850198266269a7decfbd20e9405e0e081b913bd403e1aa86aea0171a1c36a500980a602a2803c2d305ed104e2088412a00b0e1c90e5001870e0ba41d583809fdb1a5c4464fe782723d2a7f2c05301493f6e15e82889e974d147a54fd582724d142fa4fd38cca16d27e7c3c10d261b627e2c201051122d645a86d89f8719ec3408d369f8342dc1bf81a302f5252e00a894a9f7b0b4c8bb4fbb81420a327dcc13925553ede34886709f6b07040dc8a3c9f671a542fb4ef1871e3bc27d8c167156517d62fa86a09f5f18fc1ed4fada1ea1a8a75cceb915493eae06a83d29f531e4433d92a89f4f0d441a04fa5871e4872735c6dd1cd5255600a8954925300544944fa182ce4aba7cfc2b303460f427cec02d003e05125f0d35b17c13e660998f8f85a60bea7c6c67b1f093e2e33992fe9f0f13b40184f85826644027c1c683073a1b127c0c6df26b93df637086d49ef743749164f79873645e4867922c9eef1e6c87a91789eeb17ec9ad4f73a1b63dc686f86c49edf180434e4f5f8c4617ec1e74f57868a3d460d0811702f53d2e3508e5d90221df43e88e5c9e6b07bc20b85b89e6345dc3514f2f8c0e16d236dc3b10db53cae40986a29e4f105c27e4ec18c163b02266c60509993aee1638eba9e473d243228f429e3b04e409989b68beb17d44084f0d80620bc4784c4ef0ce13c1e277815725b13c0e09c813313493c063bf87de8db71b8436d4ef9a55e43748ba4ef1858e0a42771c6070b6d0ffe1ff90749dc30b4c09c91709dbf108c10685b89d9318f43624ec79e763d243608f449d8b188c9894ec3826604e44d74ec1840216ea75fc2010b6d3aee10082909d7306ec5054e91802a221a745d3dd09fd3a260e2899e8db7184c36d4e6b8d0e1b62734c4ad227d399616482909cc70e848b68e61a3021b1272fc39507dd397687784f89cb703a49064e578a1a4c12382c6830e0909a60cb82689cab038489c414b81be052a727c0e9270d393603293169c9303a49834e47833a4a5237bc0e90ded171626185c49c8700fc04c47bd88a61ef2720c19926d938fe2a3933c9c7712ac98e4e3981c6025a40ec4a310392036033880c87cf126c1f34281834a0a02705c1a51c1501ce07980728e3b00f438e48bd8a9222f271bc1a7237d38d615c93009c670e748724e31835647ea713c0f501491cae08b872a8ff703743fd48698dc221a2432c2e310c922fe1c888be8a6b069429a4e2380a24882710c6dd21ad387615890889c2b014c1074e0d8b8e) (q (ReplayFast.packedGroup 6 0x544683a90cf20e14336045808f2199543e01280190281501e06580c701220234a03550d8116023c35a828eaa170e1ca0650d3a1a614ba457c941115d4dd6048808f26e95426334866d0bd9541e4558992aa0b0e3c1c38596a69b05847c8431f8bf2114c18f4f11a69a3c42a81c08f011a0ba485b4ed7819202f4167491b9dae246a4c8c8ab1321540606480c70b2e0f2a41cc669107153fe05e8019214153f63a187c708d153ee048808f0c394ab61c792aca3bf023c04691dea38f454c4504941811e02341c48940901b20348e38e40a95b1a3c2d294ac932348f44c885fd12a553e62179269092553de017802d05e52a9e01684f12542520429d456395563b14553426d871609ec1568385034603620bbc38b02ee09b48fb4177806205dc8df446b88d6158c29d54f58b3e00b413882f1256648cc85b84bb02ee11e2a79c2710716034414794f181e60292a77c37d0ce153b61c881fd051153ae2b9920085b30b6409382f8a9bf3564a6f8dfca9d312ec90c54e7a3121feaa69c45108ae534a6d1c4511b4553962a692c2a9c719d433982290c1953862fb860ca9a7534c6f954df88a237caa6ec5fb17b1536e0808832a9b303a40738dc4a9af46f42f7514f8cfe453c80351c9a392515aa44c47f01ea5222a6ac27125cd534e6f4805b2971534615282971b95533e0e794cd852e0862a65cd59299309246a554c789121092a62c4830859530e244929ea98308ac12a54bf81d24a2aa5ec6630d720324a0683caa977013c8ee54b98cea4772a5bcacb026629d2688c5fb1a2152d634b834aa967169430c54b18b4a18b430c4fdb872e41c41ed82611fb552be95084c7898e14eaa56c62d0bd952ae0739196939328f42ce8607139152a6316886893933afc4e44895912a402aa11d4230061529e316900aa01f1a3480754a58d2215f436c54a386be095aa05c1a528151ee6347862d0bdd1046275841088bb11743dc86a6a2071b642a69102a9432cd47628b30a3570f6414c91aa8e171c2c8cb4e21a016491c71053af8aa24eba9bcc3f908ca4de420d549f87420b6c1b245398a720e12a4ec27107060dfc336811d1c161872a4dc34f24bd3b460c38ed09d9b061c0c18ecc9c1b12ac706549981ba01e2a4bc19101da1ca23c6d071072e1e32a4ac22904ad3c6637094310db13b560c181871da9246e78c8eac91a3246c09c88d09e2f061478b4f19830a3c62768c1831da11d6e75a81851e3d075601f81d51c851c6e3ad871a8eef1d543bb410982120542a49c1e904ed52460d1837b24fd523e01a8986a91b0ff4981548b8a4a05eaa44c4af09b1521e01a8076a90b030406a84d8a9070b6c1b35481834a05e23b5c1d10ed51da67528e9f0ed23a8aa3fc02f005a0bcc2045453a8a6186a8bfc18f28fa45fc0a7547d82ba3a9aa3dc5bd039e0862a3cc47b09b12b6e56d89b3038a2a9aa3bc59d0c0a16da85dc04b217505160258144a8eb006c8505473a54610e4a38c00d28df004c89e546da8da32bc50881bb155551b6a368adf0372290aa36c1c5038226daa35c4ad09421612315c4ad0c550cae0318065065551a603f8254a8cf15142b2853ca4c30d6c102946706261ad493085b6a8cf19b42db47e787120c622d3c5a7088617ca2acc55902de1cec3f3534b8c4617ec9a5546589ba11b424a545f871a517aa31c2c701a13b8e2cf8ee2a8c344e41ae860b272a41bc12b50f1869a43c2a2fc34d24bd517602d93fa89b711fc26d545b8b8e17048204831852e20c2414c68310524392870d0e109ed1bce1fc80470de5469603091a4a3a703e403481ab23a5516604782b101b1515e25183fd086d5156081818d02dd514e13b81eb0c2d51460ce8154a89f03d4257847f014a007c23c544d8b3e3afaa25c59f0c311ee63e887b8a4970e54925544981ce01e2a23c5a52565461e16a9186a88b0e5c450519b8956073c8cd544388c6185a834c4732541252e09c90da920b0b4ca1948a185aa0d9a43dc16522d9212e2269068908f1a2c423884a90df04e427f484b929621bc0dd88a0908f212c423894b037621ea425c69928862414853884aa88719e435088110efa237486d54418cda19941a3532ba6561a72a1fc2db072e0c9a491c38b12454ff6959827122291d960e787650b0d3aee1c78eba9c23057470851af8dc246ba068c38b01a1390e0708e42a08b1514822528d87124ff28a0c191251922563448894843b171c98f91410439466e2e3919b002d4a2e22b803b00ed393e3b1870d00ea001410c401182c2393c22890ad100a0044001928aa87b02149d1543b80b243040a049978722265a31cc68f0c721b5aa1cc1390f3550de1c886bca86b0b54a19c12d26a550c61dd83b901b146be1c391aea85f1544872542d8c3238742fb542b8116024424a5429811a02442a05427885e49a4247542582ae0d1aa11d3dd27cd508633386690241507e2d181f904460bac0f643458cda19941a2541d844607b2a0dc347068a08941e854198e761c22a0bc5e70ce127a61cd89e8a82b1a5c2f954138b4607ec2db541180b205129fcd3f9196d503e286840ca56b1a6495a4bc7977a1a9c5e350458ac22272498c931208a387a784c6951e115036046808f07094fee04893faa81706ac1c04b03873a0e6c581540987360d9a9acc4eb26b1501e8bd853ea80b0aa41578618a807) (ReplayFast.packedGroup 6 0xc8410b800f22b103360d395a8800b546c75780892b323a8441a8eb32b4a062c06680c71aba139c75b87392276465c03a8eab1d3e00cc002840321261a5428185bd0bbe19c489e938105de0a7475293111d451ce604495991d4201940c580d501821c1c386915b0e5a1ce498c87551c9a0a7414b8ea9034e068cacd8e9b1d3a137497c85270b0205c43c681caaa37102cacc8ea10bf2035421790b10b7a546c755803b08b201e43839127228e3a8c2d286130bdd546e217847b0b4a546aad2c0d5018202bc41a8eb3094a3abcad2845928f23aaaad2d5ab1d6e02bc41a8eb309523ab4ad28707094a3abc2058079006600ec755847b084d20d6acc8ea1031606a40d58e9b106a3aa2ad2d1270e5a02e4acc8ea12b4a16f48a382191d46003cad888051d3556c60d48eb3094a56b63098eaeab4b1cb405795991d42062cad68ea92b4a3acc0d488351d3556b60d381a31d364be440255a5894a10bc7575599ab4a56640c5816101ca3a6c75381a7034206a411e822f046a3aa474e8eb31d6a3a7c7528299010a00e42878ead08a612a48d25555aaaa3a8aacccea704765664ad6872d2b5f062c0d381a31d364be40a855ad8e0e5694ad68eb5047208cc75294ab1d3d56b6acf95ad01a6039c03d919708a63a7c75681052b4717a4ad18eb6ab5b550c74f959f2b16381401c831d01ce01d4383872d2b32566e0d381a32b363a6aaafd54f1d511faeaaf8eb48a2f56ac28b8eb51d4e1fac421c23d1d411faead581611d3603940c58061034e3aa415381a11d3a021439387eb03523acc360862b0b8e569a28bc5171d42210cad4c1611d35210e152818b01ca56a442155ab895612b4ac08eacab53114cad3c50f1d595696ac58e04ab473a9c11a823d1d4a56863218eb4ab3f564c752559daa7e3ad2accd5932b31566e8ce8e9cab33565475255978ef21dcaacace051d520f6414c80e50e17550c3858e9e8a2f145cac9c2351d4d145e3218ea489cf018415285c1227a1efc00284e683cb0a8475b82951d4a145c0f2559188a602e4056829307fa56442de81051d3e00e49cd8078ab2302b494d80392ae9086e22985c30435563e24d83f908c9563611b86451d49562e11d8ea68217042c3af5589849e3a9aac3c4592b0b111c2018eaaab07191475b55818a0e3aca10fc19b00c60c848d3914522b21d84007821ea34f002400591a6a32b021c0e993808e670a4c15582ad1d423aa40e98321043e1ccc8ca5577aafa072a19dce9b06763aa228bc5d91d6a031406080c3017a145c70280f92ade3926aae8eb08a2f17a475685d91d6a036c01c845300f21c1c8b0851725da3a9228bc0fb1d62145c24e84a11d5a17a475b451781f63ac401c85bd0a2e3924756451781b6018404385e91d6e0a8441087bf1d36064cabb41e781f63ac424e849f2aee3ab20f2c0f71c0a00e407d8eb101b6030c0c781612b023a840f285172b05079606d80f71c0a03ec75895811d4205840c780390186079c75681e52b0708ac18e938300e9079e07b8e0501f63ac406d801083cb036c07b8e0501f63ac4ac08ea103ca079c6ae850c8a2f357424e849f1d5a145c7595581810e05840c7829d24c620849e4831d093e12847538ea91d663adcabfc3e11c6155f60b0957b82b63a6a8fac2950e1647d41325579856e3574015811d2af219c49f38695045555e601582b70bc2553c11555778a323acaabacea7045e3a7aab9c00f043155c6228821b0b7a18eaab7c06901ee0362ab6c4510b163ac2ab5c36102f155a60c882990f7d4bd6043829f2289470e14b829d1d4a470c751440988124bd219bcea7066e3a6aab3c44f2acb441475a5563852e127403380ef018a130425d8eb31d5e02240c985830f7e1f24ab1844900463aaaab1c49d099d558601c955aa3a712a48e98eb2aabf0944752555d8c9a3a92aadc0e900f155667529557849a3a9aaaac6131d6d554e19b8ea6aaa312ac21e554f86663a9a9e5c087279555362858e9aaa8f5524aa3554b8026005aaa4c0ef054a114470651d3894612747578eb10122474a421c5c11086549aaa3ce052a8b091c75348438002002c4215543845e3a9aaa0cea52a82190475a5541853603bc2288e0d1d4254fe11e8ea6aa4b0aec3699524aa7b045ca9dce9d033254e62858eb2aa6f06343958e9ca59b005c756510584a63a9a768c5c707ee12ac21f4beda59a22822e7c5d50b9d2c965108abf0372323a45bced1116d2c5e6198cb3072e31d2582cb0517f60e846214b05873a0e6c5f6450d8a1a140c3384b0396062c1458b83a116692c0e5818b15072e2c9228bc5130a2e4412500c9e9140228424fac10504bd27a64f489f4a7f34eec9fc5535a0ea30ca564c38b159154ce64d8aa902722e82a98d06b146154be28e8670aa5b54b4a978a550266293aa97c12d025e2bd2a96c9c5133a04e44dc415382c2054a975c3f725d554ae7018df30b8e36e2a94c0550cea531620294c4aa4f0a9438f4df5aa4e17042e18df4aa4f36ec2df8db2a16f0154a5c4ac9a16e068c1bf4a7393662b240998a7293d327a44f5506b9e3a41ac53b55258cda18441ba55238afe501c06c5521823a05e2a8fc0f924dd4fd61ce93f49847308c632839719394b469688142aa3b11442248e8caa3725e42125519803a00bc215551784520972a8ac2051dc5544e271812f09f1))))) (q (q (q (ReplayFast.packedGroup 6 0x5634702954108a208e437885bf1d6910e608d81190056357411584391d5a174e2f185eb0ce110e66ae811b023200ac11585e11d6e16f408b8e9d059645fcac58e050ba612ac07680e71d623a9425784b304723abc7598eb507fa149c22991c10871174eac585d31c0945fe6ae811b023200ac11585e11d6e0084012800501b245fc702958d01f23ac28bfc0250042001406c80db02360464015822b022e3a7416585d29c933ad4717c2331d3d174e6ae85e11d6e12ac2de80850d2a19c42e98eb508a654dc37842cb8056357414982cb1c5e3adc8ed822b1c923a6c08c811b0bc139260128293004200147178eb700560b2c8ed822b0c5e03642ec8eb5016a03fc8bf8e4923463812724c23701f239228bfc025052600840028e2f1d6e00ac16591db045618bc06c85d91d6a16f48bf8ead017202b439b90ad0f6e1c34918928b889e10f2918ceb101f238140b0845300f5476e16595931d4a0a64aaf517f859635748bf8eaf23b638bc75b51db805638d430793c69c5f38bc165517f859645fcaaf82ed1aba0a9c14f8eb71d4618449f351d786f63a728e1c021004a03e48eb517f88c60b2c149802b045638d49474e2f8536567a3fbce411d5d1d0e22895671c0917862f0941685973a8414e8ea305463aa4165837b005a0094010801b05de0a9475b802b1aba18443a18eb309de3c3428d81208e873a8414e8ea3054a3adc3098eaf05463aa4165837b1d3a0d8401087eb1d6202e405a80ff0b06149c72093ef0e850b2e75082971d4a001401282930fee0a8c754802101b20a7475182a51d6e00ac6ae90c90c220b2c9e383ca8fef008475087eb1d620a7475182971d4a0a8c75482a51d6e02b414980ff000a35742608eb30fee38bc1ea83d1063a0bb41eb83e10c22160c9f9833f22fe3a6a717c2a51d6e12ec75784bf1d5a0ff42608eb3053a3a8c1518ea9017203fc1b0837b1d3a149ca7e8e408fef0a943198eb68fd70a9475b8005096a470a3d9c6d50cca185a0ebc293093e00146ae81d7066a459c74e80ff023213bc28785111d5a19c422887eb1d5e149ca2b87af0f661cec3d38e410abe0d8435f83d48fd71fac752860f1d6e0a9411a8ea08fd70a6c14a95548d9b067ca9b83351d51145e0cd806301da1c1c00487bf05460a64acf8ea089cf00e40d4c22d1d3d062e2e182531d690336157916a8163445c366400589ce145c70280cd000a3ac407681a91d5a5664750818b01aa030424f920521423a7c00f804f088e3aac2de845501624eac3f54517819a001475880ed03523ab4acc8ea101aa115c22d8eab1d6a424428385bd0bae143c7598eb71d3644ec28b82a5043e50f475481a31d3903360028eb1019a127c273ceb3035213962838eac819b033470280051d62139475481ab1d66160c07684e701625664750818b018248148508e9f009e073c755913d054a3adcaab8e2e89cb001475880ed09ce06a475687392b323a840028eb101da02c40c582a323b502c60028eb101da5664750808501623a740d081a31d36087c75440cd800a3ac407695991d420334042800100123a740d081a31d363aa40b087f709c903360028eb1019a1c7e3238eb4819b001475880ed03523ab4acc8ea101aa51cc75b85d721223aac38f82a31d5206ac0668eb32516160c918471f800a3ac407684e72b323a840c5871ea8e7001475880ed09ce5664750818b2a4d139e2de84e728e63812aabd5991d420a74a8dc6131d4538be0028eb11d5e0fe42678e2f0f9551ce0d48ead01aa03042238771803e4282273c5bd03523ab40c580d509ce111c21784031d5e3aac044877089cf566475082a3042a3aa406684e72b354c6604380892b5a3a8a3b8c03b234906a60028eb10ee23a6c076849d03423a74042818b2b323a8403281a71d520a8c3df87c903523acc2c193191c0a11442675319ab323a8403280051d621dc474d80ed093a068474e80850316069c75482a3228a450c06090a1009e3aac847c44924751dc60028eb101da1274acc8ea100ca062c0088e0526323aa40d18e9d010a1dc4847943d228a450c21e844f27a63ad2847d5991d420a5c75280051d6212740768011211d1dc60028eb1093a03b40088e052b321dc475053d384a651f298cc0051d62127407680111c0a566475082a3043e1dc62e19564800b1dc47528005211f555c70247718182566475082970ee23ad40028e052142481400f80331d3e073c847810b0431423e2de85c3211e3ab289dc4a922763ab23b8c005220a3812002c7711d52069c0d18e9b25f2001441ad0ad100900160028eb50ee23aa40d58eb3019a068c07293191d5a44ec74e80852b323a84032818b0e1a465c74f8835017544ee25684a51d6e44ec7574835ab323a8414b8834a6331dc475481a31d3a021407281ab1d66069c74d92f9019a001475a95991d42062c254883327a642b4752870d232e4c6289dc40b06e11dc689d8e9b01ca068474e808503523accacc8ea10546001475a806503163a9c2878ead09521efc3b8824f0ee63a9289dc1612b323a8419082a3000a3ad40728eff24c644ea98cc2451d3d44ee74f8835848a3a92002c0e52b4a5664750818b000a3ab42e1845328e60a8c75480cd2b5e139e88d807a800b566475088351d6656940c5951b1d5e022400280cd1d5239343b084e70e73143c74d44e78546) (ReplayFast.packedGroup 6 0x12d475a80d9246203e43838e050e5a468a2f5c1650a320adc37885bd02363a6c0ca808502a23ab403182cb093a17ac3948eb70f6e17649458eb48de3054408d80eb0ab63a9411c84b68a331464ace45ed82363a6c042819501fe0b2c8ac451982ca0544756811b1d36008401280050bf212dc15c85190932127406c8eb101f603e47528e0502c2565228cc11b02a205942fc84b70572156c2de811b1d36065404281511d5a0b2c753823b233e381225bd4212a1217b4335812082a312dc0a895a31d41054608d8e9b02a20674ac04151805a0094010801b02363a6c28c83211d520b2c25b85bd0de21d8c18e80051d4e054475283e107960bbc4038eb101da4f2c75192e90bcb13bc090415182363a6c2f28e05096e16f416580ff01d6058472790ad02a11d8e15682b31d4a3a8c07593ca8bcb146408d8e9b0ed61d8c00284b70de2046c74d818f0f4e470c75880ed0b7a3574753824d048e094c7528e9f1d6a4eac32180851d6e3a742f285df21a91e9e2de82ad044e0acc7528ea11d461cf607591948de31bc4702851902363a6c39e876b9d520c843b1d58b1d411cf63788e05093212dc0108025000a1cf406c92fb057652ca39ec0f90a0e3ac424f8eb28de3046c74d8161015e02dc25b85bd02363a6c16580ff02a242b47278ea10bd256ac75b462b9d524bec75145d382363a6c0108025000a174a25bc02d096e111a2e9d24701f63aa48de83211d411476165906f1d46021c8d244b782363a6c16580ff0036031424c84bd096e12c47598eaf1d62067404480ed0f62428428dc1611c09146608d8e9b059603fc28c8499097a12dc2588eb31d5e3ac40ce808901da456228cc01b0a323ac428d908d1c09146e28d8ea5005a13bc223811b1d3603fc2838eb3033a0554856816101d616f408d8e9b059635747278ea10ba617a408e8eb71d3a12b4a1e451b8a323ac401684470042009400280fb019a44cca594519ab0203b401684470b7a13bc08d8e9b059603fc6ae819d093e456404291a71d3a3a8408e85d28873564c750433f8e7a1d840e9816f8642085a08dc2cb01fe357408b811902363a74042816f2a7a0cfc75b82af05760ad415c8ea51d523a8c75080eb06c6019421c8ead0a323acc3b18eaf1c821294892443982de0cfc75b82b91d4210e415a8ea303a60b2c1578ea50432170c75a82bb1d523a9c08b8e9d06c603ac1248e9f07b21daa21cc16f067e3adc15c8ea1022e3a7415d8ea9056a3a8c1b181d3059649da19fc16f067e3a9415482ab1d463a8421c875f0a3616f48a3451b88721d7c0b7833f1d4a0aac75082a91d46074c966816f01ae478221cc1171d3a05bc19f8ea5055a3aa41548ea306c60aac75081d3059649c219fc33f1d42045c74e816f056e3aa41588ea306c60f64075876b0c86392219fc0eb0a163acc256953d00ca045c74e8085059645fa134c269002d065e01d958482df569c0b78eb7004a0084002819701b2036c21c8ea1022e3a7404282cb0b8e12ac0c692a3217d09a6009843e82df0cfc0cb863b1aba001408b8119023605bc75482691d5e0cfc2de927b0a363ab2134c60f0c2609a4338451b804a0084002819701b2036c0b78ea908723a8408b8e9d059603fc251953900ca02140cc913101760c7439f83d506c2390219fc025004200140cb80d901b605bc75484391d42019408b8e9d010a046c08c82cb1aba1afc36886d30ce23acc0cc860f1d5e129429380bb0f4e157a134c6d1067e0dd20cbc1970872045c08d80ed0ab63ac425984af0a8609a4234c0e51c0909a674e80ed1d6212bc75784b31d66149c2588eb701d63a9413482510be109a675080ed1d6212c475685c715a606dc51b419782de3aa40cb8ea7066a54da0cbc49908723a8403281171d3a0214165801b0e4e4514394911722861f1c0cb8eb704d212dc2578ead1d62171caa580c50ffe11a2134c1171d3a10e41348ea088d3428470242699d5e126404282cb00ca1ca43e382690a4e3acc25e880b1d5909a624c8466832f126425f84c109763ab4759948d1d5d05be21c8ea100ca045c74e80850596065c0b7855b04d2126425f84c109761ca47568eb31d5e1f1ca46426982de045c74e84391d42046c08c8d5d04d216f428d84691d45146e16581d324f111a6308910884d305bc234855b022e3a7421c8ea10232046c37880651aba146c338861104d111a60b7855b022e3a7404282cb032e10e475080650232046c37887290f8e18ac39f80ff1aba3acc8e08eaf0a4e39041b18ea30c2219c423483fd0a3a3ab28e0ce9d00ca184c134c2691d451bc66ae86f11d6612a42528ead1d5e1d8e307952e8de3357428c8ead2382128c757462b805a046408d816f022e3a740cb8085059610e475080650ab602ec24c86f11d661d8c6ae862b1d5a128c75791c10b7a451ca8d51c18c76183c3fec6cf0ce118ae6ae862a8de335742548ead0c5749ec9bb455b8042009400280db01da036425a8eb082df045c74e819708723a8416580ff004200940028eb70de2036c07680d91d6212c42598ead1d66171c360816f0ffa18aa0b7c0ed1d6212cc75984af1d5e149c057873f0f4e05bc0df855a8de33adc08b8e9d032e10e47508065010a0b2c378917fa28a450c2878ead0b8e42fea37843e8de3046408b84ad09563acc85f8eac8873554c21c45eb8956)) (q (ReplayFast.packedGroup 6 0x3a840a88ead02363a6c165833f01560f7475b85c7043e3aa415682b31d4a3a8c32291471d621d9c3db931f1da23abc8458eaa8157035c1588ea104263acc0a88ead02363a6c07f80ab01da03ac7588ea50ba60abc15481551d6e3a8c39a85c701610f761588ea102363a6c16580ff05760ad47548ea303360c848e5433f85623a841098eb302e23a7408d8e9b059603fc29b8eaf01120cfc1ee8eb705763aa40cd91b287bb05c474e82131d6614dc757852505623a840a88ead0b8e4c8a19fc0d704263acc08d8e9b01fe02ac07680eb1d623a942e981550e5e1f041ee42b1867e0ac4751808705960aac75280eb02363a6c03182b71d52066c8a2873101fe1ec4402947d047638121eec1711d3a054475685250a6e2074757433f84263acc0b88e9d023e047408d8e9b059603fc0158d5d067a0cfc75b85e1263208ac18e9159033655e4754433f867e563470281511d5a564caa0433f84263acc19e811b1d36008401280051d6212cc06c818f01f238140b082131d6605c474e81511d5a046c74d82cb01fe1ec43918089089a3abc755853721150cf60108025000a036c07680d909663ac2109c2131d420cf4075959e867b05c474e854d07ba0cf418e802b04263a8415b822b1aba047c08e85e1096e3a8c04385bd02363a6c0ce81511d5a018c16580ff0f621ca43db843d067e51f225bd2e922e61b849ae433d84263a841ee82b702363a6c0ce81511d5a05c474e811f023a0b2c07f802b1aba514439b87b7096e45640438089001a3a8c757843f0b7a08ac30a833d0ce112de0a88ead01d6156c28c8ea50a3a3ada1eec2131d4205447568021004a00141ee84b701b603b40758eb11d4a03341558eb70a3214762df82391d6912de75484b702a23ab407f811b1d360f74a2887370f6e1cc41098ea1033a05c474e811d00c60b2c015915925ea0034751843f056216f496b822a896f0f740a88ead01fe046c74d94510e6e1edc1098ea1033a0b2c11a833f1d4a10dc075800d22b10f761098ea102363a6c0ce81511d5a0b2c18e95931d4a3a9c075823b045e0cfc7028e9f007201e4388851d234a1edc2de93b6867f08f411d8eb508a63812109c2131d4a054475683dd1d6e171c08d8e9b05963a9c25b80e5067d12de0ce826887bb4c641098ea5055e156c08d8e9b033a0b2c07f87b102c251f419fc24d1c09084e08d8e9b033a054475682cb01fe03ac19f8e0504263ad41ee8eb726324f4c3d843dd81d6046c74d819d02a23ab416583758b8e09a219fc0eb02363a6c0ce81511d5a0b2c13485c71d6e4c6408d8e9b0596067407f81610f6109a69519471087d05c60b882691d6e046c74d808502a23ab41658021004a0014157855b067e0364ab780fb1c0a3ac40b0849d27450cfe1348eb702363a6c0ca808502a23ab403182cb093212ec25a87291d5e3ac43db833e82e309a475b811b1d36065404281511d5a018c1658ea501d617ac39487b702e212ec25a8eaf1d620cfe1fe8743086d05c675280eb02363a6c0ca82cb010a018c2f587290f321c848a484b71d420cfc75383211d520c740b882691d6e0594a10802d0036008401280051aba17b475986f11d460dd425b8ea103a6046c74d82691d6e0654165802d000a357435f86cb0abe157429285271d5e11e4132836107960f7435e858308fa3ac2378c11b1d3635740028165284209a475b8ea502e20cfc18e84b71d420c8475485ed1d6603ac0ca82cb010a018c2f587290f321c8439d80ff0de21afc2af85272b591bc600283d50c260d843fb45ed804a0084016801b00561b4ca928f0d07a917ae08d8e9b096e3a8419f83211d520c74752817104d23adc0b281511d5a00b400d8021004a001425484a31d663abc369861306eb0f541778374867f3a940b884b71d420544756811b1d360cfc75485eb23a6200470245eb9d4a03ac2f645e5a45e3aca19fc17101d612dc750811b1d3620540a88ead02363a6c0108025000a126424e80d91d6203e477f8e0482e303ac1348eb7096e3a8408d8e9b032a054475682cb01fe001415d82b51d523a8c1908363067e17b40b884a9093a14947598eb10c6a162c8b44269896e3a8408d8e9b032a054475682cb0b8e12ac13485e51d4a03ac2f583210ec63aa22f2c26902a23ab425b8ea10b8e046c74d82a90e663a8a134c1511d5a12dc75085c702363a6c07f8021004a00142f2826901b603b4075851901b23ac47528321096612bc7548ea71d663abc1f09211101909a60a88ead095612dc75085c702363a6c0ca808500c60b2c3938729222e1edc13445eb82a23ab4255811b1d3606541658085096e3a842e391308bcb054475684ab096e3a842e3811b1d36065404282cb063a44c428cc1511d5a046c74d80ff0042009400280db01da036475884b3095e3acc7238eae896f0544756811b1d3603fc01080250056001425b851901b603b40758eb11d4a0aac8de80cd23aa08ac2578eb71d660c7411c8eaf1d6a16fc723451982ca12dc28c811b1d36065404281511d5a0b2c2f28eb71d4e08f411d8eb51c0a16fc8cf45e5810a046c74d81950596059425b851901fe00ac15c822b063a456228cc1511d5a046c01584ab1d6e0ae411582ed0bc912de0b2811b02a21464a9f84b68a3317ac75881650a320adc378811b1d3606540a88ead01fe008401280050bb2) (q (ReplayFast.packedGroup 6 0x3ac7068eb702360ad42e18ea3228e1d9c89387b70e0e10ec00394488677086c75880cd02e23a8414b833f1c0a03ac74d833b0b7a0f7475b811b0a2212a405543dd819a05c4750829701d60f7219dc0cd02e23a8414b80eb06763adc1eec4ab06e90cee74d821b1d6203340b88ea1067e381408d85c308a621b44188825015702ac75942819d5611ec26b421b886203340b88ea1052e0cfc70280eb000a552419d8451093a3adc37685bd04363a8c04782b501b201ac74d843d05020f7221ec19b08d23aa210dc1711d420cfc70280cd052e127407584510dda16f4aa48eb708620cec10d8ea9057610f42348e9b24b60234a9d4469833a179221ec1711d42021c24e833f1c0a1144066829701d60f7603091b8843705c475081d3010e127419f8e0508a2033414b80eb00c246e424e833f1c0a114406681711d420a5c10d82170ece449c3839449000e49ca10dc19b1d360c74a9b419fa2c24bb20b8c17105723adc066953f2b4105c6036800507ba3ac489b8eaf033e05c4756419f87ba3ac403680050962036401489911d6a1774934417187ba3ac40368005033e3acc25980d91322046c75b8eb50966033419f8e0509ba55b40b88e2e833f0f7475880cd067e381400880050436114c08d8eb7033e0ff4251829b01d6022419f8e0500c2386c394421b894602241ee8eb100da0334075833f1c0a086c75a811b1d6e0a6c0c991a5007238ba0cfc19f033a55ea10dc0cd067e3814002899101b212d475b85bf053644b410d8ea687bb033415e953f2aba3ad210dc6cd033a3a6a066c0cd1d49065e228955a819b033421c8197132200142e085c31d6e3ab415791fc832f0cfc702819700da01bc0728ea11d5a114c75382411d3e073c01c80790e0e1eb48938219017210f20cbc21b1d6e26442fc833f000a065c28c8ea10be20f7489980d91d4611a41568087228e3aa43b085072b5639347594519832e264419f8e05000a46f42228ead045a3a7c0728518832f065c21c4519867e3814229803909324a5a0cbc21b1d6e0cfc7028005054a0f748998ea308d2451c8938707032e3ab42558510832f0cfc7029587067e38140cb807887bb0a944c8833f1c0a001406b849907ba144475688070c823ac2288c4530dd90f7619f84688437264419f8e05000a02bc1578eb101b203b422d8499097e12ec7568eaf23521ed43db91170e224a6c01c8e9f045a3a8419f8e050022001410d807b063a55f21d4c29b22890cfeaac833f07ba3ada19fd1051d6a2644034833f1d6203e400283a90962036407582bd056a0aec75483d92a8a1da225bc31d064255ea19bc33702f10ea619f8eb101f2441475a899100d2001475683a907ba3adc25a80d905720ad415d8ea11d463aa48a387610eea1dca1eed1052b410ea607c91051d6a264403480050b8616fc7508eb7057245aa19fd1050c9a3ad219ec49f2b010cee7568ea1067a3a7c19d9582867b0a5c03380ed0932551c75b84bb09823abc759808907fa1d0c0c99145228610da19dc29709763abc2608eb30e86022407684992ac6381401c81932349067e0ce819f06750cde1b083a88663058419b42cba4a63aca158c0db00f1062e217861682e300e414d80eb1c1a01e4750870700da4584002829b25da383475194591d41046e75a80cd1d4a3a9c08d823d1d42092407c8e051d3e12d435681710426062c75642818c26022475742138bae42441b8860d081e16e20c5c6ad052e03ac00880051aba062c2de860d0b3e084c74d81611042465c00492288427056c28285110661062e0e7829701d600440028219224e1c1c8cb81612afa3a6c19a8ea9032209a20b8d13b1d6602acaa6411b9d4e3ad44218eb5019a3a9475382530492381474f829701d612d400884dd0b163acc89d811b1d363bfc4108ea902ab021c0428ea3262a3a7208dc4b509ba1364032800500d6055475182b5023505560438011000a142c0ad8eb3063a44ec0c9915e82a3100c1b8411b917a0362066d5891d6902c683f8e9c815f03ec06640ab9c0a058405780b7017202ac03680b11d423a94753811b1d5255fc18e911c823702bc05b806d019f4f2475040ab819e001405582af23a9033e0088027003200a404889911d5e3ad42518ead0bae42a2058c02102c202bc05b8011000a01b40378ea11d5a200477f84a3002a0c747548eaf00f638c4369870d07ae382c1ea875525f23a741b095770b0202c2055ce051d4a02ac75080cf1d520f647028161015e02e438540cf9c0a02ac75084990da6162c06782811d5e128c75685e92431033e00286d300424be474e80b106c2553c1ea40ab8042058405780b70172004400288011dfe0c7475486d31c620f541eb836101564be474e80b10b0255dc91787550b7a393a058c0b70ea214940678804815700446ae83791c163abc2518ead245e14d493d402185720aec7508eff1d5100466ae81511d5a05c474e811d023e004425584a90946127475b8eb31d5e3ac430786710d9e162c140401182e23a7408d8e9b059603fc0108025000a084c75980ab01623adc98c84c101b20044758916301f23a9470281611c11004605582131d6602c475b9319067a0ac475081511d5a046c74d82cb01fe063c00882690f6238140c5947c8163054475682b11d42171c1098eb301560cf408d8e9b0596063c13440ab8562) (ReplayFast.packedGroup 6 0xc05c80b501b6139c03a87070a2e4ec2004cea70006001c05f87eb1d620a5c752824f0e3d001600182991d520a54751829b1d6e0a5c750954f2105000e004833f0162001c07e800b1d5e02ac756800d1d3638140028ea100061c1c3969127085e16f4ab988048017003474d833f094e12940104003800a3a840068e9b067e38140b080b1000e03f405b800901563ab406d80750016000c75590930b7a20d47274005aaea003474d833f1c0a05840588ea5016e001c06d80c3000a465c383870f22c21de40668ea30ee6003c75440cd81623a9405b800901563ab483790830bba568475b40b18012001c07d80b11d6102de004831d016e3a84058800d1d36001c19f8e051d6203ec4008ea4816f0c7405b800d1d36001c06d833f1c0a550c74f81612706465a058c0ab067a3ab2055c00d1d360cfc24e84ab09523ac4010c0ab1d6d004e17187e68013002400680131d35003e0e891f480130024007801102a9004e19f851a801f003474d8007031e036c19f8e0500c24f42004c00d1d36001c06d833f1c0a3aa40cd8161019e567c00380db067e3814030800d1d363aa40cd8009228a1d8439880131d420c840b7800f26cd004e009800d1d363aa40cd833f1c0a018400380db00121efc383800b1d56008401980391d3e076c00380c3017e02f419f8e05002208ac2de803127f6100c75782331d5a44b475a40218026003474d8ea903360cfc7028061000e036c0048011000a55f4895400b867e381401d80208013004c754800d1d36000400580091d3e0084383912702de550c7504021800e036c19f8e0500220014abe807480130cfc7028009001a3a6c00380db02c20c92009c00d1d363aa40cd800701b602fc19f8e0500220c740098ea10042021c04480091d463abc0f180b11d56517474f8161029e446c8cb40b180420024000831d001a3a6c0cd800701b60cfc70280b11d4a03ec758845702c24c9403b40b18042021474e8009063a003474d819b067e3814008800502c2053c39a83f1066d008618e800d1d36066c00380db067e381403091450e6200840068e9b000e036c19f8e0500c200440028eb101f63a948ce91412ad63a72010c33f000e130cac980fc8027001c0068e9b04223aa406d8011000a1a6440a834b1d3a0ba40bc400d800e036c19f8e0500c20044002800d01f63ac400987ad02e20084abe83311d4e3a8419a850f1d523ab40c882a308a2215a010c1710026449c003800d01f63ac406d80c501860cfc7028d5d00420c7434c80b11d420b3488980cd1d460ba40c682a505463adc7548611078219c4ab885151d5906360588ea10026449c010831d22263a8c003800d059a033434c817101b60cfc702806124c6085c74f800b04821efc446818d23ad05c600381e7001903360588ea10026449c010831d22263a8c3f28007001a03ec75880db067e38149888e9f24c6161c0f380b5054a3aa475b93f10da61afc75985830ab902c6aa98021801a10e4ad380130f5a001c00680fb1d62036c19f8e050022114424e8e3b28ae3adc75786131d460a7439181930595004e00684390e0e001c00680fb1d620cfc702850f0a163ab4759849d032600841518ea703ae3aa2006d5a71d4a02c47508297019a1c1c3d69127001a05c41408219002610ea0b8c33f01fa001a006c0cd0e0e3a940588ea1052e0cfc70284511d620a04285800d1d65033675280b11d4254e414b84a90326008600380db067e3814030826905023ac4228802081630044002955302b500868dc8001032d003625487ad000e036c19f8e0500c210fc00681930f7d001e01080071d5a086c10e402180423a8c04780b11d62001c756806f019a00140b880d9056a560a0b8c0cd000e3ab40588eb1097e560a010c0b11d6200840038ead019a05c47508297067e38140758061010e4f2c8a285bd22b60534755840326ee560a0a6c03b08ae556a058c0071d5a12c4037833f1c0a03340b88ea101d6001421883dd25f63a8c05885bd21263aac01d83750f86456c3b08075029a444a1bac0071d5a12c405885bd088e0fd41ba8eaf00421192058c3751d5e001c75684b1000a01bc21883dd25f63a8c0b88ea103a6008406682970022451c3af91490f8209941b084670a4a05a4058443186ea3abc04480071d5a12c4010806f019a05c4750829701d6001421e93cb086218aa21ec0cd02e23a8414b80eb06ea3abc044833f1c0a018401087290f8e001c75684b10b7a111c1fa84648863008406681711d420a5c0758011000a12dc89843dd83223aa21bac0071d5a10bc2de8171000e3ab406683751d520084750829701d6087c39c4375800e3ab4258802100de03340b88ea101d6001497d8ea3085e16f48ca850f043b141c74d819d1d65008610d8e9b000e3ab403780cd067e381400295ab1d6e0874759849f094a3ac47578021226d087600384e48437569c003c21b016e001a10dc011000a086c18e957b031e001a0a6c31d002200140a6957a8437086c758833f1c0a033407581711d420a5c140851102363adc376844d1d560874757833b895e51e2140c5c70501001e19d806b06ea128c2548eaf000e3aca1bac21b1d6203340b88ea1052e03ac13483750503170c08d8eb6800f086c75884b3067e38140029137000e1134ab68280800f086c75880cd02e23a8414b833f1c0a)))) (q (q (ReplayFast.packedGroup 6 0x14845bac9d503762e6a43dc391071e20a45ba8ba307160c8c411c68307421aec41186a10a9a204444e878f10f52dce1af89eb825e3cea414c38f07160e4419184eb0d762dcc1c7882917fe29ec4f5852103762fe2414c38f07160e44191882917ca148465b93bb17812f9635d8829113a05941c88143071e0e2c1918c2517ca1a2c9aa946d071e45b43c8877f01622a943cd8e498ba604e450248298722050c1c7838b06461aec612852510522f92723c139134920a62a6838f105232cc720c59f1893182c75f482985aa0e8487288270f1e45b487288270efa20a490a82f897cb0f341af8a0f196e4eec7024bc1871e0e44a998bff05aa1aec44e8165220e520a5b9cb7314f63f9c5fa4b738cfe1a847158811101e1ca43c79079074245b45e090e486471aec612832318922f943418b87151a0b4c4fb9433213614840dd8c4086470c8c5b94e3b94c638c60e08b8e96e72dcc4fd81c113452dce0e281b915290c8e1e6852106be0c8c5b98be917de38be70d8f4a86470c8c5318ad38372274a191c14305a6386c7828f3b06460e745698c789c37386c54881331345386e09c812d13f117c61cb82db0be238ca705c6910db2068c2534e059e7605747c8429f85460a7c7f44d5d85860b24a914d29a0de08ac15c944a9a3b183c29d4d07882e0552681c39b104533b627585730d8e1a4436c8fb70346548261cc5730d224d54612c50b22ae227258bcd151fce2b92582cb05162d2f060b292c897770e6c4504b938af64c22569d35317252a9e1d08f7294e7146c2a04a37823a05fa516c3a121c905be151816e82a7063c0a94a01889e5472237c46f154d27d61c5949c93d3039c03d498388b655824bfc0fb0e69215e24e908e908703ec928446b8a8a11aa41ac0c729791ee62d287b890630374a43482f806a52622d3c6950b4d136e25784da904b060ca2a47e78a921f9a2c3c6df0b0d06060d08180902b182c930480d81ea530a402c2ed27e51ffe1dc92f08fef151487747eb8d324e623f3c6e726c51c06380893e86ef27d412e419580ae43aa084c195021105ee035808f03ba043c02b80312192069c1bb817b223d1f0e02a94c487c70f7c1f186bc8f4f112c97546678cce20ba3ccd3a120791de62cd92668eeb0d442ad47738a8e42d21bec37d1f760bba3b5c6890b9208bc9c647698a9247aa3b1c2291f4d1d4633a90868e87152495d473b871e0b1c7e24739a69a39b239bc08300c203749e04735896a1372399c75f0e2a390a394cc9d02722aaa393c62d251d1c8e08c82f28e3f11cca5784f3028201640288e3e8e23187430b82b50c751c3604391648e17016421546f1869e050a376c59d22111036a7b840c8da709d40f642fb85aa0bea367c60b27291b367bf81611cb11b2e15b822a8cb7182c958464185b6202231bc5730c5713ac9614611817e19ac83445f19052209c3be878f0f364854a0445eda69243b205bc0b70bdd17ae16683f28bcf4b1c45045e5831e07222e9c12d02662a7a05cd17505fa04b40998a9080a7167c05f898b1c7e014c13f80b88b131b941c693268b0f1a3c2b6855f8c6e1b522adc6e107d914de87b851d904e1e3c3ee90fc8a3705e40bf81a50a75146602c8f9d0855145e00e802b02811456015802f246e409c215451180b248d2273c609201d139653984e5025e04e44f144e5945a04b45e044d7a7ae1a82263c6e726bd12de34786d8894f480c36c4469872e0e846444467895e11e221ec4a5260510ee0cb849d273510e60308297225510c608a8f8687e30e2c13894f51f810f761ad89968753131c3cb43758cee4f943384363a77630e219fc61d051e12ec9b9433d8cb6162219bc02f04ee0ad409e43318b5a02fa192c27107160a3a190d00721be3e0a165c39127ca0c6210ec6b3092d085e10e867d1a3a085c33f8c2522de346a10ec21d042e46c210ec2170cf6349433d867f185619f48b78d28842f085c10e4281a05a40441b18fca843b19ec10e8bcf0ca60a0451d86a310221df417c81331a0d0a0633d860119a1087633f867b18560b8433b89830cfa34a44bf86790c6218bc2d292b527ce0874114931d06860d1ca2f90ab27e2496a10ec67f0cf60d3c615421b872207f4a4d4219876e495a10bc67d0c5a347436f8d0316ba33b42a48ad3029e2f2c51b812d1e95079e097813314dd07960f18ac3025a2eea0f1c12f026629b20ebc5dd085d06a61c383ec83373d4496b418d8dca4e5482a823907d505ee2d592b482e303ec84c4155827243e427f414f8cee50da08dc6212895033e23b8616819b09c430e40bf88e6187205cc0a301ea431a05bc66d0cca0d0a05ac6bb10c20c6c0898051028102c61008ee28157050c4984021822205ea008c0eb0751003e4f48a01073a0e844fb400d830e46aa005c0ed24b900261c690f0800f18ec25d861c800b11b4947400380123a84ac9800b063a0024750833f1c0a000c0038ea501fa0a6c14a80051d6e3a8c756811b20de56442fc85e7270a3aba005c00d1d360cfc70281610006001c06d801100163a9407e829b052a0a640028eb71d463aa4756811b08a601ec98a870722523a72005c0091d42000c0068e9b000e002c75181e50351002e0058ea900123a840068e9b067e38140b0800701b6004498a8e9d09ce46ea005c00701f63ac40048ea1001a3a6c19f8e0502c2) (ReplayFast.packedGroup 6 0x20443c7831d192a324c54f81670a6e520c1608c7d072a1a448814537a786154429b477785b619fc1cb9075065220444078e110f1e1e143979071064e452414e81d304cd1d3625d84788e5341aca988acd025a2f12380c2612965179e0ab81208aaf18c4947455582ce4aa43cd453782ce14da20cc05b23d90b066538ba3193a1ca4426428b8296473a0f2c1f503fe00c20dec0eb05821ddc0e5414b829606f455541c3a18250420dec3a114f506de0f28a27027227720b5c16b1c36274a0b5c12d025e2e2a0b4c5d1212102e62c0804d07220e2c29081b705161afc0de855702d219ec35080b91022206c4d689ab134620fc41d89a70e021e3c3e887a1109a1a9c09d82d5073617b48c1816b083203ac3a6416995aa196c565884d153102e633d86a110221df405c81691c5e2a420b4c67b0d42206c3d088110f1e1df416a839b0f36208c681918306ca41f409981e502d2070c2aa829b03a2222c386455794ea298c33d86a10736206c83e87a10c7e460a0dec28b036e14841c8804d0716179c0dc89dd13a627941cd81670a6e155c2aa867b07362114350907d037a20443c7940906d20b74150870c8bcf06e42f3865b0272386c4118167144d179e2f38a2f230e27e22f3cf4b147227fc47082d502ce1f3c8a99408851706dc290804d07220e2c35d86b5051620a444881391e96231c34885690db20e540dc8a3913fe23840b385e6918f06e4526489191220e5492b81b9146122460dc8a27145e27e450a816711421e444099176905320a40dc89da905320a446e865b20d604bc42d86910ad21b5436c89dd13a60aec1ca816711220f244e89483219e41d2448c9d910ff4c842ca482995a6279c34885690db20e5441481b913c920a641481b913b920a647081670f9e1f5c8a98819118e0d9a145c521009a0e441c586bb0d6a3a441458a6d14ee29d45358a6314ce1a442b486d50db20aec41488e10fae20648bb4829933e0e5443f815d14d2165499083c9266e2982145c3910a423a440db804d07161aec35a8829159a2a445658aad1356224434885690daa1b6416a82bb072a250c4bc86a11022206c3be878f0f420bdc1b283db03de09840ae82bd0b2a0ca414584b5150203d41e480d892f319f431684e492871e6c3c1881b22ed20a62c0882915aa26b4549821703c638aa414c8291c5e2a62414c84d1052196a426d0f911c120a616a85811e963c7409d813302561a442b486d9107e20ec4d3839522ee204440d877d0fa21e8417b86a707b61064075878f0e9b0d9c1b2816903a249120dbc521009a0e441c5838f036e1d3454f8aa914ca429c4d2474d8d6a20a43a68fe71926281464e8c3d025a1a442b486d905aa059c3cd839522a920a62908b9917462e5c5d089d5172a1a442b486d52a261f5c40c90fb0c5a2e7a3a6c5210d6a329464d865b196e426c47086910ad21b640b387cf072a471a0dbc38f072220a41c581b717322e5c5d089d5025e26220dbc829109a329464d865b2136250c507816709c6544c3e787d9035e06dc3ed91530e9a1e0c297852b11424ae417d84a507463d82426c8290cf625e4503884d140a27dc0b384e3027213e43e787d920f21f6c8a9874d0f0614ac84288a125720bec2ab83a3007e037c89f4979825a38ac7a58c3c90532a8454f8aa914ca3e344d24701936e267c41189a28cb7196ca5b812f025a2f0a32dca2f136a04e44f2409981be02621b1d0030ff240520ebc3972905052e1cd8397151501360eb85750ac20e2c0a583230d321aec1c78c25009a148c1aa941b2a4211cc3cb404d8cb60d8c0eb86bb071630942ba85710ac2052c191839119ee050c1c7854d0fde0e2c35d86b5201e0d54510893109f608fc1a0804d27e24282026cd5d009a01f4145826b2a45196e0eb85610be31a6c291436383ae158429186bb071613ac1b1802d0b4211bc539860b12f10d8e0eb85610a9a1fbc35d838b184a15d40a583230d3213aca14838f06c64f741aa941a86c7083432d41d783ae1aec0a5838b113a455c34c80b126a9075e1b184eb0d7614ec0a5838b113a455c96c869907221ad4380834103ae1abc96185f090473ea45dd470182961aec1c884eb0a760d5423985f1a6c233dc6738f4b176d0d8e0a5838b0d7622748ab86990d72068ca9093590b4a4d52191c4eb0d761ae435a857329d63474676414b87160e3c35d86b5029615cc70586c682970e441c5838f064620a4411814b072e0e6c5458c2302723d2c1b18155082e3b04582414b871e0e2c1c88323104620a41e686bb184a1ad42f88581208a4a0c2b085210b2a05941af8143114238147c88f3b0f2254c40c7814b10263b948768b7308fe30522f8c38f28da208c414838f07160e4419184eb0a4a1aec38081c1038a2de445081650a7a15342f889a096f320a44d08b738f1e1e743ca882d13d73ebc7c1470185aa14944f585f10a9a064c44e8165288a1e443ca877f0f1220b417c92d31f060574256870093d72a140dc89f0904720a41c7838b07220c8c1e68823170a29841cd89eb03822df24f5ca6116f214840a1835f13d62742411c829071e0e2c1c8832316e6208c53b89e78372279a5b9c829071e0e2c1c88323072e0f340a18bc10a42279453a8b7317852f061c888291782277c0dc8a6e97830e44414887b83823a22414c38f072220a4532887b1742)) (q (ReplayFast.packedGroup 6 0x227e3308663024122460c381831d95222e35886b907e521e6020829090c70f2c7be83d48f5f031c4a083d08eaf4ad4a11441d8f5e1d5c20e48458ce220ee27984f1006120a62cf88258aae1c42411c60b201d1fde246929e8fe3033425d92b28fcb2094a0c81d88fb316b413786188fab41bc30c47cf8b1613523bbc38b04e20a323b2c39110f119563fb85948ba7057c39b455d90ae4a749404553811e259a22ec085238910d60d183792a41037606e8e0c8517030406a84dc82970a2c0a58a9a8867431c94292c284c741d483d8f8280cb018c0328f88842b412ca2d8ffa83cf169428641d9806e03940b18074836b021c14a9144836303ec26e413b84e2512a09bc6690cda17ba02fc49300be123a095c4170125049e0f79174817309bc2d6941c81331a4c2b286aa812708044c5404d8b5a07b2020c12700820264565804d0082049c04c8ad509c6024c3eb80b925be076205cc0410132049c1008ae28127049c0208099012604dc573838b153220ac9d28ae90d222b8c2cf879303ce06c4099812b027602e456e889f1146013456a86b504023afc0ec8ab70bf2105c26486a708ba1f543e88433086a1eec3f884612206039403a8395036a1c1c916912b04c61baa0d8c041024e02641c58a9903ce06c43c0879a83b3262c57141b1824e0134020809903b22b5204cc0b9024e01040498099036107663eb88e0836306e45204041812601040e081b100821ad41c581370126079c0ec81c51356268c4d98685109a04ec2a987cf0fb21e148a98783287e41c410a90068aa71a9c20b8ec11361085610a876c83b30764540900f0c162b1a0ecc553268e0b540ec45539342403c30589b08363024c020804d0a5a010404cc1c10125010602680b90716024c0f38041159e33fc63385d31a35010602087651529010632a8041037228a2020c16709c604e4a1c81b10ef61e043ed91530e961f5c952852b17764ae427e84a5008202642ae87e50e25024e0f380b9009a0e2c1c786bb0aa6310464f8aa302ce3254a1c813909c61dec3c087db0e961f5c95292b909fa118c0498417092a32322a9c04d071e154c6508553009a0e3c1c58127194a324c61f8aa103ce174e6838ec08aa70e3c09385531936154c1c78e41192d154e1c7838b03ce154c3ec87831e061e6c2e94553a4da391c47044e7a6822382160c4470a3d04de1c88127026e0b04273838f174202e40e08bd4858302e4093804d026e139c34a8391071e1ad4160909b194a0b540b39533193617fc1b383950aa6153465686d9196d17fe3c887d311c10b0616080b9024e013409b84e70d2a0e2c2ff81c118e117fe35a879b0ef61f6c8a985ff02ce070468f45ff91422eec0e083951a6a347c9069258858302e4093813709ce04b40e08a40826f04dc2ff84e7058202e41c787771c92208c4268c94904721340dd8a048eef139c05c81c10372272209bc5ff09ce02e41c8838b071e04dc0e08765837227ea09bc137188651dc26681ef082e3a2c61e45ff89ce02e41c8838f16ea0e4405c901709cd0b0605c804d01620b0468d81c514690b061c782c089cf02e4026838f09ce2a84567852d838a26b2273c1270bfe1ad4273838f07160e4405c852d0eca3a241c580b110461ddc53c92f71521208e05889b08eef0b549a38ac68ecb2a545378655935e2b14099884c8bff02c4571452d951a299416a8a65134a4d1c54f42c181623282093c1e7024e0b043cd8783103645dc29685ff0c8307040e289a68bff0e3c2968a9d0376280a296c0b9071e32040f382c105aa049c026852d0c82059c2ff464181722ac2296c52d03ce049c16082d5009a17fe10b93528a5b079c09382c10f361dec8a982d506ce0e545dd92af0fb617fc05c86b504c2336434886d90a9a14b423192328bff02e466942c183ce0e2c05c82c1024e3d2c62f42c187160e3c16085d3951a06ec4fb42c1871602e40e082c08b9b4fd462a455391c2434487341e783ce02e41c8838f0aa6277c0e089d48aa7079c05c8391071e154c0dc8b9a8aa706ec0f3c391017229bc1c78e8914c9049e2a983910172049c0f3838f172e07144ed4553872202e409381e7071e154c4ea81c1133d154e09383910172079c1c7812f038a29920f3cbbd03ce277a09ac18703063b62093c38f024e04d42a7c5d314090fee231839f84c248ca0dfc5f91d7d04d61c781271e0504a63008ab2824f04a40e28126825304a40df82d5009a0e444d689a7136226ac09a80b109c904d62ff90fb1e6220440f787d12532262a094c1c1024f06fc16a81290172013435a839f13e2218c4338a33143226bc34c8167026a049c4118a43139228fc33e85ff21f63cc440888170f1e1f743f688a1072a1b649b7854d0c4214ac32a84e90eca17321cfc0b906573b0c0968ac4837f0e3c1c58391026e02e471d838b1c3504a61c7838b072204a409b80b9037e0b0654a81d9838a268a0dfc38f07160e440948137017238c41c7838b072204a409b80b9025a07044fd4137951a2e1c09689f682530e3c1c880b90eee0b0402682db0cfe1a84408880f0f1e1f443c2832b105204a409c813717362e6446a8b9502ce138c353878b29060dac32083fb0a9e154c1cf81d9037e448a414c391071e2a845328aa50d4e3ef429bc59f1e690b0605c804d071e1ddc1c8838b0d6a19fc35088190fea) (q (ReplayFast.packedGroup 6 0x3141674ceda89648cc319847899bf4ea40a048f1806223c495a4cad84be0ccc12c4ca18ad216525ffc5f9249d286641d853a88132ffc6464407840a526a094c1290d3219d44c885f90b3e4ac49278c551d7e443c6468a190812101c17488dc991b081c0fc803098cf10845454c558cea167c9e34c43971e0e6c5cd4c41a1fe13da5fcc40317f128fe56d81b9038228fa5ffc4030b692fe62da92390b6d2f967f2828c978310842da48698b7610844344ba3885e49a42484b8b8d260f242b786d8970f151435e4b79818203142bf43bf877a0efc06c4b7580820a3a5b9ca8f03823132569c50f1071137e33d855109bd2ab602d922a955304440bf4a7b85d20eac7ab900082532a6c09486010d3226442fc8a6f143608a433d85a71552320c1a88a8d14f6313ca1a8ba89553180450d81b902512a9e1a88aa3859a0fa20d4c3ab035102de34b82ad055e02da507c5a5141d2a6e34d833c951b0eac1a88fec94f70b840048a7b021e0d1a545c9510ead29ee4a6945e94d71ee470e94b092cf0e2c9fe495386ae4a3417190bd03ee080c33b85a508624422262c4ed0989219608881408e7b1cf42e5836716720cf44a98387058e32e413880d1288e169430e92ef03fe18bc23889d513cd1cf61b385cb0e7a2ce45d4826714d620443be8c0905a60bdc0f794628e7b099c5378a6b06ce2ce4407907904e21cf4432928919b51cf613894470c425004432451d874250bc2a881670a3918f627193070f35184616394691de10d9e66e8c4f06ce29bc33d8c09175216a4553863d1eed0d9e66e873d06ce313c537867b14de30241d08611104e3b2239ec367189e29bc8bc88110c231e3c604916d293e0594130861119710c9e1d082db0cf6098c83a8811101e206c38281930f1e1e143d084ad293e0c9c39e918286cf259c6278a6f181233041d08ccb14f642e466986e706cd29e62a4814e92cf259c5378a7919b929ee7d88cca94f3099c234863d20f9259e66e826714d6099c2348c4f1812332c16d896694df099c66f4a6b8d3e45e433f8c0e94d318bc31880d88b9b10942158405214511a62e6846917e1261e01c898688d317342348c3a8b9b17341cb93f5181d298e16182c901b12986a428594948715ec06c4a41876e54044ef455f8d2215ec2af4727834e147a16ec25b04ae013c921426784ce0b74393835d235d28c63b790189403145c18c47278e4e148a2a9c2cd1401029e07980a6802b00542a9484b802a212a422c015108920ee00a883a8eaf00543ab48c7802a231a0cac0150329079600a81e486fb00541be42cb802a0b2a28ac0150a2910c600a8430898b00542624375802a0dd2513c015226d102600a840894330054a2e40af802a02ba136c01504d905de00a8176941f00549ea48f1802a23c2501c0151e19280600a91cc93f7005478c49f7802a38824f3c01523ed277e00a943093bb00549fd49d5802a49224e9c01527c926de00a932092a300549ee494d802a4c72177c01505dd21fe00a91be90d3005481347ed802a4c2a3d5c01521491de600a91d481b3005406c4031802a00c23bac3c124ad1dbe09c812f13ad1b1e2a386c685bb1c9c16e8c828e4f32e41339257078a0f0c2b480150a921b7c4a9887e8caf49fc29f426784ce18dc65c46258b4a50b2133c26716710b7e0b39513258e520a133c5cb04ce19cc65c838f05bd172e6418399956606e450d42df8ed22acc66981bb1435099e660826719ba332c1cc82de8a530edc3ba43998dc20d9e59c8357071a4b8216fcba905be3024434862d19b64f3450d42df975219fc7c28a1a84cf33046658c4f19ba320c4db8c0904ce336c16f85f904521ee216fc72708c6138c16f854d0a523cac3ef42df8c5a3e0416eccd3038a286a133cccb189e33742718951129a17ec33e932b0d3a20443e887dd04ce1a9c312804526f23ec429742678cfa138c995869d1022205c3c787d10fda1a9c02282dd0cae166c2cc841b0ef21eac081876f06ce0dac1cc826685bb20242e582df05ba0fdc93349b799ba0b6c1cb907512cf20443c78fb106cd253e319900a92931694316861e925309c488a80cc9217242c1bd9068921711cc05f861b0b4a48ba480d2c30cd6151c23980bf292214fa46bc01523c9227610292b090a318b4a234847802a4d0a3f7c3c30c6a1b5a08dc261023501be348889d0e564d52035c62d26b901a61bd817c802b00542908068802b01a4494806b06b200541c683130fde15344db406b92ce211c034860b00d24d3c4944015925201a41ae801500d201ac40a894e80d7242c0f7806900de01ac290868b0fde153428f84e1002a21444a4890111ae04cc86e93411f1d242e485806881bb0a9406e48b387ee466a034c0691252005416388b292ab082c148488788f22372036c54926d101a64aa8069125200541a8835723f6240446b867f120a3a42034c52312aa01b403480151292221c12a89d303de3f5446b49d392522746373838d07e5272673b85831ce926de037806b27b126ce83c8a2c935f05840ae8d409343127421b499f8ac24d524c4c6df258125e633b86ee925324a474881b923f5242e485860b12cf00544a7484ba862156a2e2c5c51d2e212c83649438466538246ec6170c3a0ad4a4945c58b8a280474948958c5a2252463c67523023c320edc5a303b616da448c8911e21) (ReplayFast.packedGroup 6 0x3c291884b1402035c2238d399d02286a68ec4d5079a148c4258a0101ae111c5c5c79908d21ce2500c2cf2981212e53486092712212c12f495381a603542ba82cf12a6147a4e8c94d02b525d64a6815b0a4625d406b82cf260125d62bf80d90a3e50144a9cf85088d253606980d504ee0b3c30c825f04aa176431d48af9c3a0952443c6910c664c4a430c9cb109f2d8c0dd8a588c3f19b42b689d28b2f17ec69c458988ee34722c3c6690cde06ac393457ba9f61d5a2b6c4710c3910d625c861a877716ac30f43af8b4a155c77a438d840a2d1a1abce7902c23e6a0c2c277000d02d605a8185071a0d5c2f58309a40a4284025831a838f1cf466e418586ae02d44e8818506ae1a64170945f071a3a9c1168346830b15b40fe80b50dce0d5c1c683f30b2e06141ab80b5071a0c542f5856d05ce25340e38435040a091411685a7251a452c37383d7061201b42c343098a420d9c18484250a922e4c2ca856b25c90c2619e831f0a0e143c2178931109e3a344d88eab08ae061c7b341c78dce0e341f641858ada02d4102818500da10920c2c357016a165c2b683bb048a0b141c6820500ae0c248a5852107ae3a9c0a081110b1201b44a983af067a3b2c2bd8ef71d1a26c40e38e13030a39422c4c0b506ae15b41dd838d048a17ac102806d0a420d9c7518587a90a136425a91b125c915ee4038ea28adb02d41ab89d1058e0d5c05a83bb071a42ac0a39045058a17ac457886105ca19b4334866f063619dc0368cdf003e15b42c38ea9110d0eee1ab838d016a1b9c1f640b586ae0e34291868b12ea02d4a2f82e11f010d662389232816b0d5c29183591f4a07f405a8ef086b30d5c2918f89140216241dc83bb06b222bc34589750dca0e34166824501b20c6c430857b1716447c9cf4a018d1625d45008f5721552806795868b12ea0e341ac82450b1e2184500866d280618627c4d1390a453e1e91e8f1c8bc7022c048932e8ba319dc7c28057061207dc26285d10bc609727c2c25f0bba095277bcef71cf13e0675393309ee70b841148ea720353d5e12283589e6b447c28f4f31a8760c7a795cea90b113c3e2e8850c9d33058c0b08f0e909f3a644278e2c9d033cac740844d08ae415a795d04f1cfa11448264f1d8b4a131278cc6950b4a3c5e28685f29dab246c9c5844d1daa3c5c00144c59e1213140184e95885e4ddc9624e45a6e21c42427ce511d2a213c7224f11891e10bc18f4f0d805a10aa781c15d1c893a0673f84491d013bd6987861c9da313547514a418bb2095250fc4c9143d218e7688e588b2f25042cb42b5884a10ac202813d005a16ac30e82b504ee0504946456d9dea290431983bb0ada218a77ec73d14393bee145897f144e4a3a2e0cefb0b82170c8214efb9fe616fc7fe4ef7a77a4efa0e3c459038d3bd6a018ea92432186276cc98b13ba48ca0e3c44d1fae071c77d4ed19fe611447fb4ecb8e7a32ea003c0070c313b2606287109d830ad413b4eb98c32186c04888d686b30e341ac86e507e53ade02c8cde9d1b3f4477b81c71d193ad6016801f02813ace920831a90073aa4145880309b93abe25881b08b8b00dc01a8002863f0c7c2e24eab9d56115c22d8ef69d573bf422c8ef49d473a8c755845b08aa39ba755ce7908ae40e22f5c6e70bd534d669a8eae8f331e6475593b91ce93ac60e7873329993abe73c904708a24102756c60522313aae9ce84491cdd3aa606b91509d4f0c4c18a8057213d3a9602c870b005a0502751d0471cea116481a416d82da082c732ce6506353a86344835b22992eee5dd8e9f83061e6a74ec2b90dad3a6e1d08ec49d2f18fc99e4e9394aa07045a848bf84160c6445f866d244122fe10588bf06320b2c3368ede9d23108c4634e878306075a621cc8d1dc5299e0fd85b88a9f3c0c2a74a4398862f5a518c57d14851dbe3b78a3114cd395e155822a99530a24148906f28d132867438fb51d7232a25e0cb8b1cad026e1c8809a97271b7c65040b7855602da4a9c94112a529061d88a408a2b009c28a46ab8cd21aaa034c1a300d124a61c5892897171a445c9446f8a8e11ba38fc6df171515662d08bc0867f0cfc30c418d86a606321bec5470e3d0dce1b9837c8873039c21c4213897e084a136c08b04d906660cc85588ed718143b5443b88a210ea482c67f1209145600e8514854703acab4400b8326002a10fc2a3043d3a3e22d94d29d131ad496846f381121bca0bbd1df02ed279e8db89e69d0f2a944d881c515b1391e1c58e469ccb01649204e4f813e3992724c6ef092d391e56490f29c774164741844d20a138ae34a866d1c56274a355c66f0d56519a718c39d205938be33b8511261a48d23d7c0c90f5d38ae22185f69c430b8434b834f04520d1c33b815725e625323f6c9cb037229621e1c3c507861fb2425c227059d161e36f83570b0e212a70dc2db06d5383660e8b7f1fce2a1a705c129183938160d191b4985f15f490047e58cfe19f461742098a4e1f9204dc20901360a425c0c67f1701051e21a81a3028e0c52500c2e514012f965f282889abb04e48314ab58bf62ad2605c1290bf6302a39ec69b0e791ef60b3836a8d57159421a86aa863f0c7c3de8e8708aa3a3a69ad3e91cea114c81e4d1f8cf61b124efc6750ed11f9e92b85690fce277a68ec54514e5212e2f5884a9a0f436c0ae92d29a07)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x95c18b8d030e150c1e109802d07220e2405a8d1d0c1a0cf412b83171d4e089a12bc02d07220e2405a866d05ca061406194051cca1f5412b4227879a2c142c9951f1c75084e0168677247a084c0fb8203060a3c72109d515016a00b41c482b51c26169491e83910cee089c18b866f05a219a417282e711ba280430f8473146e11cc1b385a5079a2c1410983071c3a186471a85d914fe422c0278a1b14f2254c248815b126129fe1e69028860f2c142c083cd060e1f0c027825512a6056c4a6ced31ca10c1e1b38b050b4a48f42de83cd060e3ffc37d851114fd084e1b38b050b4a48f41e68417060e1bec03e82131c3a18643108ed315c641f452f4213960a0f342d2923d0a22084c30c451184c23b4c5528ae3152e54445434213a4a229a412b856b0426147c0a48ed30a21089ea8a80b5005a0e242d283910d76280419b870b0b4a3bec5b982271c3a308c4a64b739df63aa41884a7f8ff2404a500d5151d4522be53f89ed03722fca188cc231df6095215ac8af005a0ad41828203040a0c441c88389016a19dc5008b73246a38fe2158665066d2dce59c8b031d4e0f342e8828b06923bd471f8b8b01f205f476a902f15c2188c5724a01860a080c0fb86771f0d22be01682b5040a3a322e8cb730b25125e35d8497092a0a2c07c8a26856b0ad418b82e50cda00b435d85d112420e441c480b50c3e3bdc7688a01030a1864a0288ae9def1bec027807d1de9253650d86188a232b8c1948a86860f11cc236805d013a513c4a68e8101b250147c242b59da200b418385d107220e2405a86770a46205434585110d763bec75a94270a2e0df477b82b49df71beca8f8496856b034c15a8f349def1aec490866b0862061402880c31deb1aeca3284969da300b435a8ea10a45308e88682cf01f6125a2e8c02d07221744611831705ce0b9433686690cde00b41c483910cee3aac5a34ecb8c1a212a755d2b10c0e262c694838d030a013c754d40504a93a8e0168e8d87222d1a611c4d5016a00b41c483cd07223a347518ea71d52167c4c58059084e48dc2028c229d530d9c30684250b253a9e21789d1081e11043884ea3805a0e447718b469d1b00b41c88389016a2c0a742c83b0a79399692893db04ad28065c58a009caf292c3118a4c9403494450082b904a939467368f91291e3b9241ece831f4620f47a74e138dc63a8269cc0d71f5513b627690888e73326c7af8c988b271ce42c9904d08aa415a39cd0590e72416a68ec2051315340e2d58337866e15b2611c71101ae06125c5c0c3018a18ea5bcc2311a692dce1258e8092734fe449c886494f33a0c82d845120b12986742905308ae417220ac66d0cde184c20a863a9483183419e90609437290412f48b38cee2e1a432cc2327860e6c1ce8be89097097c72b825a8b2f18747608616871b0e344c54327937a273c4df89bb26960c9a184c5971a750b0627f8b56856b034c2bf8b7901ae2802069c0d301822802016c2c1061201f475981fd05820c2403e8eb3040a07dc07c807f056a00b239cc44920a1164e227844b209d16464329294856b2d1c15a909c8923180452342c1805a14841604315932e2d1a160c2c105c64a348558203040a07dc4cb8941016a19dc0a08111252a3c74069895309210b0618a8019004a02d41e68141058112463068376862b0c5401685210eca07f4732816d016a0f340168367092229e458285930b222884740850f0e71164e58283cd14421ce42858a61223d12469208051079a1acc2c9849709222c1439c8a2089230d9c2878798862b00b4248831b040a0c545a388418a923e2a18ac491062a0b9c18d81f7040600c4102802d016a19dc1b3884b056a2102425c3150cd219bc18d83cd1262003c4258a370c3e402476989b090971584941840b0a3d2106395850f02b6030405186ef1095124633b802d09221b8c84384910ba320545a3449189220814732898a89233a941b38b47005a152433b86ef0f32125c247910d0ba210ba1c6c9dd11b900b605a802d017a25043d783092a1e0b06996808b011a24c40078ed31081087606b8d02805b00b44cb81fd0eca19bc334866d05c60b049208e6502da007c028828f052209ac16480b5079a148c1c688b3043a2dcc2488a1a96e74264934851e892312442178798843b3a8477d821c9167148c26a88b30f322dcc304837103152dce76888b3879a11a439c8a12871b148c15e80b5079a143c88f828b071a125c24886b30c264e4c11c879908d23f748148fef205622cc817438da23e0a2c28782610f32300c63d878d16e50b06184807f022703dc148402d8226080c1c6861f062a3a9c10281f7056a02d433b8141022a0444834802d0a461a2c78e82c1079a274428f909516f248143cc8a1b88d21ce450d461f85c6274c19b861e871b0e3408942c1a52a0354a0582c093a3111c9bb842f01ae514a4bac5ab0309254e06980c1059d212e1e68ed502963a02189ca3f1419044e732898b06364904025801f016a42ac1e6831305ca19b4334866f0226212c06180c1018a09dc0ad895306fa13544ba844713a2003c69c49d189aa0f345c5497589aa02d44c590ab079a25d400785230c12096c30c8e351a7125d605a90ab079a148c304825b0c3238d45c549538afe1864291851f0c7638d4304825a9097262c1e6897506fa13544e889531a3a) (ReplayFast.packedGroup 6 0x44468e41ad96065282088d2b10bf2048c20b943b12720df476285630e72328c6228a0d05be2ff204dc0171a3a081400980b50712167c171809b035a4ac42fc9515005a0d6c0888b71016a00b41ad80172a2a34740d6820500260e242cf82e301364ac42fc81110442048c20b8b6d16264f8441387d10581088605a802d06b6005ca8a8d1d040a4ac42fc81ad00260e242cf82e301362ccc088c111038e2cd2088cc370d3e203c83c805905c60e244558221044e0f3c7c183950702044458484210061089e61b82210d3e206c3d0805905c60e2431092c513ba04441c083951f5d088602c82e3071222ac11083cf072a0e040888eb5006108863118b3083e306e44e641c7939e06e452f41ad85c602d40fe827101a20b0c723409b8da609d4110805c80cb11e430e405d86fe0f4c028c37f03460e1200bc02d06b6026c19e860d016a0bd4028805d00fe0934123823b00260f340f38065009e3a9c58190a120b23f8c779902320062e2c0e78733002e2902032c3cd16063f8c7a78ef32046400c8288045039e07c43ac87171c85017605a802d06b6026c02881c7067a1834182867700ba01940fe839100260c641e6866d03162c143778a78831710bc905861680cb02d4016835b013601440e3805d060a0194101818b005a0c1418589788317477403283010616071c19e860d0cee062c2e687c3266a028c2a486bd018203142c692950e221cac9f1418b879a2c0c53c4065867a183400983cd16063a0c7a7816313950176028802d06b6026c19e860d016a01740fe839100260c641e6866d160a095c032842f09621c4202ec05d00a200b41ad809b0c1a0c1405a818b0f8a0d24268801f0406111c00983cd0359062e3068b470a923c4202ec02d06b602d41548051005a0d6c04d860d060a02d433b822703fa0e4402e8319219a0a4414782cb0cda0b0c377841503160c7a113c677044e0e2453f42278c1a0f3475381ad960a095a032ce8320a2115c82d4051805a0d6c04d80b506060c34028804b2142030406282a91d4a0cf430680650b22089a032ceb5088d0146016830d06060d6c04d860d060a02d4032823520de06b402894ed0552028c05483491716152478887c30c3506b6837860d0cee0a341548ea520de28040d68f310ba20dfc5818256835b3ad428b844701ae08aa032c02d06060c3c1ad809b067a183418280b504b20194886805104f60b0ca788e47000e15241b385ab1d4a509c1134065805a0d6c04d860d061e09641868303060a02d40d68ea5064a19dc377860d06ce0c7c28383cd067a3ad45829377088e143c7f18a6120063bcc82d905f093201940768193054a3d820d6c60d0cee0aa475281ac85533bf439e8c8703722ada0d6ca01035a1bbc79841ad835a0314a078446835b10bc92882cf01ae0aa41dd8446813700b404d823b048e0934129830506b602d403f81ad03cf0e4414841ad8cee06b400982e70cde19a409b8631292616f41e68b0506c6079c1b342e78cee3c620f3c60116d106b603f867700960c0c18690a1018216442c9867714fd052607d9275250e0b3a04dc0b5005a0d6c0a480b5005a026c2e581ad05ce0f3458281e7084a0c142c0867712c20c1c17f8a370c023d3c7e686ef0306180441e850f14f10c1e34a84250b4a19dc7179235072200742cb847b0a1a180453c42e7835a00b404d82e683cf06b405a802d0b96026c33b8329160a079c33782e5060202d41e6802d160a095c28784430d2a16941b6823527120abc1ba82cf247a0b2c183805c86eb02f4079805d06e90db612b850f08861a542d282591c6a4dd41ba805d0c323874183c0a10c020c1c51041e7879a079c12b4329805a0b9e33b82e3002608bc78c41ad8cee00b404d80b50b9616941818ea5061a0c14377850d063d026e05a802d06b60c14124823d1282093c04d8149948e2b8c0dc8cb081371a540098367160a0f3433b85a5150e19bc16882e705fe026c8408149084a3a042c59485225d05262a486bd0b1a147c0a483291865026e54385f90bae141c287844508864dd44e9937505a21a8c408878f00260f3458286770a222d1ca59826b0136098406c81ad02ca0db462c451185a2169458283cd12c24a3c30c8a3704c22dcc9b9851096e71a8c408878f140202841b28b20950f169400983cd0d2a19dc18c86711e1e4f7c78486b50d760e4428084eb1f6648f40bf8631168e16540d689b6928300b4124824f060a02d41ad830d060619dc7528941079a0d9c5828f0f0dde3a024a0c30d0606250428b8ea50cee034478e805114ff2d1c500c5491c91187e1488b688ba34e1c69c84d88a133a647818e2c860f3a647414305805a0d6c291425784ae38ea15ad10f1095095e12b8e7d08a6413212bc459089639fa109d405059d00b615a8521060a00b41c4821306ce081412b4305805a084c1c88305102a2ce2182c02d0712084c68e8366842702d40168389060e0e441098ea70cee081410183050b260ad429083cd1606183419e85088b2748d471f84248a13174471d80f924090c1e183852105690c1e1838257805a0e441c4867704ae167c28483170cde19a417282e71d55142612b859f04260ad401686bb0d6a14249628711096a13042ca450980b200b412b859f056a1aec35a8677080a109c23d85950a123ada12bc213005a0e441c4860d084a)) (q (ReplayFast.packedGroup 6 0x7c6316944a83db22ac088416d885e4ddc30d41118c6a18cc06c40d38dc20ee431c409b9a5e2b8c0e08cb0805b11cc4cd40178ffe4c3a009c013005a0d6c75086b50dba3dcc00b402d805a0d3c17080130452026c34a8343016a034c047809112921eba069c01305c219dc34a834f0452406c97981571c42211c35a86bb04421a5411481ed203605640f8855f01b203ec5c985228137004c01682e1069e19dc96781f704063e1a016c02d0a45012e36f862d296601ac4c4826b054900b60099365002d004e016801305c60f740b6402d80262054016801704360442016c013005a086c0b6402d80262054290802d03fa2182016c01306b6081436e8eb5102a3a942908267218a00b41c8814f19520aa4128897f06e21e62016c01306b6081428b868b0dba0c0475a88151d4a02d4290826713a200b402580d304aa129c0b88798805b00b4009835b0a4202d475986bb0136030c188420580260d6c3b2816d902a044629088608137028c77a4021936e428a009c1110712004c203821b04ad004e00b811105c60e24016809b03fa004c31b8271004104562758fb68137026c5b4801702220e2401689df0a4504460888017069e086c016809b0d3208145b44111822a04441c8899705ca1d940fe821b02da0bfa088c09b16d2044408a8693040a00b2154c5170d2202d435986bb060230bc36b8eb307960ab40258254822302d4016809b0221081610286771a3a167c45584210846337c18b866d13a60a3621185b8822b19dc08a8391005a1da4291425781362da208ac02d069e026c05a81118a46152461c8b13164629745ab8b33139a2d7c1cb82de805b00b41718111060e42aa016c111022a00b410d8b4702220454154802c844b061406b8e44828f088c1128184822b044405a825704360e444cb8765022a15cc337869118721acc44386d9094e051c2238586822b095c14681150a421b742a5814e851b04440b6425782222d1c3488677040a167c68e828d04ad0c3e2648abc861b187430b8635261d05b61c8816c861733b42029232860f081418a43058a16129a181d39720190c0611586cb1d3904461ad809b19ee044444e42a58ade0f2a0f3d2530601045604d8cf682230d6c04d8cf70492045412794ed04d6079c068834f002e0d6c05a81111a39045618181150492004c1ad82a50c190c0e04d835b19ed0a9668e834f002e0d6c1524065803e007431a863304ee0192180d1670db10b060be81a3034a1b6204dc6770136086c00b839105821da42f842ff9d66012c765414788ee051a160c2c1016a2c92160c09b0436433400b839103fa19dc68e92b10b3e0b0445f84210846274c4cb824f12aa123424182ff19bd051e1d485790d661b640a385428583045416042ffa58a1b2495e42c1813607f405a821b2562347400b8765049e53b413582c085cf287c50942c187222554009869b02234a7c06083cb24ae148a04dc111040a026c1a792cf0cee34742cf86991d6d0aa6102834f259e0456a1d8d1c813704441028677002e22ac68e92b10b3e0aa4210842313a6026c8558013047a1b4c01881151f6d065e01c8196813704444558d1d0552108421189d3040a167c00b867701360c5c3488eb6813704444558d1d0552108421189d3040a4ac42cf80170d3619dc11e82531f6e13bc04d82610a4646c43108613016a044468e8423115610844e986770b3e005c7db84ef044e0734102869119be0c6435d86b50c6e05fc27092b10bf2105c9ef85010d46129c408881701821f4437f80a300be130c27b82cb11220b044e242cb95022a44a888a9e85830b040ea864e8583000c0ae81631c0d0aa608882051a3a0aa4a1d80128553044468e80170d360a9633b82a52362148a152d2370b3e18d43198277246610449b88fb70d56148a146c0590b3e22ac91b90c108620e3212bc6910cee0c5c18d866f0d6a0c8c46e888726e108861708347231e0882113c8d7066e00c2067ceb9011e235c067803084430b841a180b5259e42ac8c281ec83e31a4c1e38225068507b61a384f504a9071e2608710822302d43f68b2e80430e1402880208137167c0f68ed8802f02d4016835b0222005c5268cb703722ba200bc0b5005a0d6c04d8111002e545468e82052562093c20b81c727f2167c33b81f1072225544c792c50c422e2c94f88bf02463adc33c86c5104e20b43c787d10f4213fc6318fdb184107c60f88a5c838f4fe42cf8cb51d8a209c3e88c9119361a9c65281ada3b211cc3884111835a044405a802d002e545461b8205256217e434f88110fa21e3c04d824f1156167c68e81c707222554a76898f00aa09849628711276a2e2c06a84c1253e1fdc32b842113a63c9c9e241ad822202d4016835b002e545410292b10136093c68e81ad256217e42cf8257044e0e441108954844f30dc34f880f20f2089a12bcc37256217e434f880f20f222ac21184210596089e58183271d8a06e452d41ad986e4ac42fc869f10361e8420b812312723ebc1e74111816a005ca8a8c37040a4ac42fc869f10221f440888a11035a2aac0978c9c835b02d468e841709fe3272088c0b5005a005ca8a82052562026c68e824f022230dc95885f90d3e203c83c8227072206b2113c59f035a255445f8221931e3b2494f4111816a00b41ad80172a2a30dc10292b10bf21a7c40790790136) (q (ReplayFast.packedGroup 6 0x5641a045638a0a0ce22adc1671799145e0b388a08a230bb4a12443b87fa10ea171c0c508da0b8ca29450d900a00c20c6c2e907560e1c0c642eb8c76514c23c802f12e902e617580b889a30b1c5b4409d94d24c6a03ec07d013a03f20f4c0c508da134402f404d85d6088c0f081e900990d1e11f83468a030ba449143c1971649420fac2e90782248a05cc1f5017113de9618473038d05060a092ce89eb08a480d405780ae083a276c2e903e5130627785e6885720ec9614029803200a4215942a892f09fc24a446b8a9250a423580d8891b0eac446407ba34201ea238c04f0855111610781dd2425071e0e38616888711c40184431a31220ba20ac5f5026626fa203d12107d90f0e5c58734864b059c9124111871609c4068839706c60bc40f24051871609c419280a1013e0d8c04582ef13ce01441e1811108da186a068c38b04e2034419283630116028417789e71a7209b202ec27100b90f768038af08797152445e93570cc6197c1dc431b87620c6a1e2c6e7110e1f9a1ddc621288d080e9d7820326710ca623980cd125219ac19443b984e2248c3f892ef13a90ea662e894b15250e5e13894470c6201721c8cabf176e304c4828a20871b20443be878f17750e260208392870b248c81280d080972144025438184c23de21bfc013001e0c545db437395ca30cc33f82d32866292218bc317001e33e218bc373058e004c0078bb701a20c5a1bec013176d0dd67a58e0a86e7003c5a34371977e436c60e436d8ce613b21b3c6bb1d110d8e2d5856c86b71b9c2ca434f8026528a1a4c013241d0cde1eb8a3e8653242c480432781ae20a2191c1390bfd0c7e046837284db03cc136431b84e227d445a43198c5a262218bc67b14423164a1a8abe862b2afc7f38ce686230e543108966861753dc2094307811a024429f400f9dc6003a110c9dd1431080e310944283e7088c369400f8d36148c0078c551316080c13b80410442080c10d86a310221e3c3e881f284434a0c82284eb085e1fac0bc41f38026262c13b84170b3e0cfc0f981e304c208820d4c6990a8a30940d441e389fe1a9c0f181b71359080e009898b082e086c35188110fa2080a17fc0d70fe50aa63039494844b14042ca41a98a8a267a032c69b00ca148a04cc14704a90196373800f00ca0b1c1a8838f07e501962cf898b1156003c7718351035208941db809900c9089691b8351028e08940c282a9058a013c12a41a98dce06a2172c3b70ab5046e08d949e85c3004c57942cb82724d1472e869c854b15cc8c8426b82724c1c4a5422199c6315c7d08aba83e72ec43538bb2801f1a6c291801303e602c4007873b058e3bc433a838f04ae1b9c2cf898b04e2015494f898f084e03141f792c528fe1b4472242059f5a252a101cb4114a621bc57941f380262bcc0e1ca5313862414584411587620e1c370859f235e0a1c1f7400f9dc6262c0078205082e4ac42cf821b038630dc34e88110f1e1f4406a81bd079a010419f826120de080c08a8483258a188483e81f2822b0a4412782511fba3b947f78e6d007e073c08a42038b3e262c10281bd101e41e440887d1001e105c009886502961a9c43782a504422dea06ac473275a151c06687110982035432b41f3854a1a9c9da41c38b3e262c0078ee3031610841028edf115619d40bf86910082393c19f820304d600c451884ef0a3e04647db41bd871609c419f417f88e64eb405f826f006220ec95092c3023a1ff208ac1f30e361fea067d4e72499029614c83d90379003e0098205131648dc33a817f09d6167c13b90c105e619c434a8d290316070c0208115256202941478291049e09442f883cd208a4a0c8ab86131262003c7f78f3b205e40ac2e384e4814b01540528b8b019d0aa68609237084e20ec2c4417f9316081413b869b002643040bf859f0082080c17981c3022a4ac433a8ee31c8a031494f8291049e0944154854b0dd10aa62c083cd27be02ac007894c822b262c102811504ef53cc02a8324822b19d42cf8277131648dc00990c105e6045213bc20513160c2c13892b1002608144c5830b04de098420b859f043619d40e190c102fe0bcc3488fb7008249ac27080550d460a44408824f0fa213dc45b82ca840b4ac4303898b082e167c10d820504ee0b94170427784ee081610286690cde004c4c584170b3e22ac10d86750552108421182ef072623743b484730d4620443e882ff1d262caa17fc6a7163a295c0aa8af68553086c4c58205082e0bfc35582a885ff1a8c40887d116821a9c5a142df94a22c1c4a58af0840b262c20b859f0436081417082df05cb151c17242e1a6da203c83c88110fa20b843538b2d161a2d749f08b6085c34db4407907905c10b9623993ad0e222e2c171c4b500bd0b865858b2b16aa4f845ac42df840a09de10d82de840b17c4009820513be0e4c2cf89df0dbe22ac33a86911f6e495c2b487ef09de0f141b789b70ca9081610d80130d4620443be88af16822bcc98289c280cb262c2cf92372182081431a806504ee3b6216fd36d101e41e416f41d5839e075216fcb49169a2ca49f08b088553294c59481c116890a9640d87a110221e3c6158c6d1fb6329a12bc6e7170d088635383a1073a13dc61f84e125a9086e2fc92b0840b512c962827701ae4dc2101c26f067d07f637d849683ef1b5c36c85010bc1) (ReplayFast.packedGroup 6 0x143c366434586f63fa219bc18f1ff2142c7bf43238e3a3ca218fce591fee218c22b90911fe10c5e72c86cd02c6447c7944313945207044d542eb9b021af2154d2b108e60c9a140c201001d09ce0f7821a844f15646468868844b014c2cf80bf04de4b54211883a8433080410c92b084470cdc18942198c1619d42918041210d07b60f6863a841f50e43bd87db22a64a941fd92ae83d350145f240d581aa32d457381b91495035606a8cfa83330e3c491827112ce24a44fa83630cd20e0c97784bb13f6163c18f40d58332035463b8b6d133234dc2cf8edf124609c41b182ee83370e3c1388967125227d436d84bb1716163c5f2419981aa31dc5b683ad076234dc13885ca81ab2b9c5b68d370cea0e3c06a80130dc22f7c67d859f21b2349c68b816705f60c8c95781ef04c2061619f898a81ab34f45738b6d1a6e0e3c0c28c3519f6167c06a8d270a3a1b646994185804a34da0b5cac7183a24145df413fa47a29a2090c2b920de001a07ec5b30849037665f8ba702722aba053ce9704c5025e1fc843d262e025a04ec66b0cda048203ec22f2561009e5cf89e3038a2f4a012c0190d9e148a00fc527033100661a88013004e0ed400c8521003e0b342a9807d0286009401383b50032007c166855300fa0d4416383df07660edc373805f08121d442e59311062d007e00c802707660edc1a8805f003e167c1548223000e07a49878184803f004c1a880190286148401383b50766007c1c785eb01b2009403ec6990139007e00c8699004e0ed41d9801f01b201f404ec5a50452027203ec351002614840a18025a6c2029a00fc01306a200640a186990a42009c1da83b3076e1b9c02f80c50bd61ae435d801f0b2a08942b08507009a05f4260807d05d6195c2d28229004a505203ec07d044d007e06286990a42004c4db80f9003e0dfc12a82290da5007e35c827d003e484c2088348803f006c00f8179208a0bac23383ae804b092c70a80fc8033004c00c8025115604fc045808d06a222dc44d40a78c1a0cf47a3402786a21b9c9568027014e086455383ed07d21aec16280dd02b2289c06c84b906b503761a8805f1f4e0d143b18146804f004c01383510dce4ab44558019041e148445e837f1325029e34c83510dce4ab402f80a70cde198c33688dc814f004c1a881430dce4ab4941869900be0f5c96b83430302387491983e9045214840098239067a3d1c140816b0ca9017e1d5805f06a20fa202fc18d29aa40041d5805f014e2d2c3ac8f511f4e08e411692b116d1029ea6a818d00be0e1c2948615151a4b8c9628b6880bf1234166861506a20e1c174950b0a522a34973827329aa40041d581290eca502c97187790aa612f40cd853300be029c18b822d048609147fd8d351cf2412c82080dd1dd91d96094835120020eac824824504720dfc1a087591ea112361a8848d0ec91d6630a8351070e14a454685470eb206b23b2c54d059a18541a883870a522a34973827329aa0eac0c683ed0d661d6430b86ab00be0c5c5a547598cd6199429d8a7a8c2b0ba41a883ab25ae1d6435892e70c2a0ba480093591ea11236116848c8eb30eac1c3835107d9123634c848c87731a447be43978cea23c21accf7b0f350a762cf8edf0cea0e2c1948271256603341ac89e705de53a496583b915920e5c83b8a0e84ef1a2414e41bd8b3e09c44c581bd017e09da3a0c1ef25611ce63be87d105f2196486e473583ea0172399c6dd10451c8e1ca85008e371e0c3ca8bba8e1b08340fd803083bf077c39146ff8b8a01d237dc0670112128c8a241418282504219bcadb066e06ec65542038d0e1b7428582031cd51bbe7398e770a4e392a374c1dd0026083a18dc38b0dc20c6a1cfd2cb0cda033217dc2d502ce0bec1918463073e0daa193d233064e4c3a17dc13902ce0bec78092a480bb0e2c33a83290b3e04ec1388edf06c6279c17782bb25962b2402e907727211b663738750860b024c21080b10b3e174406a4203834e0c120dac811101e1f7483c820281c303840da46d78936207a23cc01b1e19104e20984788da7183419e86ab1cf2412c7a381631cad12ae25684ab207d1b467918f328d2f0a5c34b46c992fe27da355c4b50c750b9e0b182e68d2f1ccc9f646798d663c5232bc37f19ed195618e902d20223d1c3a08fca8bef201c2fb464f9fe612a47fc463582520f3a318c7290c46139230dc65121c10a7630286ae83a7074c14e870c8c2319d421084230b5e2a2a2ffd41300620834434430f861e2ac22d1c5a314cd179e2a890e311c115b62a38fa48447088c2b645e181721782111c2010c22088c2f0c6750b3e024c76f8c668a231a6428845d18cea167c76f817e8b9b12d4388456d871e3aec2f5929f0125130617684c0830b167c0c2898a881314845a5840903d3152433a84c704321a64373859f18aa07a42b6871123e2013423d82248b97167c00345c98a8e11cc5394325827243a419245ab882e493a2c9d2db258915b66818031191a108c4c544098c0e16748b78229282a12fc154856d0aa50aa6114859d0d2e19d43038805282a102415445918b3e4eb2266c68d0c0a13342e4859d0ce608a49c68805080632322c6c5b50b6e016c3ab458994de15446654185a46e06122c3c42108462542249c9dd092515e65ab813914b90b961c782e48adf519426a456d876a)))) (q (q (ReplayFast.packedGroup 6 0x43a005c07b08fe3fdc0058ff100d203cc38394bf02f701fc72c407b821e3fdc0058ff100b23ca403d85070a163fcc7bf849d089248ec0b4d0af1c2101ee0878ff701da002c7f88ff9093e160c27d8e5908ae01ec26740f380163fc43d6872d10ae3fcc28380c11ff1038e03f8edc8017038c0058edc81c7015400093ea81b7006c17892cb014501de8e48076807b3fdc07180591e5200f403480db2766396206dc0db1fee3fc40b4844901e505a67fb8ff100b23ca401e816901e703cc7f941699c721c5c3d483f7083503ce07180591e5200f42838ff90182365c39740c180b23ca4034850f29b63dfa005c00b01823fdc23d810e8183030406d8e58818303cc02c8f29030e0302079c4c30002008c431400b8a0e3fe400580010a1e3dfc079929f1db9002e2418edd001603ce02c8f2900d20674079893e828301647948e1101e70ac439740f180b23ca4000847f01e23b7438c80df030e1d5407984dc821f12bc00084d881e701a42c0858b0392064c7fc40f180b23ca423f871d1db90386a5f91a10dad036e0008022818303b4034803524a901ee076806900f5025e2fd8a46812b043ca084069800201a472c80951efe05749378f28812b01a472c80951fee00040118ff10a1e3fcc03f855d1db902560608ffb012e02340348e590002092ca8f807f04a23f647948edd1fd6020c06f8187235602547f787130a1e142c8f48ff31ff2193c7fe80670326383a060c0970e56068404680691cb200042fc81290a1e008c28580c11fe63fc43278ff7089648ec3da937b0fd202bc2e08602818303b4000850f0046142c7f98ff11ff2193c22588570b06425a04bc0691cb2000406094750a163fe4794800100463fc40228fbf030636bc902807f00263f6476e80df012e3fd406d8ffb04a23fac8d580951fde1c4c0d3815b0a1e158c7f9864f0c1e019c22e829b1ff9036e2858ff1008a143c7f9864f07ee112c91d876f083903060348e59000249ba034c1631e52016600981428017143c7bf4001800203dc7f580e11fee01647f986451ffa19340cf8ffa800300040058edc800300040b480f11cb20e0c8cc87070f5a000402c80f1070601a47f880f31fd639640708ff71fe6127403381690c8a3ff40608fef245e16f48d4898f1fe903061ca83d905460fa4495406981e239647f9816901b600ec03b870701c23fdc3d6885680b3141c000c0011ff203842c18ff6801739640b484310ff500067fc80011fe601a476e808300ce03847fb849f02d2036c005817b01c23fdc24f816900b2396407b8feb052a3fa41d987cd228607aa02cc0e11fee127c0b480db03ba01c40b480e11fee030405e8daf2286456c41886cd02c60c5c794810f0d32141442b89a11fe20fd402c8195028105ee7fe806702f603847fb849f02d2036c313819703bb1f34267419782d2450caa8417b810603847fb849f02d2036c005c00b063d01a60008ff31ff203847fb80f31fd601a40bd86451ff905ee0788e5901c23fdc7fc8169032e05ec7f84197893e00ec72d417b9fea064c0798feb01e239640708ff702d205ec7f482950dee16f45c5923304cd05ee02a8ff501e603c40708ff702f6065c13f92090dd1065e72c81971fb105ee1fe80e11fee127c0b4939a80d303847fb849f02d2036c267806701c23fdc24f81690f9a1f248a1817b10a6002a000cff9000201a47fa81dd1dba05ee079817a83bb3fe400080691fea0ebc72c80f702f73fac14d8295075a3ff2034c0e11fee127c0b483b30f9a1f2c8ad87c10e2a01a47f580f301ee3b7472c835b106101a60708ff71b5e0a6414d82951fde3ff47f4817b1dba390c7ec81dd00d23fc402d8337064501a61f385250a4e01a47df4337818a02f42018031088e42c42ef93a882f73fa40b480e11fee36bc0788e59066e3fec4f4898303b21b347ec8f2904fe05ea19bcffd01c23fdc0a8814d1fe100060708ff71ff2127c19b8edd01e20ecc72c80e11fee05a406d835b00010ece0b480e11fee036c267400180c21f343e4915b0016000403b433781c23fdc7fc849f02d2036c041850f1efe018c0ce8336875f00d40708ff7093e05a472d43378f7e0c7e3e484ce82d303847fb81691ff6116c72c80f70c9a3faa0b4c33701c23fdc062816902a2175c7f8831f085e03dc0788ff51fd63b741d987130f46563a0b4c33701c23fdc06d80c5017a36bc7fe83af1ff20ed47f8909102d23c3c2ed850f1efe018c0ce83b707be3fac0798edd0d9a160c1f68f2900b24ea4715941087db061c3a78e1087bf3ff407086451fed0ede0708ff70942036c07b80f11fd63b7414d80830eba0eca1dac0e11fee115c72c80f70c8a3faa1d7c507066f03847fb80db10c63fcc07b80f100ce12742278feb1dba3fec04183b30e261c540cf8ffd05361c840058336833f03dc7f580e11fee12740788edd07661c4c3d1819f10163fd20cfc0f71fd6184c7f4819f075d0ece72183af84963f621d6c6131fd1038607080f91cb203d40678edc87571c24158c7150e3907aea2b86131fe9038607c8e5900c203d476e8035010603ec7f580c1017a36bc3668163062e3ca4087850f0a163fcc3278ff903260eac158870722b61eb415180e1247610dc7f78fe91fe20fd42b181eb00b200c21d5c0f91cb21b340b18f290a1e043c999801328210e0e28586cc86b7) (ReplayFast.packedGroup 6 0x72e1688670839307245e88bb503962f5457c867511d63dd440887d10b3e3b7c0da812b178d072e57c8bd1176a1b7410c41c997a22ed457c88eb0e6902361aa84cc803f18b4347801f011906d6237817e835314d4a7741a1815a06f20cfc5590bfd061e0228c4d030e31c43008013171e0b2c54a418798de390458f406f8d5a3d0a035c6df0aca01ac03785650dbe061a037c5650a8a01ba0cbcd59032b37cc2268de8830f3f3c0d44069825201a40c380d50266025a0c3c1291a2506062a78a6482f705941cf4177802605a20b5d14f02d327640bb89e513c2276c4eb917710221f444248169131626e4182816a82ef278472089b882d7105c0f14169840226e20a0c725240a16ea087c5bb0b6a1684646410382ba38f2079c013175903c6468888281db4ffc2db40e38b4216e2070c167041d037e2e0821481b319d437640d394d2511a046c6e10cea18b4069806b0d1e0232060c201037902ce3708218815b167c06681fb041a53d423b80308147138c0da408d83e21894289949280f702341be801300f602345df8bdd0cf643b440888190fa21fd49b0910109f213fc5e484e1082e25842198bd0811f2f249b0910080f7004c0468bb713c229c404781b900f5023e0098a7111de27840dd83c517a1023618a808f014602b4059808c81470bd406080a30119030604780c11a2a19ec876881b0f4228ac17a936102d617d402f82e903de0e1403d40c185ea4d847a540b383ea01440f78fbd13e6429c60e40ad85ea028e9b083ff06ea229a047c9cb214e2d4a046c9fd214e318203bc12900ed01ee5ce8c97214e282a034d4dd17b501261068396808b01145a88e411a1101166848d0d16a20a04686804518362d440098bbd0092343c33f896900d22b1434f8811101e453c3c7907903de06f41128c5f19fe018e0b3916c809334340228c1b0cfe2d440098bbd1a1219d40248c5f00c62b14034914f1eaa1a7c0f788110f1e3a1c64a838f216a151c67f8167255e09841478485246501a65a882010435018e6848d0d05022d42024cb51040206f45a84045808a34340948063192a01a462f807b0c42022c687862d1a1619f4672869f10221f743c78b5112d20b54684808d04c20c14562804906d50236310808b1a1e1a4c5a889691a1219d42cf923308c633941b185d11dbe2b1467f895102ce19c4270852e81170e6c31a407b9a1a018c64a806918be01ec6878013177a34243498ce5258a118ca2582610b3e19d45a889690b2204f476f8ac519fe25440b38671255e1384869407b825201a462f839b00ef18d48bc807390361e847d7406996a207d42808d0f072a18d4310813b1a11018e0128d088093059c67f404580262ef201ec54906fd007e370886a8017030c15794d68003007c01e8edd000201840bd400180f6007c7fb858301da002c7fa84a50326022402c8f2900d201248a2872124361cc48a481831f7e01dc0228ff1080600040318f7e8003000400f803d1dba01147f880550146022c08b8f5122ae00c40bb836106f607341328fe8809301247bf80730a1e01de00f803d1dba3fcc03b807f10c501de0058ff507fa450c00f89a11fed01ce00f803d1dba01147f88055011601ec7fb858301da064c2a6800b00b23ca403480010ea607240e58183057e028c3fb8fbf1fd609ec14181171ea208849bf853a8093007c01e8edd008a3fc402c8f2900923fac031872f0df201cc8a58fe91fb207448fc406380b23844794404980b23ca4080807b003e3fdc2c180ed032601a415f81cb0ea61cc44194045803e00f476e807b1fee160c0058ff500d203840bd401f80f60164794801f1dba1c7438b87150e6201dc0608ff2803f012400f8ff3008a01fc999401f803e002c7fa807b094a064c04480010a1e03047bf90ad00c602ec07291e31cb1011600f807b0326002c7fa80450df6450ca2b4077803e002c7fa807b094a064c04480670e42011606f80e502f63b7200fc0ad00b23ca40248ff1008a002c7fa806901c63dfc00f8e590a1e3fcc9998076803f038c7bf80591e52007c0818fbf034203648ab401f81c63dfc0788feb04863f6405980ad00923fc403d819300163fd402c8f2900d2000400f8fe9053e0a840e88fef1ffa1bcc8f4897f0eaa023404585811d9a072200fc0e31efe03c47f5829300923fc402c8f29011e007c7fe82a71fde069c4038ff300fe3b741288ffb0e3a4a743d3401f80163fd403d84a500b23ca4057897f034216047df8183003d03c60008299052a0a6c7f78fe91ffa023c8f440e380163fd40248ff107f20164794807b094a384439787c1001611947fa404981e23dfc02c8f291c221cc43a980e300d2012405685e50b02050476e848909a9012603d80f11efe0164794810100163fd42528193011201a43d880df01ca3b7472c80490912389a078c00b1fea01ec25281930112016479480690e4a396401b80e501e23efc0d080f30a4a06048c980d9811a000414980d9096a3ff415382a1068a3fba079c50f1fe61c9472c80591e52002c7fa81d90e0e1e8c40e40f19cb20164794800b1fea082403d40e380b23ca40c3880d1db901ee7fc850700f603c401e80e310c503c67fc800124f901ee03d8ff8807b01647948187007901ee2838ff300163fd402c8f290a16515c0b48f7e8017002c76e80591e52061c01e84af01e2)) (q (ReplayFast.packedGroup 6 0x2140418881257224620f4c271054607a209dc59f069a20443c7813b10221e3c4b68747010a020c1be92b92566246209dc013010a021c46688f702764a9c467437d827622021bad2b911010d3604288110e8e020c00988a5117609e695c887684e701ac0d6418991be4a94471414f825e2044012878f002623b44b6805f123d04be458812f00120624407907904e6251c0a78501072a18d47628278829f0624408878f029d09ce0c488110f1e04bc00981f506f90626004820f025f04bc45882f511fe0024040893d04e61e441be805d125d053e009837c801300240c4814f1161078e00988a4831306240a7834d038223020c4c877029f0d34009800906ea0d340a7800903c6062402281c1126506267dc8973031224da0f1c14f1126223c0f1883e86fb23544b6891486eb21f480b88d486d3004c46f42a5802623da0a7c2a50ce600240a783690a8e0ca4239868b09d61e5c2e4811d0ce2167c49e4369829e0024497414f829e07041b4436d922e06844af4369829e071441f414f854a19cc004808501060da4442893b0dc6151495d814f122a23544b687930e964ae44994369869a225c0dc8866869b148415242a983de3be2105c20b28ed0a964518009128a06e44384279877621b20c4c1c510bd04be00988d4801304bc29088c9025e0e3c4b781890f26002449283cb12c500261c7812f0dce0214041808706c225b41b4836b11e60e5416d86771222095c1a6925f00122aa41f5914b04f23b3a0c4c8a3025e1b9c042808901061d2c3f092b9254a23cc459897a825f0624152801306da04bc42c82a9025f4aac1ba8169025e21f21bac089010a4a943ef87d3255649b409c883e86db217c0dd8892854b06244b980b500ca011443381e382664aaa0c4c189054a0db40f190050a8e21521b6c1e300260634802854706da06ec444436d810a020c032890d1186225a154c1bb111d078e00981e3115a15b448b41e38552078c032887d037605a20f1c085010625b43c9874b2572078a154c95b0ada0aa446242a591460a9400988f2854b23244b7808501064ae43a2915312da24941948962831302140418013031223cc152892512da1e4c3a588a3257225ba0c4c013031222942b688da831306240f1c8770ada22220c4c08501060db40c481e30e910db609c88bb0ada256a0f1c7d30efe436c17c865909f2241c0f188ba86bf442c1f4435b8ab62e421a4c02f0b5a09bc1a44353849e0d0a048c09108850d2630c874d0c39044e03f811321410d162488176866f19d42c385b10ead0c9e80e83d920550c8e9b0831f9aee1af218bc0c323190c5613087bc862713ac83b43119a22344a04bc09714890bc61898a0485cb016c1a442b19d3e22820f4c59f0c32172c5c581e88553167c154860503590a7e4fe829f1c8226f2157c01306bd0a9e094869e84e719fc139429f93fe004c0b489a31fce27e2139c77f1026401c139869e82ef05dc14f8a1d134e3f9c50a42a3853a0c6c39a42a190ea099a14fc1c91c82270214ac3a124390a4e2cf836d1d290a0e05a816884f7139c86d41a191560682132c5ad09d90016317800483ef1a3c0fb42218272138c0b3855524962fb2104c2e9015a0fc2093c1d1024e07220f9c8ab0b3e0ba433a81f3001e081c0fc875683e722ac2cf82e90cea1a6462a92b5191a07cc4c584231405049e093820918aa22ac2cf82e90cea1a6495a8c8d03e606f44c58a030846003c59e4209824e0ba433a860b10461ad4887940d0b3e1632093c127028f182c88783550d1a19d42cf88ab1c824ac492780ed099a051c19384050a19049e0938959167e178465e41278412049c0f88201042b54342f0800e824f073401288110efa085458c81271dc5085658c8b3f025208540458b26842b1884311944b07023212107c1290d4508266298ab712ae331459e8cbb01c20c1466741f18402086400741eb99c22ae47f38cc683a307240e8944d160d074660789030bf2182c60691791022203c3be9079180629f40e881ef160e06f41128be7180e038460241d194fa0bf409c8c04839b04a48bc41c98732320c05a8ba9039a30240e48cdd031a313c66081d1109a2ce40f58cb883a30e6464180b50b5107260e68c0903a2072462741d194de073460481290732320c05a8ba90b523dda0e6c31d0e7a33741cc8c83016a2ea40e881cd189e2acc2d48bed167232e40b381eb8ada332a0e8ca6f0742313c0e6c39919060e1c0e8831d0e7a337459c8cb9039a15b42c48cd283a30e6464180b5175229bc3418ab31982252c3bd8b3920f228b487286c30622313a0e6c8411971072617481c914de04a433d869f101e41e41ca83cf1d8a188466d9447167107264918b3883370b2c022406583922be40e88bd517a2066c10080648337066c0c381d1039a2f4c0e48bd503d62f445be8af904321b849a58bd6833707245e88af904e21cea0ccc199033507ae0e4802517a1078e1a982e483bb0b1c39d820128c1074e1df8500839307245e981cd95f202c45e841c983922f442fd8bd51c822be20e4c5bd1736239c0e48bd70d0207445ea8be11022203c40d878f20f21e143d081cd16fa3e0c71986210c5207740c3918320e250fc0c980eb03a5077657c813b17a107362de81d103922f545f0880f20f207320e8caf91c822f420e6cbd71d8a2be41ca85011485) (q (ReplayFast.packedGroup 6 0x4c5cb8c8b1656167c76f81f5153e06d461e8c9305aa059c1ba8c9b041e20443be878f05ee4abc0f78261008206121becc9706eb1ccc18acc97165608347208c9a841b2fd41ba8c990d0a31f42fe89350d3e20443c78b2b00262e5c169837d192e19d42cf820d229e07bc0f880930182322c54f86b5187a06d419f831519250df6595837519322fd449a8c9d2696325c61e829d19150dd664b80b116550db64c592c518aa003c21189dc86d715f439394a4851b0a3400740cd871619d413887f1019a0a8c29c841286d3152470c420d841a3b7c007434f8cbe19d4a704009801243d21a6c009087100460048010865300248c9431b8012525a17dc00927550b5e0048e08855300249b542a780124e02152c0091c9909e600486ea8177002405d420980121bd20fdc0092279078e004882083af002488841cd97161aac25a833b1049072ea5980d4834b068c0d28e6a829f2d3c7f38a56817f02fc0a78aaf1fce32fa0ccc69f10221df48ba8a931fce31720c4c6df03e105fe1d88851033102fe02f80bf199d053e0098ba6827739044e3412f8b561d0474540bf817e285c0e28521199102fe1338687252231fa02fccd100262f3c51d80bf1a5604bc6538ad7025a04ec35188110efa4d443cd805f185504ee05f86011a55017e02f8c6c825f28ec0dc8ad6817f28ec692868b2522148465381c51a4102b6099873881531ac435c83ef240d02262eb860c810f0eac0ec408585ae0bda041c6952719020693480f90ee1014e3418e6280a3004c0b48051053e014c0f789b5145e291c2cf867505f628e44e684eb144608340fd90690b9218dc0d6811d1f0d014e523898b082e26d4009816900a20a7c16a8d5d145d01465118a4710e60a8c4e6401f8b4a02fa004c00900a2204410780511022002483a801f121e0304454401f8012014c00f88fb00a2204433f869f0bf2249c2fd891f10da02c4535401f80a220443c38009003e020433f943f0d3e08442fc8083054a1ee42fd886c8107021c004801f0102021477c81ef00a2204433f869f0bf21e3415e8787287e08441eb869b069d0206028881100121a8c00988cd010e021477c81ef0436243a029c051102200240299179010a021c00f80090cf63984028879d0c86460a029c0511022002400f88fb22f2209c7c1879d0c864cf2028c013039605fc004805303de04ec040805103ea07344b8405180a607bc0e5808100120dfc00f83d700a20342040c05303de04ec3c788df12da2462029c17f001202043be80530106237c80389068107072c0bf877d001207d40e682a720e623da040c0ad0f1e1df400f80850151014e0e5813b0106014c04040838106022404287dd254a072c3be8189029e07d480389088103020409740ad84f20a9a040c0830276072c3be808103ea02b41a6408382761d1c0eb81e3010a020c104412f8276072c1ba812f06f9078e0e5805380a6078a0ebc089010a1f74952817f0efa00240a78981200e0734484413b811202143ee92a5039605fc00f83d70012075c09d81e3055206244c081cd01a10aa60eb81cb00a2078c0c441d782fe002410d86a281530aa40eb896d01510aa6467900711f509e63c7877d010a021c329836b05ee233a0d0c1a107e105fe3c78081039605fc4ad827912320a8c4b5427992da0da20bfc80f20f2072c3ee8747010a022404192a502fe09e40f18013029e4ae44494279810a1d1c04180130413236c95c888883c70ca4009837511d905fe04480850fba4a940e5878f0012020433a859f002605fc76f8053037a06241ba81b5044a23da0bfc01311b625744b6836c80a707ec10680130b3e19d404082a303120df4237817f1076014c2c3922709ed072e45d81e3010a1d1c041827882770dfc004412f8fba1e3c00f8081010a021c476814f0cea167c10681fb041220ec46792dd11ee0dac34981ca803f002409d86a1001204bc33f867b0cfa21b400f80a9002652a447b40a98026233200fc0090cfa21b433d867f025e007c054891311f60ec4316885c8153007c09780090cfa21b433d805f2952249a00fc085010e25b43c987e101523be40f782a9001219ec328801f025e0214044899512ee4cec2a685308553002433e831a815325b43c987e1001219fc328801f010a02242978908803f002409d8383003e0e0409d808109d61a5415480b11dc6181c2ce8207118e15642d3822f0112020c23b80a91dd50aa6154800887073dd4436401f801204bc1c08013003e23b446688cf070623dc37081f111490e0e1c18795105a3a6c14a886d0c4202c42c88af2803f00241c0813b003e0aa683a890e803f0e04004812f02760aa437081f1115219fc09d812f00121a7c2fd801f10d90aa600482a910da30dc2fd869e855300248768085010e265449382a91dc50e06004813b041d0dd63c78747010a020c4b68374869b243c80388ec83131f743c780850112053c1a6896d03110d363ee878f123225b40a7431b9dc621b20c4d2a51239053e0428089031104ee408812f029e0d3409d801306360df63c78085010e0df44668e1b119d04ee09d83808707021404392a6870322644088747010a020c00988ed257225aa09dc34d101e41e40408013027618841c088cd11ee0a5446782a311b50e061a6881106fa1df404082a3037a02b40f7915d07e10df63c7896d0e8e) (ReplayFast.packedGroup 6 0x198c2858507271e13d204dc09b028f19cc33a860c8247050c18f409b8cea19cc0bb84d10cbe026c0bf8dd9024609346ac8039280a051c2c786ab097e12ec6fe8df3087637e20a3c65f02ee05fc6ec82351b7219cc06a8e03028e185a0c4c1611a9505fe33986750679049e21787108137049c33a86730136495c8d8833d1bb2023c12683c9015e046a04dc67302ee19d404d41778cea01ea0a3c5c7085e37ca093c65f29f5048e6d482411bb1046e6fe8d590086537c90584571bd103ce6ea84511ba103664d78d42811b1ae499f8ed680bb2c146e6404380ba1484021405d8392036402e80130236010c0468cd51756330c666817702662134628818d038a3212046c04300ba03cc009831d0086023409388d881e71674302868d0ce61b7486280f31e2e0ccc0fb40f38c0a4314346832d065e39ac283938c81b3017406c82670e66010a06cc05d00860d5402181c900ba036413b86b3280e023206cc05d00260c7408d8127175501760218189227207240918c81153a2fc40798c890312010c344867328ee017461d851d18fe13ac06c81e100260bcc08e906918f50176091892d164e017463d4123824603cc66c81c11571048e0c480f30246010c0e4814704162c1a091c1890086048c59c947703de05fc0dac3210c7e234a0c4c1c90236010c7208b3a81e7046c0798189190a190466a418980862254133411b8236048e0218e410391046e59c812302362cfc3118b3f0086004c3058af1024e1d041904123964e010c0e4868b2521046e02182670dba208c08d8b070236010c133860b02ee05fc0918b3682ff004c578412385a604cc2d590628237010c720826681e70a8402140eba74a1c6c416408ba3de0192021c1c900860c740458127009203ca045c0f30086004c578817f00922ebc04580251729022e5c480f3041e203c83c808b274a18848b78baa808703cc0098123031219fc02481b504361a7c408880f10361e3c83c811b00862cfc06ed3e101d5010e07980130246062402481b5043619fc34f88110f1e203c83c811b229e3d6c02187d11316105c00783d7115606f423486fd057e1db4182907101ba1a9c62541b583de08045788b3f229e0c8432188d2831301240a3412381e6004c091867f0d4203cc009812310221df40c481ef04020f720c4c80f20f220443c7877d01e6004c09180490236062416f8b36831303cc007898b10221df40c48a9d129603320c4c41701e6167c00b880f20f220443e8878f11560e3c0de81eb044a0cfc130949f151e21bc625411b95e22ebc0bf8b8902360a520bfc8ab05462e92091c147002e2fc2079c0f3156e048c0c48ce102fe321c38d882d274a03540e480b116790626133859f0cea048c1b08957167a062465d8edf036906261338123199e0384662412398a6048c59e417f967a05fc66b81c906d232ea0bfccbb12ae0624670817f18a6099c33a86e1016a2eb455b8773199e1a441108cc483132adc05a8bad0d7e33140918c53064a333c0c484eb0aea4b0c65d418989d632ec83495210392167c06c81ac8247255c0e482a31975045608a80490a42344a08ac045145606ec56340f1a29e304a05fc01326c1025e103828c809301242f8408f855e3762025c01315ed012600980170092012c04787750726277c10788110efa0c52047c07b00961b7c3a880170092004c1c980bf011e025a05fd4b106de0c6204bc04900d6004c35f80bf0c02025c57b82cb14ad025e0358049169d023e0098049011e2cdc271809717fe17ec55a8c0b082e09ac5d54097822a1a7c408877d05bd023e00b804900261b7c02587510726167c33a88bd0d22180408a869f10221f44047898b051a105c21082ef0ce21384353869f10221df4009804915ea2c2c18690db05a6010c52a8b551172202416c859b0b32385c104408f8026180402481ef061a180400981150092138ca96932a8097012c02482e08097004c024837f03de012c10788110efa54b417e404b83860126025871f0dbe495c2b483c70092152445e89b70b29012602581f50dbe01ac34882c106920dfc009820f10221df41ba81ef00260bdc8ba82fd05a2048c07884c100923162025c1890026005c34d804b0702023c18894dd214e025a047c0130fca01ac1c1808f177d0e0e00993611eb50e060c480131c190df615181a086eb07c45db430d95ea453c585430b9c2a015c001401780f61b840f88016860f004ca9641158cfe19f460f8b8105962a2200bc01700f622ac34d83c50a45020e2ce8083243e16d200bc30700f6003c08a80170d2219d4009859f061a33b4012830a822b045403d436da2e2493a18acafb164254b43cd43078d3601ac29141fb839e07ea0e8c76b04ed06161838e84828f07445bb40eb9f0638cc256839d05a61e843c1870307b6401c86180eb03260bea066cb2b019a32640588c96819b2cac0668623193a004c5cb8621192e0c540fa87d9187a051c64d820f10221df48ba81ef06d9051e066862306fa3272066c0cd062a0dd464d8185028e325a066cb2b062a0ba41ba8c9b0d1a325c49a859f01990dd60c28c9d062a18d41ca837505d2248c5954375830a0c5464e8635187a0e8c5958c3d062a083c407907910221e3c64e8c97062a04a40098b97274e07bc0078f77153e010c16a8935044a324c3b687bc830b325c33a8315126a))))) (q (q (q (ReplayFast.packedGroup 6 0x5848f9408f811e12b42528dbb1bf63ac4a448d6c811f039c0c982fb1b76361414d81e28113002c6e48da920ce380c287829b095a078c6c9404781d20034004805b001612d490c8a1b008e32b40474047896a486415d923d0b7a002c33a86770112176408680d923fe496c07a93611aea011c6b840e9814a1534006805b001619d432e86b10ce61b540748cad0c1a022450d810d866a0362074c0a50a9a197435886d50012016c33a8673011e18b4306408f896a010c005867504b203a407b84250912023c0678d6a81d317a471a802f088d0296006800900b619d435c867301d204340528049027e12cc3e7858b09ba393c5b441478cba19cc11e834e827f010c00586750cba1ac43398e011b4e1b546e3860d011217642de8df11b6e11347588de7298e35a2086c00d00b6002c33a86730186035c15982b709ba09642c5860d1b6e36f42de87f881d3016c0058673063a32b4a718255066a148c2c58dc71b6e20046c840a5801619d433980a501d238046d38dc70c1a08f42de8db7299e449c38394ab03b205846bf918b1b2103a6339858b0a450296005888b1bae06ac1e940099ab205dc2c58d5701d2064c33a86731ab218342de805b1a8a002c6a48d471d62002469f84a52912354a006c0a500b635146a6800b1a9200342de819101fa351c75880091a7e126407a948909ba354c2c584a51aad03f66ac80e9847a352a052c0a5001a016c005825f04b208a400580a8814b003402d800b014a197433180d90bba3e141a580a881b319cc291858b0219029633b81430ce6143c29185810086002c06c844d1b86377c6bd819102c6029206cc6730a1e148c2c5800d0b7a002c32e866101b208f4054834f0fd603a46f18ddd1b82379c6d8829901ce0644254826881d319d421284d3027d0366006805b0016286c6e786750cbe109423d8616808f35cc7588002801b011c0a38de11c02002c6e48d5900b636a414c800d085e143c6fc8d93094a078a006cd5900b636a401c8df3001a03a2023c1471ab2016c6f080d9008e141c074c00b1b92039c07b80792b2e1c3a023c0e91a9e011c6a240d98cea19cc849860d00b636a46f08df3001b356401c800b1b920a6435b86750d721ac40c880d9094637e4a94840508f635ac214800d05d503666ac800b1b92039c047832880b7002c32f865d01fa036402d94b90292092411785f302fe37cc6fc8d591b9236e403384a301ce0a5c0b58de103220f640eb416b81fa0364124822f0cba197c02d94b90be605ac33980d5031a19dc33a8149088a18740bf8d5904fe35ac6dc800b1b920a5c6f98df9094648bc7008193011e1cda0c6cdf52a5505ae07e80d9045e1974124865f00b652e42f981490092197c2e6861681b303f4021824901b203f4124818d1ab209240f7822f1b72002c6e486730cee143c6c98161100205ac028418d8a1e010c33a86730cee023624881430119052633a840508f610b207ec1491a96373c02d80fd04663764a5c8dd10247114c02140fd8292373c6a58061001636fc0738001052e097420c80fd1ba211ec0918dd3006a128c067913f035e06cc72a41499a9605246ec818988b2010a0a4cd4b0076052411980010312352c0058dbf1bb6141c2878dd71b1212b40ce805d0699062633a865f0cba19cc4a141498292352c6e88183889a010a0a4c00b0cea19cc044825d0bd20cf46ec40898cea19cc04441239b9e12246b140f780e202bc0ca40e9807600e46d040d9832e02be05782851aa102be22584531a9d028622c84551aa9026e02186b70cea37f46ac84491bd2109423c8515009e124a047c6b70d721ac433b8d5902c6058417580951b2501760c48d888017002c11a80288017023c005824f0051002e02e800b0136197c32e8d590be637646dc850f07c203946c988371bc1023e04d865f0bf219d433983450cba17cc02e86770a1e050c9b081c302c23502046c08d08b20362046cd4f02c635e202ec24d00531adc33a86b90d6219dc0a18322801700a404d86750cc61ae4358808d1dae254c005824f0472023c07d8149031a49d431c805c811f026c005804304a208e4127808d005216f435b86731baa148c6a5800101d211440478dd11b9a175c2878ddb1b12128410f400b811a026c76b895300160b3c07b80a10052010c9038dd91baa116c6a5400b8cbe197406b800a8143254c76b865f0cba03ec05793f7059d023e4a982ad24ea0f4c07d8b92811b00a404d86b70cea1ae435886730cee023441a80a1034e060c157808f1b120d140ae812283070234358809b005220d405081a7034617e4122824f04a219cc33b85231b12367c6a58d950b02058401c80e5130e01440b491bb03063d6a050c2c314c6157c1e9408d811a00a4903408d85860b2404d86b1014212dc5188991011a09146ec40a1805202820bbc6730a4502866e686750cc6248c582402980520564063831d01361adc32f86630d6219cc11484f5296a093c12681ab0346169c9c485230b2a521442180b90de2227c0188033014205dc0de81c38cea19dc9b08d6e837b039433a867302c246ec1a28d9882ef34fc6a192931a8100a604d865f0cba198c01480c901ae0ab41558353001500a604d8673045200a429186b70d6205dc2ca40298d6e19d407d818d019600a426c418d8cbe197405785f682ef026c114865f0cba) (ReplayFast.packedGroup 6 0x262c151833f04c201cca4f83a880e72a0c1658c188097010c300804b161a295c1028b4e80bb309c02e80698c02010a02ec01317922b447ad812d1469004629080108053152426340118d160044345805d037600a202ec68b252228d2014d29115a100469488d1a8017004c0058aa5173a2414505400b8092002c008802906fe07bc2de831d0d360c2407880468053004400585bd0cfe1a6c184869f1022004c008831d17ba00a4572877d0f1e401c0f780d1160a0ac463a402980222daa005c01100922dac02e831d002201240148a9b1322004c088800a80bb00440248cf8808f004c5ee40298052012418e914f03de0dfc7ad867f0d3e20443c7801115ca3a1c63a80d116d500a6008801317ba29c45ec9365202d004633f839d00221a7c03983ce8023004499e92b70f3d00463218262801b004c5bf400b960a2f746598c3318ea17ec324878d07b61fe43cf8789242d002600486750ce6002c3068253047e092c2de80468017002c006800900e21adc33a86b90d6219cc33b852300fe46c42879067067a380c6f98dd9048e026ca8f863105d5002e014800900ba0044034800d20ce002c35886b70cea1ae4339867700860cf47018d931b9237f46f9829b094211246f4847928220bac0ae810105ad01a607c927c8023004402ec50700530034004865f0052017403480d904764e2404040698d62017401480090d6e19d435c86731bb23624a8f834502ba0c7a02ec6750ce618342de80090496094c11f80468053002433a867300521834129823f049616f4006800b1b3e376c6c48dd71baa36fc000829b095a067407781fa808f0024005807f1b3e36fc0008eb11ac500a600680090cbe197402385ef047600a2023c00d001619d4339833d1c0637243228dfc80230034004865d0ce608fc1a7400d80220034004800b0cea1ae4339824700fe187a008c0430c02011c008854d0092188420086770e51011e006804300121adc35c86b1008e094c30082ea802300440bb405b808a3b0c0324011801a002400586b70d721ac433b859501f249bc123823b00fe0a44a968d751ae235cc0ea8002801b002433a800d1baa010c0088455089e373ca5d8dd08023002c6df80090cea19cc0088dd8801b00240058dbf0cea19cc0068011849618346cf823f0b7a0004758807f1ac50036004800d0e4a373a006c6730cea376419e800901f2010c005844b1ba217a49bd4009808600440068009001619d4339805b1aaa351c02e8d4f00d209646a2860d039e16f4a668eb10ece34fc3db90b72a5235446a9849d07fa10fa034c67500b601746a780091aaa432c2018d51089e532a02ec00900b6355422a8d592992002402d8d550892354422a8d590cea19cc30685d71ab612842de801101de00346a38d450a1e0bec0c78d4280b700440068009001619d4339867729b2016c6da805d1bca11340508def1bfa18342de8dd50492143c6d28d8f299e449c383919702be050c6be405d8012016c02e8def08a637f403482491ba901a633a8673001237f430685bd00ba37bc0068db500223694a678eb10ece359c3db95291bee0ff4251843e80bb19d42128009001a36d400886b7080642dc86594f91ace36942de8eb080b70044006845708a2116c02d8db91b6236cc0a886451b75016e228845700b63a3c1248dcf0832374202dc011052e115c0068009001619d4339825904aa183402d808d1b42100c85b81510a0e143c3858d611b56369c6c18d71094206742e9405b8b7a0a5c228845700165364a67875f0ec2449c88b87150e0e465c02d93cf0bae143c6f585071b1612841548de680b719d433b84790a32390c02d8d7b1aca057ca948d8d1bda142c8b3849b1be20a946ef405b8cee19d428c90b70006143c0af8d5e80230034004800b0cea19cc6e28d491b5a53640088707224e010c22b845108b637046e18dc9083205443068d9d29a251ea023c677028500460058677002201e401b80468023002c0a68dc10cea11446e18403216e1c2c6ba86ff0a1e057c6c3400d8012004433a8673001a016c19e8dfc80b708f46ea4047828635d2006c05b047a004433a86730cee0034837804700d2193400586f11ae9011e005800900b9003602d823d008e002c00480110d720a24006805d9b92046c02e400d8cea19cc0068b6880b7011c00580110cea19cc306825e808f002c1178dbf045e08cc3268dd88023011c008800900b617742f48dfd00bb1914701405b80120174008805b047a0222046cda31b490226079804280bb004407e405ba9be010a023c0110012002c6e48dc51a9217746e1802f88a2010a008c00b002200243238dc48023002400886430c9a37fc2f48009024637ba008c0090c9a3552006c65f009204a409087d4801300242fc805b001619d4339867700860cf412f8259045200340468675001217e402d800b0ce6097c12c833d0452003433a842508f619cc19e865f01b217a430b400d8086002c33a850f015e02a423c916680130024021800d00b6002c33a86730022183465682590d9600bc28a926901ed004602380e9014a1534006800900b6002c2de80890022222c12a8d9f1b7e3e146ed94e3056e00e40728193053612ac083805d065100460058147047a143c0088d9d1b9636b46c384ad29a2078a008c06101ce023c6d58d9b1b06064c2568011054e)) (q (ReplayFast.packedGroup 6 0xb4003846d0cca123c8ee851e829b0e541ce85011861051e138899307b623f43ce86530d063f0c3be82f71862051c00281ef05d214041368b74829300445718cb10736344c0b3814902722fb20a4c01317b5051e00285010eee027c1df413f8a9202a209dd0372066149c7e34131848e4ac2035c06b002100260048f16825f0024172412580121032090c0090351046e00490b2809b00240264111801215ea086c00927bd041e00484c4820300243b440fd80121d5a07bc009067103ce00483e281e3002426340ef801247aa074c00914050376004947e81b30024a4940d180124f1a05dc009256902d60049358816700249d440ad80123eda054c00926ad02360049086810b0024911406780121af201ec0090ce100b6a81850104e2074c3d58434801b0ba40d0400b80861804006801f03de004c0058043005a00f435188110efa45d4100808d010a0e1c36c80671f7a27ba042cfbd17d1019e35188110efa44d40928131102e1eec02284c902c6118422f806707ee107c3d2808504f1023635188110efa012405090d7229e26ea01ec04903de1a8c408877d007a19ec04690d71f7a3042046c1ef1f7a27b201ecc1719d63e64512402d803e002c10082e10016004c00f820115ea0024005801f03f2081c0218013001a080435181ef1156167c01e867b011a028c36c84c7005a0044a969100814719ec03280a30f1600442a6842a811b15242a3808d0146004201ec00b003e080400980491601003600f800b0402010c3008049003e07bc009803d019a003420a8aee807b012435188110efa004c01e8b59139e2c049828b14807b1a8c00f81ef0016203c83c8013007a02a45858aeb226a04cc4dd40a9a29e4f843038afc807b19ec34d8049003e07bc1578013015238c49c39275007902a65858aeb21ae26ea01ed01f0d460f6404040298402007e021800b002602a4004800f1156167c958828d0092262c21082ef003e004414e821b082e1a8c408880f1032206c3e887dd20f21fd43d086a716162d6401e80a7008a00a4066401f801206b400f93ad04ea20ec2e740a98016086c024898b082e02b435188110f1e1f4405480110d4e2c2c057c0af16b102a62cf8049256202a400740af94aa018c58d40ad8016003c455859f25620a344c58421009202b400880430026086c20b86a310221e3c3e886a703e21ad419f8261015e45f40228369041a219404040af978a2b347d08c64815b00240d6801f275a09bc2ea80311076211408e90688153181c0d640a58a8e0042050c6530cf619fc17b8b84811b1a8c408877d15f2401c0cd8a84807b01245858af511722d6405283fe802f19ec34e880f20f2167c45592d509e613c46218272801b19ec33f8c008017005c01e800d002e002a01ec0490142203c3c288110efa00f4054808d183a341c06640a98142206c407907913e60374505408d809202840568810807b01241b94017811a00f44e58017014220440568b52814b15443828551285e4ebc26f83a7074a51ac265831b01761f1c39f91e7257e14ac2748464814343b4a9a409b81ae0b8a01ec0b5072200f404680b50086005c9b08b17014243b4408877d0fa20dc4470809b002102866168ad91dc2011204dc67b09d653943c5403d811a010c00486010dce0e3c35e803d03de1524078408d801202d40218b7f0cfe3dbc40887d1011a0e3c04d825702d229c45df95130021026e5bf867f002e2f74032878b0a9a154400884eb25862eda046c0b515f502260ed8d28810709f400340798ace05d40c240778086020c26a921f16f101ce099812e80d31e64021405f8bfa010a02ec6210c46072a008c01100e6014409d8a34802301dc02e8011041e012402f8079071a01a45ad80810e4631a203ccad100d301740348011041e012402f8a5701020e541cd8501152501a6008820f00ee012402f838d00d2259462e82e906fa2d3a034cfe700ed0046094807700222a8416580cc80bb01dc008805d0b3e01a4550820d17ee04e47ad85f91d7e2cb2034c06900ba167c024805f00f2160410b8089073a0e6c0608bea811302040df869e8103203c40d90790f423ebc68f40778092017c009801117322f2403b8b7b073a3d7c044407780262f240088b9911ca012402f807715ee0e6c5d982a3171901ce0398013002202040dc8b98810301cc008808d082e0204024805f21da20443e8886f011f06e4066408180e6020400881b919490236040808d1a46024c5af408d80e6004c0db80790b02085c2fa81ef1316429c680407381022b540098a6d00e63d2c56140818a4201e603c801101022a840dd8a0681132f2c0588af6810301e40e0852c80f3004464f8acf037228ca034c013029e2bda025c0090e85004603c801100d2012c0408fe7004a2b42040c0251a0101e60258013004a2f22039c12d02662b0a034cd23004a012e008804b1a46012c0088b5f0022012c6778011009630a456a8013179a01cc03c868300d101e6059805e80e704e468240698022004c0258bcd18520b4c4be82a318d60e840348261289618847b882f880d30e841ac8bcc80970174025801700be004c03488e516f60a0415190ed171a204416d83a126961e3c83e836517961884380406980960174140804b071e017400b805f00d219ec45582a300e607bc0cc4073a2f220443c7877d0b3e) (q (ReplayFast.packedGroup 6 0x4444a5839d0ef61df483c879d13d503ce03c808d022203cc0a881c1025103ce024806b025a066c13d408d81e601e40468101025a09ec024408d81e603f40468019032a06642cf80db034202940a6814f22f648cc0e38695024102360968199022e04a404685e68237036c0d0854d0b2504060d4919081e7066c03c40f19c523d9c0918f5881b340d473a8183207903560708184815f262c147828905924a7a046c1bd025101460a4818f035900767b18f6b0a4e3c7a00cc0130a4200a406a8019011a0014290801d00a203c402481d90a921b9c033838701b21e043eb877b22a603cca8980ae81e706840eb40f1803203542a486e700ce54141e240d5800a0352046c52102a2001629086e7071e00140468166800b004c2908029000a076437380f10f36436c079804b29aa05fa079c13f014503c60098029071e1b9c3bd9153023604fc080819701e2030405140f19cbe145a00ec521002600a429080f301e200741a8854d03b21b9c0bf816721b61dec3ed811b030a040427192650aaa14ac231817b014503ce290819901e3148400e835101e204fc02440f18a921b9c08d85690026148400e83510a9a076408b802901b21dec07e89b301410076002801d07d103660d782f8803b15a400e813f035600742908019022e0f5415d82b32896065203cc0130051007629081990dce4ca2002c521058e066403c85210dce1524002856b0b2a00741f28066803b019c34a82c5059a0b1c0098051070e1694078801d0c3a0cec7978006803b3b0406c801d0a0a428405540f18b4a1a5430c86250a060362002c521032201e4002855280f301e416380d58a42066203cc0790a9203cc92b4079858e14840ee8079033217e42a482c7058a03c488794030b9501e60ee852101aa0b1400981d90032167c03c85cb02860a1c8378f47000209440c58e1f1e7e00bc2e38f430d563d220eec521058e06520edce1f03063cfa0ecc0132a5a004c0c981dd26c1075e06980a88207070c021810283ab3d9c79c86451ed905760ae8f9683a74e2c091891a83974e1c69c84dc833f00bc823402b834202942cb81ad015200aca40400f8d32003a0bbc633033e05dc3d94043889e010a0e4c4570085070e22d8042837f115402141bd8992010a0dcc5250a9506de292857e82fb14940be40118a7a00420d9c53f002106b62a08010834f150c00841a188e600420cfc4750021063e23b801082eb05d400841778aee00420a7c571002105362ba8010829313c4008414789e60042080c5450021034e275801080f71a441b540798b3e0db202ec0d71049014e45582a28053063c0d08177000e167c1518edf00a601ec069802900f20192029c1770342010408080d300c900a6008814d0a4a063c0d08177000e034c2cf806500520da40d3814f028e01749528463258a1874310826100a639840a4868101a20354303819e80bb0e6c3f187e10f2a20ac96e940904c2194c02e86c480f3152423981ad08de155c03c40d3805206ec028407981a601e4018414181f20502092c125088d06be16a82d3012d06a62b98010801702c406a40078016001a02ec00b00b901460058050834f002c1ad40d5801603520d0c00b15fd066e00585788333002c5a54197801633da0cac00b16d1064e005865a8323002ca83418f801623d20c6c00b188d06160058ce882ff002c60a417780162ee20b9c00b192105ae0058cf282cf002c560415f80162b720a8c00b14b9053e0058ba0829b002c5c8414980162e0a0a3c00b178504b60058b568253002c5b2411180162cca07ec00b16e1038e00588ca8173002c67e40b5801631e2053c00b1a31028e0058c5a8143002c591409780162fba040c00b18c501ee0058be28093002c589404780162a62014c00b14e900960058aca803f1084071401786f63e7a007c2e90079002e005802900f5002e005831d003d002e00581291616011c0058bff082e003c3c087830fae206c26b400f808e002c10d81ef17fe105c0248129002e004c05082f70cb23102005c00b041e20443be8047002e167c4558097014e011c455859f004a003c4c584170b0e261405a402580922d640238b410b3e22ac01280971656028c0f7898b0102044200fc01f03de3ef400b40a783de07e417b82d101f9028e05190ed10221df400b85ed05ee0b44023859f012e22ac58d806301f9028e00b801f03de3ef45854081808e04a400b941f04ca09847bc8b1a808f2d4c02380170266272a023cf4b002f01ec00b8029840207c410a8028802f005c012820f008e004c5778081073607cc576406384ea507a00bc2e10b3e025c45580470026010c00f860103f245e4408881b0f1e1e8457a8aeb149e028c0538549002e2bbc00880f100c62bb2023c049008e167c04b801311f204b45808201012602e400781118b0e0442096c013008e00a458041178a9203c205ac0b50021036e315801081a709bc1984079803611cc41d80790042027c23540a98a760042003c0d300262f6c5238ae3000e15140dc8cb101522da2003ca470022036c6398b6919ee0e2c1e5854901de32c40038d3a81b7344c571812d1099034e5238d2f03762b8a016c6c70021001e1eb8525029231cc1c585490d7e264c138805d06c605340a382bd05121ddc0f781ff013e079419089e701b6047c08b817318620ef41df89b701a6) (ReplayFast.packedGroup 6 0x91c7968f25039e01fc001803f00be533a02ac00501023cdc71480e700c201bc03e80f11ece014c1aa81890a1e141c7a98f0b1eca4774a8c819d006601545568e3500063da414d8e6880df01bc002403f807e042a040c007000a014c1278f67046a3cb41208f25039e09341aa801301061c1c396912726fa3da407880811e1605bc7a6830302d2042478d8bed0346381414f935b06f2023e5e085030159020e0418053049a0394714408380a60904792824d1c5200e4127807501e2143c181407d80fa020628780f080fb03c4029808100fa3cb2040c0051ece38a40c48f5308061a2c79b89910422096455681f9040216c464680e901fe001400382971ece38a40c48f5308063c2c029835506063bfc16b8f4d09320f34535844680f7001c10e4079800e004c03c816903762994009887b00f3004c024806480bb001c0028e41137d014e002852100ba001c009805302d201647a182f10272411c650805f09ca02c44ce405d800a001c3058ca080af504428c80050d4a16bc05940538026014c73a814302c63d0a029c01300a605740a18f4280a7001c002801321763d0c290802b037607140c0404d808a0174032401f8026019456f804b1a6226345b38cf500a6007a025c04b1456001472089c48097001c04740498a42001200cc3550009001e002835d000d00569278b46800f001437280192726182c0248015000e291469681bb15c1005600286e500324e4c305801326c2050c0de864b16c60b1c7994007800a001c31186e500324e4c305801326c2050c7a18f49002a25fc1c383f2800f001437280192726182c0038a491a6206ec5724047826a1d6a00ac019000a001c37284d5051600542438047080e200c1c783e9013606c2023c00509aa0054243847b09120a2c00393951f4a012c0238ead0b5e1c42023c47902f2011a025c00509aa00542438fa50135011e0098479282222dc52c4015800a0a2c26a80070dca005407c84dd01ae011c1f9840704a24e52023c38f03f900560029139002a12c4757842f009500560028079000e0054023868d0ade03ec1af4047808e005614584d508fa029433c817d02e20052023c4d5008e01e414584950ade12bc06180fb15460684002800707aa1b941f99329036e01ec04080050dca4ca4009804d00ae0c1c0574081800e095471b851e80f719ac041809880f30a2c26a848b09b603d40129099096249fc036c015036501ae7f08fdf0306394a003c0050dca001c994806c800f01ac0dd800680db001434392911395001e00291af00da01ac8628013037a050c08a8a9726c2001a036d0650009001e0028521000e213403780c109a901ae0028687252214848d7818715b2001429080450d0e001c372822102aa105c6788063034202940bb802480bb00ac83140518c160012024d1390009011e00292910c163f4a003c0050026148403281bd000d00a670f802f1e7d001e00280130a420a0c023868b25220d74024814300ca4d3c014850b00a20b1c183806f1e8a13540dd800714ed0146002868b25220d74014850f0a0a00141ae929100261b9499483f307d20d9c1c38e3704aa04bc9b080ae80530014290850b0a1e141434586e5267601ec1dc932d02b6046423c803d01b2183c4a78029009719e40124049800a004c345934f049601fc9488ef115f5011e002828306ba001400981430a421a2c37286af126201fc1288679008e1c9407c856e808f00140ae806e80570cac03240298d920012012d1ad09a9005600a813a804302ec73880bb2082070c81e40158dde060c079400d8c120012005c5850c3623a2002c0050b02148a003c54d0aa2036a002c0070322002c006838f002600a400280530db20084022400580160034002816a801b002c0038199025204b4036800d0051002e005819900f204b4003800d82a2167c02480a101c2034c015400b80f2001c0c8804b001a002c01280150043057c00fc18700d60384052400b800e003405c80a302ce002c0b940158322001c0068015004a152417a801f008e08044c58417032618f200fc0070b3e3b7c006819100d602d40c6801f06c6187401080310e1a168c4c78b748043001c010853700b9007e0c8800700d6138c2cf8edf04de007c048802103de262c20b80508043001c2cf81b50041007e1378191000e01ac2cf8edf003e00c4095805d89c6001c2cf805184d600860688096803f108424b801e802b15242cf8edf03420174962861d04de014400a851b029200c200ac549028e05d40548021013e0052035c59f1dbe50e4070877b0342454c30e826104de4abc0b2805180a206b40a38030804b001c00680a7019a0094040800b81d6002a025c5230032148c36f806b01aa012c02440d58a4601ac2a48013071203ba060c1a901b501ae060806b0a4503060cb80130052059c06080d5014503060cc80c1032d03ce81f8fc90a4e40ea071c5bf0b8639ec00082b90d5502ee05d8123008639d205dc19f1cf102be0ed8f3c811b19b433485ef097e20e2006c07905ea014c006808d00a602e2046c19100520e2c138805303d252cc05781730c4207bc190817e80c702940d0848e809301e40cd80e300920ba40ca81990b3e02ec00784e1011a0bf40f7898b2562018c308408d98aa04b407187810fae13f420b8c8d1315012603c808d01e60544096804901fa)))) (q (q (ReplayFast.packedGroup 6 0x40038229001a545c12d80b700120d0427a902105da04dc41c808d01aa027c98880c1247e031c20581e48013001c00082290012003400585a501ed002e00380b506822b4c1a14009800e14143334003800203c400380b50b3a020c77180ed0b6a08c4004800b29fe161a000c007002600040019205048608c407c8b8b0a22014c0a281bd00b61b42001c0270026016400b8e1e8003009c00780011ce2000c73c802101c604aa001c0130286000a00bc05b0c6206f473d83c300a5000e01380011c3e014405f400180fe005c336801b04a2008c11f805100060002011c007016a004c85d83468037004c0a1812b00be3d1c2cf80be802f53fc00380170a22006c16e810f01e1006e0098007002e14440a2800100fe09440288003817e001c18e8f3300061a5c7904017847e16dc078400f801e141c207844724d24ddc0628053003601fc93780231746005c0b6401b881e49a402980070a1e4ddca20866d004e39ec08c801b1cde11e400994110c62387a00dc1bf0c8a39e411c8e66801f140c003800f024e141c2878007018a12c422084bf02420d04014807f046e21e40118ba3003500a60138e77139239ec73686c1003d009e013802924d2135418b86ab027900a602981c90052014c0098143026a3cf2014c0530386009c287920b008a01640148051037a28f2014c013209618c47a3402780e2004c01380370066014c010806900ae00a2019c007006a00ec01c80370066004c26a80470912121c2e28edb12424bfc19b8518808f01c4009811d015e01ac023805500a24bfc71180850615009e0388013009600bc0918053004e058c0268143015d0136003801309aa11ec24380450a1605640ab809503ae3d047a2948b1e25011603880131262015c1ab4027800e012c0c18123005e014c26a80e500ea1c2438a87070e5a013402781570a161e8c1458027019e0112013c04b0306048c017805309aa039403a87090e2a1c1c396804d009e142c06784d508f612243d183170d563bac013880a809f004c7cd8f9300ae1224782871d1d790136003831d02a5012e003831d0096142c7ca80e502a605848e8404b80e2001c783804b009a410c02783c300d1013e2cf88ab0026504409681cd1e7e0b9c029404d8096001c7838013009a50443188f3e809b01c403484d50bc604b2025c0071e0e01c4009804d2086012c027903100ca011c97e8061015d01960388013010e050c0ed4061802618c2027c0130a3210942448f3f010e3ba2026c3c3009740fc038801300a601a428c8f3f0b06016a023cee703063ba2022c07103063b9ca44848b206601b4a45881c804f126425584dd01ea3bba00bc013011603ec09d804b116e04e400b8ec68037135408f80528023074c0234007809203c400380110126045c1008041009e008c2d08e4f084d004600382011dc6014415a40078092218402880070026004405685051386006c4e54011909e001c2828013015a00440e28111003722ac927859f25621564211810d118e077a008c0070a0a142c39580ef0d660044056884f00260194022802b109a09ec455924f0b3e061c58484211d21001e09f80071dc6030a003c13f00a20124100801b000e014c18b814101360dda003c01b027e014400380cd0092028c04481bd00c1006e09f820700a2001c056807d0d6604bc02480130b3a3cbc20b800b124204b408380b3007a0b4400d8053004e06f40264027837a024200dc0130912050405588b7012d002e03b8f2e800f001c00d813f00a2042c2ce85b5082e3b8c0fc81ef01da1acc05880a90092033400980770ab2248409680e9020e02cc01e84ef05a2009c0de8053091211ec45b81ad01ce15440a080ab00162712013c065009a06d44f84007809204fc02880cd003e06f400d80a9027e167408580490d66014406680fb124204b401e855901623b8c0fc85b501da1ad4029800708f621fc2cb401b827e006c06181ef040201ec0248b11002606d4013407b827e01440668b6e8037022409f8051019a012400980ad025e01f407d86b30d6a1564490812d003603cc061811300f641bc365822d020a279c06b8317024a02ec193407b819a0974084807b088e037a089c0cd00fe428411894f91716037a061c13f00a204bc2dd82dd109608ac061802281e704fc02882010226212a044c13f00a20334311805f20962e2c075859f011203cc9bd40fb803e13540de8052813703ec04d413f809203c208fc1bd1689047681c9031024639ba051c1bd014500f608f811d007904ee0de830e826b06f402d412f80a2443a096c051044d001e00381ca800b0744002412b800e088a094c1a50009048600382fe802f001c00b41198526001208bcc490009045600280070405009e00380268223001c594410b84ee0012084c00707810406003838881ff001c64740fd800e2cba079c007042503c60038ca081df4e4c00240eb9c820012073c0070295038600384a681b3529c00240d5800e4fc2068ce6b0009033686280048183001c92840b98dba001205ac68d000902b6345800481531a2400240a78d0e0012051c0071955028600380cc813f001c1e8409b800e0b3a04cc0071415025e00389a48123001c50440838c0a0012040c00717f501f6357800480df001c6594061800e32ba02ac6a9000900fe02980811e6e01bc7b380550476) (ReplayFast.packedGroup 4 0x436c3be879d0ef641e40008049038a007c74b8f828003001c05c80a70036003400290c1002e00040d480d3034e002428f40018026012400d800d000a10940dc800f266a000400380a70172430400b84d50286006400580111351006600d800d000a109405c8bc117f1003e05c80412579000600d800d000a0004212400d803604a4189800d03520084a45400d800e1cac0538019004e147a002c13f001a0124016801b000e02e4053812f084608642ac801d000a0c040078725062e121c04d892104b216c4074400f805a0034097801b0846156400e859f01720014009812f0286029c00780e9017a031c06480cb1322216c0f681d4803b004c0a180b9014e141c5e0800901d2264442d801c801b004c0a1801b000e02e408a81010052003409782190046019c04e84810b2d00360098007014e006c06e84792a3211c41798027001900a605c848700cd0036009814326c20032013c0b9011d008e0098007014e03740978423115600c2010c0a708f2167c01e401b8092493c0784009801210ba00cc0d1000e02e4053837902520382005c01900160c0a00cc30302061422000c1310001005e0f38000801f0a1c000400d807e002e005804303863892005ce2d005e3d72004d4ad0a0e0362003c01900030004066800380a204fa000c0490006)) (q (ReplayFast.packedGroup 2 0x4c03c80050266028402481c50055001603c80090142001400380730101002602481c5000a001c61680eb161d0016002800105a600240509063082e493c0374009800a0284004877b2609002602490790d06001405082d304f6418c20b8009012603fc05281a101b6018c0a780248013005408d80fc800b) (q (ReplayFast.packedGroup 1 0x1400380eb139d001e0058009000a004c0b4800d000e26ec3a081b4801b03ac004400b8012001402e4009800a002404c81c1009228f2004c9b1000b) (ReplayFast.packedGroup 0 0x180090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34354 : (runProg 6 (evenMask 217) (s34354,get4 s34354 0) p34354).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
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
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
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
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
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
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h16 h28 h30 h46 h54 h56 h64 h76 h78 h84 h100 h106 h107 h108 h117 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34354 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3824,Z7598,(R u1 Z4 1)⟩,⟨(R u84 Z903 84),(R Z4825 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u1 Z1675 1),Z5442,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u56 Z2683 56),Z6702,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z194,(R Z4067 u78 78),Z194,Z194⟩,⟨Z1110,(R (R Z4956 u78 78) u106 106),Z1110,Z1110⟩,⟨Z1955,(R Z5591 u100 100),Z1955,Z1955⟩,⟨(R u57 Z3029 57),Z6851,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4322 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1316,(R Z5207 u22 22),Z1316,Z1316⟩,⟨(R u108 (R u107 Z2216 107) 108),(R (R Z5762 u50 50) u106 106),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3337,Z7040,Z3337,Z3337⟩⟩,⟨⟨Z651,Z4647,Z651,Z651⟩,⟨(R Z1496 u125 125),Z5322,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2454,Z6162,Z2454,Z2454⟩,⟨Z3569,Z7219,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3875,Z7698,(R u65 Z25 65)⟩,⟨(R u84 Z944 84),(R (R (R Z4853 u38 38) u50 50) u76 76),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1744,(R Z5471 u106 106),Z1744,Z1744⟩,⟨Z2825,Z6739,Z2825,Z2825⟩⟩,⟨⟨Z292,(R Z4114 u78 78),Z292,Z292⟩,⟨(R u7 Z1145 7),(R Z4983 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1987 7),(R Z5626 u50 50),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6888,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z436,(R Z4400 u50 50),Z436,Z436⟩,⟨Z1358,(R (R Z5229 u22 22) u50 50),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5822,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3384,(R Z7085 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4736 u76 76) u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1566,Z5350,Z1566,Z1566⟩,⟨(R u121 Z2541 121),Z6370,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3619,Z7262,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3976 u76 76) u78 78),(R Z7752 u28 28),(R u1 Z42 1)⟩,⟨(R u84 Z1007 84),(R Z4887 u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u107 Z1802 107),Z5514,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u56 Z2884 56),Z6759,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4227 u22 22),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z5010 u38 38) u78 78),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u71 Z2023 71),(R (R (R Z5666 u50 50) u100 100) u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3231,Z6910,Z3231,Z3231⟩⟩,⟨⟨(R (R (R Z488 u76 76) u78 78) u106 106),Z4451,(R (R (R Z488 u76 76) u78 78) u106 106),(R (R (R Z488 u76 76) u78 78) u106 106)⟩,⟨Z1388,(R (R (R Z5258 u22 22) u38 38) u106 106),Z1388,Z1388⟩,⟨(R Z2346 u125 125),Z5958,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3447,(R Z7131 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u16 Z774 16),(R (R (R Z4772 u22 22) u76 76) u100 100),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1592,(R Z5377 u106 106),Z1592,Z1592⟩,⟨Z2620,Z6502,Z2620,Z2620⟩,⟨Z3663,Z7325,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4020 u76 76),Z7796,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R Z4937 u78 78),Z1023,Z1023⟩,⟨(R Z1844 u44 44),(R (R Z5545 u50 50) u106 106),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u121 Z2952 121),Z6816,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4276 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1265 121),(R (R Z5042 u50 50) u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2083,(R Z5707 u100 100),Z2083,Z2083⟩,⟨(R u126 Z3294 126),Z6975,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u16 Z551 16),(R Z4535 u38 38),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1447,(R Z5291 u22 22),Z1447,Z1447⟩,⟨(R u107 Z2428 107),Z6046,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3501,Z7160,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4793 u50 50) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1637,Z5411,Z1637,Z1637⟩,⟨Z2652,Z6594,Z2652,Z2652⟩,⟨Z3739,(R Z7524 u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3835,Z7613,(R u1 Z12 1)⟩,⟨Z907,(R Z4831 u76 76),Z907,Z907⟩,⟨(R u65 Z1695 65),(R (R Z5448 u50 50) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u84 Z2701 84),Z6715,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4079 u38 38) u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u118 118),(R Z4961 u78 78),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1963,(R Z5597 u100 100),Z1963,Z1963⟩,⟨(R u121 Z3046 121),Z6858,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4339,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1322,(R (R Z5211 u22 22) u38 38),Z1322,Z1322⟩,⟨(R u108 (R u107 Z2221 107) 108),(R (R Z5768 u50 50) u106 106),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3352,Z7046,Z3352,Z3352⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4655,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1533 126),(R Z5328 u100 100),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2482,(R Z6194 u28 28),Z2482,Z2482⟩,⟨Z3575,Z7225,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,(R Z7733 u28 28),(R u65 Z30 65)⟩,⟨(R u84 Z952 84),(R (R Z4861 u76 76) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1761 u100 100),Z5486,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2842,Z6743,Z2842,Z2842⟩⟩,⟨⟨(R Z298 u78 78),(R Z4195 u22 22),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u71 Z1158 71),(R Z4989 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1995 7),(R Z5632 u50 50),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u108 Z3114 108),Z6892,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z447,(R Z4422 u100 100),Z447,Z447⟩,⟨(R Z1364 u28 28),(R (R Z5236 u22 22) u38 38),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5831,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3390,(R Z7097 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4740 u38 38) u76 76) u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1574,(R (R Z5357 u50 50) u100 100),Z1574,Z1574⟩,⟨(R u121 Z2548 121),Z6394,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3635,Z7269,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3988 u76 76),(R Z7766 u28 28),(R u65 Z62 65)⟩,⟨(R u84 Z1011 84),(R (R Z4893 u50 50) u76 76),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1819,Z5520,Z1819,Z1819⟩,⟨(R u56 (R u54 Z2891 54) 56),Z6768,(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4247 u22 22),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1220 84),(R (R Z5016 u78 78) u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u56 Z2047 56),(R Z5680 u100 100),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3242,Z6915,Z3242,Z3242⟩⟩,⟨⟨Z493,(R (R Z4474 u100 100) u106 106),Z493,Z493⟩,⟨Z1392,(R (R Z5263 u22 22) u38 38),Z1392,Z1392⟩,⟨(R u126 Z2388 126),Z5986,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3454,(R Z7136 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4777 u22 22) u76 76),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1598,(R Z5391 u50 50),Z1598,Z1598⟩,⟨Z2633,Z6526,Z2633,Z2633⟩,⟨Z3689,(R Z7355 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4026 u50 50) u76 76),Z7810,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1049 u53 53),(R (R Z4941 u38 38) u78 78),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1897 u53 53),(R Z5560 u50 50),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2957 121),Z6832,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4286,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1274 121),(R Z5056 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2100 57),(R (R Z5715 u38 38) u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3315 u120 120),(R Z6994 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z615,(R Z4564 u106 106),Z615,Z615⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5301 u22 22) u50 50),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u107 Z2433 107),Z6090,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3517,Z7166,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z854 65),(R Z4799 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1653 u80 80),(R Z5421 u106 106),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2658,Z6622,Z2658,Z2658⟩,⟨Z3754,(R Z7568 u28 28),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3859,(R Z7650 u28 28),(R u1 Z16 1)⟩,⟨Z917,(R Z4837 u76 76),Z917,Z917⟩,⟨(R u65 Z1703 65),(R (R Z5454 u38 38) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2758 117),Z6724,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4084 u78 78) u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u118 118),(R (R Z4969 u78 78) u106 106),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1973 u118 118),(R Z5606 u38 38),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6866,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4363,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1331,(R Z5217 u22 22),Z1331,Z1331⟩,⟨(R u108 (R u107 Z2225 107) 108),(R (R Z5774 u50 50) u106 106),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3359,Z7054,Z3359,Z3359⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z4676 u50 50),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R u126 Z1544 126),Z5338,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u108 Z2491 108),Z6222,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3593,(R Z7248 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3923,(R Z7741 u28 28),(R u65 Z34 65)⟩,⟨(R u84 Z999 84),(R (R Z4867 u76 76) u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1765,(R Z5497 u50 50),Z1765,Z1765⟩,⟨(R u117 Z2864 117),Z6748,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4203 u22 22),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1167 71),(R (R Z4995 u78 78) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2010 71),(R Z5641 u50 50),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3200 126),Z6896,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z454,(R Z4430 u106 106),Z454,Z454⟩,⟨Z1370,(R Z5242 u22 22),Z1370,Z1370⟩,⟨(R Z2321 u61 61),(R Z5842 u50 50),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3425,Z7105,Z3425,Z3425⟩⟩,⟨⟨(R u16 Z761 16),(R (R (R Z4745 u50 50) u76 76) u78 78),(R u16 Z761 16),(R u16 Z761 16)⟩,⟨Z1583,(R (R Z5363 u38 38) u106 106),Z1583,Z1583⟩,⟨Z2596,Z6418,Z2596,Z2596⟩,⟨Z3645,Z7275,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4002 u76 76) u100 100),Z7774,(R u65 Z66 65)⟩,⟨(R u84 Z1015 84),(R (R (R Z4925 u22 22) u78 78) u100 100),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1825,(R Z5527 u100 100),Z1825,Z1825⟩,⟨(R u57 Z2940 57),Z6777,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4260,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1235,(R (R Z5030 u50 50) u78 78),Z1235,Z1235⟩,⟨Z2058,(R Z5686 u100 100),Z2058,Z2058⟩,⟨Z3255,(R Z6922 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4491 u50 50) u100 100),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u84 Z1425 84),(R (R Z5270 u22 22) u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2404,Z6002,Z2404,Z2404⟩,⟨Z3470,Z7145,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z817 1),(R Z4784 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1603,(R Z5397 u50 50),Z1603,Z1603⟩,⟨Z2642,(R Z6542 u28 28),Z2642,Z2642⟩,⟨Z3708,Z7375,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z141,(R Z4043 u76 76),Z141,Z141⟩,⟨(R u117 Z1058 117),(R (R Z4946 u50 50) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1903 117),Z5570,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6841 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z4295,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1280 121),(R (R Z5196 u22 22) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2126 121),(R (R Z5732 u38 38) u50 50),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3322,Z7002,Z3322,Z3322⟩⟩,⟨⟨Z625,(R Z4587 u106 106),Z625,Z625⟩,⟨Z1476,(R Z5312 u22 22),Z1476,Z1476⟩,⟨(R u107 Z2438 107),Z6114,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3545,Z7180,Z3545,Z3545⟩⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R Z4806 u76 76),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z1657 u80 80),(R Z5431 u100 100),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2662,Z6642,Z2662,Z2662⟩,⟨Z3759,(R Z7589 u28 28),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,Z7668,(R u65 Z20 65)⟩,⟨(R Z940 u20 20),(R (R Z4842 u76 76) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1714,(R Z5465 u106 106),Z1714,Z1714⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6734,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4099 u50 50) u78 78),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u7 Z1137 7),(R Z4977 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1977,(R Z5612 u106 106),Z1977,Z1977⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6881,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4383 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1339,(R (R Z5223 u22 22) u100 100),Z1339,Z1339⟩,⟨(R u107 Z2233 107),(R Z5788 u106 106),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3376,Z7061,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z720 7),Z4704,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1555,Z5344,Z1555,Z1555⟩,⟨(R u57 Z2521 57),Z6286,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3613,(R Z7254 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3971,(R Z7746 u28 28),(R u1 Z38 1)⟩,⟨(R u84 Z1003 84),(R Z4881 u76 76),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1788,Z5508,Z1788,Z1788⟩,⟨Z2869,(R Z6754 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4213 u22 22) u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),(R (R Z5001 u78 78) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2018 71),(R (R (R Z5657 u38 38) u50 50) u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3206 126),Z6904,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z459,Z4442,Z459,Z459⟩,⟨Z1379,(R (R (R Z5252 u22 22) u50 50) u100 100),Z1379,Z1379⟩,⟨Z2339,(R Z5856 u50 50),Z2339,Z2339⟩,⟨Z3441,Z7126,Z3441,Z3441⟩⟩,⟨⟨(R u16 Z770 16),(R (R Z4768 u22 22) u76 76),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨Z1588,(R Z5371 u38 38),Z1588,Z1588⟩,⟨(R Z2611 u118 118),Z6442,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3653,Z7285,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4011 u76 76) u106 106),Z7780,(R u65 Z70 65)⟩,⟨(R u84 Z1019 84),(R (R (R Z4931 u22 22) u50 50) u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1834,(R (R Z5536 u38 38) u50 50),Z1834,Z1834⟩,⟨(R u57 Z2947 57),(R Z6808 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4268 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1245 57),(R (R Z5036 u50 50) u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5692 u100 100),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R Z3260 u125 125),Z6930,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4512 u100 100),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1433,(R (R Z5276 u22 22) u106 106),Z1433,Z1433⟩,⟨(R Z2423 u43 43),Z6022,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3491,Z7153,Z3491,Z3491⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4788 u38 38) u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u16 Z1614 16),(R Z5403 u50 50),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2646,(R Z6562 u28 28),Z2646,Z2646⟩,⟨Z3715,(R Z7491 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4056 u22 22) u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1103,(R Z4952 u78 78),Z1103,Z1103⟩,⟨Z1919,Z5586,Z1919,Z1919⟩,⟨Z3018,(R Z6846 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z367 71),Z4312,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5201 u22 22),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5742 u38 38) u50 50),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3327,Z7017,Z3327,Z3327⟩⟩,⟨⟨(R Z646 u78 78),Z4631,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1485,(R Z5317 u106 106),Z1485,Z1485⟩,⟨Z2443,Z6138,Z2443,Z2443⟩,⟨Z3550,Z7208,Z3550,Z3550⟩⟩,⟨⟨(R u84 Z894 84),(R (R Z4816 u76 76) u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u1 Z1666 1),Z5436,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2666,Z6666,Z2666,Z2666⟩,⟨Z3789,(R Z7594 u28 28),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,Z7603,(R u1 Z5 1)⟩,⟨(R u84 Z904 84),(R (R Z4826 u76 76) u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1689 65),(R (R Z5443 u38 38) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2690 u20 20) u50 50),Z6710,(R (R Z2690 u20 20) u50 50),(R (R Z2690 u20 20) u50 50)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4068 u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R Z4958 u78 78),Z1114,Z1114⟩,⟨Z1957,(R (R Z5592 u50 50) u100 100),Z1957,Z1957⟩,⟨(R u57 Z3031 57),Z6854,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4324 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1317,(R Z5208 u22 22),Z1317,Z1317⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z5763 u106 106),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3339,Z7042,Z3339,Z3339⟩⟩,⟨⟨(R u16 Z653 16),Z4648,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R Z1497 u125 125),Z5325,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u16 Z2463 16),Z6178,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3570,Z7220,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3880,Z7703,(R u65 Z27 65)⟩,⟨(R u84 Z945 84),(R (R Z4857 u38 38) u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1757,(R Z5472 u106 106),Z1757,Z1757⟩,⟨(R u56 Z2830 56),Z6740,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4115 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1146 7),(R Z4984 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1990 7),Z5627,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6889,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z440,Z4403,Z440,Z440⟩,⟨Z1360,(R Z5233 u22 22),Z1360,Z1360⟩,⟨(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108),(R Z5826 u50 50),(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108)⟩,⟨Z3385,Z7088,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4737 u76 76) u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1568,Z5351,Z1568,Z1568⟩,⟨(R u121 Z2542 121),Z6374,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,Z7263,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3984 u22 22) u76 76),(R Z7753 u28 28),(R u1 Z43 1)⟩,⟨(R u84 Z1008 84),(R Z4888 u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u107 Z1805 107),(R Z5515 u50 50),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u56 Z2885 56),Z6761,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4230 u22 22) u50 50),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1209 84),(R (R Z5013 u78 78) u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2030,(R (R Z5667 u100 100) u106 106),Z2030,Z2030⟩,⟨(R (R Z3232 u61 61) u64 64),Z6911,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u106 106),Z4461,(R (R (R Z489 u76 76) u78 78) u106 106),(R (R (R Z489 u76 76) u78 78) u106 106)⟩,⟨Z1389,(R (R Z5260 u22 22) u38 38),Z1389,Z1389⟩,⟨(R Z2347 u125 125),Z5962,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3449,(R Z7132 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u16 Z775 16),(R (R (R Z4773 u22 22) u38 38) u76 76),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1594,(R Z5380 u106 106),Z1594,Z1594⟩,⟨Z2623,Z6506,Z2623,Z2623⟩,⟨Z3665,Z7336,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4021 u76 76),Z7798,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1034,(R Z4938 u78 78),Z1034,Z1034⟩,⟨Z1871,(R Z5549 u106 106),Z1871,Z1871⟩,⟨(R u121 Z2953 121),(R Z6819 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4283,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1268 121),(R (R Z5045 u50 50) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2089 57),(R (R Z5709 u38 38) u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3302 126),Z6985,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u16 Z557 16),(R Z4547 u38 38),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1461,(R (R Z5292 u22 22) u50 50),Z1461,Z1461⟩,⟨Z2429,(R Z6062 u28 28),Z2429,Z2429⟩,⟨Z3503,Z7161,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z849 65),(R Z4794 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1641,Z5417,Z1641,Z1641⟩,⟨Z2655,Z6602,Z2655,Z2655⟩,⟨Z3741,Z7537,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3837,Z7616,(R u1 Z13 1)⟩,⟨Z908,(R (R Z4832 u50 50) u76 76),Z908,Z908⟩,⟨(R u65 Z1698 65),(R Z5449 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u84 Z2707 84),Z6719,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4081 u78 78) u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1125 u118 118),(R Z4965 u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1965,(R (R Z5598 u38 38) u106 106),Z1965,Z1965⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6860,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4342,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1325,(R (R Z5212 u22 22) u106 106),Z1325,Z1325⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5769 u106 106),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3353,Z7048,Z3353,Z3353⟩⟩,⟨⟨Z705,Z4666,Z705,Z705⟩,⟨(R u126 Z1535 126),(R Z5330 u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u108 Z2485 108),Z6202,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3579,Z7240,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R Z7734 u28 28),(R u65 Z31 65)⟩,⟨Z969,(R (R (R Z4862 u50 50) u76 76) u106 106),Z969,Z969⟩,⟨(R (R Z1762 u100 100) u106 106),Z5487,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2851 u53 53),Z6745,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4196 u22 22),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),(R Z4990 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1996 7),Z5633,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u108 Z3116 108),Z6893,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z450,(R Z4423 u100 100),Z450,Z450⟩,⟨(R Z1365 u28 28),(R (R Z5237 u22 22) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5837,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3413,Z7100,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4741 u76 76) u78 78) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1580,(R Z5358 u100 100),Z1580,Z1580⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6398,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3639,Z7270,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3990 u76 76),(R Z7768 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z1012 84),(R Z4896 u76 76),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1821,(R (R Z5522 u100 100) u106 106),Z1821,Z1821⟩,⟨(R u56 (R u54 Z2894 54) 56),(R Z6769 u28 28),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4248 u22 22),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1222,(R (R Z5019 u78 78) u106 106),Z1222,Z1222⟩,⟨Z2048,(R (R Z5681 u50 50) u100 100),Z2048,Z2048⟩,⟨Z3246,Z6918,Z3246,Z3246⟩⟩,⟨⟨Z496,(R Z4486 u100 100),Z496,Z496⟩,⟨Z1393,(R (R Z5266 u22 22) u38 38),Z1393,Z1393⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z5990 u28 28),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3456,Z7138,Z3456,Z3456⟩⟩,⟨⟨(R u16 Z783 16),(R (R (R Z4778 u22 22) u50 50) u76 76),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1600,Z5392,Z1600,Z1600⟩,⟨Z2634,Z6530,Z2634,Z2634⟩,⟨Z3690,(R Z7360 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4030 u76 76),Z7821,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1053 117),(R (R Z4942 u78 78) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1899,Z5564,Z1899,Z1899⟩,⟨(R u121 Z2961 121),Z6837,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4288,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u121 Z1276 121),(R Z5193 u22 22),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5716 u38 38) u106 106),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3317,(R Z6995 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z618,(R (R Z4567 u50 50) u106 106),Z618,Z618⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5302 u22 22) u50 50),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u107 Z2434 107),Z6094,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3519,Z7170,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z856 65),(R Z4800 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1654,Z5423,Z1654,Z1654⟩,⟨Z2659,Z6626,Z2659,Z2659⟩,⟨Z3756,(R Z7578 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3860,Z7652,(R u1 Z17 1)⟩,⟨Z932,(R (R (R Z4838 u38 38) u76 76) u100 100),Z932,Z932⟩,⟨(R u65 Z1704 65),(R (R Z5458 u38 38) u50 50),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u117 Z2761 117),Z6729,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z247,(R Z4091 u78 78),Z247,Z247⟩,⟨Z1129,(R Z4971 u78 78),Z1129,Z1129⟩,⟨(R Z1974 u118 118),(R Z5609 u106 106),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z3057 121),Z6867,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4367,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1336,(R Z5220 u22 22),Z1336,Z1336⟩,⟨(R u107 Z2226 107),(R (R Z5777 u50 50) u106 106),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3372,(R Z7058 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z4688 u50 50),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R Z1547 u78 78),Z5339,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u108 Z2497 108),Z6226,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3595,(R Z7249 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z3947,(R Z7742 u28 28),Z35⟩,⟨(R u84 Z1000 84),(R Z4876 u76 76),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1768,(R Z5498 u50 50),Z1768,Z1768⟩,⟨(R u117 Z2865 117),Z6750,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4206 u22 22) u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z4996 u50 50) u78 78) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2012 71),(R Z5642 u50 50),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3202 126),Z6898,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z456,(R Z4431 u106 106),Z456,Z456⟩,⟨Z1372,(R Z5245 u22 22),Z1372,Z1372⟩,⟨Z2325,Z5845,Z2325,Z2325⟩,⟨Z3427,(R Z7118 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u16 Z764 16),(R (R Z4746 u76 76) u78 78),(R u16 Z764 16),(R u16 Z764 16)⟩,⟨Z1584,(R Z5365 u38 38),Z1584,Z1584⟩,⟨Z2602,Z6422,Z2602,Z2602⟩,⟨Z3647,Z7276,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4006 u38 38) u76 76),Z7775,(R u65 Z67 65)⟩,⟨(R u84 Z1016 84),(R (R (R Z4926 u22 22) u38 38) u78 78),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1828,(R Z5530 u100 100),Z1828,Z1828⟩,⟨(R u57 Z2941 57),(R Z6796 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4262,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1239 57),(R Z5031 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2071,(R (R Z5687 u50 50) u100 100),Z2071,Z2071⟩,⟨Z3257,Z6923,Z3257,Z3257⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4492 u50 50) u100 100),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1427,(R (R (R Z5271 u22 22) u50 50) u106 106),Z1427,Z1427⟩,⟨Z2405,Z6006,Z2405,Z2405⟩,⟨Z3471,Z7147,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z823 1),(R Z4785 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1604,Z5398,Z1604,Z1604⟩,⟨Z2643,(R Z6546 u28 28),Z2643,Z2643⟩,⟨Z3710,Z7377,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z156,(R Z4044 u76 76),Z156,Z156⟩,⟨(R u117 Z1064 117),(R Z4947 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1905 117),(R Z5575 u50 50),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6842 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4307,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1282,(R (R Z5197 u22 22) u38 38),Z1282,Z1282⟩,⟨(R u121 Z2128 121),(R Z5736 u38 38),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3323,Z7007,Z3323,Z3323⟩⟩,⟨⟨Z637,Z4623,Z637,Z637⟩,⟨Z1479,Z5313,Z1479,Z1479⟩,⟨(R u107 Z2439 107),Z6118,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3546,Z7181,Z3546,Z3546⟩⟩,⟨⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R (R Z4807 u50 50) u76 76),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨(R Z1658 u80 80),(R Z5432 u38 38),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2663,Z6646,Z2663,Z2663⟩,⟨Z3760,(R Z7590 u28 28),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,Z7671,(R u65 Z21 65)⟩,⟨(R Z941 u20 20),(R (R (R Z4843 u50 50) u76 76) u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z5466 u106 106),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6735,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z285,(R (R Z4100 u50 50) u78 78),Z285,Z285⟩,⟨(R u7 Z1139 7),(R Z4978 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1981 7),(R Z5615 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3071,Z6884,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z428 65),(R Z4384 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1340,(R (R Z5225 u22 22) u106 106),Z1340,Z1340⟩,⟨(R u107 Z2234 107),(R Z5817 u50 50),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3378,Z7063,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z722 7),Z4707,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1557,Z5345,Z1557,Z1557⟩,⟨(R u57 Z2522 57),Z6350,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3614,(R Z7255 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3973 u76 76) u78 78),(R Z7748 u28 28),(R u1 Z39 1)⟩,⟨(R u84 Z1004 84),(R Z4882 u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1789 u43 43),(R Z5509 u100 100),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2876 u120 120),Z6756,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4215 u22 22) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5002 u38 38) u78 78) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2019 71),(R (R Z5661 u38 38) u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3209 126),Z6906,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z460,Z4443,Z460,Z460⟩,⟨Z1384,(R (R Z5253 u22 22) u100 100),Z1384,Z1384⟩,⟨(R Z2342 u125 125),(R Z5862 u50 50),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3443,(R Z7128 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u16 Z771 16),(R (R Z4769 u22 22) u76 76),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1589,(R Z5374 u106 106),Z1589,Z1589⟩,⟨(R Z2612 u118 118),Z6446,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3656,Z7290,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4012 u76 76) u106 106),Z7789,(R u65 Z71 65)⟩,⟨(R u84 Z1020 84),(R (R Z4932 u22 22) u78 78),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1837,(R Z5540 u38 38),Z1837,Z1837⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6810,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z334,(R Z4271 u38 38),Z334,Z334⟩,⟨(R u57 Z1248 57),(R Z5037 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2080 u120 120),(R (R Z5693 u50 50) u100 100),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3261 u125 125),(R Z6949 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4515 u38 38) u106 106),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u84 Z1435 84),(R (R Z5286 u22 22) u50 50),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2425,Z6026,Z2425,Z2425⟩,⟨Z3495,Z7155,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4789 u76 76) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5406 u50 50),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2647,(R Z6566 u28 28),Z2647,Z2647⟩,⟨Z3733,Z7494,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4058 u78 78),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1105,(R Z4953 u78 78),Z1105,Z1105⟩,⟨Z1951,(R (R Z5587 u38 38) u100 100),Z1951,Z1951⟩,⟨(R u57 Z3019 57),(R Z6847 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4315,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5202 u22 22) u50 50),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5745 u38 38),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3328,Z7020,Z3328,Z3328⟩⟩,⟨⟨(R Z647 u78 78),Z4643,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1487,Z5319,Z1487,Z1487⟩,⟨(R u107 Z2444 107),Z6142,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3563,Z7210,Z3563,Z3563⟩⟩,⟨⟨Z897,(R Z4819 u76 76),Z897,Z897⟩,⟨(R u1 Z1669 1),(R Z5437 u50 50),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u56 Z2671 56),Z6670,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3799,(R Z7595 u28 28),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,Z7605,(R u1 Z6 1)⟩,⟨(R u84 Z905 84),(R (R Z4828 u76 76) u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1692 65),(R (R Z5444 u100 100) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2694,Z6713,Z2694,Z2694⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4071 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1116,(R Z4959 u78 78),Z1116,Z1116⟩,⟨Z1959,(R Z5593 u100 100),Z1959,Z1959⟩,⟨(R u57 Z3033 57),Z6855,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4330 u106 106),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1319,(R Z5209 u22 22),Z1319,Z1319⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z5766 u106 106),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3341,(R Z7043 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u16 Z654 16),(R Z4650 u50 50),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R Z1498 u125 125),Z5326,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6182,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3572,Z7222,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,Z7705,(R u65 Z28 65)⟩,⟨(R u84 Z948 84),(R (R Z4858 u38 38) u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1759 u100 100) u106 106),Z5481,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u56 Z2831 56),Z6741,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4191 u22 22),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1148 7),(R (R Z4985 u50 50) u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1992 7),Z5630,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u108 Z3105 108),Z6890,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z443,Z4415,Z443,Z443⟩,⟨Z1361,(R Z5234 u22 22),Z1361,Z1361⟩,⟨Z2295,(R Z5827 u50 50),Z2295,Z2295⟩,⟨Z3386,Z7090,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4738 u76 76) u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1571,(R (R Z5352 u38 38) u100 100),Z1571,Z1571⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6382,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3632,Z7265,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3985 u76 76),(R Z7760 u28 28),(R u1 Z44 1)⟩,⟨(R u84 Z1009 84),(R (R Z4889 u50 50) u76 76),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u107 Z1808 107),Z5516,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u56 Z2888 56),Z6762,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4231 u22 22) u50 50),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1213 84),(R (R Z5014 u78 78) u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2035,(R (R Z5670 u100 100) u106 106),Z2035,Z2035⟩,⟨(R (R Z3233 u61 61) u64 64),Z6912,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z4463,(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨Z1390,(R (R Z5261 u22 22) u38 38),Z1390,Z1390⟩,⟨(R u126 Z2377 126),Z5974,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3451,(R Z7134 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u16 Z777 16),(R (R (R Z4774 u22 22) u76 76) u106 106),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1595,(R Z5381 u106 106),Z1595,Z1595⟩,⟨Z2629,Z6514,Z2629,Z2629⟩,⟨Z3666,Z7346,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4022 u76 76),Z7800,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1044 u22 22),(R Z4939 u78 78),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z5550 u106 106),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 Z2955 121),Z6822,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4284,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u121 Z1270 121),(R (R Z5046 u50 50) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2091 57),(R (R Z5710 u38 38) u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3303 126),(R Z6992 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z599,(R Z4560 u106 106),Z599,Z599⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5296 u22 22),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2430,Z6074,Z2430,Z2430⟩,⟨Z3505,Z7164,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z851 65),(R Z4797 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1643,Z5418,Z1643,Z1643⟩,⟨Z2656,Z6610,Z2656,Z2656⟩,⟨Z3750,Z7547,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,Z7625,(R u1 Z14 1)⟩,⟨Z909,(R Z4833 u76 76),Z909,Z909⟩,⟨(R u65 Z1700 65),(R Z5452 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2713 u100 100) u120 120),Z6720,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4082 u78 78) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u118 118),(R Z4966 u78 78),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1968,(R Z5601 u38 38),Z1968,Z1968⟩,⟨(R u121 Z3048 121),Z6861,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4343,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1326,(R Z5214 u22 22),Z1326,Z1326⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z5772 u106 106),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3355,Z7050,Z3355,Z3355⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4672,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u126 Z1539 126),Z5332,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u108 Z2486 108),Z6206,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3589,Z7241,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R Z7739 u28 28),(R u65 Z32 65)⟩,⟨(R u84 Z997 84),(R (R Z4863 u76 76) u106 106),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1763 u106 106),(R Z5488 u50 50),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2862 117),Z6746,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4199 u22 22),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z4992 u78 78) u100 100) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1997 7),Z5636,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u108 Z3117 108),Z6894,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z452,(R Z4424 u100 100),Z452,Z452⟩,⟨Z1368,(R Z5239 u22 22),Z1368,Z1368⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5838 u50 50),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3422,Z7102,Z3422,Z3422⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4743 u76 76) u78 78),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1581,(R Z5361 u100 100),Z1581,Z1581⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6406,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3642,Z7272,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3997 u76 76),Z7769,(R u65 Z64 65)⟩,⟨(R u84 Z1013 84),(R Z4903 u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1822,(R Z5525 u100 100),Z1822,Z1822⟩,⟨(R u56 Z2897 56),Z6772,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 Z327 71),Z4255,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1225 84),(R (R Z5020 u78 78) u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u56 Z2049 56),(R Z5682 u100 100),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3247,Z6919,Z3247,Z3247⟩⟩,⟨⟨Z499,(R (R Z4489 u50 50) u100 100),Z499,Z499⟩,⟨Z1421,(R (R Z5267 u22 22) u38 38),Z1421,Z1421⟩,⟨Z2401,Z5994,Z2401,Z2401⟩,⟨Z3458,Z7140,Z3458,Z3458⟩⟩,⟨⟨Z811,(R (R Z4782 u22 22) u76 76),Z811,Z811⟩,⟨Z1601,Z5395,Z1601,Z1601⟩,⟨Z2635,(R Z6534 u28 28),Z2635,Z2635⟩,⟨Z3691,Z7368,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4031 u76 76),Z7825,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1054,(R Z4944 u78 78),Z1054,Z1054⟩,⟨(R u117 Z1900 117),Z5565,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2962 121),(R Z6839 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4291 u50 50),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u121 Z1277 121),(R Z5194 u22 22),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5727 u38 38),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3318,(R Z6999 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z620,(R Z4571 u106 106),Z620,Z620⟩,⟨(R Z1473 u61 61),(R Z5305 u22 22),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2435,Z6098,Z2435,Z2435⟩,⟨Z3521,Z7172,Z3521,Z3521⟩⟩,⟨⟨Z859,(R (R Z4802 u38 38) u76 76),Z859,Z859⟩,⟨(R Z1655 u80 80),(R Z5425 u50 50),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2660,Z6630,Z2660,Z2660⟩,⟨Z3757,Z7581,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,Z7658,(R u1 Z18 1)⟩,⟨Z935,(R (R (R Z4839 u76 76) u100 100) u106 106),Z935,Z935⟩,⟨Z1706,(R Z5462 u38 38),Z1706,Z1706⟩,⟨(R u117 Z2764 117),Z6731,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4094 u78 78),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u7 Z1132 7),(R Z4972 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1975 u118 118),(R Z5610 u106 106),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6872,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4371,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1337,(R Z5221 u22 22),Z1337,Z1337⟩,⟨(R u107 Z2230 107),(R (R Z5778 u50 50) u106 106),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3373,Z7059,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z716 7),(R Z4691 u50 50),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,(R Z5340 u100 100),Z1553,Z1553⟩,⟨(R Z2504 u80 80),(R Z6254 u28 28),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3596,(R Z7250 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3955,(R Z7743 u28 28),(R u1 Z36 1)⟩,⟨(R u84 Z1001 84),(R (R Z4877 u50 50) u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1771,Z5501,Z1771,Z1771⟩,⟨(R u117 Z2866 117),Z6751,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4210 u22 22) u38 38),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1171 71),(R (R Z4997 u78 78) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2013 71),Z5645,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3203 126),Z6899,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z457,(R Z4432 u106 106),Z457,Z457⟩,⟨Z1373,(R Z5246 u22 22),Z1373,Z1373⟩,⟨Z2334,Z5852,Z2334,Z2334⟩,⟨Z3428,Z7121,Z3428,Z3428⟩⟩,⟨⟨(R u16 Z768 16),(R (R Z4749 u76 76) u78 78),(R u16 Z768 16),(R u16 Z768 16)⟩,⟨Z1585,(R Z5366 u38 38),Z1585,Z1585⟩,⟨(R Z2607 u118 118),Z6430,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3649,Z7278,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4007 u38 38) u76 76),Z7776,(R u65 Z68 65)⟩,⟨(R u84 Z1017 84),(R (R (R Z4927 u22 22) u78 78) u106 106),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1830,(R Z5531 u100 100),Z1830,Z1830⟩,⟨(R u57 Z2945 57),Z6799,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4263,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1242 57),(R Z5034 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5688 u100 100),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R Z3258 u125 125),Z6924,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4506 u100 100),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u84 Z1429 84),(R (R Z5272 u22 22) u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2415,Z6010,Z2415,Z2415⟩,⟨Z3472,Z7149,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z825 1),(R Z4786 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1605,Z5401,Z1605,Z1605⟩,⟨Z2644,(R Z6550 u28 28),Z2644,Z2644⟩,⟨Z3712,Z7378,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4046 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u117 Z1067 117),(R Z4950 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1911 117),(R Z5576 u50 50),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6843 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4308,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1288,(R (R Z5198 u22 22) u106 106),Z1288,Z1288⟩,⟨Z2145,(R Z5737 u38 38),Z2145,Z2145⟩,⟨Z3325,Z7011,Z3325,Z3325⟩⟩,⟨⟨Z638,Z4624,Z638,Z638⟩,⟨Z1481,Z5314,Z1481,Z1481⟩,⟨(R u107 Z2440 107),Z6126,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3547,Z7183,Z3547,Z3547⟩⟩,⟨⟨(R u84 Z891 84),(R Z4812 u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1659,(R Z5433 u106 106),Z1659,Z1659⟩,⟨Z2664,Z6650,Z2664,Z2664⟩,⟨Z3762,(R Z7591 u28 28),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R Z7690 u28 28),(R u65 Z22 65)⟩,⟨(R Z942 u20 20),(R (R Z4847 u76 76) u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1736 u50 50),(R (R Z5467 u50 50) u106 106),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6737,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z286,(R Z4103 u78 78),Z286,Z286⟩,⟨(R u7 Z1141 7),(R (R Z4979 u78 78) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1984 7),(R Z5616 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6885,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4391,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,(R Z5227 u22 22),Z1341,Z1341⟩,⟨(R u107 Z2235 107),Z5818,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3380,Z7065,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4734 u22 22) u76 76) u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1560,(R Z5346 u50 50),Z1560,Z1560⟩,⟨(R u121 Z2535 121),Z6358,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3615,Z7258,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3974 u76 76) u78 78),(R Z7749 u28 28),(R u1 Z40 1)⟩,⟨(R u84 Z1005 84),(R (R Z4883 u50 50) u76 76),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1790 u43 43),(R Z5511 u106 106),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u56 (R u54 Z2879 54) 56),Z6757,(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4216 u22 22) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,(R (R Z5005 u38 38) u78 78),Z1182,Z1182⟩,⟨(R u71 Z2021 71),(R (R Z5662 u38 38) u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z6907 u28 28),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z464,(R Z4447 u50 50),Z464,Z464⟩,⟨Z1385,(R (R Z5256 u22 22) u100 100),Z1385,Z1385⟩,⟨(R Z2344 u125 125),Z5868,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3445,(R Z7129 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u16 Z772 16),(R (R Z4770 u22 22) u76 76),(R u16 Z772 16),(R u16 Z772 16)⟩,⟨Z1590,(R Z5375 u106 106),Z1590,Z1590⟩,⟨Z2613,Z6482,Z2613,Z2613⟩,⟨Z3658,Z7313,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z87,(R Z4018 u76 76),Z7790,Z87⟩,⟨(R u84 Z1021 84),(R (R Z4935 u22 22) u78 78),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1839 u44 44),(R Z5543 u106 106),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u121 Z2949 121),Z6811,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4274 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1253 57),(R Z5040 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z5696 u50 50) u100 100),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u126 Z3291 126),(R Z6961 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u16 Z547 16),(R Z4523 u38 38),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R u84 Z1438 84),(R Z5287 u22 22),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2426 u43 43),Z6030,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3498,Z7156,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z843 65),(R Z4791 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1633,(R Z5407 u50 50),Z1633,Z1633⟩,⟨Z2649,Z6570,Z2649,Z2649⟩,⟨Z3735,(R Z7522 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4059 u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1107,(R (R Z4954 u78 78) u100 100),Z1107,Z1107⟩,⟨Z1952,(R (R Z5588 u100 100) u106 106),Z1952,Z1952⟩,⟨(R u57 Z3020 57),Z6848,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z386 u80 80),Z4318,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5203 u22 22),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5752 u38 38),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3333,Z7029,Z3333,Z3333⟩⟩,⟨⟨(R Z649 u78 78),Z4644,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1490,Z5320,Z1490,Z1490⟩,⟨(R u107 Z2446 107),Z6150,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3564,Z7212,Z3564,Z3564⟩⟩,⟨⟨(R u84 Z901 84),(R (R Z4820 u50 50) u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u1 Z1672 1),Z5438,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2672 56),Z6682,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3822,(R Z7596 u28 28),Z3822,Z3822⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3833,Z7612,(R u1 Z7 1)⟩,⟨(R u84 Z906 84),(R Z4830 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1694 65),(R Z5446 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u84 Z2696 84),Z6714,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4074 u78 78) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1119,(R (R Z4960 u50 50) u78 78),Z1119,Z1119⟩,⟨Z1961,(R Z5596 u100 100),Z1961,Z1961⟩,⟨(R u121 Z3045 121),Z6856,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4331 u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1320,(R (R Z5210 u22 22) u100 100),Z1320,Z1320⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5767 u106 106),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3351,Z7045,Z3351,Z3351⟩⟩,⟨⟨(R u16 Z663 16),Z4654,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u126 Z1530 126),Z5327,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u108 Z2481 108),Z6190,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3574,Z7224,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,Z7713,(R u65 Z29 65)⟩,⟨(R u84 Z950 84),(R (R Z4860 u76 76) u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5482 u50 50),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u56 Z2832 56),Z6742,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4192 u22 22),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u7 Z1149 7),(R Z4986 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1993 7),Z5631,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u108 Z3107 108),(R Z6891 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z446,Z4419,Z446,Z446⟩,⟨(R Z1363 u28 28),(R (R Z5235 u22 22) u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2310,Z5830,Z2310,Z2310⟩,⟨Z3388,Z7092,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4739 u76 76) u78 78) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1572,(R Z5355 u100 100),Z1572,Z1572⟩,⟨(R u121 Z2547 121),Z6390,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3633,Z7267,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3986 u76 76),(R Z7761 u28 28),(R u1 Z45 1)⟩,⟨(R u84 Z1010 84),(R (R Z4892 u50 50) u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1814 u100 100),Z5519,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u56 (R u54 Z2890 54) 56),Z6763,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4235 u22 22),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1219 84),(R (R (R Z5015 u50 50) u78 78) u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u56 Z2036 56),(R (R Z5671 u100 100) u106 106),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6914,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u106 106),Z4467,(R (R (R Z492 u76 76) u78 78) u106 106),(R (R (R Z492 u76 76) u78 78) u106 106)⟩,⟨Z1391,(R (R (R Z5262 u22 22) u38 38) u50 50),Z1391,Z1391⟩,⟨(R u126 Z2382 126),Z5978,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3452,(R Z7135 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u16 Z779 16),(R (R Z4776 u22 22) u76 76),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1597,Z5390,Z1597,Z1597⟩,⟨Z2632,Z6522,Z2632,Z2632⟩,⟨Z3670,(R Z7354 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4023 u76 76),Z7801,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z4940 u78 78) u100 100),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R (R Z1895 u38 38) u53 53),Z5559,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u121 Z2956 121),(R Z6829 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4285,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1271 121),(R Z5049 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2093 57),(R (R (R Z5711 u38 38) u50 50) u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3306 126),(R Z6993 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z609,(R Z4562 u106 106),Z609,Z609⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5297 u22 22),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2431,Z6082,Z2431,Z2431⟩,⟨Z3506,Z7165,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z853 65),(R Z4798 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1650,(R Z5419 u100 100),Z1650,Z1650⟩,⟨Z2657,Z6618,Z2657,Z2657⟩,⟨Z3752,Z7550,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,Z7636,(R u1 Z15 1)⟩,⟨Z915,(R Z4836 u76 76),Z915,Z915⟩,⟨(R u65 Z1701 65),(R Z5453 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u117 Z2757 117),(R Z6721 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4083 u78 78) u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u118 118),(R (R Z4967 u78 78) u100 100),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1971 u118 118),(R (R Z5602 u38 38) u50 50),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z3055 121),Z6864,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4347 u50 50),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1328,(R Z5215 u22 22),Z1328,Z1328⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z5773 u106 106),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3357,Z7051,Z3357,Z3357⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z4675 u50 50),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R u126 Z1541 126),Z5333,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2488,Z6214,Z2488,Z2488⟩,⟨Z3591,Z7243,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3895 u76 76),(R Z7740 u28 28),(R u65 Z33 65)⟩,⟨(R u84 Z998 84),(R (R Z4866 u76 76) u106 106),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1764 u100 100) u106 106),(R Z5494 u50 50),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨(R u117 Z2863 117),Z6747,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4200 u22 22),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),(R (R Z4994 u78 78) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2007 71),Z5637,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3119,Z6895,Z3119,Z3119⟩⟩,⟨⟨Z453,(R Z4427 u38 38),Z453,Z453⟩,⟨Z1369,(R (R Z5241 u22 22) u50 50),Z1369,Z1369⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5841 u50 50),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3424,Z7104,Z3424,Z3424⟩⟩,⟨⟨(R u16 Z759 16),(R (R Z4744 u76 76) u78 78),(R u16 Z759 16),(R u16 Z759 16)⟩,⟨Z1582,(R Z5362 u100 100),Z1582,Z1582⟩,⟨Z2589,(R Z6410 u28 28),Z2589,Z2589⟩,⟨Z3644,Z7273,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3998 u76 76),Z7771,(R u65 Z65 65)⟩,⟨(R u84 Z1014 84),(R (R Z4921 u22 22) u78 78),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1824,(R (R Z5526 u50 50) u100 100),Z1824,Z1824⟩,⟨(R (R u56 Z2903 56) u64 64),Z6773,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4259,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1232 u120 120),(R Z5029 u78 78),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2052 u38 38),(R Z5685 u100 100),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3254,Z6920,Z3254,Z3254⟩⟩,⟨⟨Z514,(R (R Z4490 u50 50) u100 100),Z514,Z514⟩,⟨(R u84 Z1422 84),(R (R Z5269 u22 22) u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2403,Z5998,Z2403,Z2403⟩,⟨Z3469,Z7143,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4783 u22 22) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1602,Z5396,Z1602,Z1602⟩,⟨Z2640,(R Z6538 u28 28),Z2640,Z2640⟩,⟨Z3707,Z7370,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4042 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1056 117),(R Z4945 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1902,(R Z5566 u50 50),Z1902,Z1902⟩,⟨(R u121 Z2963 121),(R Z6840 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4292 u50 50),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1279 121),(R Z5195 u22 22),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5730 u38 38),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3319,(R Z7000 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z621,(R Z4583 u106 106),Z621,Z621⟩,⟨Z1475,(R Z5306 u22 22),Z1475,Z1475⟩,⟨Z2437,Z6102,Z2437,Z2437⟩,⟨Z3524,(R Z7178 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z864,(R (R Z4803 u76 76) u106 106),Z864,Z864⟩,⟨(R Z1656 u80 80),Z5429,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2661,Z6634,Z2661,Z2661⟩,⟨Z3758,(R Z7588 u28 28),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3862,Z7667,(R u65 Z19 65)⟩,⟨(R Z938 u20 20),(R (R Z4841 u76 76) u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1712,(R Z5463 u38 38),Z1712,Z1712⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6732,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4095 u78 78),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1135 7),(R (R Z4973 u50 50) u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1976 u118 118),(R (R Z5611 u50 50) u106 106),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z3059 121),Z6876,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4379 u38 38),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1338,(R Z5222 u22 22),Z1338,Z1338⟩,⟨(R u107 Z2232 107),(R Z5781 u106 106),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3375,Z7060,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z719 7),Z4703,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1554,(R Z5342 u106 106),Z1554,Z1554⟩,⟨Z2507,Z6266,Z2507,Z2507⟩,⟨Z3611,(R Z7252 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3967,(R Z7745 u28 28),(R u1 Z37 1)⟩,⟨(R u84 Z1002 84),(R Z4878 u76 76),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1787 u43 43),Z5502,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2868,Z6753,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4212 u22 22) u38 38),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),(R (R Z5000 u78 78) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2016 71),Z5652,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3205 126),Z6900,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z458,Z4439,Z458,Z458⟩,⟨Z1375,(R (R (R Z5248 u22 22) u100 100) u106 106),Z1375,Z1375⟩,⟨Z2336,(R Z5855 u50 50),Z2336,Z2336⟩,⟨Z3430,Z7123,Z3430,Z3430⟩⟩,⟨⟨(R u16 Z769 16),(R (R Z4750 u76 76) u78 78),(R u16 Z769 16),(R u16 Z769 16)⟩,⟨Z1586,(R (R Z5367 u38 38) u50 50),Z1586,Z1586⟩,⟨(R Z2608 u118 118),Z6438,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3651,Z7284,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4010 u76 76) u106 106),Z7777,(R u65 Z69 65)⟩,⟨(R u84 Z1018 84),(R (R Z4929 u22 22) u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1831,(R (R Z5532 u38 38) u106 106),Z1831,Z1831⟩,⟨(R u57 Z2946 57),Z6804,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4266 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1244 57),(R Z5035 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2078 u100 100),(R Z5691 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R Z3259 u125 125),Z6925,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4508 u100 100),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u84 Z1431 84),(R (R Z5275 u22 22) u106 106),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2417,Z6018,Z2417,Z2417⟩,⟨Z3489,Z7152,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4787 u76 76) u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1606,Z5402,Z1606,Z1606⟩,⟨Z2645,(R Z6558 u28 28),Z2645,Z2645⟩,⟨Z3713,Z7381,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4055 u22 22) u78 78),Z163,Z163⟩,⟨Z1070,(R Z4951 u78 78),Z1070,Z1070⟩,⟨(R u117 Z1914 117),Z5579,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6845 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4311,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5200 u22 22),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z5741 u38 38) u50 50),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3326,Z7014,Z3326,Z3326⟩⟩,⟨⟨Z644,(R Z4627 u50 50),Z644,Z644⟩,⟨Z1484,(R Z5315 u100 100),Z1484,Z1484⟩,⟨Z2441,(R Z6130 u28 28),Z2441,Z2441⟩,⟨Z3548,Z7185,Z3548,Z3548⟩⟩,⟨⟨(R u84 Z892 84),(R Z4813 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u1 Z1663 1),Z5435,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,Z6654,Z2665,Z2665⟩,⟨Z3763,(R Z7592 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R Z7695 u28 28),(R u65 Z23 65)⟩,⟨Z943,(R (R Z4852 u38 38) u76 76),Z943,Z943⟩,⟨(R (R Z1737 u38 38) u50 50),(R Z5468 u106 106),(R (R Z1737 u38 38) u50 50),(R (R Z1737 u38 38) u50 50)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6738 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z289,(R Z4113 u78 78),Z289,Z289⟩,⟨(R u7 Z1143 7),(R (R Z4981 u78 78) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1986 7),Z5625,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6887,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4399 u50 50),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1355,(R Z5228 u22 22),Z1355,Z1355⟩,⟨(R u107 Z2241 107),Z5821,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3382,Z7066,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4735 u76 76) u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1564,Z5347,Z1564,Z1564⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6362 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3616,Z7260,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3975 u76 76) u78 78),(R Z7751 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z1006 84),(R Z4884 u76 76),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1791 u43 43),Z5513,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u56 (R u54 Z2882 54) 56),Z6758,(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4224 u22 22),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u56 Z1191 56),(R (R (R Z5006 u38 38) u50 50) u78 78),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u71 Z2022 71),(R (R Z5664 u100 100) u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3211,Z6909,Z3211,Z3211⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),Z4450,(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1386,(R (R Z5257 u22 22) u100 100),Z1386,Z1386⟩,⟨(R Z2345 u125 125),Z5954,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3446,(R Z7130 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u16 Z773 16),(R (R Z4771 u22 22) u76 76),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1591,(R (R Z5376 u50 50) u106 106),Z1591,Z1591⟩,⟨Z2619,(R Z6494 u28 28),Z2619,Z2619⟩,⟨Z3661,(R Z7322 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z88,(R Z4019 u76 76),Z7794,Z88⟩,⟨(R u84 Z1022 84),(R (R Z4936 u22 22) u78 78),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1843 u44 44),(R Z5544 u106 106),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u121 Z2951 121),Z6813,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4275 u106 106),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u57 Z1254 57),(R Z5041 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2082 u100 100) u120 120),(R (R Z5697 u50 50) u100 100),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u126 Z3293 126),Z6964,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z548,(R (R Z4531 u38 38) u50 50),Z548,Z548⟩,⟨(R Z1443 u76 76),(R Z5290 u22 22),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R Z2427 u43 43),Z6034,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3500,Z7158,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z845 65),(R Z4792 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1634,Z5410,Z1634,Z1634⟩,⟨Z2651,Z6574,Z2651,Z2651⟩,⟨Z3737,(R Z7523 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4060 u78 78),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1108,(R (R Z4955 u38 38) u78 78),Z1108,Z1108⟩,⟨Z1954,(R Z5590 u100 100),Z1954,Z1954⟩,⟨(R u57 Z3022 57),Z6849,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z387,Z4319,Z387,Z387⟩,⟨Z1315,(R Z5206 u22 22),Z1315,Z1315⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5761 u106 106),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3335,Z7039,Z3335,Z3335⟩⟩,⟨⟨(R Z650 u78 78),Z4646,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1495 u125 125),(R Z5321 u50 50),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2451,Z6158,Z2451,Z2451⟩,⟨Z3566,(R Z7217 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u84 Z902 84),(R Z4824 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u1 Z1674 1),Z5441,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2674,Z6686,Z2674,Z2674⟩,⟨Z3823,Z7597,Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34354 ok34354)
